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

public import Papers.arxiv_2511_20047.Defs
public import PaperLib.Geometry.Sphere.CapVolume

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Outer Parallel Bodies and Volume-Drop Lemmas for `arXiv:2511.20047` (Section 3)

Formalization of Section 3 of Kupavskii and Pach, "Non-dissective coverings by planks":
outer parallel bodies `B(K) = Metric.cthickening 1 K`, Propositions 1 and 2, the Case A
spherical-cap volume drop along the vertical line `ℓ`, the monotonicity bridge to Case B,
the unit-sphere normal perturbation bound for Stage 1, and the Case B cone-volume drop.

## Main declarations

* `Papers.«arxiv-2511.20047».outerParallelBody`: outer parallel body `B(K)` at distance `1`.
* `Papers.«arxiv-2511.20047».prop1_outerParallel_inclusion`: Proposition 1 inclusion
  `B(K \ P') ⊆ B(K) \ H ⊆ B(K) \ P''_open`.
* `Papers.«arxiv-2511.20047».prop2_unitBall_at_max`,
  `Papers.«arxiv-2511.20047».prop2_unitBall_at_frontier_max`: Proposition 2 inscribed unit ball
  touching `frontier (B(K))` at an extremal boundary point.
* `Papers.«arxiv-2511.20047».topHeight`: upper intercept height along ray `x₀ + t • n`.
* `Papers.«arxiv-2511.20047».caseAConst`,
  `Papers.«arxiv-2511.20047».caseA_volume_drop`: Case A spherical-cap volume drop `≥ c_A * δ^2`.
* `Papers.«arxiv-2511.20047».topHeight_sub_lt_half_width_imp_inner_le`: Case B height
  consequence `⟪q, u_i⟫ ≤ M_{i-1} + 1 - ε / 2`.
* `Papers.«arxiv-2511.20047».angle_le_of_isMaxOn_closedBall_inter`: normal-angle perturbation
  bound `angle v n ≤ θ` on intersections of `closedBall 0 1` with `θ`-tilted half-spaces.
* `Papers.«arxiv-2511.20047».caseBConst`,
  `Papers.«arxiv-2511.20047».caseB_cone_volume_drop_of_gap`,
  `Papers.«arxiv-2511.20047».caseB_cone_volume_drop`,
  `Papers.«arxiv-2511.20047».caseB_volume_drop`: Case B cone-volume drop
  `≥ c_B * ε^(5 / 2 : ℝ) / θ`.
-/

public section

open Convex Convex.Plank MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_20047

/-! ### 1. Outer Parallel Body, Proposition 1, and Proposition 2 -/

/-- The outer parallel body `B(K)` of `K` at distance `1`, defined as `Metric.cthickening 1 K`. -/
noncomputable def outerParallelBody {E : Type*} [PseudoMetricSpace E] (K : Set E) : Set E :=
  Metric.cthickening 1 K

/-- Definitional unfolding of `outerParallelBody`. -/
theorem outerParallelBody_def {E : Type*} [PseudoMetricSpace E] (K : Set E) :
    outerParallelBody K = Metric.cthickening 1 K := by rfl

/-- Membership characterization for `outerParallelBody`. -/
@[simp]
theorem outerParallelBody_apply {E : Type*} [PseudoMetricSpace E] (K : Set E) (x : E) :
    x ∈ outerParallelBody K ↔ x ∈ Metric.cthickening 1 K :=
  Iff.rfl

private lemma bddAbove_inner_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKb : Bornology.IsBounded K) (u : E) :
    BddAbove ((fun x : E ↦ ⟪x, u⟫) '' K) := by
  rcases hKb.subset_closedBall 0 with ⟨R, hR⟩
  refine ⟨max R 0 * ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left R 0)
  exact (real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg u))

/-- For any nonempty bounded set `K` in a proper inner product space `E`, there exists
`x ∈ closure K` maximizing `⟪·, u⟫` on `closure K` with `⟪x, u⟫ = sSup ((⟪·, u⟫) '' K)`. -/
theorem exists_mem_closure_isMaxOn_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {K : Set E} (hKne : K.Nonempty)
    (hKb : Bornology.IsBounded K) (u : E) :
    ∃ x ∈ closure K, IsMaxOn (fun y : E ↦ ⟪y, u⟫) (closure K) x ∧
      ⟪x, u⟫ = sSup ((fun y : E ↦ ⟪y, u⟫) '' K) := by
  have hcomp : IsCompact (closure K) := hKb.isCompact_closure
  have hcont : ContinuousOn (fun y : E ↦ ⟪y, u⟫) (closure K) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨x, hx_mem, hx_max⟩ := hcomp.exists_isMaxOn hKne.closure hcont
  have hbdd : BddAbove ((fun y : E ↦ ⟪y, u⟫) '' K) := bddAbove_inner_of_isBounded hKb u
  have hle1 : sSup ((fun y : E ↦ ⟪y, u⟫) '' K) ≤ ⟪x, u⟫ := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx_max (subset_closure hy)
  have hle2 : ⟪x, u⟫ ≤ sSup ((fun y : E ↦ ⟪y, u⟫) '' K) := by
    have hclosed : IsClosed {y : E | ⟪y, u⟫ ≤ sSup ((fun z : E ↦ ⟪z, u⟫) '' K)} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact hclosed.closure_subset_iff.mpr (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩) hx_mem
  exact ⟨x, hx_mem, hx_max, le_antisymm hle2 hle1⟩

/-- The supremum of `⟪·, u⟫` on `outerParallelBody K` equals `sSup ((⟪·, u⟫) '' K) + 1`. -/
theorem sSup_inner_outerParallelBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {K : Set E} (hKne : K.Nonempty)
    (hKb : Bornology.IsBounded K) {u : E} (hu : ‖u‖ = 1) :
    sSup ((fun x : E ↦ ⟪x, u⟫) '' outerParallelBody K) =
      sSup ((fun x : E ↦ ⟪x, u⟫) '' K) + 1 := by
  obtain ⟨x₀, hx₀_mem, hx₀_max, hx₀_eq⟩ := exists_mem_closure_isMaxOn_inner hKne hKb u
  obtain ⟨hsub, _, hmax_cthick⟩ := closedBall_subset_cthickening_of_isMaxOn hu hx₀_mem hx₀_max
  have hxu_mem : x₀ + u ∈ outerParallelBody K := by
    rw [outerParallelBody_apply]
    exact hsub (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu])
  have hbdd : BddAbove ((fun x : E ↦ ⟪x, u⟫) '' outerParallelBody K) :=
    bddAbove_inner_of_isBounded (by rw [outerParallelBody_def]; exact hKb.cthickening) u
  have hsup_eq : sSup ((fun x : E ↦ ⟪x, u⟫) '' outerParallelBody K) = ⟪x₀ + u, u⟫ := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨x₀ + u, hxu_mem, rfl⟩)
    refine csSup_le ⟨⟪x₀ + u, u⟫, x₀ + u, hxu_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax_cthick ((outerParallelBody_apply K y).mp hy)
  rw [hsup_eq, inner_add_left, real_inner_self_eq_norm_sq, hu, one_pow, hx₀_eq]

/-- Translating `upperSupportPlank K P` by `P.unitNormal` yields the upper supporting plank of
`outerParallelBody K`. -/
theorem upperSupportPlank_outerParallelBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {K : Set E} (hKne : K.Nonempty)
    (hKb : Bornology.IsBounded K) (P : Plank E) :
    upperSupportPlank (outerParallelBody K) P = (upperSupportPlank K P).translate P.unitNormal := by
  ext
  · simp [upperSupportPlank_def]
  · simp only [shift_upperSupportPlank, Plank.shift_translate, unitNormal_upperSupportPlank,
      sSup_inner_outerParallelBody hKne hKb P.norm_unitNormal, real_inner_self_eq_norm_sq,
      P.norm_unitNormal, one_pow]
    ring

/-- Proposition 1 (`main.tex`, `prop1`): removing the upper supporting plank `P'` of `K` removes
the open half-space `H` (and hence the open plank `P''`) from `outerParallelBody K`. -/
theorem prop1_outerParallel_inclusion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKb : Bornology.IsBounded K) (P : Plank E) :
    let u := P.unitNormal
    let M := sSup ((fun x : E ↦ ⟪x, u⟫) '' K)
    let P' := upperSupportPlank K P
    let P'' := P'.translate u
    let H : Set E := {v | M + 1 - P.width < ⟪v, u⟫}
    outerParallelBody (K \ P'.closedSet) ⊆ outerParallelBody K \ H ∧
      outerParallelBody K \ H ⊆ outerParallelBody K \ P''.openSet := by
  simpa only [outerParallelBody_def] using cthickening_diff_upperSupportPlank_subset hKb P

/-- Proposition 2 (`main.tex`, `prop2`, maximizing-center form): if `x ∈ closure K` maximizes
`⟪·, u⟫` on `closure K` (`‖u‖ = 1`), then `closedBall x 1 ⊆ outerParallelBody K`,
`x + u ∈ frontier (outerParallelBody K)`, and `x + u` maximizes `⟪·, u⟫` on
`outerParallelBody K`. -/
theorem prop2_unitBall_at_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {u x : E} (hu : ‖u‖ = 1) (hx : x ∈ closure K)
    (hmax : IsMaxOn (fun y : E ↦ ⟪y, u⟫) (closure K) x) :
    Metric.closedBall x 1 ⊆ outerParallelBody K ∧
      x + u ∈ frontier (outerParallelBody K) ∧
      IsMaxOn (fun y : E ↦ ⟪y, u⟫) (outerParallelBody K) (x + u) := by
  simpa only [outerParallelBody_def] using closedBall_subset_cthickening_of_isMaxOn hu hx hmax

/-- Proposition 2 (`main.tex`, `prop2`, frontier-point form): if
`s ∈ frontier (outerParallelBody K)` maximizes `⟪·, u⟫` on `outerParallelBody K` (`‖u‖ = 1`),
then `closedBall (s - u) 1 ⊆ outerParallelBody K` touches `frontier (outerParallelBody K)` at
`s`, and `s - u ∈ closure K` maximizes `⟪·, u⟫` on `closure K`. -/
theorem prop2_unitBall_at_frontier_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {K : Set E} (hKne : K.Nonempty) {u s : E}
    (hu : ‖u‖ = 1) (hs : s ∈ frontier (outerParallelBody K))
    (hmax : IsMaxOn (fun y : E ↦ ⟪y, u⟫) (outerParallelBody K) s) :
    s - u ∈ closure K ∧
      Metric.closedBall (s - u) 1 ⊆ outerParallelBody K ∧
      s ∈ Metric.sphere (s - u) 1 ∧
      IsMaxOn (fun y : E ↦ ⟪y, u⟫) (closure K) (s - u) := by
  rw [outerParallelBody_def] at hs hmax
  obtain ⟨w, hw, hsw_ball, hsub⟩ :=
    exists_mem_closure_closedBall_subset_cthickening_of_mem_frontier hKne hs
  have hwu_mem : w + u ∈ Metric.cthickening 1 K := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
  have hle : ⟪w + u, u⟫ ≤ ⟪s, u⟫ := hmax hwu_mem
  have hinner_ge : 1 ≤ ⟪s - w, u⟫ := by
    rw [inner_sub_left]
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_add_left, huu] at hle
    linarith
  have hsw_norm : ‖s - w‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsw_ball
  have hsq : ‖(s - w) - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hu, one_pow]
    nlinarith [norm_nonneg (s - w)]
  have hzero : ‖(s - w) - u‖ = 0 := by nlinarith [sq_nonneg ‖(s - w) - u‖]
  have hw_eq : w = s - u := by
    have hsub0 : s - w - u = 0 := norm_eq_zero.mp hzero
    have heq : s - w = u := sub_eq_zero.mp hsub0
    rw [← heq]
    abel
  subst hw_eq
  refine ⟨hw, by simpa only [outerParallelBody_def] using hsub, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel, hu]
  · intro y hy
    change ⟪y, u⟫ ≤ ⟪s - u, u⟫
    have hyu : y + u ∈ Metric.cthickening 1 K :=
      closedBall_subset_cthickening_of_mem_closure hy 1 <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
    have hmax_y := hmax hyu
    change ⟪y + u, u⟫ ≤ ⟪s, u⟫ at hmax_y
    rw [inner_add_left] at hmax_y
    rw [inner_sub_left]
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    linarith

/-- Volume stopping criterion (`main.tex`, eq. `(1)`): if `volume.real (outerParallelBody K) <
unitBallVolume d`, then `K = ∅`. -/
theorem eq_empty_of_volume_real_outerParallelBody_lt {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKb : Bornology.IsBounded K)
    (hlt : volume.real (outerParallelBody K) < Metric.unitBallVolume d) :
    K = ∅ := by
  rw [outerParallelBody_def] at hlt
  exact eq_empty_of_volume_real_cthickening_lt_unitBallVolume hKb hlt

/-! ### 2. Height Along `ℓ` and Case A Spherical-Cap Volume Drop -/

/-- Upper intercept height `sSup {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K}` along the line
through `x₀` in direction `n`. -/
noncomputable def topHeight {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n x₀ : E) (K : Set E) : ℝ :=
  sSup {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K}

/-- Definitional unfolding of `topHeight`. -/
theorem topHeight_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n x₀ : E) (K : Set E) :
    topHeight n x₀ K = sSup {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K} := by rfl

private lemma bddAbove_topHeight_set {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hKb : Bornology.IsBounded K) {n : E} (hn : ‖n‖ = 1) (x₀ : E) :
    BddAbove {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K} := by
  rcases hKb.cthickening.subset_closedBall x₀ with ⟨R, hR⟩
  refine ⟨max R 0, fun t ht ↦ ?_⟩
  have hmem := hR ht
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    hn, mul_one] at hmem
  exact (le_abs_self t).trans (hmem.trans (le_max_left R 0))

private lemma isClosed_topHeight_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n x₀ : E) (K : Set E) :
    IsClosed {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K} :=
  Metric.isClosed_cthickening.preimage (continuous_const.add (continuous_id.smul continuous_const))

/-- If `x₀ ∈ closure K₀` maximizes `⟪·, n⟫` on `closure K₀` (`‖n‖ = 1`), then
`topHeight n x₀ K₀ = 1`. -/
theorem topHeight_eq_one_of_isMaxOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₀ : Set E} (hK₀b : Bornology.IsBounded K₀) {n x₀ : E} (hn : ‖n‖ = 1)
    (hx₀ : x₀ ∈ closure K₀) (hmax : IsMaxOn (fun y : E ↦ ⟪y, n⟫) (closure K₀) x₀) :
    topHeight n x₀ K₀ = 1 := by
  obtain ⟨hsub, _, hmax_ct⟩ := closedBall_subset_cthickening_of_isMaxOn hn hx₀ hmax
  have h1 : (1 : ℝ) ∈ {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K₀} := by
    refine hsub ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, one_smul, hn]
  refine le_antisymm ?_ (le_csSup (bddAbove_topHeight_set hK₀b hn x₀) h1)
  refine csSup_le ⟨1, h1⟩ fun t ht ↦ ?_
  have hle : ⟪x₀ + t • n, n⟫ ≤ ⟪x₀ + n, n⟫ := hmax_ct ht
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [inner_add_left, real_inner_smul_left, inner_add_left, hnn] at hle
  linarith

/-- Monotonicity of `topHeight` with respect to set inclusion when bounded. -/
theorem topHeight_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Set E} (hK₂b : Bornology.IsBounded K₂) (hsub : K₁ ⊆ K₂)
    {n x₀ : E} (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ Metric.cthickening 1 K₁) :
    topHeight n x₀ K₁ ≤ topHeight n x₀ K₂ := by
  refine csSup_le ⟨0, by simpa using hx₀⟩ fun t ht ↦ ?_
  exact le_csSup (bddAbove_topHeight_set hK₂b hn x₀)
    (Metric.cthickening_subset_of_subset 1 hsub ht)

/-- If `x₀` maximizes `⟪·, n⟫` on `closure K₀`, `K ⊆ K₀`, and
`x₀ ∉ Metric.cthickening 1 K`, then `topHeight n x₀ K ≤ 0`. -/
theorem topHeight_le_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₀ K : Set E} (hsub : K ⊆ K₀) {n x₀ : E} (hn : ‖n‖ = 1)
    (hmax : IsMaxOn (fun y : E ↦ ⟪y, n⟫) (closure K₀) x₀)
    (hnot : x₀ ∉ Metric.cthickening 1 K) :
    topHeight n x₀ K ≤ 0 := by
  by_cases hSne : ({t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K}).Nonempty
  · refine csSup_le hSne fun t ht ↦ ?_
    by_contra ht_pos
    push Not at ht_pos
    have hle_inf : Metric.infEDist x₀ (closure K) ≤
        Metric.infEDist (x₀ + t • n) (closure K) := by
      rw [Metric.le_infEDist]
      intro p hp
      have hp_le : ⟪p, n⟫ ≤ ⟪x₀, n⟫ := hmax (closure_mono hsub hp)
      have hinner_nn : 0 ≤ ⟪x₀ - p, n⟫ := by rw [inner_sub_left]; linarith
      have hnorm_sq : ‖x₀ - p‖ ^ 2 ≤ ‖(x₀ + t • n) - p‖ ^ 2 := by
        have heq : (x₀ + t • n) - p = (x₀ - p) + t • n := by abel
        rw [heq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hn, mul_one,
          real_inner_smul_right]
        have hnonneg : 0 ≤ 2 * (t * ⟪x₀ - p, n⟫) := by positivity
        nlinarith [sq_nonneg t]
      have hdist_le : dist x₀ p ≤ dist (x₀ + t • n) p := by
        simpa only [dist_eq_norm] using le_of_sq_le_sq hnorm_sq (norm_nonneg _)
      have hed_le : edist x₀ p ≤ edist (x₀ + t • n) p := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist_le
      exact (Metric.infEDist_le_edist_of_mem hp).trans hed_le
    have ht_cl : x₀ + t • n ∈ Metric.cthickening 1 (closure K) := by
      rwa [Metric.cthickening_closure]
    rw [Metric.mem_cthickening_iff] at ht_cl
    have hx₀_cl : x₀ ∈ Metric.cthickening 1 (closure K) :=
      Metric.mem_cthickening_iff.mpr (hle_inf.trans ht_cl)
    rw [Metric.cthickening_closure] at hx₀_cl
    exact hnot hx₀_cl
  · rw [topHeight_def, Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]

/-- If `K` is bounded and `x₀ ∈ Metric.cthickening 1 K`, then `x₀ + topHeight n x₀ K • n`
belongs to `Metric.cthickening 1 K`. -/
theorem mem_cthickening_add_topHeight_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKb : Bornology.IsBounded K) {n x₀ : E}
    (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ Metric.cthickening 1 K) :
    x₀ + topHeight n x₀ K • n ∈ Metric.cthickening 1 K :=
  (isClosed_topHeight_set n x₀ K).csSup_mem
    ⟨0, by simpa using hx₀⟩ (bddAbove_topHeight_set hKb hn x₀)

/-- If `K` is bounded and `x₀ ∈ Metric.cthickening 1 K`, then `x₀ + topHeight n x₀ K • n`
belongs to `frontier (Metric.cthickening 1 K)`. -/
theorem add_topHeight_smul_mem_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKb : Bornology.IsBounded K) {n x₀ : E}
    (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ Metric.cthickening 1 K) :
    x₀ + topHeight n x₀ K • n ∈ frontier (Metric.cthickening 1 K) := by
  refine ⟨subset_closure (mem_cthickening_add_topHeight_smul hKb hn hx₀), fun hint ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨ε, hε, hball⟩
  have hmem : x₀ + (topHeight n x₀ K + ε / 2) • n ∈ Metric.cthickening 1 K := hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show x₀ + (topHeight n x₀ K + ε / 2) • n - (x₀ + topHeight n x₀ K • n) =
        (ε / 2) • n by module,
      norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_one]
    linarith
  have hle : topHeight n x₀ K + ε / 2 ≤ topHeight n x₀ K :=
    le_csSup (bddAbove_topHeight_set hKb hn x₀) hmem
  linarith

/-- Explicit positive constant `c_A = ω₃ * exp(-1) / (24 * √(2π))` for the Case A spherical-cap
volume drop. -/
noncomputable def caseAConst : ℝ :=
  Metric.unitBallVolume 3 * (Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)))

/-- Definitional unfolding of `caseAConst`. -/
theorem caseAConst_def :
    caseAConst = Metric.unitBallVolume 3 * (Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi))) := by
  rfl

/-- `caseAConst` is strictly positive. -/
theorem caseAConst_pos : 0 < caseAConst := by
  rw [caseAConst_def]
  have hω : 0 < Metric.unitBallVolume 3 := Metric.unitBallVolume_pos 3
  positivity

/-- `caseAConst ≤ unitBallVolume 3 / 2`. -/
theorem caseAConst_le_half_unitBallVolume : caseAConst ≤ Metric.unitBallVolume 3 / 2 := by
  rw [caseAConst_def]
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsq : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hfrac : Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  nlinarith [Metric.unitBallVolume_pos 3]

private lemma volume_real_openBall_cap_translate {w x₀ : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real {y ∈ Metric.ball x₀ 1 | t < ⟪y - x₀, w⟫} =
      Metric.unitBallVolume 3 * Metric.capVolume 3 t := by
  let cap0 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | t < ⟪y, w⟫}
  have htrans : {y ∈ Metric.ball x₀ 1 | t < ⟪y - x₀, w⟫} = (-x₀ + ·) ⁻¹' cap0 := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, cap0,
      sub_zero]
    rw [show -x₀ + y = y - x₀ by abel]
  rw [Measure.real_def, htrans, MeasureTheory.measure_preimage_add volume (-x₀) cap0,
    ← Measure.real_def, Metric.volume_real_openUnitBallCap_eq (by norm_num) hw ht,
    Metric.volume_real_unitBallCap_eq (by norm_num) hw ht]

private lemma volume_real_sdiff_cthickening_ge {K₀ K_m : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₀b : Bornology.IsBounded K₀) (hsub : K_m ⊆ K₀)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS0 : S ⊆ Metric.cthickening 1 K₀)
    (hSm : Disjoint S (Metric.cthickening 1 K_m)) :
    volume.real S ≤
      volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
  have hfin : volume (Metric.cthickening 1 K₀) ≠ ⊤ := hK₀b.cthickening.measure_lt_top.ne
  have hct_sub : Metric.cthickening 1 K_m ⊆ Metric.cthickening 1 K₀ :=
    Metric.cthickening_subset_of_subset 1 hsub
  have hmeas_m : MeasurableSet (Metric.cthickening 1 K_m) :=
    Metric.isClosed_cthickening.measurableSet
  have hsplit := measureReal_sdiff_add_inter (s := Metric.cthickening 1 K₀) hmeas_m hfin
  rw [Set.inter_eq_right.mpr hct_sub] at hsplit
  have hS_sub : S ⊆ Metric.cthickening 1 K₀ \ Metric.cthickening 1 K_m := fun y hy ↦
    ⟨hS0 hy, fun hym ↦ (Set.disjoint_left.mp hSm) hy hym⟩
  have hmono : volume.real S ≤ volume.real (Metric.cthickening 1 K₀ \ Metric.cthickening 1 K_m) :=
    measureReal_mono hS_sub (measure_ne_top_of_subset Set.sdiff_subset hfin)
  linarith

private lemma exists_unit_sep_point_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCc : Convex ℝ C)
    (hCl : IsClosed C) {p : E} (hp : p ∉ C) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ b ∈ C, ⟪b, w⟫ < ⟪p, w⟫ := by
  obtain ⟨f, u, hfp, hfb⟩ := geometric_hahn_banach_point_closed hCc hCl hp
  let w₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hinner : ∀ x : E, ⟪x, w₀⟫ = f x := fun x ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rcases hCne with ⟨b₀, hb₀⟩
  have hlt₀ : ⟪p, w₀⟫ < ⟪b₀, w₀⟫ := by
    rw [hinner, hinner]
    exact lt_trans hfp (hfb b₀ hb₀)
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right, inner_zero_right] at hlt₀
    exact lt_irrefl _ hlt₀
  have hnw : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  refine ⟨-(‖w₀‖⁻¹ • w₀), ?_, fun b hb ↦ ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
      inv_mul_cancel₀ hnw.ne']
  · have hlt : ⟪p, w₀⟫ < ⟪b, w₀⟫ := by
      rw [hinner, hinner]
      exact lt_trans hfp (hfb b hb)
    rw [inner_neg_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    exact neg_lt_neg (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hnw))

/-- Case A1 (`main.tex:275-277`): if `x₀ ∈ closure K₀` maximizes `⟪·, n⟫` on `closure K₀`,
`K_m ⊆ K₀` is convex, and either `x₀ ∉ Metric.cthickening 1 K_m` or `topHeight n x₀ K_m ≤ 0`,
then `volume.real (cthickening 1 K₀) - volume.real (cthickening 1 K_m) ≥ unitBallVolume 3 / 2`. -/
theorem caseA_volume_drop_of_notMem {K₀ K_m : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₀b : Bornology.IsBounded K₀) (hsub : K_m ⊆ K₀) (hKm_conv : Convex ℝ K_m)
    {n x₀ : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ closure K₀)
    (hmax : IsMaxOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, n⟫) (closure K₀) x₀)
    (hcond : x₀ ∉ Metric.cthickening 1 K_m ∨ topHeight n x₀ K_m ≤ 0) :
    Metric.unitBallVolume 3 / 2 ≤
      volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
  have hball_sub : Metric.ball x₀ 1 ⊆ Metric.cthickening 1 K₀ :=
    Metric.ball_subset_closedBall.trans
      ((closedBall_subset_cthickening_of_isMaxOn hn hx₀ hmax).1)
  by_cases hKm_empty : K_m = ∅
  · subst hKm_empty
    rw [Metric.cthickening_empty, measureReal_empty, sub_zero]
    have hvol_ball : volume.real (Metric.ball x₀ 1) = Metric.unitBallVolume 3 := by
      rw [Measure.real_def, Measure.addHaar_ball_center volume x₀ 1, ← Measure.real_def,
        Metric.volume_real_unitBall_euclideanSpace]
    have hfin : volume (Metric.cthickening 1 K₀) ≠ ⊤ := hK₀b.cthickening.measure_lt_top.ne
    have hle := measureReal_mono hball_sub hfin
    rw [hvol_ball] at hle
    linarith [Metric.unitBallVolume_pos 3]
  · have hKm_ne : K_m.Nonempty := Set.nonempty_iff_ne_empty.mpr hKm_empty
    have hCne : (Metric.cthickening 1 K_m).Nonempty :=
      hKm_ne.mono (Metric.self_subset_cthickening (E := K_m))
    have hCc : Convex ℝ (Metric.cthickening 1 K_m) := hKm_conv.cthickening 1
    have hCl : IsClosed (Metric.cthickening 1 K_m) := Metric.isClosed_cthickening
    have hex_w : ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧
        ∀ b ∈ Metric.cthickening 1 K_m, ⟪b - x₀, w⟫ ≤ 0 := by
      rcases hcond with hx₀_not | htop_le
      · obtain ⟨w, hw, hsep⟩ := exists_unit_sep_point_closed hCne hCc hCl hx₀_not
        refine ⟨w, hw, fun b hb ↦ ?_⟩
        rw [inner_sub_left]
        exact (sub_neg.mpr (hsep b hb)).le
      · have hp_not : ∀ k : ℕ, x₀ + ((k : ℝ) + 1)⁻¹ • n ∉ Metric.cthickening 1 K_m := by
          intro k hk
          have hmem : ((k : ℝ) + 1)⁻¹ ∈ {t : ℝ | x₀ + t • n ∈ Metric.cthickening 1 K_m} := hk
          have hle := le_csSup (bddAbove_topHeight_set (hK₀b.subset hsub) hn x₀) hmem
          have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          rw [← topHeight_def] at hle
          linarith
        choose seq hseq_norm hseq_lt using fun k : ℕ ↦
          exists_unit_sep_point_closed hCne hCc hCl (hp_not k)
        have hseq_sph : ∀ k : ℕ, seq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
          fun k ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hseq_norm k
        obtain ⟨w, hw_sph, φ, hφ_mono, hφ⟩ :=
          (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).tendsto_subseq hseq_sph
        have hw : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
        refine ⟨w, hw, fun b hb ↦ ?_⟩
        have htend_l :
            Filter.Tendsto (fun k ↦ ⟪b - x₀, seq (φ k)⟫) Filter.atTop (nhds ⟪b - x₀, w⟫) :=
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ
        have htend_r : Filter.Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
          refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_)
          refine ⟨Nat.ceil (max M 0), fun k hk ↦ ?_⟩
          have h1 : M ≤ (Nat.ceil (max M 0) : ℝ) :=
            (le_max_left M 0).trans (Nat.le_ceil _)
          have h2 : (Nat.ceil (max M 0) : ℝ) ≤ (φ k : ℝ) := by
            exact_mod_cast le_trans hk (hφ_mono.id_le k)
          linarith
        have hle_ev : ∀ k : ℕ, ⟪b - x₀, seq (φ k)⟫ ≤ ((φ k : ℝ) + 1)⁻¹ := by
          intro k
          have hk := hseq_lt (φ k) b hb
          rw [inner_add_left, real_inner_smul_left] at hk
          have h1 : ⟪b - x₀, seq (φ k)⟫ < ((φ k : ℝ) + 1)⁻¹ * ⟪n, seq (φ k)⟫ := by
            rw [inner_sub_left]; linarith
          have h2 : ⟪n, seq (φ k)⟫ ≤ 1 := by
            calc ⟪n, seq (φ k)⟫ ≤ ‖n‖ * ‖seq (φ k)‖ := real_inner_le_norm _ _
              _ = 1 := by rw [hn, hseq_norm (φ k), mul_one]
          have hpos : (0 : ℝ) ≤ ((φ k : ℝ) + 1)⁻¹ := by positivity
          exact h1.le.trans (mul_le_of_le_one_right hpos h2)
        exact le_of_tendsto_of_tendsto htend_l htend_r (Filter.Eventually.of_forall hle_ev)
    obtain ⟨w, hw, hw_le⟩ := hex_w
    let hemi : Set (EuclideanSpace ℝ (Fin 3)) := {y ∈ Metric.ball x₀ 1 | 0 < ⟪y - x₀, w⟫}
    have hdisj : Disjoint hemi (Metric.cthickening 1 K_m) := by
      rw [Set.disjoint_left]
      intro y hy_h hy_m
      exact not_lt_of_ge (hw_le y hy_m) hy_h.2
    have hvol_hemi : volume.real hemi = Metric.unitBallVolume 3 / 2 := by
      rw [volume_real_openBall_cap_translate hw ⟨by norm_num, by norm_num⟩,
        Metric.capVolume_zero (by norm_num)]
      ring
    calc Metric.unitBallVolume 3 / 2 = volume.real hemi := hvol_hemi.symm
      _ ≤ volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) :=
          volume_real_sdiff_cthickening_ge hK₀b hsub (fun _ hy ↦ hball_sub hy.1) hdisj

/-- Case A2 (`main.tex:258-270`): if `x₀ ∈ Metric.cthickening 1 K_m`, `0 ≤ δ ≤ 1`, and
`topHeight n x₀ K_m ≤ 1 - δ`, then
`volume.real (cthickening 1 K₀) - volume.real (cthickening 1 K_m) ≥ caseAConst * δ ^ 2`. -/
theorem caseA_volume_drop_of_topHeight_le {K₀ K_m : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₀b : Bornology.IsBounded K₀) (hsub : K_m ⊆ K₀) (hKm_conv : Convex ℝ K_m)
    {n x₀ : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ closure K₀)
    (hmax : IsMaxOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, n⟫) (closure K₀) x₀)
    (hx₀_m : x₀ ∈ Metric.cthickening 1 K_m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (htop : topHeight n x₀ K_m ≤ 1 - δ) :
    caseAConst * δ ^ 2 ≤
      volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have hfin : volume (Metric.cthickening 1 K₀) ≠ ⊤ := hK₀b.cthickening.measure_lt_top.ne
    have hle := measureReal_mono (Metric.cthickening_subset_of_subset 1 hsub) hfin
    linarith
  · let t : ℝ := 1 - δ / 2
    let p : EuclideanSpace ℝ (Fin 3) := x₀ + t • n
    have hp_not : p ∉ Metric.cthickening 1 K_m := by
      intro hp
      have hmem : t ∈ {s : ℝ | x₀ + s • n ∈ Metric.cthickening 1 K_m} := hp
      have hle := le_csSup (bddAbove_topHeight_set (hK₀b.subset hsub) hn x₀) hmem
      rw [← topHeight_def] at hle
      dsimp [t] at hle
      linarith
    have hCne : (Metric.cthickening 1 K_m).Nonempty := ⟨x₀, hx₀_m⟩
    obtain ⟨w, hw, hsep⟩ := exists_unit_sep_point_closed hCne (hKm_conv.cthickening 1)
      Metric.isClosed_cthickening hp_not
    have hnw_pos : 0 < ⟪n, w⟫ := by
      have hx₀_lt := hsep x₀ hx₀_m
      dsimp only [p] at hx₀_lt
      rw [inner_add_left, real_inner_smul_left] at hx₀_lt
      have ht_pos : 0 < t := by dsimp [t]; linarith
      exact (mul_pos_iff_of_pos_left ht_pos).mp (by linarith)
    have hnw_le : ⟪n, w⟫ ≤ 1 := by
      calc ⟪n, w⟫ ≤ ‖n‖ * ‖w‖ := real_inner_le_norm n w
        _ = 1 := by rw [hn, hw, mul_one]
    have hsep_t : ∀ b ∈ Metric.cthickening 1 K_m, ⟪b - x₀, w⟫ < t := by
      intro b hb
      have hlt := hsep b hb
      dsimp only [p] at hlt
      rw [inner_add_left, real_inner_smul_left] at hlt
      have hsub_lt : ⟪b - x₀, w⟫ < t * ⟪n, w⟫ := by rw [inner_sub_left]; linarith
      have ht_nn : 0 ≤ t := by dsimp [t]; linarith
      exact lt_of_lt_of_le hsub_lt (mul_le_of_le_one_right ht_nn hnw_le)
    let cap : Set (EuclideanSpace ℝ (Fin 3)) := {y ∈ Metric.ball x₀ 1 | t < ⟪y - x₀, w⟫}
    have hcap_sub : cap ⊆ Metric.cthickening 1 K₀ := fun y hy ↦
      (Metric.ball_subset_closedBall.trans
        (closedBall_subset_cthickening_of_isMaxOn hn hx₀ hmax).1) hy.1
    have hdisj : Disjoint cap (Metric.cthickening 1 K_m) := by
      rw [Set.disjoint_left]
      intro y hy_c hy_m
      exact not_lt_of_gt (hsep_t y hy_m) hy_c.2
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ht_icc1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht_icc.1], ht_icc.2⟩
    have hasymp := (Metric.capVolume_asymp (d := 3) (by norm_num) ht_icc).1
    have hnum : δ ^ 2 / 4 ≤ (1 - t ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) := by
      rw [show (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have h1 : δ / 2 ≤ 1 - t ^ 2 := by
        dsimp [t]
        nlinarith [hδ0, hδ1]
      have h2 : (δ / 2) ^ 2 ≤ (1 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hden : t * Real.sqrt (3 : ℕ) + 1 ≤ 3 := by
      have hsq3 : Real.sqrt (3 : ℕ) ≤ 2 := by
        rw [Nat.cast_ofNat, Real.sqrt_le_iff]
        norm_num
      nlinarith [ht_icc.1, ht_icc.2]
    have hden_pos : 0 < t * Real.sqrt (3 : ℕ) + 1 :=
      by nlinarith [ht_icc.1, Real.sqrt_nonneg (3 : ℕ)]
    have hquot : δ ^ 2 / 12 ≤ (1 - t ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) /
        (t * Real.sqrt (3 : ℕ) + 1) := by
      calc δ ^ 2 / 12 = (δ ^ 2 / 4) / 3 := by ring
        _ ≤ (δ ^ 2 / 4) / (t * Real.sqrt (3 : ℕ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
        _ ≤ (1 - t ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) / (t * Real.sqrt (3 : ℕ) + 1) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have hcap_ge : Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) * δ ^ 2 ≤
        Metric.capVolume 3 t := by
      calc Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) * δ ^ 2
          = (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) * (δ ^ 2 / 12) := by ring
        _ ≤ (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
              ((1 - t ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) / (t * Real.sqrt (3 : ℕ) + 1)) :=
            mul_le_mul_of_nonneg_left hquot (by positivity)
        _ ≤ Metric.capVolume 3 t := hasymp
    have hvol_cap : caseAConst * δ ^ 2 ≤ volume.real cap := by
      rw [volume_real_openBall_cap_translate hw ht_icc1, caseAConst_def]
      calc Metric.unitBallVolume 3 * (Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi))) * δ ^ 2
          = Metric.unitBallVolume 3 * (Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) * δ ^ 2) :=
            by ring
        _ ≤ Metric.unitBallVolume 3 * Metric.capVolume 3 t :=
            mul_le_mul_of_nonneg_left hcap_ge (Metric.unitBallVolume_pos 3).le
    exact hvol_cap.trans (volume_real_sdiff_cthickening_ge hK₀b hsub hcap_sub hdisj)

/-- Unified Case A volume drop (`main.tex:258-279`): if `0 ≤ δ ≤ 1` and either
`x₀ ∉ Metric.cthickening 1 K_m` or `topHeight n x₀ K_m ≤ 1 - δ`, then
`volume.real (cthickening 1 K₀) - volume.real (cthickening 1 K_m) ≥ caseAConst * δ ^ 2`. -/
theorem caseA_volume_drop {K₀ K_m : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₀b : Bornology.IsBounded K₀) (hsub : K_m ⊆ K₀) (hKm_conv : Convex ℝ K_m)
    {n x₀ : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hx₀ : x₀ ∈ closure K₀)
    (hmax : IsMaxOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, n⟫) (closure K₀) x₀)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcond : x₀ ∉ Metric.cthickening 1 K_m ∨ topHeight n x₀ K_m ≤ 1 - δ) :
    caseAConst * δ ^ 2 ≤
      volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
  by_cases hx₀_m : x₀ ∈ Metric.cthickening 1 K_m
  · rcases hcond with hnot | hle
    · exact absurd hx₀_m hnot
    · exact caseA_volume_drop_of_topHeight_le hK₀b hsub hKm_conv hn hx₀ hmax hx₀_m hδ0 hδ1 hle
  · have hhalf := caseA_volume_drop_of_notMem hK₀b hsub hKm_conv hn hx₀ hmax (Or.inl hx₀_m)
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith [hδ0, hδ1]
    calc caseAConst * δ ^ 2 ≤ caseAConst * 1 :=
          mul_le_mul_of_nonneg_left hδsq caseAConst_pos.le
      _ ≤ Metric.unitBallVolume 3 / 2 := by
          rw [mul_one]; exact caseAConst_le_half_unitBallVolume
      _ ≤ volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := hhalf

/-- Monotonicity bridge to Case B: if `K_i ⊆ K_{i-1} \ (upperSupportPlank K_{i-1} P_i).closedSet`,
`K_i ⊆ K₀`, `K_i` is convex, `b_{i-1} ≥ 1 / 2`, `ε = P_i.width ≤ 1 / 2`, and
`b_{i-1} - b_i < ε / 2`, then `q = x₀ + b_{i-1} • n ∈ Metric.cthickening 1 K_{i-1}` satisfies
`⟪q, P_i.unitNormal⟫ ≤ sSup ((⟪·, P_i.unitNormal⟫) '' K_{i-1}) + 1 - ε / 2`. -/
theorem topHeight_sub_lt_half_width_imp_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K₀ K_prev K_curr : Set E} (hK_prev_b : Bornology.IsBounded K_prev)
    (hsub0 : K_curr ⊆ K₀) (hK_curr_conv : Convex ℝ K_curr) (P : Plank E)
    (hstep : K_curr ⊆ K_prev \ (upperSupportPlank K_prev P).closedSet)
    {n x₀ : E} (hn : ‖n‖ = 1)
    (hmax : IsMaxOn (fun y : E ↦ ⟪y, n⟫) (closure K₀) x₀)
    (hb_prev : 1 / 2 ≤ topHeight n x₀ K_prev) (hwidth : P.width ≤ 1 / 2)
    (hdrop : topHeight n x₀ K_prev - topHeight n x₀ K_curr < P.width / 2) :
    x₀ ∈ Metric.cthickening 1 K_curr ∧
      x₀ + topHeight n x₀ K_prev • n ∈ Metric.cthickening 1 K_prev ∧
      ⟪x₀ + topHeight n x₀ K_prev • n, P.unitNormal⟫ ≤
        sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K_prev) + 1 - P.width / 2 := by
  have hb_curr_pos : 0 < topHeight n x₀ K_curr := by linarith
  have hx₀_curr : x₀ ∈ Metric.cthickening 1 K_curr := by
    by_contra hnot
    have hle0 := topHeight_le_zero_of_notMem hsub0 hn hmax hnot
    linarith
  have hK_curr_sub : K_curr ⊆ K_prev := hstep.trans Set.sdiff_subset
  have hx₀_prev : x₀ ∈ Metric.cthickening 1 K_prev :=
    Metric.cthickening_subset_of_subset 1 hK_curr_sub hx₀_curr
  have hq_mem : x₀ + topHeight n x₀ K_prev • n ∈ Metric.cthickening 1 K_prev :=
    mem_cthickening_add_topHeight_smul hK_prev_b hn hx₀_prev
  let t₀ : ℝ := topHeight n x₀ K_prev - P.width / 2
  have ht₀_lt : t₀ < topHeight n x₀ K_curr := by dsimp [t₀]; linarith
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  obtain ⟨t, ht_mem, ht₀_lt_t⟩ := (lt_csSup_iff
    (bddAbove_topHeight_set (hK_prev_b.subset hK_curr_sub) hn x₀)
    ⟨0, by simpa using hx₀_curr⟩).mp ht₀_lt
  have ht_pos : 0 < t := lt_trans ht₀_pos ht₀_lt_t
  let α : ℝ := t₀ / t
  have hα0 : 0 ≤ α := div_nonneg ht₀_pos.le ht_pos.le
  have hα1 : α ≤ 1 := (div_le_one ht_pos).mpr ht₀_lt_t.le
  have hq'_eq : x₀ + t₀ • n = (1 - α) • x₀ + α • (x₀ + t • n) := by
    have hαt : α * t = t₀ := div_mul_cancel₀ t₀ ht_pos.ne'
    calc x₀ + t₀ • n = x₀ + (α * t) • n := by rw [hαt]
      _ = (1 - α) • x₀ + α • (x₀ + t • n) := by module
  have hq'_curr : x₀ + t₀ • n ∈ Metric.cthickening 1 K_curr := by
    rw [hq'_eq]
    exact (hK_curr_conv.cthickening 1) hx₀_curr ht_mem (sub_nonneg.mpr hα1) hα0 (by ring)
  have hprop1 := (prop1_outerParallel_inclusion hK_prev_b P).1
  have hq'_sdiff : x₀ + t₀ • n ∈
      outerParallelBody K_prev \ {v | sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K_prev) +
        1 - P.width < ⟪v, P.unitNormal⟫} :=
    hprop1 (Metric.cthickening_subset_of_subset 1 hstep hq'_curr)
  have hq'_le : ⟪x₀ + t₀ • n, P.unitNormal⟫ ≤
      sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K_prev) + 1 - P.width := by
    by_contra hgt
    push Not at hgt
    exact hq'_sdiff.2 hgt
  have hnu : ⟪n, P.unitNormal⟫ ≤ 1 := by
    calc ⟪n, P.unitNormal⟫ ≤ ‖n‖ * ‖P.unitNormal‖ := real_inner_le_norm n P.unitNormal
      _ = 1 := by rw [hn, P.norm_unitNormal, mul_one]
  have hq_eq : x₀ + topHeight n x₀ K_prev • n = (x₀ + t₀ • n) + (P.width / 2) • n := by
    dsimp [t₀]; module
  refine ⟨hx₀_curr, hq_mem, ?_⟩
  rw [hq_eq, inner_add_left, real_inner_smul_left]
  have hw_nn : 0 ≤ P.width / 2 := div_nonneg P.width_nonneg two_pos.le
  nlinarith

/-! ### 3. Case B Normal-Angle Perturbation and Cone-Volume Drop -/

/-- For any nonempty convex set `K` in a proper inner product space `E`, every frontier point `q`
of `Metric.cthickening 1 K` is supported by a unit vector `v = q - w` with `w ∈ closure K`,
`‖v‖ = 1`, maximizing `⟪·, v⟫` on both `closure K` (at `w`) and `Metric.cthickening 1 K` (at `q`).
-/
theorem exists_mem_closure_isMaxOn_cthickening_of_mem_frontier {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {K : Set E}
    (hKne : K.Nonempty) (hKc : Convex ℝ K) {q : E}
    (hq : q ∈ frontier (Metric.cthickening 1 K)) :
    ∃ w ∈ closure K, ‖q - w‖ = 1 ∧
      IsMaxOn (fun x : E ↦ ⟪x, q - w⟫) (closure K) w ∧
      IsMaxOn (fun x : E ↦ ⟪x, q - w⟫) (Metric.cthickening 1 K) q := by
  have hq_mem : q ∈ Metric.cthickening 1 K := by
    simpa [Metric.isClosed_cthickening.closure_eq] using hq.1
  have hq_cl : q ∈ Metric.cthickening 1 (closure K) := by
    rwa [Metric.cthickening_closure]
  rw [Metric.mem_cthickening_iff] at hq_cl
  obtain ⟨w, hw, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hKne.closure q
  have hnorm_le : ‖q - w‖ ≤ 1 := by
    rw [← dist_eq_norm, ← hdist, Metric.infDist, ← ENNReal.toReal_ofReal zero_le_one]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hq_cl
  have hnorm_ge : 1 ≤ ‖q - w‖ := by
    by_contra hlt
    push Not at hlt
    have hball : Metric.ball w 1 ⊆ Metric.cthickening 1 K :=
      Metric.ball_subset_closedBall.trans (closedBall_subset_cthickening_of_mem_closure hw 1)
    have hq_int : q ∈ interior (Metric.cthickening 1 K) :=
      interior_maximal hball Metric.isOpen_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    exact hq.2 hq_int
  have hv_norm : ‖q - w‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hmax_cl : IsMaxOn (fun x : E ↦ ⟪x, q - w⟫) (closure K) w := by
    intro x hx
    change ⟪x, q - w⟫ ≤ ⟪w, q - w⟫
    have hsub_le : ⟪x - w, q - w⟫ ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      set t : ℝ := min 1 (δ / (‖x - w‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min one_pos (by positivity)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hcomb : (1 - t) • w + t • x ∈ closure K :=
        hKc.closure hw hx (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
      have hinf_le : dist q w ≤ dist q ((1 - t) • w + t • x) := by
        rw [← hdist]
        exact Metric.infDist_le_dist_of_mem hcomb
      have hsq_le : ‖q - w‖ ^ 2 ≤ ‖q - ((1 - t) • w + t • x)‖ ^ 2 := by
        simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hinf_le 2
      have hdiff : q - ((1 - t) • w + t • x) = (q - w) - t • (x - w) := by module
      rw [hv_norm, one_pow, hdiff, norm_sub_sq_real, hv_norm, one_pow, real_inner_smul_right,
        norm_smul, Real.norm_of_nonneg ht_pos.le] at hsq_le
      have hmul : 2 * t * ⟪q - w, x - w⟫ ≤ t ^ 2 * ‖x - w‖ ^ 2 := by linarith
      have hdiv : 2 * ⟪q - w, x - w⟫ ≤ t * ‖x - w‖ ^ 2 := by
        have h1 : t * (2 * ⟪q - w, x - w⟫) ≤ t * (t * ‖x - w‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left h1 ht_pos
      have ht_bound : t ≤ δ / (‖x - w‖ ^ 2 + 1) := min_le_right _ _
      have h2 : t * ‖x - w‖ ^ 2 ≤ δ := by
        calc t * ‖x - w‖ ^ 2 ≤ (δ / (‖x - w‖ ^ 2 + 1)) * ‖x - w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ht_bound (sq_nonneg _)
          _ ≤ (δ / (‖x - w‖ ^ 2 + 1)) * (‖x - w‖ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = δ := div_mul_cancel₀ δ (by positivity)
      rw [real_inner_comm] at hdiv
      linarith
    rw [inner_sub_left] at hsub_le
    linarith
  have hmax_ct : IsMaxOn (fun x : E ↦ ⟪x, q - w⟫) (Metric.cthickening 1 K) q := by
    have hq_eq : w + (q - w) = q := by abel
    have hres := (closedBall_subset_cthickening_of_isMaxOn hv_norm hw hmax_cl).2.2
    rwa [hq_eq] at hres
  exact ⟨w, hw, hv_norm, hmax_cl, hmax_ct⟩

/-- Perturbation bound (`main.tex:296`, Stage 1): if
`K = closedBall 0 1 ∩ ⋂ r, {x | ⟪x, u r⟫ < t r}` with `∀ r, ‖u r‖ = 1 ∧ angle (u r) n ≤ θ`
(`0 ≤ θ < π / 2`), and `w ∈ closure K` maximizes `⟪·, s • n - w⟫` on `closure K` with
`0 ≤ s` and `‖s • n - w‖ = 1`, then `InnerProductGeometry.angle (s • n - w) n ≤ θ`. -/
theorem angle_le_of_isMaxOn_closedBall_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} {n : E} (hn : ‖n‖ = 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) {u : ι → E} {t : ι → ℝ}
    (hu : ∀ r, ‖u r‖ = 1 ∧ InnerProductGeometry.angle (u r) n ≤ θ)
    {s : ℝ} (hs : 0 ≤ s) {w : E}
    (hw : w ∈ closure (Metric.closedBall 0 1 ∩ ⋂ r : ι, {x : E | ⟪x, u r⟫ < t r}))
    (hv_norm : ‖s • n - w‖ = 1)
    (hmax : IsMaxOn (fun x : E ↦ ⟪x, s • n - w⟫)
      (closure (Metric.closedBall 0 1 ∩ ⋂ r : ι, {x : E | ⟪x, u r⟫ < t r})) w) :
    InnerProductGeometry.angle (s • n - w) n ≤ θ := by
  let K : Set E := Metric.closedBall 0 1 ∩ ⋂ r : ι, {x : E | ⟪x, u r⟫ < t r}
  let v : E := s • n - w
  let c : ℝ := Real.cos θ
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hc_le1 : c ≤ 1 := Real.cos_le_one θ
  have hθ_pi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner_v : c ≤ ⟪v, n⟫ := by
    by_contra hlt
    push Not at hlt
    let z : E := v - c⁻¹ • n
    have hzv : 0 < ⟪z, v⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        real_inner_comm]
      have h1 : c⁻¹ * ⟪v, n⟫ < c⁻¹ * c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc_pos)
      rw [inv_mul_cancel₀ hc_pos.ne'] at h1
      linarith
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, inner_zero_left] at hzv
      exact lt_irrefl 0 hzv
    have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    have hzu : ∀ r : ι, ⟪z, u r⟫ < 0 := by
      intro r
      have hur_cos : c ≤ ⟪n, u r⟫ := by
        rw [real_inner_comm, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (hu r).1 hn]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
          ⟨hθ0, hθ_pi⟩ (hu r).2
      have hvu_lt : ⟪v, u r⟫ < 1 := by
        have hle1 : ⟪v, u r⟫ ≤ 1 := by
          calc ⟪v, u r⟫ ≤ ‖v‖ * ‖u r‖ := real_inner_le_norm v (u r)
            _ = 1 := by rw [hv_norm, (hu r).1, mul_one]
        refine lt_of_le_of_ne hle1 fun heq ↦ ?_
        have hsq0 : ‖v - u r‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hv_norm, (hu r).1, one_pow, heq]
          ring
        have hvu_eq : v = u r := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
        have hvn_ge : c ≤ ⟪v, n⟫ := by rw [hvu_eq, real_inner_comm]; exact hur_cos
        linarith
      rw [inner_sub_left, real_inner_smul_left]
      have hcinv : 1 ≤ c⁻¹ * ⟪n, u r⟫ := by
        have := mul_le_mul_of_nonneg_left hur_cos (inv_nonneg.mpr hc_pos.le)
        rwa [inv_mul_cancel₀ hc_pos.ne'] at this
      linarith
    have hzw : ⟪z, w⟫ < 0 := by
      have hw_eq : w = s • n - v := by dsimp [v]; abel
      have hzv_eq : ⟪z, v⟫ = 1 - c⁻¹ * ⟪v, n⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow,
          real_inner_comm]
      have hzn_eq : ⟪z, n⟫ = ⟪v, n⟫ - c⁻¹ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      rw [hw_eq, inner_sub_right, real_inner_smul_right, hzn_eq, hzv_eq]
      have hsc_pos : 0 < s + c⁻¹ := by positivity
      have h1 : (s + c⁻¹) * ⟪v, n⟫ < (s + c⁻¹) * c := mul_lt_mul_of_pos_left hlt hsc_pos
      have hc_inv : c ≤ c⁻¹ := by
        calc c ≤ 1 := hc_le1
          _ ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le1
      have h2 : (s + c⁻¹) * c - (1 + s * c⁻¹) = s * (c - c⁻¹) := by
        field_simp [hc_pos.ne']
        ring
      have h3 : s * (c - c⁻¹) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hc_inv)
      linarith
    let δ : ℝ := -⟪z, w⟫ / ‖z‖ ^ 2
    have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hzw) hz_sq_pos
    have hw_norm : ‖w‖ ≤ 1 := by
      have hw_ball : w ∈ Metric.closedBall (0 : E) 1 :=
        Metric.isClosed_closedBall.closure_subset_iff.mpr Set.inter_subset_left hw
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
    have hw_pert_ball : w + δ • z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w + δ • z‖ ^ 2 < 1 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hδ_pos.le,
          real_inner_comm]
        have hid : 2 * (δ * ⟪z, w⟫) + (δ * ‖z‖) ^ 2 = -(⟪z, w⟫ ^ 2 / ‖z‖ ^ 2) := by
          dsimp [δ]
          field_simp [hz_sq_pos.ne']
          ring
        have hpos_div : 0 < ⟪z, w⟫ ^ 2 / ‖z‖ ^ 2 := div_pos (sq_pos_of_ne_zero hzw.ne) hz_sq_pos
        have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w, hw_norm]
        linarith
      exact le_of_sq_le_sq (by simpa using hsq.le) zero_le_one
    have hw_pert_inter : w + δ • z ∈ ⋂ r : ι, {x : E | ⟪x, u r⟫ < t r} := by
      rw [Set.mem_iInter]
      intro r
      change ⟪w + δ • z, u r⟫ < t r
      have hwr_le : ⟪w, u r⟫ ≤ t r := by
        have hcl : IsClosed {x : E | ⟪x, u r⟫ ≤ t r} :=
          isClosed_le (continuous_id.inner continuous_const) continuous_const
        exact hcl.closure_subset_iff.mpr
          (fun x hx ↦ ((Set.mem_iInter.mp (Set.inter_subset_right hx) r : ⟪x, u r⟫ < t r)).le)
          hw
      rw [inner_add_left, real_inner_smul_left]
      have hneg : δ * ⟪z, u r⟫ < 0 := mul_neg_of_pos_of_neg hδ_pos (hzu r)
      linarith
    have hmem_K : w + δ • z ∈ K := ⟨hw_pert_ball, hw_pert_inter⟩
    have hmax_pert : ⟪w + δ • z, v⟫ ≤ ⟪w, v⟫ := hmax (subset_closure hmem_K)
    rw [inner_add_left, real_inner_smul_left] at hmax_pert
    linarith [mul_pos hδ_pos hzv]
  have hcos_le : Real.cos θ ≤ Real.cos (InnerProductGeometry.angle v n) := by
    rwa [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hv_norm hn]
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge hcos_le (Real.strictAntiOn_cos ⟨hθ0, hθ_pi⟩
    ⟨InnerProductGeometry.angle_nonneg v n, InnerProductGeometry.angle_le_pi v n⟩ hgt)

/-- Triangle inequality for chord distance on the unit sphere via angles to `n`:
if `angle v n ≤ θ` and `angle u n ≤ θ`, then `‖v - u‖ ≤ 2 * θ`. -/
theorem norm_sub_le_two_mul_of_angle_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v u n : E} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    {θ : ℝ} (hvn : InnerProductGeometry.angle v n ≤ θ)
    (hun : InnerProductGeometry.angle u n ≤ θ) :
    ‖v - u‖ ≤ 2 * θ := by
  have h1 : ‖v - n‖ ≤ θ := (InnerProductGeometry.norm_sub_le_angle hv hn).trans hvn
  have h2 : ‖u - n‖ ≤ θ := (InnerProductGeometry.norm_sub_le_angle hu hn).trans hun
  calc ‖v - u‖ = ‖(v - n) - (u - n)‖ := by rw [show v - u = (v - n) - (u - n) by abel]
    _ ≤ ‖v - n‖ + ‖u - n‖ := norm_sub_le _ _
    _ ≤ θ + θ := add_le_add h1 h2
    _ = 2 * θ := by ring

/-- Explicit positive constant `c_B = 1 / (256 * √2)` for the Case B cone-volume drop. -/
noncomputable def caseBConst : ℝ :=
  1 / (256 * Real.sqrt 2)

/-- Definitional unfolding of `caseBConst`. -/
theorem caseBConst_def : caseBConst = 1 / (256 * Real.sqrt 2) := by rfl

/-- `caseBConst` is strictly positive. -/
theorem caseBConst_pos : 0 < caseBConst := by
  rw [caseBConst_def]
  positivity

private lemma volume_real_orthonormal_box
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (w₀ : EuclideanSpace ℝ (Fin 3)) (lo hi : Fin 3 → ℝ) (hle : lo ≤ hi) :
    volume.real ((fun c : Fin 3 → ℝ ↦ w₀ + ∑ k : Fin 3, c k • b k) '' Set.Icc lo hi) =
      ∏ k : Fin 3, (hi k - lo k) := by
  let e₀ : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have he₀_mp : MeasurePreserving e₀ volume volume :=
    b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3))
  have he₀_eq : ∀ c : Fin 3 → ℝ, (∑ k : Fin 3, c k • b k) = e₀ c := fun c ↦ by
    simpa [e₀] using b.sum_repr_symm (WithLp.toLp 2 c)
  have himg : (fun c : Fin 3 → ℝ ↦ w₀ + ∑ k : Fin 3, c k • b k) '' Set.Icc lo hi =
      (-w₀ + ·) ⁻¹' (e₀ '' Set.Icc lo hi) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [← he₀_eq c]; abel
    · rintro ⟨c, hc, hx⟩
      refine ⟨c, hc, ?_⟩
      rw [he₀_eq c]
      exact (eq_add_of_neg_add_eq hx.symm).symm
  have hvol_e₀ : volume (e₀ '' Set.Icc lo hi) = volume (Set.Icc lo hi) := by
    rw [e₀.image_eq_preimage_symm]
    exact he₀_mp.symm.measure_preimage measurableSet_Icc.nullMeasurableSet
  rw [Measure.real_def, himg, MeasureTheory.measure_preimage_add volume (-w₀), hvol_e₀,
    Real.volume_Icc_pi_toReal hle]

private lemma orthonormal_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u e₁ : E} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1) (hperp : ⟪u, e₁⟫ = 0) :
    Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![u, e₁, 0]) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> simp at hi hj
  · simp [hu]
  · simp [hperp]
  · simp [real_inner_comm, hperp]
  · simp [he₁]

private lemma box_point_eq_convex_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w₀ u e₁ e₂ : E) (ε s x₁ x₂ τ a L β : ℝ)
    (hs : τ * (ε / 2) = 1 - s) (hx₁ : τ * (a * L) = x₁)
    (hx₂ : τ * ((1 - a) * β) = x₂) :
    w₀ + (s • u + x₁ • e₁ + x₂ • e₂) =
      (1 - τ) • (w₀ + u) +
        τ • (a • ((w₀ + (1 - ε / 2) • u) + L • e₁) +
          (1 - a) • ((w₀ + (1 - ε / 2) • u) + β • e₂)) := by
  have hs' : s = 1 - τ * (ε / 2) := by linarith
  rw [hs', ← hx₁, ← hx₂]
  module

private lemma box_mem_cthickening {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {w₀ u e₁ e₂ q' : E} (hu : ‖u‖ = 1)
    (he₂_norm : ‖e₂‖ = 1) (he₂_perp0 : ⟪e₂, u⟫ = 0)
    (hw₀_ball : Metric.closedBall w₀ 1 ⊆ Metric.cthickening 1 K)
    (hy_mem : w₀ + u ∈ Metric.cthickening 1 K)
    (hq'_mem : q' ∈ Metric.cthickening 1 K) {ε L : ℝ} (hε0 : 0 < ε) (hε14 : ε ≤ 1 / 4)
    (hL_pos : 0 < L) (hq'_eq : q' = (w₀ + (1 - ε / 2) • u) + L • e₁)
    {s x₁ x₂ : ℝ} (hs_lo : 1 - ε / 2 ≤ s) (hs_hi : s ≤ 1 - ε / 4)
    (hx₁_lo : 0 ≤ x₁) (hx₁_hi : x₁ ≤ L / 4)
    (hx₂_lo : -(Real.sqrt (ε / 2) / 4) ≤ x₂) (hx₂_hi : x₂ ≤ Real.sqrt (ε / 2) / 4) :
    w₀ + (s • u + x₁ • e₁ + x₂ • e₂) ∈ Metric.cthickening 1 K := by
  let r : ℝ := Real.sqrt (ε / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let τ : ℝ := (1 - s) / (ε / 2)
  have hτ_lo : 1 / 2 ≤ τ := by
    dsimp [τ]; rw [le_div_iff₀ (by positivity : 0 < ε / 2)]; linarith
  have hτ_hi : τ ≤ 1 := by
    dsimp [τ]; rw [div_le_one (by positivity)]; linarith
  let a : ℝ := x₁ / (τ * L)
  have ha_nn : 0 ≤ a := div_nonneg hx₁_lo (by positivity)
  have ha_le : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity : 0 < τ * L)]
    calc x₁ ≤ L / 4 := hx₁_hi
      _ = (1 / 2) * (1 / 2 * L) := by ring
      _ ≤ (1 / 2) * (τ * L) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hτ_lo hL_pos.le) (by norm_num)
  let β : ℝ := x₂ / (τ * (1 - a))
  have hτα_ge : 1 / 4 ≤ τ * (1 - a) := by nlinarith
  have hβ_abs : |β| ≤ r := by
    dsimp [β]
    rw [abs_div, abs_of_pos (by linarith : 0 < τ * (1 - a)),
      div_le_iff₀ (by linarith : 0 < τ * (1 - a))]
    have hx₂_abs : |x₂| ≤ r / 4 := abs_le.mpr ⟨hx₂_lo, hx₂_hi⟩
    calc |x₂| ≤ r / 4 := hx₂_abs
      _ = r * (1 / 4) := by ring
      _ ≤ r * (τ * (1 - a)) := mul_le_mul_of_nonneg_left hτα_ge hr_pos.le
  let c₀ : E := w₀ + (1 - ε / 2) • u
  let d : E := c₀ + β • e₂
  have hd_mem : d ∈ Metric.cthickening 1 K := by
    refine hw₀_ball ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd_sub : d - w₀ = (1 - ε / 2) • u + β • e₂ := by dsimp [d, c₀]; module
    have horth_d : ⟪(1 - ε / 2) • u, β • e₂⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, he₂_perp0, mul_zero,
        mul_zero]
    have hdsq : ‖d - w₀‖ ^ 2 ≤ 1 := by
      rw [hd_sub, norm_add_sq_real, horth_d, mul_zero, add_zero, norm_smul, norm_smul, hu,
        he₂_norm, mul_one, mul_one, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs, sq_abs]
      have hβsq : β ^ 2 ≤ ε / 2 := by
        have h1 : |β| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hβ_abs 2
        rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
        exact h1
      nlinarith [hε0, hε14]
    exact le_of_sq_le_sq (by simpa using hdsq) zero_le_one
  have hτ_mul : τ * (ε / 2) = 1 - s := div_mul_cancel₀ (1 - s) (by positivity)
  have ha_mul : τ * (a * L) = x₁ := by
    dsimp [a]; field_simp [show τ ≠ 0 by linarith, hL_pos.ne']
  have hβ_mul : τ * ((1 - a) * β) = x₂ := by
    dsimp [β]; field_simp [show τ ≠ 0 by linarith, show 1 - a ≠ 0 by linarith]
  rw [box_point_eq_convex_combo w₀ u e₁ e₂ ε s x₁ x₂ τ a L β hτ_mul ha_mul hβ_mul, ← hq'_eq]
  have hcomb1 : a • q' + (1 - a) • d ∈ Metric.cthickening 1 K :=
    (hK_conv.cthickening 1) hq'_mem hd_mem ha_nn (by linarith) (by ring)
  exact (hK_conv.cthickening 1) hy_mem hcomb1 (by linarith) (by linarith) (by ring)

/-- Core Case B cone-volume drop from a point `q ∈ Metric.cthickening 1 K_prev` satisfying the
width-gap and secant slope bounds `P.width / 2 ≤ δ_q` and `δ_q ≤ ‖y - q‖ * (2 * θ)`, where
`y = y₀ + P.unitNormal` is the supporting point of `Metric.cthickening 1 K_prev` in direction
`P.unitNormal`. -/
theorem caseB_cone_volume_drop_of_gap
    {K_prev K_curr : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_prev_b : Bornology.IsBounded K_prev) (hK_prev_conv : Convex ℝ K_prev)
    (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (hstep : K_curr ⊆ K_prev \ (upperSupportPlank K_prev P).closedSet)
    (hε14 : P.width ≤ 1 / 4) {θ : ℝ} (hθ0 : 0 < θ) (hθ14 : θ ≤ 1 / 4)
    {y₀ q : EuclideanSpace ℝ (Fin 3)} (hy₀_mem : y₀ ∈ closure K_prev)
    (hy₀_eq : ⟪y₀, P.unitNormal⟫ =
      sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, P.unitNormal⟫) '' K_prev))
    (hq_mem : q ∈ Metric.cthickening 1 K_prev)
    (hδq_ge : P.width / 2 ≤ ⟪y₀ + P.unitNormal - q, P.unitNormal⟫)
    (hδq_le_norm : ⟪y₀ + P.unitNormal - q, P.unitNormal⟫ ≤ ‖y₀ + P.unitNormal - q‖ * (2 * θ)) :
    caseBConst * P.width ^ (5 / 2 : ℝ) / θ ≤
      volume.real (Metric.cthickening 1 K_prev) - volume.real (Metric.cthickening 1 K_curr) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let u : E := P.unitNormal
  let ε : ℝ := P.width
  have hε0 : 0 < ε := P.width_pos
  have hu : ‖u‖ = 1 := P.norm_unitNormal
  let M : ℝ := sSup ((fun x : E ↦ ⟪x, u⟫) '' K_prev)
  have hw₀_ball : Metric.closedBall y₀ 1 ⊆ Metric.cthickening 1 K_prev :=
    closedBall_subset_cthickening_of_mem_closure hy₀_mem 1
  let y : E := y₀ + u
  have hy_mem : y ∈ Metric.cthickening 1 K_prev := hw₀_ball <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
  let δq : ℝ := ⟪y - q, u⟫
  have hδq_pos : 0 < δq := lt_of_lt_of_le (by positivity) hδq_ge
  let t : ℝ := (ε / 2) / δq
  have ht_pos : 0 < t := div_pos (by positivity) hδq_pos
  have ht_le1 : t ≤ 1 := (div_le_one hδq_pos).mpr hδq_ge
  let q' : E := (1 - t) • y + t • q
  have hq'_mem : q' ∈ Metric.cthickening 1 K_prev :=
    (hK_prev_conv.cthickening 1) hy_mem hq_mem (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  let c₀ : E := y₀ + (1 - ε / 2) • u
  have hq'_c₀_perp : ⟪q' - c₀, u⟫ = 0 := by
    have hdiff : q' - c₀ = t • (q - y) + (ε / 2) • u := by
      dsimp only [q', c₀, y]; module
    rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      show ⟪q - y, u⟫ = -δq by dsimp [δq]; rw [inner_sub_left, inner_sub_left]; ring]
    dsimp [t]
    field_simp [hδq_pos.ne']
    ring
  have hq'y_ge : ε / (4 * θ) ≤ ‖q' - y‖ := by
    have hdiff : q' - y = t • (q - y) := by dsimp [q']; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
    dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδq_pos]
    calc (ε / (4 * θ)) * δq ≤ (ε / (4 * θ)) * (‖y - q‖ * (2 * θ)) :=
          mul_le_mul_of_nonneg_left hδq_le_norm (by positivity)
      _ = (ε / 2) * ‖y - q‖ := by field_simp [hθ0.ne']; ring
  let w₀ := y₀
  have hw₀_eq : ⟪w₀, u⟫ = M := hy₀_eq
  let L : ℝ := ‖q' - c₀‖
  have hpyth : ‖q' - y‖ ^ 2 = L ^ 2 + (ε / 2) ^ 2 := by
    have hsplit : q' - y = (q' - c₀) - (ε / 2) • u := by
      dsimp only [c₀, y]; module
    have horth : ⟪q' - c₀, (ε / 2) • u⟫ = 0 := by
      rw [real_inner_smul_right, hq'_c₀_perp, mul_zero]
    rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hL_ge : ε / (8 * θ) ≤ L := by
    have h1 : (ε / (4 * θ)) ^ 2 ≤ ‖q' - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hq'y_ge 2
    have hθsq : (ε / (8 * θ)) ^ 2 ≤ (ε / (4 * θ)) ^ 2 - (ε / 2) ^ 2 := by
      have hfactor : (ε / (4 * θ)) ^ 2 - (ε / 2) ^ 2 - (ε / (8 * θ)) ^ 2 =
          ε ^ 2 * (3 / 64 - θ ^ 2 / 4) / θ ^ 2 := by field_simp [hθ0.ne']; ring
      have h4θ : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hθ0.le hθ14 2
      have hnn : 0 ≤ ε ^ 2 * (3 / 64 - θ ^ 2 / 4) / θ ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
      linarith
    have hLsq : (ε / (8 * θ)) ^ 2 ≤ L ^ 2 := by linarith
    exact le_of_sq_le_sq hLsq (norm_nonneg _)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  let e₁ : E := L⁻¹ • (q' - c₀)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  have he₁_perp : ⟪u, e₁⟫ = 0 := by
    dsimp [e₁]
    rw [real_inner_smul_right, real_inner_comm, hq'_c₀_perp, mul_zero]
  let v₃ : Fin 3 → E := ![u, e₁, 0]
  let s₃ : Set (Fin 3) := {0, 1}
  have horth_v₃ : Orthonormal ℝ (s₃.domRestrict v₃) :=
    orthonormal_two hu he₁_norm he₁_perp
  have hcard : Module.finrank ℝ E = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth_v₃
  have hb0 : b 0 = u := by simpa [v₃] using hb_ext 0 (by simp [s₃])
  have hb1 : b 1 = e₁ := by simpa [v₃] using hb_ext 1 (by simp [s₃])
  let e₂ : E := b 2
  have he₂_norm : ‖e₂‖ = 1 := b.orthonormal.1 2
  have he₂_perp0 : ⟪e₂, u⟫ = 0 := by
    rw [← hb0]; exact b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)
  have he₂_perp1 : ⟪e₂, e₁⟫ = 0 := by
    rw [← hb1]; exact b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)
  let r : ℝ := Real.sqrt (ε / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let lo : Fin 3 → ℝ := ![1 - ε / 2, 0, -(r / 4)]
  let hi : Fin 3 → ℝ := ![1 - ε / 4, L / 4, r / 4]
  have hlohi : lo ≤ hi := fun k ↦ by
    fin_cases k <;> dsimp [lo, hi] <;> linarith
  let Box : Set E := (fun c : Fin 3 → ℝ ↦ w₀ + ∑ k : Fin 3, c k • b k) '' Set.Icc lo hi
  have hBox_sub_ct : Box ⊆ Metric.cthickening 1 K_prev := by
    rintro z ⟨c, hc, rfl⟩
    have hsum : ∑ k : Fin 3, c k • b k = c 0 • u + c 1 • e₁ + c 2 • e₂ := by
      rw [Fin.sum_univ_three, hb0, hb1]
    dsimp only
    rw [hsum]
    have hq'_eq : q' = (w₀ + (1 - ε / 2) • u) + L • e₁ := by
      dsimp only [e₁, c₀]
      rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
      abel
    exact box_mem_cthickening hK_prev_conv hu he₂_norm he₂_perp0 hw₀_ball hy_mem hq'_mem
      hε0 hε14 hL_pos hq'_eq
      (by simpa [lo] using hc.1 0) (by simpa [hi] using hc.2 0)
      (by simpa [lo] using hc.1 1) (by simpa [hi] using hc.2 1)
      (by have h := hc.1 2; simpa [lo, r] using h)
      (by have h := hc.2 2; simpa [hi, r] using h)
  let H : Set E := {v | M + 1 - ε < ⟪v, u⟫}
  have hBox_sub_H : Box ⊆ H := by
    rintro z ⟨c, hc, rfl⟩
    change M + 1 - ε < ⟪w₀ + ∑ k : Fin 3, c k • b k, u⟫
    have hc0 : 1 - ε / 2 ≤ c 0 := by simpa [lo] using hc.1 0
    have hsum_inner : ⟪∑ k : Fin 3, c k • b k, u⟫ = c 0 := by
      rw [Fin.sum_univ_three, hb0, hb1, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        hq'_c₀_perp, real_inner_smul_left, he₂_perp0]
      ring
    rw [inner_add_left, hw₀_eq, hsum_inner]
    linarith
  have hprop1 := (prop1_outerParallel_inclusion hK_prev_b P).1
  have hdisj : Disjoint Box (Metric.cthickening 1 K_curr) := by
    rw [Set.disjoint_left]
    intro z hzB hz_curr
    have hz_sdiff := hprop1 (Metric.cthickening_subset_of_subset 1 hstep hz_curr)
    exact hz_sdiff.2 (hBox_sub_H hzB)
  have hvol_box : volume.real Box = (ε / 4) * (L / 4) * (r / 2) := by
    dsimp [Box]
    rw [volume_real_orthonormal_box b w₀ lo hi hlohi, Fin.prod_univ_three]
    dsimp [lo, hi]
    ring
  have hvol_ge : caseBConst * ε ^ (5 / 2 : ℝ) / θ ≤ volume.real Box := by
    rw [hvol_box, caseBConst_def]
    have hsqrt_div : r = Real.sqrt ε / Real.sqrt 2 := Real.sqrt_div hε0.le 2
    have hpow : ε * ε * Real.sqrt ε = ε ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one ε]
      conv_lhs => arg 1; arg 2; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
      congr 1; norm_num
    have hmul : (ε / 4) * ((ε / (8 * θ)) / 4) * (r / 2) =
        1 / (256 * Real.sqrt 2) * ε ^ (5 / 2 : ℝ) / θ := by
      rw [hsqrt_div, ← hpow]
      ring
    calc 1 / (256 * Real.sqrt 2) * ε ^ (5 / 2 : ℝ) / θ
        = (ε / 4) * ((ε / (8 * θ)) / 4) * (r / 2) := hmul.symm
      _ ≤ (ε / 4) * (L / 4) * (r / 2) := by gcongr
  exact hvol_ge.trans (volume_real_sdiff_cthickening_ge hK_prev_b (hstep.trans Set.sdiff_subset)
    hBox_sub_ct hdisj)

/-- Core Case B cone-volume drop (`main.tex:281-303` and Figure 3): given `K_prev` bounded convex
nonempty in `ℝ^3`, `K_curr ⊆ K_prev \ (upperSupportPlank K_prev P).closedSet` with
`0 < P.width ≤ 1 / 4`, a supporting point `q ∈ cthickening 1 K_prev` with normal `v` satisfying
`‖v - P.unitNormal‖ ≤ 2 * θ` (`0 < θ ≤ 1 / 4`) and `⟪q, P.unitNormal⟫ ≤ M + 1 - P.width / 2`,
the volume drop `volume.real (cthickening 1 K_prev) - volume.real (cthickening 1 K_curr)` is at
least `caseBConst * P.width ^ (5 / 2 : ℝ) / θ`. -/
theorem caseB_cone_volume_drop
    {K_prev K_curr : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_prev_ne : K_prev.Nonempty) (hK_prev_b : Bornology.IsBounded K_prev)
    (hK_prev_conv : Convex ℝ K_prev) (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (hstep : K_curr ⊆ K_prev \ (upperSupportPlank K_prev P).closedSet)
    (hε14 : P.width ≤ 1 / 4) {θ : ℝ} (hθ0 : 0 < θ) (hθ14 : θ ≤ 1 / 4)
    {q v : EuclideanSpace ℝ (Fin 3)} (hq_mem : q ∈ Metric.cthickening 1 K_prev)
    (hv_max : IsMaxOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, v⟫) (Metric.cthickening 1 K_prev) q)
    (hvu : ‖v - P.unitNormal‖ ≤ 2 * θ)
    (hqu : ⟪q, P.unitNormal⟫ ≤
      sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, P.unitNormal⟫) '' K_prev) + 1 - P.width / 2) :
    caseBConst * P.width ^ (5 / 2 : ℝ) / θ ≤
      volume.real (Metric.cthickening 1 K_prev) - volume.real (Metric.cthickening 1 K_curr) := by
  obtain ⟨y₀, hy₀_mem, _, hy₀_eq⟩ :=
    exists_mem_closure_isMaxOn_inner hK_prev_ne hK_prev_b P.unitNormal
  have hy_mem : y₀ + P.unitNormal ∈ Metric.cthickening 1 K_prev :=
    closedBall_subset_cthickening_of_mem_closure hy₀_mem 1 <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, P.norm_unitNormal]
  have hy_inner : ⟪y₀ + P.unitNormal, P.unitNormal⟫ =
      sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, P.unitNormal⟫) '' K_prev) + 1 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, hy₀_eq]
  have hδq_ge : P.width / 2 ≤ ⟪y₀ + P.unitNormal - q, P.unitNormal⟫ := by
    rw [inner_sub_left, hy_inner]; linarith
  have hyq_v : ⟪y₀ + P.unitNormal - q, v⟫ ≤ 0 := by
    rw [inner_sub_left]; exact sub_nonpos.mpr (hv_max hy_mem)
  have hδq_le_norm : ⟪y₀ + P.unitNormal - q, P.unitNormal⟫ ≤
      ‖y₀ + P.unitNormal - q‖ * (2 * θ) := by
    calc ⟪y₀ + P.unitNormal - q, P.unitNormal⟫
        ≤ ⟪y₀ + P.unitNormal - q, P.unitNormal⟫ - ⟪y₀ + P.unitNormal - q, v⟫ := by linarith
      _ = ⟪y₀ + P.unitNormal - q, P.unitNormal - v⟫ := (inner_sub_right _ _ _).symm
      _ ≤ ‖y₀ + P.unitNormal - q‖ * ‖P.unitNormal - v‖ := real_inner_le_norm _ _
      _ = ‖y₀ + P.unitNormal - q‖ * ‖v - P.unitNormal‖ := by rw [norm_sub_rev P.unitNormal v]
      _ ≤ ‖y₀ + P.unitNormal - q‖ * (2 * θ) := mul_le_mul_of_nonneg_left hvu (norm_nonneg _)
  exact caseB_cone_volume_drop_of_gap hK_prev_b hK_prev_conv P hstep hε14 hθ0 hθ14
    hy₀_mem hy₀_eq hq_mem hδq_ge hδq_le_norm

/-- Packaged Stage-1 Case B volume drop (`main.tex:281-303`): combines the monotonicity check,
frontier normal perturbation `angle v n ≤ θ`, and cone-volume drop for
`K_prev = closedBall 0 1 ∩ ⋂ r, {x | ⟪x, u_r⟫ < t_r}`. -/
theorem caseB_volume_drop
    {ι : Type*} {K₀ K_prev K_curr : Set (EuclideanSpace ℝ (Fin 3))}
    {n x₀ : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (hmax : IsMaxOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, n⟫) (closure K₀) x₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ14 : θ ≤ 1 / 4)
    {u : ι → EuclideanSpace ℝ (Fin 3)} {t : ι → ℝ}
    (hu : ∀ r, ‖u r‖ = 1 ∧ InnerProductGeometry.angle (u r) n ≤ θ)
    (hK_prev_eq : K_prev = Metric.closedBall 0 1 ∩ ⋂ r : ι, {x | ⟪x, u r⟫ < t r})
    (hK_prev_ne : K_prev.Nonempty) (hK_prev_conv : Convex ℝ K_prev)
    (hx₀_eq : x₀ = n) (hsub0 : K_curr ⊆ K₀) (hK_curr_conv : Convex ℝ K_curr)
    (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (hstep : K_curr ⊆ K_prev \ (upperSupportPlank K_prev P).closedSet)
    (hPu : InnerProductGeometry.angle P.unitNormal n ≤ θ) (hε14 : P.width ≤ 1 / 4)
    (hb_prev : 1 / 2 ≤ topHeight n x₀ K_prev)
    (hdrop : topHeight n x₀ K_prev - topHeight n x₀ K_curr < P.width / 2) :
    caseBConst * P.width ^ (5 / 2 : ℝ) / θ ≤
      volume.real (Metric.cthickening 1 K_prev) - volume.real (Metric.cthickening 1 K_curr) := by
  have hK_prev_b : Bornology.IsBounded K_prev := by
    rw [hK_prev_eq]
    exact Metric.isBounded_closedBall.subset Set.inter_subset_left
  obtain ⟨hx₀_curr, hq_mem, hqu⟩ := topHeight_sub_lt_half_width_imp_inner_le hK_prev_b hsub0
    hK_curr_conv P hstep hn hmax hb_prev (by linarith) hdrop
  have hx₀_prev : x₀ ∈ Metric.cthickening 1 K_prev :=
    Metric.cthickening_subset_of_subset 1 (hstep.trans Set.sdiff_subset) hx₀_curr
  have hq_fr := add_topHeight_smul_mem_frontier hK_prev_b hn hx₀_prev
  obtain ⟨w, hw_cl, hvw_norm, hmax_cl, hmax_ct⟩ :=
    exists_mem_closure_isMaxOn_cthickening_of_mem_frontier hK_prev_ne hK_prev_conv hq_fr
  let s : ℝ := 1 + topHeight n x₀ K_prev
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hq_eq : x₀ + topHeight n x₀ K_prev • n = s • n := by
    dsimp [s]; nth_rw 1 [hx₀_eq]; module
  rw [hq_eq] at hvw_norm hmax_cl hmax_ct
  rw [hK_prev_eq] at hw_cl hmax_cl
  have hvn : InnerProductGeometry.angle (s • n - w) n ≤ θ :=
    angle_le_of_isMaxOn_closedBall_inter hn hθ0.le (by linarith [Real.pi_gt_three]) hu hs hw_cl
      hvw_norm hmax_cl
  have hvu : ‖(s • n - w) - P.unitNormal‖ ≤ 2 * θ :=
    norm_sub_le_two_mul_of_angle_le hvw_norm P.norm_unitNormal hn hvn hPu
  rw [← hq_eq] at hmax_ct hvu
  exact caseB_cone_volume_drop hK_prev_ne hK_prev_b hK_prev_conv P hstep hε14 hθ0 hθ14 hq_mem
    hmax_ct hvu hqu

end Papers.arxiv_2511_20047
