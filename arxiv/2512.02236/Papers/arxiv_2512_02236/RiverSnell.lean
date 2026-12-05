module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold and Jaewoo Park,
   "Snell meets Fagnano. Path optimization through an imperfect mirror.", arXiv:2512.02236,
   https://arxiv.org/abs/2512.02236. Original paper copyright (c) 2025 Maxim Arnold and
   Jaewoo Park, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.CircleProjection
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# The Classical and Weighted River Problems and Snell's Law (`arXiv:2512.02236`)

Formalization of the introductory path-optimization results in Maxim Arnold and Jaewoo Park,
*Snell meets Fagnano. Path optimization through an imperfect mirror.*, `arXiv:2512.02236`
(`OBSOLETE.tex`, lines 55–128): the classical Heron/river reflection
problem on a planar affine line, the weighted two-point river cost `weightedRiverCost`, its strict
convexity and first-order stationarity along the riverbank, the corrected planar Snell's law of
refraction, Cartesian oval tangency via vanishing directional Fréchet derivatives, and concrete
counterexamples documenting the ratio inversion in the source statement and proof.

## Main declarations

* `EuclideanGeometry.reflection_mk'_span_singleton`,
  `EuclideanGeometry.inner_reflection_sub_rot90`,
  `EuclideanGeometry.river_dist_reflection_eq_and_ge`,
  `EuclideanGeometry.existsUnique_river_minimizer`,
  `EuclideanGeometry.river_minimizer_iff_mem_line_reflection`,
  `EuclideanGeometry.river_minimizer_iff_wbtw_reflection`,
  `EuclideanGeometry.river_inter_line_reflection_eq_singleton`: classical river reflection
  lower bound, existence and uniqueness of the minimizer, and characterization as the unique
  intersection `L ∩ line[ℝ, A, reflection L B]` (`Wbtw ℝ A X₀ (reflection L B)`).
* `EuclideanGeometry.weightedRiverCost`, `EuclideanGeometry.weightedRiverCost_def`,
  `EuclideanGeometry.weightedRiverCost_apply`, `EuclideanGeometry.continuous_weightedRiverCost`,
  `EuclideanGeometry.strictConvexOn_weightedRiverCost_line`,
  `EuclideanGeometry.hasFDerivAt_weightedRiverCost`,
  `EuclideanGeometry.hasDerivAt_weightedRiverCost_line`,
  `EuclideanGeometry.existsUnique_isMinOn_weightedRiverCost`,
  `EuclideanGeometry.existsUnique_isMinOn_weightedRiverCost_halfPlane`,
  `EuclideanGeometry.isMinOn_weightedRiverCost_iff_stationarity`,
  `EuclideanGeometry.isMinOn_weightedRiverCost_iff_stationarity_of_notMem`: weighted river cost,
  directional/Fréchet derivatives, strict convexity, unique minimization, and exact stationarity.
* `EuclideanGeometry.sin_angle_normal_eq_abs_inner_div`,
  `EuclideanGeometry.sin_angle_normal_ne_zero_iff`,
  `EuclideanGeometry.isMinOn_weightedRiverCost_iff_snell`,
  `EuclideanGeometry.snell_sin_div_eq_of_isMinOn`,
  `EuclideanGeometry.snell_sin_ne_zero_iff_inner_ne`: corrected Snell's law (`lm:Snell` /
  `eq: snells`).
* `EuclideanGeometry.fderiv_weightedRiverCost_eq`,
  `EuclideanGeometry.fderiv_weightedRiverCost_eq_zero_of_isMinOn`,
  `EuclideanGeometry.isMinOn_weightedRiverCost_iff_fderiv_eq_zero_on_direction`,
  `EuclideanGeometry.cartesian_oval_inter_line_eq_singleton`: Cartesian oval tangency along
  `L.direction` (line 125).
* `EuclideanGeometry.snell_erratum_counterexample`,
  `EuclideanGeometry.snell_normal_collinear_counterexample`: concrete counterexamples for the
  ratio inversion in `eq: snells` / line 121 and the normal-collinear `sin β = 0` case.

## Source correspondence

* `OBSOLETE.tex` (`arXiv:2512.02236`, Section 1, lines 55–128):
  - Problem `\label{prb:river}` (lines 60–66): `reflection_mk'_span_singleton`,
    `inner_reflection_sub_rot90`, `river_dist_reflection_eq_and_ge`,
    `existsUnique_river_minimizer`, `river_minimizer_iff_mem_line_reflection`,
    `river_minimizer_iff_wbtw_reflection`, `river_inter_line_reflection_eq_singleton`.
  - Lemma `\label{lm:Snell}` and equation `\eqref{eq: snells}` (lines 68–77, 118–122):
    `weightedRiverCost`, `hasDerivAt_weightedRiverCost_line`,
    `existsUnique_isMinOn_weightedRiverCost`, `isMinOn_weightedRiverCost_iff_stationarity`,
    `isMinOn_weightedRiverCost_iff_snell`, `snell_sin_div_eq_of_isMinOn`.
  - Cartesian oval tangency remark (line 125): `fderiv_weightedRiverCost_eq`,
    `fderiv_weightedRiverCost_eq_zero_of_isMinOn`,
    `isMinOn_weightedRiverCost_iff_fderiv_eq_zero_on_direction`,
    `cartesian_oval_inter_line_eq_singleton`.

## Formalization Notes

* Equation `\eqref{eq: snells}` (line 74) states `\sin \alpha / \sin \beta = \lambda_1 / \lambda_2`
  and the proof (line 121) writes `\lambda_2 \sin(\alpha) = \lambda_1 \sin(\beta)`. For the
  objective `d(X) = \lambda_1 \dis(A, X) + \lambda_2 \dis(B, X)` with `\lambda_1, \lambda_2 > 0`,
  the stationary horizontal cancellation yields `\lambda_1 \sin \alpha = \lambda_2 \sin \beta`, so
  for `\sin \beta \neq 0` the true ratio is `\sin \alpha / \sin \beta = \lambda_2 / \lambda_1`,
  and when `A` and `B` share a normal to the riverbank (`\sin \beta = 0`), the ratio
  `\sin \alpha / \sin \beta` is degenerate (`0/0`). Verified in `snell_erratum_counterexample` and
  `snell_normal_collinear_counterexample`.
-/

public section

open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2512_02236

open EuclideanGeometry

/-! ### Private Line and Frame Helpers -/

private lemma mem_mk'_span_iff {p₀ u X : EuclideanSpace ℝ (Fin 2)} :
    X ∈ AffineSubspace.mk' p₀ (ℝ ∙ u) ↔ ∃ t : ℝ, X = p₀ + t • u := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [eq_add_of_sub_eq' ht.symm, add_comm]
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

private lemma mem_mk'_span_iff_inner_rot90_eq_zero {p₀ u X : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) :
    X ∈ AffineSubspace.mk' p₀ (ℝ ∙ u) ↔ ⟪X - p₀, rot90 u⟫ = 0 := by
  rw [mem_mk'_span_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_left, inner_self_rot90, mul_zero]
  · intro h0
    refine ⟨⟪X - p₀, u⟫, ?_⟩
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (X - p₀)
    rw [h0, zero_smul, add_zero] at hdecomp
    rw [← hdecomp, add_sub_cancel]

private lemma notMem_of_inner_rot90_ne_zero {p₀ u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hP : ⟪P - p₀, rot90 u⟫ ≠ 0) : P ∉ AffineSubspace.mk' p₀ (ℝ ∙ u) :=
  (mem_mk'_span_iff_inner_rot90_eq_zero hu).not.mpr hP

private lemma inner_sub_rot90_eq {p₀ u A X : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hX : X ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    ⟪A - X, rot90 u⟫ = ⟪A - p₀, rot90 u⟫ := by
  have hX0 : ⟪X - p₀, rot90 u⟫ = 0 := (mem_mk'_span_iff_inner_rot90_eq_zero hu).mp hX
  rw [show A - X = (A - p₀) - (X - p₀) by abel, inner_sub_left, hX0, sub_zero]

private lemma line_direction_reflection {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂)
    (v : EuclideanSpace ℝ (Fin 2)) : K₁.reflection v = K₂.reflection v := by
  subst h
  rfl

/-! ### Section 1: Classical River Problem -/

section ClassicalRiverProblem

/-- Closed-form formula for the reflection of `B` across the planar affine line
`L = AffineSubspace.mk' p₀ (ℝ ∙ u)` with unit direction `‖u‖ = 1`:
`reflection L B = B - (2 * ⟪B - p₀, rot90 u⟫) • rot90 u`. -/
theorem reflection_mk'_span_singleton {p₀ u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (B : EuclideanSpace ℝ (Fin 2)) :
    reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B = B - (2 * ⟪B - p₀, rot90 u⟫) • rot90 u := by
  let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
  rw [reflection_apply_of_mem L B (AffineSubspace.self_mem_mk' p₀ _), vsub_eq_sub, vadd_eq_add,
    line_direction_reflection (AffineSubspace.direction_mk' p₀ (ℝ ∙ u)),
    Submodule.reflection_singleton_apply, hu, RCLike.ofReal_one, one_pow, div_one, real_inner_comm]
  have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - p₀)
  calc
    2 • ⟪B - p₀, u⟫ • u - (B - p₀) + p₀
        = 2 • ⟪B - p₀, u⟫ • u - (⟪B - p₀, u⟫ • u + ⟪B - p₀, rot90 u⟫ • rot90 u) + p₀ := by
          rw [← hdecomp]
    _ = (⟪B - p₀, u⟫ • u + ⟪B - p₀, rot90 u⟫ • rot90 u) + p₀ -
          (2 * ⟪B - p₀, rot90 u⟫) • rot90 u := by
          rw [two_smul]; module
    _ = B - (2 * ⟪B - p₀, rot90 u⟫) • rot90 u := by
          rw [← hdecomp, sub_add_cancel]

/-- Reflecting across `L = AffineSubspace.mk' p₀ (ℝ ∙ u)` (`‖u‖ = 1`) negates the signed normal
coordinate `⟪· - p₀, rot90 u⟫`. -/
theorem inner_reflection_sub_rot90 {p₀ u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (B : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B - p₀, rot90 u⟫ = -⟪B - p₀, rot90 u⟫ := by
  rw [reflection_mk'_span_singleton hu B, sub_right_comm, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow, mul_one]
  ring

/-- For any point `X` on `L = AffineSubspace.mk' p₀ (ℝ ∙ u)` and `B* = reflection L B`, the
broken-line length `dist A X + dist X B` equals `dist A X + dist X B*` and is bounded below by
`dist A B*`. -/
theorem river_dist_reflection_eq_and_ge (p₀ u A B : EuclideanSpace ℝ (Fin 2)) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    let Bstar := reflection L B
    ∀ X ∈ L,
      dist A X + dist X B = dist A X + dist X Bstar ∧
        dist A Bstar ≤ dist A X + dist X Bstar := by
  intro L Bstar X hX
  have hXB : dist X B = dist X Bstar := (dist_reflection_eq_of_mem L hX B).symm
  exact ⟨by rw [hXB], dist_triangle A X Bstar⟩

private lemma lineMap_mem_mk'_span {p₀ u A B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    let Bstar := reflection L B
    let t₀ := ⟪A - p₀, rot90 u⟫ / (⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫)
    AffineMap.lineMap A Bstar t₀ ∈ L ∧
      Sbtw ℝ A (AffineMap.lineMap A Bstar t₀) Bstar ∧
      dist A (AffineMap.lineMap A Bstar t₀) + dist (AffineMap.lineMap A Bstar t₀) B =
        dist A Bstar := by
  intro L Bstar t₀
  have hsum : 0 < ⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫ := add_pos hA hB
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hA hsum, (div_lt_one hsum).mpr ?_⟩
    linarith
  have hBstar_n : ⟪Bstar - p₀, rot90 u⟫ = -⟪B - p₀, rot90 u⟫ :=
    inner_reflection_sub_rot90 hu B
  have hne : A ≠ Bstar := by
    intro h
    rw [h] at hA
    linarith
  have hX₀_mem : AffineMap.lineMap A Bstar t₀ ∈ L := by
    rw [mem_mk'_span_iff_inner_rot90_eq_zero hu]
    have hvec : AffineMap.lineMap A Bstar t₀ - p₀ =
        (1 - t₀) • (A - p₀) + t₀ • (Bstar - p₀) := by
      rw [AffineMap.lineMap_apply_module]
      module
    rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBstar_n]
    dsimp only [t₀]
    field_simp [hsum.ne']
    ring
  have hSbtw : Sbtw ℝ A (AffineMap.lineMap A Bstar t₀) Bstar :=
    sbtw_lineMap_iff.mpr ⟨hne, ht₀_mem⟩
  have hdist_eq : dist A (AffineMap.lineMap A Bstar t₀) +
      dist (AffineMap.lineMap A Bstar t₀) B = dist A Bstar := by
    rw [← dist_reflection_eq_of_mem L hX₀_mem B, dist_comm (AffineMap.lineMap A Bstar t₀) Bstar]
    exact (dist_eq_add_dist_of_angle_eq_pi hSbtw.angle₁₂₃_eq_pi).symm
  exact ⟨hX₀_mem, hSbtw, hdist_eq⟩

private lemma eq_lineMap_of_mem_mk'_and_line {p₀ u A B X : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hXL : X ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hXline : X ∈ line[ℝ, A, reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B]) :
    X = AffineMap.lineMap A (reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B)
      (⟪A - p₀, rot90 u⟫ / (⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫)) := by
  let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
  let Bstar := reflection L B
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hXline
  have hXn : ⟪X - p₀, rot90 u⟫ = 0 := (mem_mk'_span_iff_inner_rot90_eq_zero hu).mp hXL
  have hBstar_n : ⟪Bstar - p₀, rot90 u⟫ = -⟪B - p₀, rot90 u⟫ :=
    inner_reflection_sub_rot90 hu B
  have hsum : 0 < ⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫ := add_pos hA hB
  have hvec : X - p₀ = (1 - t) • (A - p₀) + t • (Bstar - p₀) := by
    rw [← ht, AffineMap.lineMap_apply_module]
    module
  rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBstar_n] at hXn
  have ht_eq : t = ⟪A - p₀, rot90 u⟫ / (⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫) := by
    field_simp [hsum.ne']
    linarith
  rw [← ht, ht_eq]

/-- **Classical River Problem (existence and uniqueness)**: given a line
`L = AffineSubspace.mk' p₀ (ℝ ∙ u)` (`‖u‖ = 1`) and `A, B` strictly in the same open half-plane
`0 < ⟪· - p₀, rot90 u⟫`, there exists a unique global minimizer `X₀ ∈ L` of
`X ↦ dist A X + dist X B` on `L`. -/
theorem existsUnique_river_minimizer {p₀ u A B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    ∃! X₀ : EuclideanSpace ℝ (Fin 2), X₀ ∈ L ∧ IsMinOn (fun X ↦ dist A X + dist X B) L X₀ := by
  intro L
  let Bstar := reflection L B
  let t₀ := ⟪A - p₀, rot90 u⟫ / (⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫)
  let X₀ := AffineMap.lineMap A Bstar t₀
  obtain ⟨hX₀_mem, -, hdist_eq⟩ := lineMap_mem_mk'_span hu hA hB
  have hX₀_min : IsMinOn (fun X ↦ dist A X + dist X B) L X₀ := fun X hX ↦ by
    have h := river_dist_reflection_eq_and_ge p₀ u A B X hX
    calc
      dist A X₀ + dist X₀ B = dist A Bstar := hdist_eq
      _ ≤ dist A X + dist X Bstar := h.2
      _ = dist A X + dist X B := h.1.symm
  refine ⟨X₀, ⟨hX₀_mem, hX₀_min⟩, ?_⟩
  rintro X ⟨hX_mem, hX_min⟩
  have hle₁ : dist A X + dist X B ≤ dist A X₀ + dist X₀ B := hX_min hX₀_mem
  have hge₁ : dist A Bstar ≤ dist A X + dist X Bstar :=
    (river_dist_reflection_eq_and_ge p₀ u A B X hX_mem).2
  have heq₁ : dist A X + dist X B = dist A X + dist X Bstar :=
    (river_dist_reflection_eq_and_ge p₀ u A B X hX_mem).1
  have hdist0 : dist A X₀ + dist X₀ B = dist A Bstar := hdist_eq
  have hsum_eq : dist A Bstar = dist A X + dist Bstar X := by
    rw [dist_comm Bstar X]
    linarith
  have hA_ne : A ≠ X := fun h ↦ by
    rw [← h] at hX_mem
    exact notMem_of_inner_rot90_ne_zero hu hA.ne' hX_mem
  have hBstar_ne : Bstar ≠ X := fun h ↦ by
    have hBn : ⟪Bstar - p₀, rot90 u⟫ = -⟪B - p₀, rot90 u⟫ :=
      inner_reflection_sub_rot90 hu B
    rw [h] at hBn
    rw [(mem_mk'_span_iff_inner_rot90_eq_zero hu).mp hX_mem] at hBn
    linarith
  have hSbtw : Sbtw ℝ A X Bstar :=
    angle_eq_pi_iff_sbtw.mp ((dist_eq_add_dist_iff_angle_eq_pi hA_ne hBstar_ne).mp hsum_eq)
  exact eq_lineMap_of_mem_mk'_and_line hu hA hB hX_mem hSbtw.wbtw.mem_affineSpan

/-- **Classical River Problem (line-intersection characterization)**: a point `X₀ ∈ L` minimizes
`X ↦ dist A X + dist X B` on `L` if and only if `X₀ ∈ line[ℝ, A, reflection L B]`. -/
theorem river_minimizer_iff_mem_line_reflection {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    IsMinOn (fun X ↦ dist A X + dist X B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀ ↔
      X₀ ∈ line[ℝ, A, reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B] := by
  let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
  let Bstar := reflection L B
  let Xopt := AffineMap.lineMap A Bstar
    (⟪A - p₀, rot90 u⟫ / (⟪A - p₀, rot90 u⟫ + ⟪B - p₀, rot90 u⟫))
  obtain ⟨hopt_mem, hopt_sbtw, hopt_dist⟩ := lineMap_mem_mk'_span hu hA hB
  have hopt_min : IsMinOn (fun X ↦ dist A X + dist X B) L Xopt := fun X hX ↦ by
    have h := river_dist_reflection_eq_and_ge p₀ u A B X hX
    calc
      dist A Xopt + dist Xopt B = dist A Bstar := hopt_dist
      _ ≤ dist A X + dist X Bstar := h.2
      _ = dist A X + dist X B := h.1.symm
  obtain ⟨X₁, -, huniq⟩ := existsUnique_river_minimizer hu hA hB
  have hopt_eq : Xopt = X₁ := huniq Xopt ⟨hopt_mem, hopt_min⟩
  constructor
  · intro hmin
    have hEq : X₀ = Xopt := (huniq X₀ ⟨hX₀, hmin⟩).trans hopt_eq.symm
    rw [hEq]
    exact hopt_sbtw.wbtw.mem_affineSpan
  · intro hline
    rw [eq_lineMap_of_mem_mk'_and_line hu hA hB hX₀ hline]
    exact hopt_min

/-- **Classical River Problem (betweenness characterization)**: a point `X₀ ∈ L` minimizes
`X ↦ dist A X + dist X B` on `L` if and only if `Wbtw ℝ A X₀ (reflection L B)`. -/
theorem river_minimizer_iff_wbtw_reflection {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    IsMinOn (fun X ↦ dist A X + dist X B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀ ↔
      Wbtw ℝ A X₀ (reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B) := by
  rw [river_minimizer_iff_mem_line_reflection hu hA hB hX₀]
  constructor
  · intro hline
    rw [eq_lineMap_of_mem_mk'_and_line hu hA hB hX₀ hline]
    exact (lineMap_mem_mk'_span hu hA hB).2.1.wbtw
  · exact Wbtw.mem_affineSpan

/-- Uniqueness of the intersection `L ∩ line[ℝ, A, reflection L B]` as a singleton set equal to the
unique minimizer `X₀`. -/
theorem river_inter_line_reflection_eq_singleton {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hmin : IsMinOn (fun X ↦ dist A X + dist X B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀) :
    (AffineSubspace.mk' p₀ (ℝ ∙ u) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (line[ℝ, A, reflection (AffineSubspace.mk' p₀ (ℝ ∙ u)) B] :
        Set (EuclideanSpace ℝ (Fin 2))) = {X₀} := by
  let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hXL, hXline⟩
    have hXmin : IsMinOn (fun Y ↦ dist A Y + dist Y B) L X :=
      (river_minimizer_iff_mem_line_reflection hu hA hB hXL).mpr hXline
    obtain ⟨X₁, -, huniq⟩ := existsUnique_river_minimizer hu hA hB
    exact (huniq X ⟨hXL, hXmin⟩).trans (huniq X₀ ⟨hX₀, hmin⟩).symm
  · rintro rfl
    exact ⟨hX₀, (river_minimizer_iff_mem_line_reflection hu hA hB hX₀).mp hmin⟩

end ClassicalRiverProblem

/-! ### Section 2: Weighted River Cost, Convexity, and Stationarity -/

section WeightedRiverCost

/-- Weighted two-village river cost `lam₁ * dist A X + lam₂ * dist B X`. -/
@[expose] noncomputable def weightedRiverCost (lam₁ lam₂ : ℝ)
    (A B X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam₁ * dist A X + lam₂ * dist B X

/-- Definitional unfolding of `EuclideanGeometry.weightedRiverCost`. -/
theorem weightedRiverCost_def (lam₁ lam₂ : ℝ) (A B : EuclideanSpace ℝ (Fin 2)) :
    weightedRiverCost lam₁ lam₂ A B = fun X ↦ lam₁ * dist A X + lam₂ * dist B X :=
  rfl

/-- Evaluation formula for `EuclideanGeometry.weightedRiverCost`. -/
@[simp, grind =]
theorem weightedRiverCost_apply (lam₁ lam₂ : ℝ) (A B X : EuclideanSpace ℝ (Fin 2)) :
    weightedRiverCost lam₁ lam₂ A B X = lam₁ * dist A X + lam₂ * dist B X :=
  rfl

/-- `weightedRiverCost lam₁ lam₂ A B` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_weightedRiverCost (lam₁ lam₂ : ℝ) (A B : EuclideanSpace ℝ (Fin 2)) :
    Continuous (weightedRiverCost lam₁ lam₂ A B) := by
  rw [weightedRiverCost_def]
  fun_prop

private lemma dist_convex_comb_le (P X₁ X₂ : EuclideanSpace ℝ (Fin 2)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    dist P ((1 - θ) • X₁ + θ • X₂) ≤ (1 - θ) * dist P X₁ + θ * dist P X₂ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hdiff : ((1 - θ) • X₁ + θ • X₂) - P = (1 - θ) • (X₁ - P) + θ • (X₂ - P) := by
    module
  rw [dist_comm, dist_eq_norm, hdiff]
  calc
    ‖(1 - θ) • (X₁ - P) + θ • (X₂ - P)‖
        ≤ ‖(1 - θ) • (X₁ - P)‖ + ‖θ • (X₂ - P)‖ := norm_add_le _ _
    _ = (1 - θ) * dist P X₁ + θ * dist P X₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ0,
          ← dist_eq_norm, ← dist_eq_norm, dist_comm P X₁, dist_comm P X₂]

private lemma dist_convex_comb_lt_of_notMem {p₀ u P X₁ X₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hP : P ∉ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hX₁ : X₁ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) (hX₂ : X₂ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hne : X₁ ≠ X₂) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    dist P ((1 - θ) • X₁ + θ • X₂) < (1 - θ) * dist P X₁ + θ * dist P X₂ := by
  have hle := dist_convex_comb_le P X₁ X₂ hθ0.le hθ1.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set v₁ : EuclideanSpace ℝ (Fin 2) := (1 - θ) • (X₁ - P)
  set v₂ : EuclideanSpace ℝ (Fin 2) := θ • (X₂ - P)
  have hnorm_sum : ‖v₁ + v₂‖ = ‖v₁‖ + ‖v₂‖ := by
    have hdiff : ((1 - θ) • X₁ + θ • X₂) - P = v₁ + v₂ := by dsimp [v₁, v₂]; module
    rw [dist_comm, dist_eq_norm, hdiff] at heq
    rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg h1θ.le, Real.norm_of_nonneg hθ0.le,
      ← dist_eq_norm, ← dist_eq_norm, dist_comm P X₁, dist_comm P X₂]
  have hinner_eq : ⟪v₁, v₂⟫ = ‖v₁‖ * ‖v₂‖ := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm_sum
    rw [norm_add_sq_real, add_pow_two] at hsq
    linarith
  have hlin : ‖v₂‖ • v₁ - ‖v₁‖ • v₂ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left,
      real_inner_smul_right, hinner_eq]
    ring
  have hPn : ⟪p₀ - P, rot90 u⟫ ≠ 0 := by
    intro h0
    apply hP
    rw [mem_mk'_span_iff_inner_rot90_eq_zero hu, ← neg_sub, inner_neg_left, neg_eq_zero]
    exact h0
  have hX₁n : ⟪X₁ - P, rot90 u⟫ = ⟪p₀ - P, rot90 u⟫ := by
    rw [show X₁ - P = (X₁ - p₀) + (p₀ - P) by abel, inner_add_left,
      (mem_mk'_span_iff_inner_rot90_eq_zero hu).mp hX₁, zero_add]
  have hX₂n : ⟪X₂ - P, rot90 u⟫ = ⟪p₀ - P, rot90 u⟫ := by
    rw [show X₂ - P = (X₂ - p₀) + (p₀ - P) by abel, inner_add_left,
      (mem_mk'_span_iff_inner_rot90_eq_zero hu).mp hX₂, zero_add]
  have hn_eq : ‖v₂‖ * (1 - θ) * ⟪p₀ - P, rot90 u⟫ = ‖v₁‖ * θ * ⟪p₀ - P, rot90 u⟫ := by
    have h := congrArg (fun w ↦ ⟪w, rot90 u⟫) hlin
    rw [inner_zero_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
    dsimp [v₁, v₂] at h
    rw [real_inner_smul_left, real_inner_smul_left, hX₁n, hX₂n] at h
    linarith
  have hcoeff : ‖v₂‖ * (1 - θ) = ‖v₁‖ * θ := mul_right_cancel₀ hPn hn_eq
  have hd_eq : dist P X₂ = dist P X₁ := by
    have hnorm₁ : ‖v₁‖ = (1 - θ) * dist P X₁ := by
      rw [norm_smul, Real.norm_of_nonneg h1θ.le, ← dist_eq_norm, dist_comm]
    have hnorm₂ : ‖v₂‖ = θ * dist P X₂ := by
      rw [norm_smul, Real.norm_of_nonneg hθ0.le, ← dist_eq_norm, dist_comm]
    rw [hnorm₁, hnorm₂] at hcoeff
    have hpos : θ * (1 - θ) ≠ 0 := (mul_pos hθ0 h1θ).ne'
    exact mul_left_cancel₀ hpos (by linarith)
  have hd_pos : 0 < dist P X₁ := dist_pos.mpr fun h ↦ hP (h ▸ hX₁)
  have hv_pos₁ : ‖v₁‖ = (1 - θ) * dist P X₁ := by
    rw [norm_smul, Real.norm_of_nonneg h1θ.le, ← dist_eq_norm, dist_comm]
  have hv_pos₂ : ‖v₂‖ = θ * dist P X₁ := by
    rw [norm_smul, Real.norm_of_nonneg hθ0.le, ← dist_eq_norm, dist_comm, hd_eq]
  rw [hv_pos₁, hv_pos₂] at hlin
  have hdiff_zero : (θ * (1 - θ) * dist P X₁) • (X₁ - X₂) = 0 := by
    rw [← hlin]
    dsimp [v₁, v₂]
    module
  rcases smul_eq_zero.mp hdiff_zero with hsc | hvec
  · exact (mul_pos (mul_pos hθ0 h1θ) hd_pos).ne' hsc
  · exact hne (sub_eq_zero.mp hvec)

/-- When `0 < lam₁`, `0 < lam₂`, `‖u‖ = 1`, and at least one of `A` or `B` does not lie on
`L = AffineSubspace.mk' p₀ (ℝ ∙ u)`, `weightedRiverCost lam₁ lam₂ A B` is strictly convex on `L`. -/
theorem strictConvexOn_weightedRiverCost_line {p₀ u A B : EuclideanSpace ℝ (Fin 2)} {lam₁ lam₂ : ℝ}
    (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hAB : A ∉ AffineSubspace.mk' p₀ (ℝ ∙ u) ∨ B ∉ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    StrictConvexOn ℝ (AffineSubspace.mk' p₀ (ℝ ∙ u) : Set (EuclideanSpace ℝ (Fin 2)))
      (weightedRiverCost lam₁ lam₂ A B) := by
  let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
  refine ⟨L.convex, fun X₁ hX₁ X₂ hX₂ hne a b ha hb hab ↦ ?_⟩
  have hba : a = 1 - b := eq_sub_of_add_eq hab
  have hb1 : b < 1 := by linarith
  subst hba
  simp only [weightedRiverCost_apply, smul_eq_mul]
  rcases hAB with hA | hB
  · have hlt := dist_convex_comb_lt_of_notMem hu hA hX₁ hX₂ hne hb hb1
    have hle := dist_convex_comb_le B X₁ X₂ hb.le hb1.le
    nlinarith
  · have hle := dist_convex_comb_le A X₁ X₂ hb.le hb1.le
    have hlt := dist_convex_comb_lt_of_notMem hu hB hX₁ hX₂ hne hb hb1
    nlinarith

/-- Fréchet derivative of `weightedRiverCost lam₁ lam₂ A B` at any `X ≠ A, B`, obtained from
`EuclideanGeometry.hasFDerivAt_dist_left`. -/
theorem hasFDerivAt_weightedRiverCost (lam₁ lam₂ : ℝ) {A B X : EuclideanSpace ℝ (Fin 2)}
    (hXA : X ≠ A) (hXB : X ≠ B) :
    HasFDerivAt (weightedRiverCost lam₁ lam₂ A B)
      (innerSL ℝ (-((lam₁ / dist A X) • (A - X) + (lam₂ / dist B X) • (B - X)))) X := by
  have hA := (hasFDerivAt_dist_left hXA).const_smul lam₁
  have hB := (hasFDerivAt_dist_left hXB).const_smul lam₂
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ lam₁ * dist x A + lam₂ * dist x B)
      (lam₁ • innerSL ℝ ((1 / ‖X - A‖) • (X - A)) +
        lam₂ • innerSL ℝ ((1 / ‖X - B‖) • (X - B))) X := hA.add hB
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ lam₁ * dist x A + lam₂ * dist x B) =
      weightedRiverCost lam₁ lam₂ A B := by
    ext x
    simp [weightedRiverCost_apply, dist_comm]
  rw [hfn] at hsum
  convert hsum using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, neg_add_rev,
    inner_add_left, inner_neg_left, real_inner_smul_left, dist_eq_norm, norm_sub_rev]
  rw [show X - A = -(A - X) by abel, show X - B = -(B - X) by abel, inner_neg_left,
    inner_neg_left]
  ring

/-- Derivative of `t ↦ weightedRiverCost lam₁ lam₂ A B (p₀ + t • u)` along the line `p₀ + t • u`
whenever `p₀ + t • u ≠ A` and `p₀ + t • u ≠ B`. -/
theorem hasDerivAt_weightedRiverCost_line (lam₁ lam₂ : ℝ)
    (p₀ u A B : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hA : p₀ + t • u ≠ A) (hB : p₀ + t • u ≠ B) :
    HasDerivAt (fun s : ℝ ↦ weightedRiverCost lam₁ lam₂ A B (p₀ + s • u))
      (-⟪(lam₁ / dist A (p₀ + t • u)) • (A - (p₀ + t • u)) +
        (lam₂ / dist B (p₀ + t • u)) • (B - (p₀ + t • u)), u⟫) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p₀ + s • u) u t := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id t) u).const_add p₀
  have hF := hasFDerivAt_weightedRiverCost lam₁ lam₂ hA hB
  simpa only [Function.comp_def, innerSL_apply_apply, inner_neg_left] using
    hF.comp_hasDerivAt t hline

/-- **Existence and uniqueness of the weighted river minimizer**: for `0 < lam₁`, `0 < lam₂`,
`‖u‖ = 1`, and at least one of `A ∉ L` or `B ∉ L` (`L = AffineSubspace.mk' p₀ (ℝ ∙ u)`), there
exists a unique global minimizer `X₀ ∈ L` of `weightedRiverCost lam₁ lam₂ A B` on `L`. -/
theorem existsUnique_isMinOn_weightedRiverCost {p₀ u A B : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hAB : A ∉ AffineSubspace.mk' p₀ (ℝ ∙ u) ∨ B ∉ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    ∃! X₀ : EuclideanSpace ℝ (Fin 2), X₀ ∈ L ∧ IsMinOn (weightedRiverCost lam₁ lam₂ A B) L X₀ := by
  intro L
  let g : ℝ → ℝ := fun t ↦ weightedRiverCost lam₁ lam₂ A B (p₀ + t • u)
  let R : ℝ := (g 0 + lam₁ * dist p₀ A + lam₂ * dist p₀ B) / (lam₁ + lam₂) + 1
  have hR_pos : 0 < R := by
    have hg0 : 0 ≤ g 0 := by
      dsimp [g]
      positivity
    dsimp [R]
    positivity
  have hg_cont : Continuous g :=
    (continuous_weightedRiverCost lam₁ lam₂ A B).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hg_cont.continuousOn
  have hg_lower : ∀ t : ℝ, (lam₁ + lam₂) * |t| - (lam₁ * dist p₀ A + lam₂ * dist p₀ B) ≤ g t := by
    intro t
    have htriA : |t| - dist p₀ A ≤ dist A (p₀ + t • u) := by
      have h := dist_triangle p₀ A (p₀ + t • u)
      have hdist : dist p₀ (p₀ + t • u) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hu, mul_one]
      rw [hdist] at h
      linarith
    have htriB : |t| - dist p₀ B ≤ dist B (p₀ + t • u) := by
      have h := dist_triangle p₀ B (p₀ + t • u)
      have hdist : dist p₀ (p₀ + t • u) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hu, mul_one]
      rw [hdist] at h
      linarith
    dsimp [g]
    nlinarith
  have hg_global : IsMinOn g Set.univ t₀ := by
    intro t _
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact ht₀_min ht
    · have hgt : R < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hgt)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR_pos.le⟩
      have hgt_g0 : g 0 < g t := by
        have h1 := hg_lower t
        have h2 : (lam₁ + lam₂) * R ≤ (lam₁ + lam₂) * |t| :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
        have hR_eq : (lam₁ + lam₂) * R - (lam₁ * dist p₀ A + lam₂ * dist p₀ B) =
            g 0 + (lam₁ + lam₂) := by
          dsimp [R]
          field_simp [(add_pos hlam₁ hlam₂).ne']
          ring
        linarith
      exact (ht₀_min h0_mem).trans hgt_g0.le
  let X₀ := p₀ + t₀ • u
  have hX₀_mem : X₀ ∈ L := mem_mk'_span_iff.mpr ⟨t₀, rfl⟩
  have hX₀_min : IsMinOn (weightedRiverCost lam₁ lam₂ A B) L X₀ := by
    intro X hX
    obtain ⟨t, rfl⟩ := mem_mk'_span_iff.mp hX
    exact hg_global (Set.mem_univ t)
  refine ⟨X₀, ⟨hX₀_mem, hX₀_min⟩, ?_⟩
  rintro X₁ ⟨hX₁_mem, hX₁_min⟩
  by_contra hne
  have hstrict := strictConvexOn_weightedRiverCost_line hu hlam₁ hlam₂ hAB
  have hmid := hstrict.2 hX₁_mem hX₀_mem hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_mem : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₀ ∈ L :=
    L.convex hX₁_mem hX₀_mem (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : weightedRiverCost lam₁ lam₂ A B X₀ ≤
      weightedRiverCost lam₁ lam₂ A B ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₀) := hX₀_min hmid_mem
  have hle₂ : weightedRiverCost lam₁ lam₂ A B X₁ ≤ weightedRiverCost lam₁ lam₂ A B X₀ :=
    hX₁_min hX₀_mem
  have hle₃ : weightedRiverCost lam₁ lam₂ A B X₀ ≤ weightedRiverCost lam₁ lam₂ A B X₁ :=
    hX₀_min hX₁_mem
  simp only [smul_eq_mul] at hmid
  linarith

/-- Existence and uniqueness of the weighted river minimizer when `A` and `B` lie strictly in the
same open half-plane `0 < ⟪· - p₀, rot90 u⟫`, together with strict positivity of the normal
offsets at the minimizer. -/
theorem existsUnique_isMinOn_weightedRiverCost_halfPlane {p₀ u A B : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    ∃! X₀ : EuclideanSpace ℝ (Fin 2), X₀ ∈ L ∧ IsMinOn (weightedRiverCost lam₁ lam₂ A B) L X₀ ∧
      0 < ⟪A - X₀, rot90 u⟫ ∧ 0 < ⟪B - X₀, rot90 u⟫ := by
  intro L
  obtain ⟨X₀, ⟨hX₀_mem, hX₀_min⟩, huniq⟩ := existsUnique_isMinOn_weightedRiverCost hu hlam₁ hlam₂
    (Or.inl (notMem_of_inner_rot90_ne_zero hu hA.ne'))
  have hAX₀ : 0 < ⟪A - X₀, rot90 u⟫ := by rwa [inner_sub_rot90_eq hu hX₀_mem]
  have hBX₀ : 0 < ⟪B - X₀, rot90 u⟫ := by rwa [inner_sub_rot90_eq hu hX₀_mem]
  refine ⟨X₀, ⟨hX₀_mem, hX₀_min, hAX₀, hBX₀⟩, ?_⟩
  rintro Y ⟨hY_mem, hY_min, -⟩
  exact huniq Y ⟨hY_mem, hY_min⟩

private lemma isMinOn_univ_of_convex_hasDerivAt_zero {g : ℝ → ℝ} {t₀ : ℝ}
    (hconv : ∀ x y : ℝ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g ((1 - θ) * x + θ * y) ≤ (1 - θ) * g x + θ * g y)
    (hderiv : HasDerivAt g 0 t₀) : IsMinOn g Set.univ t₀ := by
  intro t _
  rcases eq_or_ne t t₀ with rfl | hne
  · exact le_rfl
  · have hcomp : HasDerivAt (fun θ : ℝ ↦ g (t₀ + θ * (t - t₀))) (0 * (t - t₀)) 0 := by
      have hinner : HasDerivAt (fun θ : ℝ ↦ t₀ + θ * (t - t₀)) (1 * (t - t₀)) 0 :=
        (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (t - t₀)).const_add t₀
      have hder0 : HasDerivAt g 0 (t₀ + 0 * (t - t₀)) := by simpa using hderiv
      simpa [Function.comp_def, one_mul] using hder0.comp 0 hinner
    rw [zero_mul] at hcomp
    have htend := HasDerivAt.tendsto_slope_zero_right hcomp
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at htend
    have hineq : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (θ⁻¹ * (g (t₀ + θ * (t - t₀)) - g t₀)) ≤ g t - g t₀ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with θ hθ
      have h1 : t₀ + θ * (t - t₀) = (1 - θ) * t₀ + θ * t := by ring
      have hcv := hconv t₀ t θ hθ.1.le hθ.2.le
      rw [← h1] at hcv
      have hsub : g (t₀ + θ * (t - t₀)) - g t₀ ≤ θ * (g t - g t₀) := by linarith
      rw [← div_eq_inv_mul, div_le_iff₀ hθ.1]
      linarith
    exact sub_nonneg.mp (le_of_tendsto htend hineq)

/-- **First-order stationarity equivalence**: for `0 < lam₁`, `0 < lam₂`, `‖u‖ = 1`, and
`X₀ ∈ L = AffineSubspace.mk' p₀ (ℝ ∙ u)` with `X₀ ≠ A` and `X₀ ≠ B`, `X₀` minimizes
`weightedRiverCost lam₁ lam₂ A B` on `L` if and only if
`⟪(lam₁ / dist A X₀) • (A - X₀) + (lam₂ / dist B X₀) • (B - X₀), u⟫ = 0`. -/
theorem isMinOn_weightedRiverCost_iff_stationarity {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) (hXA : X₀ ≠ A) (hXB : X₀ ≠ B) :
    IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀ ↔
      ⟪(lam₁ / dist A X₀) • (A - X₀) + (lam₂ / dist B X₀) • (B - X₀), u⟫ = 0 := by
  obtain ⟨t₀, rfl⟩ := mem_mk'_span_iff.mp hX₀
  let g : ℝ → ℝ := fun s ↦ weightedRiverCost lam₁ lam₂ A B (p₀ + s • u)
  have hderiv := hasDerivAt_weightedRiverCost_line lam₁ lam₂ p₀ u A B hXA hXB
  constructor
  · intro hmin
    have hg_min : IsLocalMin g t₀ :=
      Filter.Eventually.of_forall fun s ↦ hmin (mem_mk'_span_iff.mpr ⟨s, rfl⟩)
    have h0 := IsLocalMin.hasDerivAt_eq_zero hg_min hderiv
    exact neg_eq_zero.mp h0
  · intro hstat
    have hderiv0 : HasDerivAt g 0 t₀ := by
      rwa [hstat, neg_zero] at hderiv
    have hconv : ∀ x y θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        g ((1 - θ) * x + θ * y) ≤ (1 - θ) * g x + θ * g y := by
      intro x y θ hθ0 hθ1
      have hpt : p₀ + ((1 - θ) * x + θ * y) • u =
          (1 - θ) • (p₀ + x • u) + θ • (p₀ + y • u) := by module
      dsimp only [g]
      rw [hpt, weightedRiverCost_apply, weightedRiverCost_apply, weightedRiverCost_apply]
      have hA := dist_convex_comb_le A (p₀ + x • u) (p₀ + y • u) hθ0 hθ1
      have hB := dist_convex_comb_le B (p₀ + x • u) (p₀ + y • u) hθ0 hθ1
      nlinarith
    have hg_min := isMinOn_univ_of_convex_hasDerivAt_zero hconv hderiv0
    intro X hX
    obtain ⟨t, rfl⟩ := mem_mk'_span_iff.mp hX
    exact hg_min (Set.mem_univ t)

/-- First-order stationarity equivalence when `A ∉ L` and `B ∉ L` (automatic non-coincidence
`X₀ ≠ A, B` for every `X₀ ∈ L`). -/
theorem isMinOn_weightedRiverCost_iff_stationarity_of_notMem
    {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hA : A ∉ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hB : B ∉ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀ ↔
      ⟪(lam₁ / dist A X₀) • (A - X₀) + (lam₂ / dist B X₀) • (B - X₀), u⟫ = 0 :=
  isMinOn_weightedRiverCost_iff_stationarity hlam₁ hlam₂ hX₀
    (fun h ↦ hA (h ▸ hX₀)) (fun h ↦ hB (h ▸ hX₀))

end WeightedRiverCost

/-! ### Section 3: Corrected Snell's Law (`lm:Snell` / `eq: snells`) and Cartesian Oval Tangency -/

section SnellLaw

/-- Sine of the angle between the unit normal `n = rot90 u` at `X₀` and the ray `X₀ → P`
equals `|⟪P - X₀, u⟫| / dist P X₀` whenever `‖u‖ = 1` and `P ≠ X₀`. -/
theorem sin_angle_normal_eq_abs_inner_div {u P X₀ : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hP : P ≠ X₀) :
    Real.sin (∠ (X₀ + rot90 u) X₀ P) = |⟪P - X₀, u⟫| / dist P X₀ := by
  let n := rot90 u
  have hn : ‖n‖ = 1 := by simp [n, hu]
  have hv_norm : ‖P - X₀‖ = dist P X₀ := (dist_eq_norm P X₀).symm
  have hd_pos : 0 < dist P X₀ := dist_pos.mpr hP
  have hcos : Real.cos (∠ (X₀ + n) X₀ P) = ⟪P - X₀, n⟫ / dist P X₀ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left,
      InnerProductGeometry.cos_angle, hn, one_mul, hv_norm, real_inner_comm]
  have hpyth := norm_sq_eq_inner_sq_add_inner_rot90_sq hu (P - X₀)
  rw [hv_norm] at hpyth
  have hsin_sq : Real.sin (∠ (X₀ + n) X₀ P) ^ 2 = (|⟪P - X₀, u⟫| / dist P X₀) ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq (∠ (X₀ + n) X₀ P)
    rw [hcos, div_pow] at htrig
    rw [div_pow, sq_abs]
    field_simp [hd_pos.ne'] at htrig ⊢
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (∠ (X₀ + n) X₀ P) :=
    InnerProductGeometry.sin_angle_nonneg _ _
  have hrhs_nn : 0 ≤ |⟪P - X₀, u⟫| / dist P X₀ := div_nonneg (abs_nonneg _) hd_pos.le
  nlinarith

/-- `Real.sin (∠ (X₀ + rot90 u) X₀ P) ≠ 0` if and only if `⟪P - X₀, u⟫ ≠ 0` (for `‖u‖ = 1`,
`P ≠ X₀`). -/
theorem sin_angle_normal_ne_zero_iff {u P X₀ : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hP : P ≠ X₀) :
    Real.sin (∠ (X₀ + rot90 u) X₀ P) ≠ 0 ↔ ⟪P - X₀, u⟫ ≠ 0 := by
  rw [sin_angle_normal_eq_abs_inner_div hu hP, div_ne_zero_iff, abs_ne_zero,
    and_iff_left (dist_pos.mpr hP).ne']

private lemma add_eq_zero_iff_abs_eq_and_mul_nonpos {s₁ s₂ : ℝ} :
    s₁ + s₂ = 0 ↔ |s₁| = |s₂| ∧ s₁ * s₂ ≤ 0 := by
  constructor
  · intro h
    have hs : s₁ = -s₂ := eq_neg_of_add_eq_zero_left h
    refine ⟨by rw [hs, abs_neg], ?_⟩
    rw [hs]
    nlinarith [sq_nonneg s₂]
  · rintro ⟨habs, hmul⟩
    have hsq : s₁ ^ 2 = s₂ ^ 2 := by rw [← sq_abs s₁, ← sq_abs s₂, habs]
    have hfac : (s₁ + s₂) * (s₁ - s₂) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hadd | hsub
    · exact hadd
    · have heq : s₁ = s₂ := sub_eq_zero.mp hsub
      rw [heq] at hmul
      have hs₂ : s₂ = 0 := by nlinarith
      rw [heq, hs₂, add_zero]

/-- **Corrected Snell's Law (`\label{lm:Snell}` / `\eqref{eq: snells}`)**: for `0 < lam₁`,
`0 < lam₂`, unit line direction `‖u‖ = 1`, unit normal `n = rot90 u`, and `A, B` strictly in the
open half-plane `0 < ⟪· - p₀, n⟫`, a point `X₀ ∈ L = AffineSubspace.mk' p₀ (ℝ ∙ u)` minimizes
`weightedRiverCost lam₁ lam₂ A B` on `L` if and only if
`lam₁ * Real.sin α = lam₂ * Real.sin β ∧ ⟪A - X₀, u⟫ * ⟪B - X₀, u⟫ ≤ 0`, where
`α = ∠ (X₀ + n) X₀ A` and `β = ∠ (X₀ + n) X₀ B`. -/
theorem isMinOn_weightedRiverCost_iff_snell {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) :
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    let n := rot90 u
    let α := ∠ (X₀ + n) X₀ A
    let β := ∠ (X₀ + n) X₀ B
    IsMinOn (weightedRiverCost lam₁ lam₂ A B) L X₀ ↔
      lam₁ * Real.sin α = lam₂ * Real.sin β ∧ ⟪A - X₀, u⟫ * ⟪B - X₀, u⟫ ≤ 0 := by
  intro L n α β
  have hAne : A ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hA.ne' (h ▸ hX₀)
  have hBne : B ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hB.ne' (h ▸ hX₀)
  rw [isMinOn_weightedRiverCost_iff_stationarity hlam₁ hlam₂ hX₀ hAne.symm hBne.symm]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    add_eq_zero_iff_abs_eq_and_mul_nonpos]
  have hdA : 0 < dist A X₀ := dist_pos.mpr hAne
  have hdB : 0 < dist B X₀ := dist_pos.mpr hBne
  have hsinA : Real.sin α = |⟪A - X₀, u⟫| / dist A X₀ :=
    sin_angle_normal_eq_abs_inner_div hu hAne
  have hsinB : Real.sin β = |⟪B - X₀, u⟫| / dist B X₀ :=
    sin_angle_normal_eq_abs_inner_div hu hBne
  have habs₁ : |(lam₁ / dist A X₀) * ⟪A - X₀, u⟫| = lam₁ * Real.sin α := by
    rw [abs_mul, abs_div, abs_of_pos hlam₁, abs_of_pos hdA, hsinA]
    ring
  have habs₂ : |(lam₂ / dist B X₀) * ⟪B - X₀, u⟫| = lam₂ * Real.sin β := by
    rw [abs_mul, abs_div, abs_of_pos hlam₂, abs_of_pos hdB, hsinB]
    ring
  have hprod_pos : 0 < (lam₁ / dist A X₀) * (lam₂ / dist B X₀) :=
    mul_pos (div_pos hlam₁ hdA) (div_pos hlam₂ hdB)
  have hmul_iff :
      ((lam₁ / dist A X₀) * ⟪A - X₀, u⟫) * ((lam₂ / dist B X₀) * ⟪B - X₀, u⟫) ≤ 0 ↔
        ⟪A - X₀, u⟫ * ⟪B - X₀, u⟫ ≤ 0 := by
    have hrew : ((lam₁ / dist A X₀) * ⟪A - X₀, u⟫) * ((lam₂ / dist B X₀) * ⟪B - X₀, u⟫) =
        ((lam₁ / dist A X₀) * (lam₂ / dist B X₀)) * (⟪A - X₀, u⟫ * ⟪B - X₀, u⟫) := by ring
    rw [hrew]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hprod_pos.le h⟩
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hprod_pos hpos]
  rw [habs₁, habs₂, hmul_iff]

/-- **Corrected Snell ratio**: at a minimizer `X₀ ∈ L` of `weightedRiverCost lam₁ lam₂ A B`,
whenever `Real.sin β ≠ 0` (equivalently `⟪B - X₀, u⟫ ≠ 0`), the exact refraction ratio is
`Real.sin α / Real.sin β = lam₂ / lam₁` (the reciprocal of `lam₁ / lam₂`). -/
theorem snell_sin_div_eq_of_isMinOn {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)} {lam₁ lam₂ : ℝ}
    (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀)
    (hsinB : Real.sin (∠ (X₀ + rot90 u) X₀ B) ≠ 0) :
    Real.sin (∠ (X₀ + rot90 u) X₀ A) / Real.sin (∠ (X₀ + rot90 u) X₀ B) = lam₂ / lam₁ := by
  have hsnell := ((isMinOn_weightedRiverCost_iff_snell hu hlam₁ hlam₂ hA hB hX₀).mp hmin).1
  rw [div_eq_div_iff hsinB hlam₁.ne']
  linarith

/-- At a minimizer `X₀ ∈ L` of `weightedRiverCost lam₁ lam₂ A B`, `Real.sin β ≠ 0` holds if and
only if `⟪B - X₀, u⟫ ≠ 0`, which holds if and only if `⟪A - p₀, u⟫ ≠ ⟪B - p₀, u⟫`. -/
theorem snell_sin_ne_zero_iff_inner_ne {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)} {lam₁ lam₂ : ℝ}
    (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hA : 0 < ⟪A - p₀, rot90 u⟫) (hB : 0 < ⟪B - p₀, rot90 u⟫)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀) :
    (Real.sin (∠ (X₀ + rot90 u) X₀ B) ≠ 0 ↔ ⟪B - X₀, u⟫ ≠ 0) ∧
      (⟪B - X₀, u⟫ ≠ 0 ↔ ⟪A - p₀, u⟫ ≠ ⟪B - p₀, u⟫) := by
  have hBne : B ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hB.ne' (h ▸ hX₀)
  have hAne : A ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hA.ne' (h ▸ hX₀)
  have hsnell := ((isMinOn_weightedRiverCost_iff_snell hu hlam₁ hlam₂ hA hB hX₀).mp hmin).1
  refine ⟨sin_angle_normal_ne_zero_iff hu hBne, ?_⟩
  have hsub : ⟪A - p₀, u⟫ - ⟪B - p₀, u⟫ = ⟪A - X₀, u⟫ - ⟪B - X₀, u⟫ := by
    rw [← inner_sub_left, ← inner_sub_left,
      show (A - p₀) - (B - p₀) = (A - X₀) - (B - X₀) by abel]
  constructor
  · intro hBu hAB
    have hAB' : ⟪A - X₀, u⟫ = ⟪B - X₀, u⟫ := by
      have : ⟪A - p₀, u⟫ - ⟪B - p₀, u⟫ = 0 := sub_eq_zero.mpr hAB
      linarith
    have hopp := ((isMinOn_weightedRiverCost_iff_snell hu hlam₁ hlam₂ hA hB hX₀).mp hmin).2
    rw [hAB'] at hopp
    exact hBu (by nlinarith)
  · intro hAB hBu
    have hsinB : Real.sin (∠ (X₀ + rot90 u) X₀ B) = 0 := by
      rw [sin_angle_normal_eq_abs_inner_div hu hBne, hBu, abs_zero, zero_div]
    rw [hsinB, mul_zero] at hsnell
    have hsinA : Real.sin (∠ (X₀ + rot90 u) X₀ A) = 0 :=
      (mul_eq_zero.mp hsnell).resolve_left hlam₁.ne'
    have hAu : ⟪A - X₀, u⟫ = 0 := by
      by_contra h
      exact (sin_angle_normal_ne_zero_iff hu hAne).mpr h hsinA
    apply hAB
    linarith

/-- Exact Fréchet derivative `fderiv` of `weightedRiverCost lam₁ lam₂ A B` at `X ≠ A, B`. -/
theorem fderiv_weightedRiverCost_eq (lam₁ lam₂ : ℝ) {A B X : EuclideanSpace ℝ (Fin 2)}
    (hXA : X ≠ A) (hXB : X ≠ B) :
    fderiv ℝ (weightedRiverCost lam₁ lam₂ A B) X =
      innerSL ℝ (-((lam₁ / dist A X) • (A - X) + (lam₂ / dist B X) • (B - X))) :=
  (hasFDerivAt_weightedRiverCost lam₁ lam₂ hXA hXB).fderiv

/-- **Cartesian oval tangency (line 125)**: at a minimizer `X₀ ∈ L` (`X₀ ≠ A, B`) of
`weightedRiverCost lam₁ lam₂ A B`, the Fréchet derivative `fderiv ℝ (weightedRiverCost ...)`
vanishes along every tangent vector `v ∈ L.direction`. -/
theorem fderiv_weightedRiverCost_eq_zero_of_isMinOn {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) (hXA : X₀ ≠ A) (hXB : X₀ ≠ B)
    (hmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀) :
    ∀ v ∈ (AffineSubspace.mk' p₀ (ℝ ∙ u)).direction,
      fderiv ℝ (weightedRiverCost lam₁ lam₂ A B) X₀ v = 0 := by
  have hstat := (isMinOn_weightedRiverCost_iff_stationarity hlam₁ hlam₂ hX₀ hXA hXB).mp hmin
  intro v hv
  rw [AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [fderiv_weightedRiverCost_eq lam₁ lam₂ hXA hXB, innerSL_apply_apply, inner_neg_left,
    real_inner_smul_right, hstat, mul_zero, neg_zero]

/-- Characterization of minimization on `L` by vanishing of
`fderiv ℝ (weightedRiverCost lam₁ lam₂ A B)` on `L.direction`. -/
theorem isMinOn_weightedRiverCost_iff_fderiv_eq_zero_on_direction
    {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u)) (hXA : X₀ ≠ A) (hXB : X₀ ≠ B) :
    IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀ ↔
      ∀ v ∈ (AffineSubspace.mk' p₀ (ℝ ∙ u)).direction,
        fderiv ℝ (weightedRiverCost lam₁ lam₂ A B) X₀ v = 0 := by
  refine ⟨fderiv_weightedRiverCost_eq_zero_of_isMinOn hlam₁ hlam₂ hX₀ hXA hXB, fun hdir ↦ ?_⟩
  have hu_mem : u ∈ (AffineSubspace.mk' p₀ (ℝ ∙ u)).direction := by
    rw [AffineSubspace.direction_mk']
    exact Submodule.mem_span_singleton_self u
  have hu0 := hdir u hu_mem
  rw [fderiv_weightedRiverCost_eq lam₁ lam₂ hXA hXB, innerSL_apply_apply, inner_neg_left,
    neg_eq_zero] at hu0
  exact (isMinOn_weightedRiverCost_iff_stationarity hlam₁ hlam₂ hX₀ hXA hXB).mpr hu0

/-- **Cartesian oval supporting-line tangency**: at the unique minimizer `X₀ ∈ L`, the line `L`
intersects the Cartesian oval `{X | weightedRiverCost lam₁ lam₂ A B X = c}` (and its sublevel set)
exclusively at `X₀`. -/
theorem cartesian_oval_inter_line_eq_singleton {p₀ u A B X₀ : EuclideanSpace ℝ (Fin 2)}
    {lam₁ lam₂ : ℝ} (hu : ‖u‖ = 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hAB : A ∉ AffineSubspace.mk' p₀ (ℝ ∙ u) ∨ B ∉ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hX₀ : X₀ ∈ AffineSubspace.mk' p₀ (ℝ ∙ u))
    (hmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X₀) :
    (AffineSubspace.mk' p₀ (ℝ ∙ u) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {X | weightedRiverCost lam₁ lam₂ A B X ≤ weightedRiverCost lam₁ lam₂ A B X₀} = {X₀} ∧
      (AffineSubspace.mk' p₀ (ℝ ∙ u) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {X | weightedRiverCost lam₁ lam₂ A B X = weightedRiverCost lam₁ lam₂ A B X₀} = {X₀} := by
  obtain ⟨X₁, -, huniq⟩ := existsUnique_isMinOn_weightedRiverCost hu hlam₁ hlam₂ hAB
  have hX₁_eq : X₀ = X₁ := huniq X₀ ⟨hX₀, hmin⟩
  refine ⟨?_, ?_⟩
  · ext X
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hX, hle⟩
      have hXmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X :=
        fun Y hY ↦ le_trans hle (hmin hY)
      exact (huniq X ⟨hX, hXmin⟩).trans hX₁_eq.symm
    · rintro rfl
      exact ⟨hX₀, le_rfl⟩
  · ext X
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hX, heq⟩
      have hXmin : IsMinOn (weightedRiverCost lam₁ lam₂ A B) (AffineSubspace.mk' p₀ (ℝ ∙ u)) X :=
        fun Y hY ↦ heq ▸ hmin hY
      exact (huniq X ⟨hX, hXmin⟩).trans hX₁_eq.symm
    · rintro rfl
      exact ⟨hX₀, rfl⟩

end SnellLaw

/-! ### Section 4: Erratum #1 Compiling Counterexamples -/

section SnellErrataWitnesses

private lemma stdE0_norm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma rot90_stdE0 : rot90 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
  ext i
  fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

/-- **Erratum #1 concrete counterexample (`eq: snells` and line 121)**: for `A = !₂[0, 1]`,
`B = !₂[3, 1]`, `p₀ = 0`, `u = !₂[1, 0]`, `lam₁ = 2`, `lam₂ = 1`, all hypotheses of Lemma `lm:Snell`
hold, the unique minimizer `X₀ ∈ L` has the form `X₀ = !₂[x₀, 0]` with `0 < x₀ < 3`, and the
angles `α = ∠ (X₀ + n) X₀ A`, `β = ∠ (X₀ + n) X₀ B` satisfy `Real.sin β ≠ 0` and
`Real.sin α / Real.sin β = 1 / 2 ≠ 2 / 1 = lam₁ / lam₂`, and `1 * Real.sin α ≠ 2 * Real.sin β`
(directly refuting both `\eqref{eq: snells}` and line 121). -/
theorem snell_erratum_counterexample :
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let n := rot90 u
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    ‖u‖ = 1 ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < ⟪A - p₀, n⟫ ∧ 0 < ⟪B - p₀, n⟫ ∧
      ∃! X₀ : EuclideanSpace ℝ (Fin 2), X₀ ∈ L ∧
        IsMinOn (weightedRiverCost lam₁ lam₂ A B) L X₀ ∧
        ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 3 ∧ X₀ = !₂[x₀, 0] ∧
          Real.sin (∠ (X₀ + n) X₀ B) ≠ 0 ∧
          Real.sin (∠ (X₀ + n) X₀ A) / Real.sin (∠ (X₀ + n) X₀ B) = 1 / 2 ∧
          Real.sin (∠ (X₀ + n) X₀ A) / Real.sin (∠ (X₀ + n) X₀ B) ≠ lam₁ / lam₂ ∧
          lam₂ * Real.sin (∠ (X₀ + n) X₀ A) ≠ lam₁ * Real.sin (∠ (X₀ + n) X₀ B) := by
  intro p₀ u n A B L lam₁ lam₂
  have hu : ‖u‖ = 1 := stdE0_norm
  have hn : n = !₂[0, 1] := rot90_stdE0
  have hA : 0 < ⟪A - p₀, n⟫ := by
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, p₀, dotProduct, Fin.sum_univ_two]
  have hB : 0 < ⟪B - p₀, n⟫ := by
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, p₀, dotProduct, Fin.sum_univ_two]
  have hlam₁ : (0 : ℝ) < lam₁ := by norm_num [lam₁]
  have hlam₂ : (0 : ℝ) < lam₂ := by norm_num [lam₂]
  obtain ⟨X₀, ⟨hX₀_mem, hX₀_min, -, -⟩, hX₀_uniq⟩ :=
    existsUnique_isMinOn_weightedRiverCost_halfPlane hu hlam₁ hlam₂ hA hB
  obtain ⟨x₀, hx₀_eq⟩ := mem_mk'_span_iff.mp hX₀_mem
  have hX₀_coord : X₀ = !₂[x₀, 0] := by
    rw [hx₀_eq]
    ext i
    fin_cases i <;> simp [p₀, u]
  have hAu : ⟪A - X₀, u⟫ = -x₀ := by
    rw [hX₀_coord, EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, u, dotProduct, Fin.sum_univ_two]
  have hBu : ⟪B - X₀, u⟫ = 3 - x₀ := by
    rw [hX₀_coord, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, u, dotProduct, Fin.sum_univ_two]
  have hsnell := (isMinOn_weightedRiverCost_iff_snell hu hlam₁ hlam₂ hA hB hX₀_mem).mp hX₀_min
  have hAne : A ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hA.ne' (h ▸ hX₀_mem)
  have hBne : B ≠ X₀ := fun h ↦ notMem_of_inner_rot90_ne_zero hu hB.ne' (h ▸ hX₀_mem)
  have hprod : (-x₀) * (3 - x₀) ≤ 0 := by
    simpa [hAu, hBu] using hsnell.2
  have hx₀_le : 0 ≤ x₀ ∧ x₀ ≤ 3 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      nlinarith
    · by_contra hgt
      push Not at hgt
      nlinarith
  have hx₀_ne0 : x₀ ≠ 0 := by
    intro hx0
    have hsinA : Real.sin (∠ (X₀ + n) X₀ A) = 0 := by
      rw [sin_angle_normal_eq_abs_inner_div hu hAne, hAu, hx0, neg_zero, abs_zero, zero_div]
    have hsinB : Real.sin (∠ (X₀ + n) X₀ B) = 0 := by
      have h0 : lam₁ * Real.sin (∠ (X₀ + n) X₀ A) = lam₂ * Real.sin (∠ (X₀ + n) X₀ B) :=
        hsnell.1
      rw [hsinA, mul_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hlam₂.ne'
    have hBu0 : ⟪B - X₀, u⟫ = 0 := by
      by_contra hne
      exact (sin_angle_normal_ne_zero_iff hu hBne).mpr hne hsinB
    rw [hBu, hx0] at hBu0
    norm_num at hBu0
  have hx₀_ne3 : x₀ ≠ 3 := by
    intro hx3
    have hsinB : Real.sin (∠ (X₀ + n) X₀ B) = 0 := by
      rw [sin_angle_normal_eq_abs_inner_div hu hBne, hBu, hx3, sub_self, abs_zero, zero_div]
    have hsinA : Real.sin (∠ (X₀ + n) X₀ A) = 0 := by
      have h0 : lam₁ * Real.sin (∠ (X₀ + n) X₀ A) = lam₂ * Real.sin (∠ (X₀ + n) X₀ B) :=
        hsnell.1
      rw [hsinB, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hlam₁.ne'
    have hAu0 : ⟪A - X₀, u⟫ = 0 := by
      by_contra hne
      exact (sin_angle_normal_ne_zero_iff hu hAne).mpr hne hsinA
    rw [hAu, hx3] at hAu0
    norm_num at hAu0
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_le.1 hx₀_ne0.symm
  have hx₀_lt3 : x₀ < 3 := lt_of_le_of_ne hx₀_le.2 hx₀_ne3
  have hBu_ne : ⟪B - X₀, u⟫ ≠ 0 := by
    rw [hBu]
    linarith
  have hsinB_ne : Real.sin (∠ (X₀ + n) X₀ B) ≠ 0 :=
    (sin_angle_normal_ne_zero_iff hu hBne).mpr hBu_ne
  have hratio : Real.sin (∠ (X₀ + n) X₀ A) / Real.sin (∠ (X₀ + n) X₀ B) = 1 / 2 := by
    simpa [lam₁, lam₂] using
      snell_sin_div_eq_of_isMinOn hu hlam₁ hlam₂ hA hB hX₀_mem hX₀_min hsinB_ne
  have hneq_ratio : Real.sin (∠ (X₀ + n) X₀ A) / Real.sin (∠ (X₀ + n) X₀ B) ≠ lam₁ / lam₂ := by
    rw [hratio]
    norm_num [lam₁, lam₂]
  have hneq_prod : lam₂ * Real.sin (∠ (X₀ + n) X₀ A) ≠ lam₁ * Real.sin (∠ (X₀ + n) X₀ B) := by
    have h1 := hsnell.1
    intro h2
    have hsin_eq : Real.sin (∠ (X₀ + n) X₀ A) = Real.sin (∠ (X₀ + n) X₀ B) := by
      dsimp only [lam₁, lam₂] at h1 h2
      linarith
    have hzero : Real.sin (∠ (X₀ + n) X₀ B) = 0 := by
      dsimp only [lam₁, lam₂] at h1
      linarith
    exact hsinB_ne hzero
  refine ⟨hu, hlam₁, hlam₂, hA, hB, X₀, ⟨hX₀_mem, hX₀_min, x₀, hx₀_pos, hx₀_lt3, hX₀_coord,
    hsinB_ne, hratio, hneq_ratio, hneq_prod⟩, ?_⟩
  rintro Y ⟨hY_mem, hY_min, -⟩
  exact hX₀_uniq Y ⟨hY_mem, hY_min, by rwa [inner_sub_rot90_eq hu hY_mem],
    by rwa [inner_sub_rot90_eq hu hY_mem]⟩

/-- **Erratum #1 normal-collinear counterexample**: for `A = !₂[0, 1]`, `B = !₂[0, 2]`, `p₀ = 0`,
`u = !₂[1, 0]`, `lam₁ = 2`, `lam₂ = 1`, `X₀ = 0` is the unique minimizer on `L`, and both normal
angles vanish (`Real.sin α = 0`, `Real.sin β = 0`), so the ratio `Real.sin α / Real.sin β = 0`
equals neither `lam₁ / lam₂` nor `lam₂ / lam₁`. -/
theorem snell_normal_collinear_counterexample :
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let n := rot90 u
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let L := AffineSubspace.mk' p₀ (ℝ ∙ u)
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 1
    ‖u‖ = 1 ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < ⟪A - p₀, n⟫ ∧ 0 < ⟪B - p₀, n⟫ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ L ∧
      IsMinOn (weightedRiverCost lam₁ lam₂ A B) L 0 ∧
      (∀ Y ∈ L, IsMinOn (weightedRiverCost lam₁ lam₂ A B) L Y → Y = 0) ∧
      Real.sin (∠ (0 + n) 0 A) = 0 ∧
      Real.sin (∠ (0 + n) 0 B) = 0 ∧
      Real.sin (∠ (0 + n) 0 A) / Real.sin (∠ (0 + n) 0 B) ≠ lam₁ / lam₂ ∧
      Real.sin (∠ (0 + n) 0 A) / Real.sin (∠ (0 + n) 0 B) ≠ lam₂ / lam₁ := by
  intro p₀ u n A B L lam₁ lam₂
  have hu : ‖u‖ = 1 := stdE0_norm
  have hn : n = !₂[0, 1] := rot90_stdE0
  have hA : 0 < ⟪A - p₀, n⟫ := by
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, p₀, dotProduct, Fin.sum_univ_two]
  have hB : 0 < ⟪B - p₀, n⟫ := by
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, p₀, dotProduct, Fin.sum_univ_two]
  have hlam₁ : (0 : ℝ) < lam₁ := by norm_num [lam₁]
  have hlam₂ : (0 : ℝ) < lam₂ := by norm_num [lam₂]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L := AffineSubspace.self_mem_mk' p₀ (ℝ ∙ u)
  have hAne : A ≠ 0 := fun h ↦ by
    rw [h, sub_self, inner_zero_left] at hA
    exact lt_irrefl 0 hA
  have hBne : B ≠ 0 := fun h ↦ by
    rw [h, sub_self, inner_zero_left] at hB
    exact lt_irrefl 0 hB
  have hAu : ⟪A - 0, u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [A, u, dotProduct, Fin.sum_univ_two]
  have hBu : ⟪B - 0, u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [B, u, dotProduct, Fin.sum_univ_two]
  have h0_min : IsMinOn (weightedRiverCost lam₁ lam₂ A B) L 0 := by
    rw [isMinOn_weightedRiverCost_iff_stationarity hlam₁ hlam₂ h0_mem hAne.symm hBne.symm]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hAu, hBu]
    ring
  have hsinA : Real.sin (∠ (0 + n) 0 A) = 0 := by
    rw [sin_angle_normal_eq_abs_inner_div hu hAne, hAu, abs_zero, zero_div]
  have hsinB : Real.sin (∠ (0 + n) 0 B) = 0 := by
    rw [sin_angle_normal_eq_abs_inner_div hu hBne, hBu, abs_zero, zero_div]
  obtain ⟨X₁, -, huniq⟩ :=
    existsUnique_isMinOn_weightedRiverCost_halfPlane hu hlam₁ hlam₂ hA hB
  have huniq0 : ∀ Y ∈ L, IsMinOn (weightedRiverCost lam₁ lam₂ A B) L Y → Y = 0 := fun Y hY hYmin ↦
    (huniq Y ⟨hY, hYmin, by rwa [inner_sub_rot90_eq hu hY],
      by rwa [inner_sub_rot90_eq hu hY]⟩).trans
    (huniq 0 ⟨h0_mem, h0_min, by rwa [inner_sub_rot90_eq hu h0_mem],
      by rwa [inner_sub_rot90_eq hu h0_mem]⟩).symm
  refine ⟨hu, hlam₁, hlam₂, hA, hB, h0_mem, h0_min, huniq0, hsinA, hsinB, ?_, ?_⟩
  · rw [hsinA, hsinB, zero_div]
    norm_num [lam₁, lam₂]
  · rw [hsinA, hsinB, zero_div]
    norm_num [lam₁, lam₂]

end SnellErrataWitnesses

end Papers.arxiv_2512_02236
