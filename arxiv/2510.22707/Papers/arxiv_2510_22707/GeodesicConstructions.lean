module
/- Source paper attribution (adapted work):
   Title: Geodesic in the Gromov-Hausdorff class for which the real line is an interior point
   Author: Ivan N. Mikhailov — arXiv:2510.22707 (v1), https://arxiv.org/abs/2510.22707v1
   Copyright (c) 2025 Ivan N. Mikhailov. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (CC BY 4.0, Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
   No endorsement by the original author or licensor is implied. -/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic

/-!
# Geodesic Constructions in the Cloud of the Real Line and Hyperspaces

This module formalizes the geodesic constructions in Section 2.2 (Theorem 3 with standing-assumption
counterexamples and sharp repairs, Theorem 4, and Corollary 1) of Mikhailov's preprint
(`arXiv:2510.22707v1`) directly on `Metric.RealL1Scaled`, `Metric.GHCloud`, and
`Metric.canonicalHausdorffGeodesic`, using only standard Lean axioms:

- Exact Gromov–Hausdorff distance along `Metric.RealL1Scaled X t`, `diam = 1` specialization,
  geodesic segments in `Metric.GHCloud (ULift ℝ)`, and standing-assumption counterexamples to the
  unnormalized and $\ell^2$-subscripted source statement.
- Isometric embedding and total variation of `Metric.canonicalHausdorffGeodesicCloseds` in
  `TopologicalSpace.Closeds X`, together with nonemptiness of slices.
- Isometric embedding and geodesic-segment structure of `canonicalHausdorffRealCloudCurve` in
  `Metric.GHCloud ℝ`.

## Main declarations

- `Papers.arxiv_2510_22707.correspondenceEGHDist_realL1Scaled_ulift_real`,
  `Papers.arxiv_2510_22707.realL1CloudCurve`,
  `Papers.arxiv_2510_22707.realL1CloudCurve_def`,
  `Papers.arxiv_2510_22707.realL1CloudCurve_zero`,
  `Papers.arxiv_2510_22707.realizationEGHDist_realL1Scaled`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled_of_diam_eq_one`,
  `Papers.arxiv_2510_22707.dist_realL1CloudCurve`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_realL1CloudCurve`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_realL1CloudCurve_of_scales`,
  `Papers.arxiv_2510_22707.counterexample_thm3_missing_diam_factor`,
  `Papers.arxiv_2510_22707.RealL2UnitStrip`,
  `Papers.arxiv_2510_22707.counterexample_thm3_l2_subscript_typo`.
- `Papers.arxiv_2510_22707.nonempty_canonicalHausdorffGeodesic`,
  `Papers.arxiv_2510_22707.isometry_canonicalHausdorffGeodesicCloseds`,
  `Papers.arxiv_2510_22707.canonicalHausdorffGeodesicCloseds_zero`,
  `Papers.arxiv_2510_22707.canonicalHausdorffGeodesicCloseds_target`,
  `Papers.arxiv_2510_22707.eVariationOn_canonicalHausdorffGeodesicCloseds`,
  `Papers.arxiv_2510_22707.nonempty_canonicalHausdorffGeodesic_real`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_canonicalHausdorffGeodesic_real_lt_top`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_def`,
  `Papers.arxiv_2510_22707.realizationEGHDist_canonicalHausdorffGeodesic_real`,
  `Papers.arxiv_2510_22707.dist_canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.isometry_canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_zero`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_target`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_canonicalHausdorffRealCloudCurve`.

## Source correspondence

- `\label{cor: simpleboundedgeodesicR}` (Section 2.2, lines 237–239):
  `Papers.arxiv_2510_22707.correspondenceEGHDist_realL1Scaled_ulift_real`,
  `Papers.arxiv_2510_22707.realL1CloudCurve`,
  `Papers.arxiv_2510_22707.realL1CloudCurve_def`,
  `Papers.arxiv_2510_22707.realL1CloudCurve_zero`,
  `Papers.arxiv_2510_22707.realizationEGHDist_realL1Scaled`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realL1Scaled_of_diam_eq_one`,
  `Papers.arxiv_2510_22707.dist_realL1CloudCurve`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_realL1CloudCurve`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_realL1CloudCurve_of_scales`,
  `Papers.arxiv_2510_22707.counterexample_thm3_missing_diam_factor`,
  `Papers.arxiv_2510_22707.RealL2UnitStrip`,
  `Papers.arxiv_2510_22707.counterexample_thm3_l2_subscript_typo`.
- `\label{thm:HausdorffGeodesic}` (Section 2.2, lines 244–246):
  `Papers.arxiv_2510_22707.nonempty_canonicalHausdorffGeodesic`,
  `Metric.hausdorffDist_canonicalHausdorffGeodesic`,
  `Papers.arxiv_2510_22707.isometry_canonicalHausdorffGeodesicCloseds`,
  `Papers.arxiv_2510_22707.eVariationOn_canonicalHausdorffGeodesicCloseds`,
  `Papers.arxiv_2510_22707.canonicalHausdorffGeodesicCloseds_zero`,
  `Papers.arxiv_2510_22707.canonicalHausdorffGeodesicCloseds_target`.
- `\label{cor:Rgeodesic}` (Section 2.2, lines 252–254):
  `Papers.arxiv_2510_22707.correspondenceEGHDist_canonicalHausdorffGeodesic_real_lt_top`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_def`,
  `Papers.arxiv_2510_22707.realizationEGHDist_canonicalHausdorffGeodesic_real`,
  `Papers.arxiv_2510_22707.dist_canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.isometry_canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_zero`,
  `Papers.arxiv_2510_22707.canonicalHausdorffRealCloudCurve_target`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_canonicalHausdorffRealCloudCurve`,
  `Papers.arxiv_2510_22707.nonempty_canonicalHausdorffGeodesic_real`.

## Formalization Notes

Two statement discrepancies in `\label{cor: simpleboundedgeodesicR}` (`arXiv:2510.22707v1`, lines
237–239) are formalized and resolved:

1. **Missing diameter factor / unit-diameter assumption**: the unnormalized distance along
   $\mathbb{R} \times_{\ell^1} (t X)$ is $\frac{|t_1 - t_2| \cdot \mathrm{diam}(X)}{2}$ (requiring
   $X$ nonempty and bounded), reducing to $\frac{|t_1 - t_2|}{2}$ when $\mathrm{diam}(X) = 1$. On
   $X = [0, 2]$ (compact, path-connected, diameter $2$), the distance between $t_1 = 0$ and
   $t_2 = 1$ is $1 \ne \frac{1}{2}$
   (`Papers.arxiv_2510_22707.counterexample_thm3_missing_diam_factor`).
2. **Product norm subscript typo ($\ell^2$ instead of $\ell^1$)**: the second factor in the
   distance formula is printed as $\mathbb{R} \times_{\ell^2} (t_2 X)$ rather than
   $\mathbb{R} \times_{\ell^1} (t_2 X)$. On $X = [0, 1]$ (diameter $1$) at $t_1 = t_2 = 1$,
   `Metric.RealL1Scaled (Set.Icc 0 1) 1` and `Papers.arxiv_2510_22707.RealL2UnitStrip` lie at
   finite strictly positive Gromov–Hausdorff distance $\le \frac{1}{2}$, contradicting
   $\frac{|1 - 1|}{2} = 0$ (`Papers.arxiv_2510_22707.counterexample_thm3_l2_subscript_typo`).
-/

public section
noncomputable section

universe u

namespace Papers.arxiv_2510_22707

open Metric
open scoped ENNReal NNReal Topology

/-! ### The $\mathbb{R} \times_{\ell^1} (t X)$ Geodesic Ray and Sharpness Counterexamples -/

section RealL1GeodesicRay

/-- For a nonempty bounded metric space `X`, `RealL1Scaled X t` lies at finite Gromov–Hausdorff
distance from `ULift.{u} ℝ`. -/
theorem correspondenceEGHDist_realL1Scaled_ulift_real (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (t : ℝ≥0) :
    correspondenceEGHDist (RealL1Scaled X t) (ULift.{u} ℝ) < ⊤ := by
  rw [correspondenceEGHDist_ulift_right,
    correspondenceEGHDist_eq_of_zero_right
      (correspondenceEGHDist_eq_zero_of_isometryEquiv (realL1ScaledZeroIsometryEquiv X).symm),
    correspondenceEGHDist_realL1Scaled]
  exact ENNReal.ofReal_lt_top

/-- Curve $t \mapsto [\mathbb{R} \times_{\ell^1} (t X)]$ in `GHCloud (ULift.{u} ℝ)` for a nonempty
bounded metric space `X`. -/
def realL1CloudCurve (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] (t : ℝ≥0) :
    GHCloud (ULift.{u} ℝ) :=
  GHCloud.mkOfFinite (RealL1Scaled X t) (correspondenceEGHDist_realL1Scaled_ulift_real X t)

/-- Equational unfolding of `realL1CloudCurve`. -/
theorem realL1CloudCurve_def (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (t : ℝ≥0) :
    realL1CloudCurve X t =
      GHCloud.mkOfFinite (RealL1Scaled X t)
        (correspondenceEGHDist_realL1Scaled_ulift_real X t) := by
  rw [realL1CloudCurve]

/-- At `t = 0`, `realL1CloudCurve X 0` coincides with `GHCloud.basepoint`. -/
@[simp]
theorem realL1CloudCurve_zero (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X] :
    realL1CloudCurve X 0 = GHCloud.basepoint := by
  rw [realL1CloudCurve_def, GHCloud.basepoint_def, GHCloud.mkOfFinite_eq_iff,
    correspondenceEGHDist_ulift_right]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv (realL1ScaledZeroIsometryEquiv X)

/-- Extended Gromov–Hausdorff distance along `RealL1Scaled` for any bounded metric space `X`. -/
theorem realizationEGHDist_realL1Scaled (X : Type u) [MetricSpace X] [BoundedSpace X]
    (t₁ t₂ : ℝ≥0) :
    realizationEGHDist (RealL1Scaled X t₁) (RealL1Scaled X t₂) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_realL1Scaled]

/-- Real Gromov–Hausdorff distance along `RealL1Scaled` for any bounded metric space `X`. -/
theorem toReal_realizationEGHDist_realL1Scaled (X : Type u) [MetricSpace X] [BoundedSpace X]
    (t₁ t₂ : ℝ≥0) :
    (realizationEGHDist (RealL1Scaled X t₁) (RealL1Scaled X t₂)).toReal =
      |(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_realL1Scaled,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) zero_le_two)]

/-- Specialization of `toReal_realizationEGHDist_realL1Scaled` when `diam X = 1`. -/
theorem toReal_realizationEGHDist_realL1Scaled_of_diam_eq_one (X : Type u) [MetricSpace X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) (t₁ t₂ : ℝ≥0) :
    (realizationEGHDist (RealL1Scaled X t₁) (RealL1Scaled X t₂)).toReal =
      |(t₁ : ℝ) - (t₂ : ℝ)| / 2 := by
  rw [toReal_realizationEGHDist_realL1Scaled, hdiam, mul_one]

/-- Distance formula in `GHCloud (ULift.{u} ℝ)` along `realL1CloudCurve`. -/
theorem dist_realL1CloudCurve (X : Type u) [MetricSpace X] [Nonempty X] [BoundedSpace X]
    (t₁ t₂ : ℝ≥0) :
    dist (realL1CloudCurve X t₁) (realL1CloudCurve X t₂) =
      |(t₁ : ℝ) - (t₂ : ℝ)| * (Metric.diam (Set.univ : Set X) / 2) := by
  rw [realL1CloudCurve_def, realL1CloudCurve_def, GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_realL1Scaled,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) zero_le_two),
    mul_div_assoc]

/-- On `[0, 1]`, `s ↦ realL1CloudCurve X (Real.toNNReal (s * T))` is a `TauCeti.IsGeodesicSegment`
joining `GHCloud.basepoint` to `realL1CloudCurve X T`. -/
theorem isGeodesicSegment_realL1CloudCurve (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (T : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ realL1CloudCurve X (Real.toNNReal (s * (T : ℝ))))
      GHCloud.basepoint (realL1CloudCurve X T) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hs_nn : 0 ≤ s * (T : ℝ) := mul_nonneg hs.1 T.coe_nonneg
    have ht_nn : 0 ≤ t * (T : ℝ) := mul_nonneg ht.1 T.coe_nonneg
    rw [dist_realL1CloudCurve, Real.coe_toNNReal _ hs_nn, Real.coe_toNNReal _ ht_nn,
      ← realL1CloudCurve_zero X, dist_realL1CloudCurve, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg T.coe_nonneg, ← sub_mul, abs_mul, mul_assoc, abs_of_nonneg T.coe_nonneg]

/-- On `[0, 1]`, `s ↦ realL1CloudCurve X (Real.toNNReal ((1 - s) * t₁ + s * t₂))` is a
`TauCeti.IsGeodesicSegment` joining `realL1CloudCurve X t₁` to `realL1CloudCurve X t₂`. -/
theorem isGeodesicSegment_realL1CloudCurve_of_scales (X : Type u) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] (t₁ t₂ : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ realL1CloudCurve X (Real.toNNReal ((1 - s) * (t₁ : ℝ) + s * (t₂ : ℝ))))
      (realL1CloudCurve X t₁) (realL1CloudCurve X t₂) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hs_nn := add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) t₁.coe_nonneg)
      (mul_nonneg hs.1 t₂.coe_nonneg)
    have ht_nn := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) t₁.coe_nonneg)
      (mul_nonneg ht.1 t₂.coe_nonneg)
    rw [dist_realL1CloudCurve, Real.coe_toNNReal _ hs_nn, Real.coe_toNNReal _ ht_nn,
      dist_realL1CloudCurve,
      show ((1 - s) * (t₁ : ℝ) + s * (t₂ : ℝ)) - ((1 - t) * (t₁ : ℝ) + t * (t₂ : ℝ)) =
        (s - t) * ((t₂ : ℝ) - (t₁ : ℝ)) by ring,
      abs_mul, abs_sub_comm (t₂ : ℝ) (t₁ : ℝ), mul_assoc]

private lemma diam_univ_Icc {a b : ℝ} (hab : a ≤ b) :
    Metric.diam (Set.univ : Set (Set.Icc a b)) = b - a := by
  let _ : BoundedSpace (Set.Icc a b) := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x _ y _ ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩) ?_
  let p₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  let p₁ : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  have hdist : dist p₀ p₁ = b - a := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hdist ▸ Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial

/-- Standing-assumption counterexample showing that the distance formula along
$\mathbb{R} \times_{\ell^1} (t X)$ requires the $\mathrm{diam}(X)$ factor: $X = [0, 2]$ is
nonempty, bounded, compact, and path-connected with diameter $2$, yet the distance between
$t_1 = 0$ and $t_2 = 1$ is $1 \ne |0 - 1| / 2$. -/
theorem counterexample_thm3_missing_diam_factor :
    Nonempty (Set.Icc (0 : ℝ) 2) ∧
    BoundedSpace (Set.Icc (0 : ℝ) 2) ∧
    CompactSpace (Set.Icc (0 : ℝ) 2) ∧
    PathConnectedSpace (Set.Icc (0 : ℝ) 2) ∧
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 2)) = 2 ∧
    realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1) < ⊤ ∧
    (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1)).toReal = 1 ∧
    (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1)).toReal ≠ |(0 : ℝ) - 1| / 2 := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  let _ : BoundedSpace (Set.Icc (0 : ℝ) 2) := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  have hpc : PathConnectedSpace (Set.Icc (0 : ℝ) 2) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 2).isPathConnected ⟨0, by norm_num⟩)
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 2)) = 2 := by
    simpa using diam_univ_Icc (by norm_num : (0 : ℝ) ≤ 2)
  have hed : realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1) = 1 := by
    rw [realizationEGHDist_eq_correspondenceEGHDist]
    exact correspondenceEGHDist_realL1Scaled_Icc_zero_two
  have hreal : (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 2) 0)
      (RealL1Scaled (Set.Icc (0 : ℝ) 2) 1)).toReal = 1 := by
    rw [hed, ENNReal.toReal_one]
  refine ⟨‹_›, ‹_›, inferInstance, hpc, hdiam, hed ▸ ENNReal.one_lt_top, hreal, ?_⟩
  rw [hreal]
  norm_num

/-- Euclidean $\ell^2$-strip $\mathbb{R} \times_{\ell^2} [0, 1]$ inside `WithLp 2 (ℝ × ℝ)`. -/
abbrev RealL2UnitStrip : Type :=
  {p : WithLp 2 (ℝ × ℝ) | p.snd ∈ Set.Icc (0 : ℝ) 1}

private def prodL1OneIccIsometryEquiv :
    RealL1Scaled (Set.Icc (0 : ℝ) 1) 1 ≃ᵢ ProdL1 ℝ (Set.Icc (0 : ℝ) 1) :=
  (realL1ScaledIsometryEquiv (Set.Icc (0 : ℝ) 1) 1).trans
    (ProdL1.isometryEquivOfIsometryEquiv (IsometryEquiv.refl ℝ)
      ⟨ScaledMetric.equivVal 1 (Set.Icc (0 : ℝ) 1),
        Isometry.of_dist_eq fun x y ↦ by simp⟩)

/-- Standing-assumption counterexample showing that the $\ell^2$ subscript in the second factor
of the distance formula cannot be literal: for the compact path-connected unit-diameter space
$X = [0, 1]$ at $t_1 = t_2 = 1$, `RealL1Scaled [0, 1] 1` and `RealL2UnitStrip` lie at finite
distance $\le \frac{1}{2}$ that is strictly positive, contradicting $\frac{|1 - 1|}{2} = 0$. -/
theorem counterexample_thm3_l2_subscript_typo :
    Nonempty (Set.Icc (0 : ℝ) 1) ∧
    BoundedSpace (Set.Icc (0 : ℝ) 1) ∧
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
    PathConnectedSpace (Set.Icc (0 : ℝ) 1) ∧
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 ∧
    realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip ≤
      ENNReal.ofReal (1 / 2) ∧
    realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip < ⊤ ∧
    0 < (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip).toReal ∧
    (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip).toReal ≠
      |(1 : ℝ) - 1| / 2 := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let _ : BoundedSpace (Set.Icc (0 : ℝ) 1) := Bornology.isBounded_univ.mp isBounded_of_compactSpace
  have hpc : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
    simpa using diam_univ_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have heq : realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip =
      correspondenceEGHDist (ProdL1 ℝ (Set.Icc (0 : ℝ) 1)) RealL2UnitStrip := by
    rw [realizationEGHDist_eq_correspondenceEGHDist,
      correspondenceEGHDist_isometryEquiv_left prodL1OneIccIsometryEquiv]
  have hle : realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip ≤
      ENNReal.ofReal (1 / 2) := by
    rw [heq, correspondenceEGHDist_def, show (1 / 2 : ℝ) = 1 / 2 by rfl,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    gcongr
    let R : Set (ProdL1 ℝ (Set.Icc (0 : ℝ) 1) × RealL2UnitStrip) :=
      {r | r.2.1.fst = r.1.fst ∧ r.2.1.snd = (r.1.snd : ℝ)}
    have hR : IsCorrespondence R := by
      refine ⟨fun p ↦ ⟨⟨WithLp.toLp 2 (p.fst, (p.snd : ℝ)), ?_⟩, ?_⟩,
        fun q ↦ ⟨⟨q.1.fst, ⟨q.1.snd, q.2⟩⟩, rfl, rfl⟩⟩
      · exact p.snd.2
      · simp [R, WithLp.toLp_fst, WithLp.toLp_snd]
    refine iInf₂_le_of_le R hR (edistortion_le_iff.mpr ?_)
    rintro ⟨p, u⟩ ⟨hu1, hu2⟩ ⟨q, v⟩ ⟨hv1, hv2⟩
    set a : ℝ := |p.fst - q.fst|
    set b : ℝ := |(p.snd : ℝ) - (q.snd : ℝ)|
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    have hb1 : b ≤ 1 := abs_le.mpr ⟨by linarith [p.snd.2.1, q.snd.2.2],
      by linarith [p.snd.2.2, q.snd.2.1]⟩
    have hpq : dist p q = a + b := by
      rw [ProdL1.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have huv_sq : dist u v ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs, hu1, hu2, hv1, hv2, a, b]
    have huv : dist u v = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← huv_sq, Real.sqrt_sq dist_nonneg]
    have huv_le : dist u v ≤ a + b := by
      rw [huv, Real.sqrt_le_iff]
      exact ⟨add_nonneg ha0 hb0, by nlinarith [mul_nonneg ha0 hb0]⟩
    have ha_le : a ≤ dist u v := by
      rw [huv]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg b])
    have habs : |dist p q - dist u v| ≤ 1 := by
      rw [hpq, abs_of_nonneg (sub_nonneg.mpr huv_le)]
      linarith
    rw [edist_dist, Real.dist_eq]
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq ENNReal.ofReal_one
  have hlt_top : realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip < ⊤ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have hpos_ed : 0 < realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip := by
    rw [heq]
    exact correspondenceEGHDist_prodL1_Icc_withLp_two_pos
  have hpos_real :
      0 < (realizationEGHDist (RealL1Scaled (Set.Icc (0 : ℝ) 1) 1) RealL2UnitStrip).toReal :=
    ENNReal.toReal_pos hpos_ed.ne' hlt_top.ne
  refine ⟨‹_›, ‹_›, inferInstance, hpc, hdiam, hle, hlt_top, hpos_real, ?_⟩
  rw [show |(1 : ℝ) - 1| / 2 = 0 by norm_num]
  exact hpos_real.ne'

end RealL1GeodesicRay

/-! ### Canonical Hausdorff Geodesics in $\mathcal{C}(X)$ and in $[\mathbb{R}]$ -/

section CanonicalHausdorffGeodesics

/-- In a proper geodesic metric space, every slice `canonicalHausdorffGeodesic A B t` along
$[0, \mathrm{d}_{\mathrm{H}}(A, B)]$ is nonempty for nonempty closed `A`, `B` at finite Hausdorff
distance. -/
theorem nonempty_canonicalHausdorffGeodesic {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    (canonicalHausdorffGeodesic A B t).Nonempty :=
  canonicalHausdorffGeodesic_nonempty hA hB hAne hBne hfin ht

/-- In a proper geodesic metric space, `canonicalHausdorffGeodesicCloseds` is an isometric
embedding of $[0, \mathrm{d}_{\mathrm{H}}(A, B)]$ into `TopologicalSpace.Closeds X`. -/
theorem isometry_canonicalHausdorffGeodesicCloseds {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Isometry (canonicalHausdorffGeodesicCloseds hA hB hAne hBne) := by
  intro s t
  rw [edist_canonicalHausdorffGeodesicCloseds hA hB hAne hBne hfin s t,
    Subtype.edist_eq, edist_dist, Real.dist_eq]

/-- At `t = 0`, `canonicalHausdorffGeodesicCloseds` evaluates to `⟨A, hA⟩`. -/
theorem canonicalHausdorffGeodesicCloseds_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffGeodesicCloseds hA hB hAne hBne
      ⟨0, Set.left_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩ = ⟨A, hA⟩ := by
  ext x
  simp [canonicalHausdorffGeodesic_zero hA hB hBne hfin]

/-- At `t = Metric.hausdorffDist A B`, `canonicalHausdorffGeodesicCloseds` evaluates to `⟨B, hB⟩`.
-/
theorem canonicalHausdorffGeodesicCloseds_target {X : Type*} [MetricSpace X] [ProperSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffGeodesicCloseds hA hB hAne hBne
      ⟨Metric.hausdorffDist A B, Set.right_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩ = ⟨B, hB⟩ := by
  ext x
  simp [canonicalHausdorffGeodesic_self hA hB hAne hfin]

/-- Total variation along `[0, 1]` of the affinely reparametrized
`canonicalHausdorffGeodesicCloseds` curve in `TopologicalSpace.Closeds X` equals
`edist ⟨A, hA⟩ ⟨B, hB⟩`. -/
theorem eVariationOn_canonicalHausdorffGeodesicCloseds {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    eVariationOn
      (fun s : ℝ ↦ canonicalHausdorffGeodesicCloseds hA hB hAne hBne
        (Set.projIcc 0 (Metric.hausdorffDist A B) Metric.hausdorffDist_nonneg
          (s * Metric.hausdorffDist A B)))
      (Set.Icc 0 1) =
      edist (⟨A, hA⟩ : TopologicalSpace.Closeds X) ⟨B, hB⟩ := by
  set d := Metric.hausdorffDist A B
  have hd : 0 ≤ d := Metric.hausdorffDist_nonneg
  let γ : ℝ → TopologicalSpace.Closeds X := fun s ↦
    canonicalHausdorffGeodesicCloseds hA hB hAne hBne (Set.projIcc 0 d hd (s * d))
  have hγ_edist : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * d) := by
    intro s hs t ht
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * d ∈ Set.Icc 0 d := fun r hr ↦
      ⟨mul_nonneg hr.1 hd, mul_le_of_le_one_left hd hr.2⟩
    dsimp only [γ]
    rw [edist_canonicalHausdorffGeodesicCloseds hA hB hAne hBne hfin,
      Set.projIcc_of_mem hd (hmem s hs), Set.projIcc_of_mem hd (hmem t ht)]
    simp only [← sub_mul, abs_mul, abs_of_nonneg hd]
  have h0_eq : γ 0 = ⟨A, hA⟩ := by
    simpa [γ] using canonicalHausdorffGeodesicCloseds_zero hA hB hAne hBne hfin
  have h1_eq : γ 1 = ⟨B, hB⟩ := by
    simpa [γ] using canonicalHausdorffGeodesicCloseds_target hA hB hAne hBne hfin
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal ((u (i + 1) - u i) * d) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hγ_edist _ (hu_mem (i + 1)) _ (hu_mem i),
            abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i) * d) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i))) hd]
      _ = ENNReal.ofReal ((u n - u 0) * d) := by
          rw [← Finset.sum_mul, Finset.sum_range_sub u n]
      _ ≤ ENNReal.ofReal d := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : u n - u 0 ≤ 1 := by linarith [(hu_mem n).2, (hu_mem 0).1]
          exact mul_le_of_le_one_left hd hsub
      _ = edist (⟨A, hA⟩ : TopologicalSpace.Closeds X) ⟨B, hB⟩ := by
          change ENNReal.ofReal d = Metric.hausdorffEDist A B
          exact ENNReal.ofReal_toReal hfin
  · simpa only [h0_eq, h1_eq] using
      eVariationOn.edist_le γ (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one)

private lemma real_subset_hausdorffEDist_ne_top {X : Set ℝ} (hfin : realizationEGHDist X ℝ < ⊤) :
    correspondenceEGHDist X ℝ < ⊤ ∧ X.Nonempty ∧
      Metric.hausdorffEDist X (Set.univ : Set ℝ) ≠ ⊤ := by
  have hfin_corr : correspondenceEGHDist X ℝ < ⊤ := by
    rwa [← realizationEGHDist_eq_correspondenceEGHDist]
  have hXne : X.Nonempty := nonempty_of_correspondenceEGHDist_real_lt_top hfin_corr
  have hHfin : Metric.hausdorffEDist X (Set.univ : Set ℝ) ≠ ⊤ := by
    rw [← correspondenceEGHDist_subtype_real_eq_hausdorffEDist]
    exact hfin_corr.ne
  exact ⟨hfin_corr, hXne, hHfin⟩

/-- Nonemptiness of every slice `canonicalHausdorffGeodesic X Set.univ t` when `X ⊆ ℝ` is closed
and at finite `realizationEGHDist` from `ℝ`. -/
theorem nonempty_canonicalHausdorffGeodesic_real {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    Nonempty (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) := by
  obtain ⟨_, hXne, hHfin⟩ := real_subset_hausdorffEDist_ne_top hfin
  exact (canonicalHausdorffGeodesic_nonempty hX isClosed_univ hXne Set.univ_nonempty hHfin
    t.2).to_subtype

private def isometryEquivUnivRealLocal : (Set.univ : Set ℝ) ≃ᵢ ℝ where
  toFun u := (u : ℝ)
  invFun y := ⟨y, Set.mem_univ y⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private def isometryEquivSetCongr {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z} (h : A = B) :
    A ≃ᵢ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Each slice `canonicalHausdorffGeodesic X Set.univ t` for
$t \in [0, \mathrm{d}_{\mathrm{H}}(X, \mathbb{R})]$ lies at finite Gromov–Hausdorff distance from
$\mathbb{R}$. -/
theorem correspondenceEGHDist_canonicalHausdorffGeodesic_real_lt_top {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    correspondenceEGHDist (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) ℝ < ⊤ := by
  obtain ⟨hfin_corr, hXne, hHfin⟩ := real_subset_hausdorffEDist_ne_top hfin
  have htarget :
      correspondenceEGHDist (canonicalHausdorffGeodesic X (Set.univ : Set ℝ)
        (Metric.hausdorffDist X (Set.univ : Set ℝ))) ℝ = 0 := by
    rw [correspondenceEGHDist_isometryEquiv_left
        (isometryEquivSetCongr (canonicalHausdorffGeodesic_self hX isClosed_univ hXne hHfin))]
    exact correspondenceEGHDist_eq_zero_of_isometryEquiv isometryEquivUnivRealLocal
  rw [← correspondenceEGHDist_eq_of_zero_right htarget,
    correspondenceEGHDist_canonicalHausdorffGeodesic_real hX hfin_corr t.2
      (Set.right_mem_Icc.mpr Metric.hausdorffDist_nonneg)]
  exact ENNReal.ofReal_lt_top

/-- Canonical Hausdorff geodesic from a closed subset $X \subseteq \mathbb{R}$ with
`realizationEGHDist X ℝ < ⊤` to $\mathbb{R}$, viewed as a curve in `GHCloud ℝ`. -/
def canonicalHausdorffRealCloudCurve {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) : GHCloud ℝ :=
  let _ : Nonempty (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) :=
    nonempty_canonicalHausdorffGeodesic_real hX hfin t
  GHCloud.mkOfFinite (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t)
    (correspondenceEGHDist_canonicalHausdorffGeodesic_real_lt_top hX hfin t)

/-- Equational unfolding of `canonicalHausdorffRealCloudCurve`. -/
theorem canonicalHausdorffRealCloudCurve_def {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    canonicalHausdorffRealCloudCurve hX hfin t =
      @GHCloud.mkOfFinite ℝ _ (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) _
        (nonempty_canonicalHausdorffGeodesic_real hX hfin t)
        (correspondenceEGHDist_canonicalHausdorffGeodesic_real_lt_top hX hfin t) := by
  rw [canonicalHausdorffRealCloudCurve]

/-- Extended Gromov–Hausdorff distance along the canonical Hausdorff geodesic joining closed
$X \subseteq \mathbb{R}$ (`realizationEGHDist X ℝ < ⊤`) and $\mathbb{R}$. -/
theorem realizationEGHDist_canonicalHausdorffGeodesic_real {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ)))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    realizationEGHDist (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) s)
      (canonicalHausdorffGeodesic X (Set.univ : Set ℝ) t) = ENNReal.ofReal |s - t| := by
  have hfin_corr : correspondenceEGHDist X ℝ < ⊤ := by
    rwa [← realizationEGHDist_eq_correspondenceEGHDist]
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_canonicalHausdorffGeodesic_real hX hfin_corr hs ht

/-- Distance formula in `GHCloud ℝ` along `canonicalHausdorffRealCloudCurve`. -/
theorem dist_canonicalHausdorffRealCloudCurve {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤)
    (s t : Set.Icc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))) :
    dist (canonicalHausdorffRealCloudCurve hX hfin s)
      (canonicalHausdorffRealCloudCurve hX hfin t) = |(s : ℝ) - (t : ℝ)| := by
  have hfin_corr : correspondenceEGHDist X ℝ < ⊤ := by
    rwa [← realizationEGHDist_eq_correspondenceEGHDist]
  let _ := nonempty_canonicalHausdorffGeodesic_real hX hfin s
  let _ := nonempty_canonicalHausdorffGeodesic_real hX hfin t
  rw [canonicalHausdorffRealCloudCurve_def, canonicalHausdorffRealCloudCurve_def,
    GHCloud.dist_mkOfFinite,
    correspondenceEGHDist_canonicalHausdorffGeodesic_real hX hfin_corr s.2 t.2,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- `canonicalHausdorffRealCloudCurve hX hfin` is an isometric embedding of
$[0, \mathrm{d}_{\mathrm{H}}(X, \mathbb{R})]$ into `GHCloud ℝ`. -/
theorem isometry_canonicalHausdorffRealCloudCurve {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤) :
    Isometry (canonicalHausdorffRealCloudCurve hX hfin) :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [dist_canonicalHausdorffRealCloudCurve hX hfin s t, Subtype.dist_eq, Real.dist_eq]

/-- Initial endpoint of `canonicalHausdorffRealCloudCurve` at `t = 0`. -/
@[simp]
theorem canonicalHausdorffRealCloudCurve_zero {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤) [Nonempty X] :
    canonicalHausdorffRealCloudCurve hX hfin
      ⟨0, Set.left_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩ =
      GHCloud.mkOfFinite X ((realizationEGHDist_eq_correspondenceEGHDist X ℝ).symm ▸ hfin) := by
  obtain ⟨_, _, hHfin⟩ := real_subset_hausdorffEDist_ne_top hfin
  let _ := nonempty_canonicalHausdorffGeodesic_real hX hfin
    ⟨0, Set.left_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩
  rw [canonicalHausdorffRealCloudCurve_def, GHCloud.mkOfFinite_eq_iff]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv
    (isometryEquivSetCongr (canonicalHausdorffGeodesic_zero hX isClosed_univ Set.univ_nonempty
      hHfin))

/-- Terminal endpoint of `canonicalHausdorffRealCloudCurve` at `t = Metric.hausdorffDist X univ`. -/
@[simp]
theorem canonicalHausdorffRealCloudCurve_target {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤) :
    canonicalHausdorffRealCloudCurve hX hfin
      ⟨Metric.hausdorffDist X (Set.univ : Set ℝ),
        Set.right_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩ = GHCloud.basepoint := by
  obtain ⟨_, hXne, hHfin⟩ := real_subset_hausdorffEDist_ne_top hfin
  let _ := nonempty_canonicalHausdorffGeodesic_real hX hfin
    ⟨Metric.hausdorffDist X (Set.univ : Set ℝ), Set.right_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩
  rw [canonicalHausdorffRealCloudCurve_def, GHCloud.basepoint_def, GHCloud.mkOfFinite_eq_iff,
    correspondenceEGHDist_isometryEquiv_left
      (isometryEquivSetCongr (canonicalHausdorffGeodesic_self hX isClosed_univ hXne hHfin))]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv isometryEquivUnivRealLocal

/-- Affine reparametrization of `canonicalHausdorffRealCloudCurve` onto `[0, 1]` is a
`TauCeti.IsGeodesicSegment` in `GHCloud ℝ` terminating at `GHCloud.basepoint`. -/
theorem isGeodesicSegment_canonicalHausdorffRealCloudCurve {X : Set ℝ} (hX : IsClosed X)
    (hfin : realizationEGHDist X ℝ < ⊤) :
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ canonicalHausdorffRealCloudCurve hX hfin
        (Set.projIcc 0 (Metric.hausdorffDist X (Set.univ : Set ℝ))
          Metric.hausdorffDist_nonneg (s * Metric.hausdorffDist X (Set.univ : Set ℝ))))
      (canonicalHausdorffRealCloudCurve hX hfin
        ⟨0, Set.left_mem_Icc.mpr Metric.hausdorffDist_nonneg⟩)
      GHCloud.basepoint where
  source := by simp
  target := by
    simp only [one_mul, Set.projIcc_right]
    exact canonicalHausdorffRealCloudCurve_target hX hfin
  dist_eq s hs t ht := by
    set d := Metric.hausdorffDist X (Set.univ : Set ℝ)
    have hd : 0 ≤ d := Metric.hausdorffDist_nonneg
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * d ∈ Set.Icc 0 d := fun r hr ↦
      ⟨mul_nonneg hr.1 hd, mul_le_of_le_one_left hd hr.2⟩
    rw [dist_canonicalHausdorffRealCloudCurve hX hfin,
      Set.projIcc_of_mem hd (hmem s hs), Set.projIcc_of_mem hd (hmem t ht),
      ← canonicalHausdorffRealCloudCurve_target hX hfin,
      dist_canonicalHausdorffRealCloudCurve hX hfin]
    simp only
    rw [← sub_mul, abs_mul, abs_of_nonneg hd, zero_sub, abs_neg, abs_of_nonneg hd]

end CanonicalHausdorffGeodesics

end Papers.arxiv_2510_22707
