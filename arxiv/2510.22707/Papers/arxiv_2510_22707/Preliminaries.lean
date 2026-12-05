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

/-!
# Preliminaries on Hausdorff and Gromov–Hausdorff Distances, Clouds, and the Bounded Cloud

This module formalizes Sections 2.1 and 2.2 (through Theorem 2 and the bounded-cloud ultrametric
obstruction) of Mikhailov's preprint (`arXiv:2510.22707v1`) directly on `Metric.realizationEGHDist`,
`Metric.GHRealization`, `Metric.GHCloud`, and `Metric.BoundedGHCloud`, using only standard Lean
axioms:

- Open-thickening characterization of real Hausdorff distance, non-empty relations,
  correspondences, and extended/real infimum forms of the correspondence Gromov–Hausdorff
  formula.
- Extended pseudometric laws for `Metric.realizationEGHDist`, zero-distance congruence,
  non-isometric zero-distance and infinite-distance witnesses, and membership/distance to `PUnit`.
- Diameter and ultrametric inequalities on bounded metric spaces, epsilon-delta continuity of
  `Metric.BoundedGHCloud.homothety`, contraction and contractibility of `Metric.BoundedGHCloud`,
  homothety geodesic rays, and the interior-point obstruction at `Metric.GHCloud.basepoint`.

## Main declarations

- `Papers.arxiv_2510_22707.hausdorffDist_eq_sInf_thickening`,
  `Papers.arxiv_2510_22707.nonemptyRelations`,
  `Papers.arxiv_2510_22707.correspondences`,
  `Papers.arxiv_2510_22707.correspondences_subset_nonemptyRelations`,
  `Papers.arxiv_2510_22707.two_mul_realizationEGHDist_eq_iInf_correspondences`,
  `Papers.arxiv_2510_22707.nonempty_distortion_correspondences_of_lt_top`,
  `Papers.arxiv_2510_22707.bddBelow_distortion_correspondences`,
  `Papers.arxiv_2510_22707.two_mul_toReal_realizationEGHDist_eq_sInf_distortion`.
- `Papers.arxiv_2510_22707.realizationEGHDist_self`,
  `Papers.arxiv_2510_22707.realizationEGHDist_comm`,
  `Papers.arxiv_2510_22707.realizationEGHDist_triangle`,
  `Papers.arxiv_2510_22707.realizationEGHDist_eq_zero_of_isometryEquiv`,
  `Papers.arxiv_2510_22707.realizationEGHDist_congr_of_zero_left`,
  `Papers.arxiv_2510_22707.realizationEGHDist_congr_of_zero_right`,
  `Papers.arxiv_2510_22707.exists_non_isometric_realizationEGHDist_eq_zero`,
  `Papers.arxiv_2510_22707.exists_realizationEGHDist_eq_top`,
  `Papers.arxiv_2510_22707.realizationEGHDist_punit_lt_top_iff_boundedSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_punit`.
- `Papers.arxiv_2510_22707.realizationEGHDist_lt_top_of_boundedSpace`,
  `Papers.arxiv_2510_22707.half_abs_diam_sub_le_toReal_realizationEGHDist`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_le_max_punit`,
  `Papers.arxiv_2510_22707.max_toReal_realizationEGHDist_punit_eq_half_max_diam`,
  `Papers.arxiv_2510_22707.forall_eps_exists_delta_homothety`,
  `Papers.arxiv_2510_22707.dist_boundedCloud_homothety_basepoint`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_nullhomotopic`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_contraction_ball`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_ray_dist`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_boundedCloud_homothety_ray`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_boundedCloud_homothety_between`,
  `Papers.arxiv_2510_22707.realizationEGHDist_punit_eq_zero_or_eq_zero_of_add_eq`,
  `Papers.arxiv_2510_22707.boundedCloud_tendsto_homothety_zero`,
  `Papers.arxiv_2510_22707.boundedCloud_contractible`,
  `Papers.arxiv_2510_22707.boundedCloud_not_isGeodesicSegment_basepoint_interior`,
  `Papers.arxiv_2510_22707.boundedCloud_not_exists_isGeodesicSegment_basepoint_interior`.

## Source correspondence

- Hausdorff distance & realizations (`arXiv:2510.22707v1`, Section 2.1, lines 163–176):
  `Metric.hausdorffEDist_eq_iInf_thickening`,
  `Papers.arxiv_2510_22707.hausdorffDist_eq_sInf_thickening`,
  `Metric.GHRealization`, `Metric.realizationEGHDist`.
- Non-empty relations & correspondences (Section 2.1, lines 180–195):
  `Papers.arxiv_2510_22707.nonemptyRelations`,
  `Papers.arxiv_2510_22707.nonemptyRelations_def`,
  `Papers.arxiv_2510_22707.mem_nonemptyRelations_iff`,
  `Papers.arxiv_2510_22707.correspondences`,
  `Papers.arxiv_2510_22707.correspondences_def`,
  `Papers.arxiv_2510_22707.mem_correspondences_iff`,
  `Papers.arxiv_2510_22707.correspondences_subset_nonemptyRelations`.
- `\label{proposition: distGHformula}` (Section 2.1, lines 197–199):
  `Papers.arxiv_2510_22707.two_mul_realizationEGHDist_eq_iInf_correspondences`,
  `Papers.arxiv_2510_22707.nonempty_distortion_correspondences_of_lt_top`,
  `Papers.arxiv_2510_22707.bddBelow_distortion_correspondences`,
  `Papers.arxiv_2510_22707.two_mul_toReal_realizationEGHDist_eq_sInf_distortion`.
- Generalized pseudometric theorem & clouds (Section 2.2, lines 208–221):
  `Papers.arxiv_2510_22707.realizationEGHDist_self`,
  `Papers.arxiv_2510_22707.realizationEGHDist_comm`,
  `Papers.arxiv_2510_22707.realizationEGHDist_triangle`,
  `Papers.arxiv_2510_22707.realizationEGHDist_eq_zero_of_isometryEquiv`,
  `Papers.arxiv_2510_22707.realizationEGHDist_congr_of_zero_left`,
  `Papers.arxiv_2510_22707.realizationEGHDist_congr_of_zero_right`,
  `Papers.arxiv_2510_22707.exists_non_isometric_realizationEGHDist_eq_zero`,
  `Papers.arxiv_2510_22707.exists_realizationEGHDist_eq_top`,
  `Papers.arxiv_2510_22707.realizationEGHDist_punit_lt_top_iff_boundedSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_punit`.
- `\label{thm: boundedcloud}` & bounded-cloud ultrametric obstruction (Section 1, lines 147–148;
  Section 2.2, lines 223–233):
  `Papers.arxiv_2510_22707.realizationEGHDist_lt_top_of_boundedSpace`,
  `Papers.arxiv_2510_22707.half_abs_diam_sub_le_toReal_realizationEGHDist`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_le_max_punit`,
  `Papers.arxiv_2510_22707.max_toReal_realizationEGHDist_punit_eq_half_max_diam`,
  `Papers.arxiv_2510_22707.forall_eps_exists_delta_homothety`,
  `Papers.arxiv_2510_22707.dist_boundedCloud_homothety_basepoint`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_nullhomotopic`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_contraction_ball`,
  `Papers.arxiv_2510_22707.boundedCloud_tendsto_homothety_zero`,
  `Papers.arxiv_2510_22707.boundedCloud_contractible`,
  `Papers.arxiv_2510_22707.boundedCloud_homothety_ray_dist`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_boundedCloud_homothety_ray`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_boundedCloud_homothety_between`,
  `Papers.arxiv_2510_22707.realizationEGHDist_punit_eq_zero_or_eq_zero_of_add_eq`,
  `Papers.arxiv_2510_22707.boundedCloud_not_isGeodesicSegment_basepoint_interior`,
  `Papers.arxiv_2510_22707.boundedCloud_not_exists_isGeodesicSegment_basepoint_interior`.
-/

public section
noncomputable section

universe u v w

namespace Papers.arxiv_2510_22707

open Metric
open scoped ENNReal NNReal Topology

/-! ### Hausdorff Distance, Relations, Correspondences, and Infimum Formula -/

section HausdorffAndCorrespondences

/-- Real-valued Hausdorff distance as the infimum of positive open-thickening radii mutually
covering `A` and `B`, assuming finite extended Hausdorff distance. -/
theorem hausdorffDist_eq_sInf_thickening {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A} := by
  set S : Set ℝ := {r : ℝ | 0 < r ∧ A ⊆ Metric.thickening r B ∧ B ⊆ Metric.thickening r A}
  have hS_ne : S.Nonempty := by
    let r₁ : ℝ := Metric.hausdorffDist A B + 1
    have hr₁ : 0 < r₁ := add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg zero_lt_one
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal r₁ := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr (lt_add_one _)
    exact ⟨r₁, hr₁,
      fun _ ha ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_lt hlt),
      fun _ hb ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.hausdorffEDist_comm (s := A) (t := B) ▸
          Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_lt hlt)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm (le_csInf hS_ne fun r ⟨hr_pos, hAB, hBA⟩ ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · have hed : Metric.hausdorffEDist A B ≤ ENNReal.ofReal r := by
      rw [hausdorffEDist_eq_iInf_thickening]
      exact iInf₂_le_of_le r hr_pos (iInf_le _ ⟨hAB, hBA⟩)
    rw [Metric.hausdorffDist]
    simpa only [ENNReal.toReal_ofReal hr_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  · let r : ℝ := Metric.hausdorffDist A B + ε
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg hε
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_of_pos_right _ hε)
    have hrS : r ∈ S := ⟨hr_pos,
      fun _ ha ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_lt hlt),
      fun _ hb ↦ Metric.mem_thickening_iff_infEDist_lt.mpr
        ((Metric.hausdorffEDist_comm (s := A) (t := B) ▸
          Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_lt hlt)⟩
    exact csInf_le hS_bdd hrS

/-- The family $\mathcal{P}_0(X, Y)$ of all nonempty binary relations between `X` and `Y`. -/
def nonemptyRelations (X Y : Type*) : Set (Set (X × Y)) :=
  {σ | σ.Nonempty}

/-- Equational unfolding of `nonemptyRelations`. -/
theorem nonemptyRelations_def (X Y : Type*) :
    nonemptyRelations X Y = {σ | σ.Nonempty} := by
  rw [nonemptyRelations]

/-- Membership characterization for `nonemptyRelations`. -/
@[simp, grind =]
theorem mem_nonemptyRelations_iff {X Y : Type*} {σ : Set (X × Y)} :
    σ ∈ nonemptyRelations X Y ↔ σ.Nonempty :=
  Iff.rfl

/-- The family $\mathcal{R}(X, Y)$ of all metric correspondences between `X` and `Y`. -/
def correspondences (X Y : Type*) : Set (Set (X × Y)) :=
  {R | IsCorrespondence R}

/-- Equational unfolding of `correspondences`. -/
theorem correspondences_def (X Y : Type*) :
    correspondences X Y = {R | IsCorrespondence R} := by
  rw [correspondences]

/-- Membership characterization for `correspondences`. -/
@[simp, grind =]
theorem mem_correspondences_iff {X Y : Type*} {R : Set (X × Y)} :
    R ∈ correspondences X Y ↔ IsCorrespondence R :=
  Iff.rfl

/-- When `X` is nonempty, every correspondence between `X` and `Y` is a nonempty relation. -/
theorem correspondences_subset_nonemptyRelations (X Y : Type*) [Nonempty X] :
    correspondences X Y ⊆ nonemptyRelations X Y := by
  intro R hR
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hxy⟩ := (mem_correspondences_iff.mp hR).1 x
  exact mem_nonemptyRelations_iff.mpr ⟨(x, y), hxy⟩

/-- Extended correspondence formula for `Metric.realizationEGHDist`: twice the realization
Gromov–Hausdorff distance equals the infimum of `edistortion` over `correspondences X Y`. -/
theorem two_mul_realizationEGHDist_eq_iInf_correspondences (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    2 * realizationEGHDist X Y = ⨅ R ∈ correspondences X Y, edistortion R := by
  rw [two_mul_realizationEGHDist_eq_iInf_edistortion]
  simp only [mem_correspondences_iff]

/-- Whenever `realizationEGHDist X Y < ⊤`, the set of finite distortions of correspondences
between `X` and `Y` is nonempty. -/
theorem nonempty_distortion_correspondences_of_lt_top {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (hfin : realizationEGHDist X Y < ⊤) :
    {d : ℝ | ∃ R ∈ correspondences X Y, edistortion R ≠ ⊤ ∧ distortion R = d}.Nonempty := by
  have hmul : 2 * realizationEGHDist X Y < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin
  rw [two_mul_realizationEGHDist_eq_iInf_correspondences] at hmul
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp hmul
  obtain ⟨hRcorr, hRlt⟩ := iInf_lt_iff.mp hR
  refine ⟨distortion R, ?_⟩
  exact ⟨R, hRcorr, hRlt.ne, rfl⟩

/-- The set of real distortions of correspondences between `X` and `Y` is bounded below by `0`. -/
theorem bddBelow_distortion_correspondences (X : Type u) (Y : Type v) [MetricSpace X]
    [MetricSpace Y] :
    BddBelow {d : ℝ | ∃ R ∈ correspondences X Y, edistortion R ≠ ⊤ ∧ distortion R = d} :=
  ⟨0, by rintro _ ⟨R, -, -, rfl⟩; exact distortion_nonneg R⟩

/-- Real-valued correspondence infimum formula: when `realizationEGHDist X Y < ⊤`, twice its
real part equals the `sInf` of finite real distortions over `correspondences X Y`. -/
theorem two_mul_toReal_realizationEGHDist_eq_sInf_distortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (hfin : realizationEGHDist X Y < ⊤) :
    2 * (realizationEGHDist X Y).toReal =
      sInf {d : ℝ | ∃ R ∈ correspondences X Y, edistortion R ≠ ⊤ ∧ distortion R = d} := by
  set S : Set ℝ := {d : ℝ | ∃ R ∈ correspondences X Y, edistortion R ≠ ⊤ ∧ distortion R = d}
  have hS_ne : S.Nonempty := nonempty_distortion_correspondences_of_lt_top hfin
  have hS_bdd : BddBelow S := bddBelow_distortion_correspondences X Y
  have hmul_lt : 2 * realizationEGHDist X Y < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin
  have h_lhs : 2 * (realizationEGHDist X Y).toReal = (2 * realizationEGHDist X Y).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  refine le_antisymm (le_csInf hS_ne fun d ⟨R, hRcorr, hRfin, hd⟩ ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [h_lhs, ← hd, distortion_def]
    refine ENNReal.toReal_mono hRfin ?_
    rw [two_mul_realizationEGHDist_eq_iInf_correspondences]
    exact iInf₂_le R hRcorr
  · have hmul_eq : ENNReal.ofReal (2 * (realizationEGHDist X Y).toReal) =
        2 * realizationEGHDist X Y := by
      rw [h_lhs, ENNReal.ofReal_toReal hmul_lt.ne]
    have hlt : 2 * realizationEGHDist X Y <
        ENNReal.ofReal (2 * (realizationEGHDist X Y).toReal + ε) := by
      rw [← hmul_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hε)).mpr
        (lt_add_of_pos_right _ hε)
    rw [two_mul_realizationEGHDist_eq_iInf_correspondences] at hlt
    obtain ⟨R, hR⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hRcorr, hRlt⟩ := iInf_lt_iff.mp hR
    have hRfin : edistortion R ≠ ⊤ := (hRlt.trans ENNReal.ofReal_lt_top).ne
    have hRdis : distortion R ∈ S := ⟨R, hRcorr, hRfin, rfl⟩
    have hle : distortion R ≤ 2 * (realizationEGHDist X Y).toReal + ε := by
      have hreal := (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hRlt).le
      rwa [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
        hε.le), ← distortion_def] at hreal
    exact (csInf_le hS_bdd hRdis).trans hle

end HausdorffAndCorrespondences

/-! ### Generalized Pseudometric Theorem and Clouds -/

section RealizationPseudometric

/-- Self-distance vanishes for `Metric.realizationEGHDist`. -/
theorem realizationEGHDist_self (X : Type u) [MetricSpace X] :
    realizationEGHDist X X = 0 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_self]

/-- Symmetry of `Metric.realizationEGHDist`. -/
theorem realizationEGHDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y = realizationEGHDist Y X := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    correspondenceEGHDist_comm]

/-- Triangle inequality for `Metric.realizationEGHDist`. -/
theorem realizationEGHDist_triangle (X : Type u) (Y : Type v) (Z : Type w) [MetricSpace X]
    [MetricSpace Y] [MetricSpace Z] :
    realizationEGHDist X Z ≤ realizationEGHDist X Y + realizationEGHDist Y Z := by
  simp only [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_triangle X Y Z

/-- Isometric metric spaces have zero `Metric.realizationEGHDist`. -/
theorem realizationEGHDist_eq_zero_of_isometryEquiv {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] (e : X ≃ᵢ Y) : realizationEGHDist X Y = 0 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv e

/-- Left congruence of `Metric.realizationEGHDist` under zero Gromov–Hausdorff distance. -/
theorem realizationEGHDist_congr_of_zero_left {A : Type u} {A' : Type v} {B : Type w}
    [MetricSpace A] [MetricSpace A'] [MetricSpace B] (h : realizationEGHDist A A' = 0) :
    realizationEGHDist A B = realizationEGHDist A' B := by
  simp only [realizationEGHDist_eq_correspondenceEGHDist] at h ⊢
  exact correspondenceEGHDist_eq_of_zero_left h

/-- Right congruence of `Metric.realizationEGHDist` under zero Gromov–Hausdorff distance. -/
theorem realizationEGHDist_congr_of_zero_right {A : Type u} {B : Type v} {B' : Type w}
    [MetricSpace A] [MetricSpace B] [MetricSpace B'] (h : realizationEGHDist B B' = 0) :
    realizationEGHDist A B = realizationEGHDist A B' := by
  simp only [realizationEGHDist_eq_correspondenceEGHDist] at h ⊢
  exact correspondenceEGHDist_eq_of_zero_right h

/-- Non-isometric metric spaces `(0, 1)` and `[0, 1]` with `realizationEGHDist = 0`. -/
theorem exists_non_isometric_realizationEGHDist_eq_zero :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : MetricSpace Y) (_ : Nonempty Y),
      IsEmpty (X ≃ᵢ Y) ∧ realizationEGHDist X Y = 0 := by
  refine ⟨Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1, inferInstance, ⟨⟨1 / 2, by norm_num⟩⟩,
    inferInstance, ⟨⟨0, by norm_num⟩⟩, isEmpty_isometryEquiv_Ioo_Icc_zero_one, ?_⟩
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_Ioo_Icc_zero_one

/-- Pair of nonempty metric spaces `PUnit` and `ℝ` at infinite `realizationEGHDist`. -/
theorem exists_realizationEGHDist_eq_top :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : MetricSpace Y) (_ : Nonempty Y),
      realizationEGHDist X Y = ⊤ := by
  refine ⟨PUnit, ℝ, inferInstance, ⟨PUnit.unit⟩, inferInstance, ⟨0⟩, ?_⟩
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_punit_real

/-- A nonempty metric space lies at finite `realizationEGHDist` from `PUnit` if and only if it is
bounded. -/
theorem realizationEGHDist_punit_lt_top_iff_boundedSpace {X : Type u} [MetricSpace X] [Nonempty X] :
    realizationEGHDist X PUnit < ⊤ ↔ BoundedSpace X := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_punit_lt_top_iff

/-- For a nonempty bounded metric space `X`, the real distance `(realizationEGHDist X PUnit).toReal`
equals half its diameter. -/
theorem toReal_realizationEGHDist_punit {X : Type u} [MetricSpace X] [Nonempty X]
    [BoundedSpace X] :
    (realizationEGHDist X PUnit).toReal = Metric.diam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_punit_eq,
    ENNReal.toReal_ofReal (div_nonneg Metric.diam_nonneg zero_le_two)]

end RealizationPseudometric

/-! ### Geometry of the Bounded Cloud -/

section BoundedCloud

section BoundedSpaces

variable (X : Type u) (Y : Type v) [MetricSpace X] [Nonempty X] [BoundedSpace X]
  [MetricSpace Y] [Nonempty Y] [BoundedSpace Y]

/-- Two nonempty bounded metric spaces lie at finite `realizationEGHDist` from each other. -/
theorem realizationEGHDist_lt_top_of_boundedSpace : realizationEGHDist X Y < ⊤ := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  refine (correspondenceEGHDist_le_max_punit.{u, v, 0, 0} (X := X) (Y := Y)).trans_lt ?_
  rw [max_correspondenceEGHDist_punit_eq.{u, v, 0, 0}]
  exact ENNReal.ofReal_lt_top

/-- Diameter difference lower bound on `(realizationEGHDist X Y).toReal` for nonempty bounded
metric spaces. -/
theorem half_abs_diam_sub_le_toReal_realizationEGHDist :
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2 ≤
      (realizationEGHDist X Y).toReal := by
  have hfin : realizationEGHDist X Y ≠ ⊤ := (realizationEGHDist_lt_top_of_boundedSpace X Y).ne
  have hle := ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist (X := X) (Y := Y)
  rw [← realizationEGHDist_eq_correspondenceEGHDist] at hle
  simpa only [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) zero_le_two)] using
    ENNReal.toReal_mono hfin hle

/-- Ultrametric upper bound relative to `PUnit` on `(realizationEGHDist X Y).toReal` for nonempty
bounded metric spaces. -/
theorem toReal_realizationEGHDist_le_max_punit :
    (realizationEGHDist X Y).toReal ≤
      max (realizationEGHDist X PUnit).toReal (realizationEGHDist Y PUnit).toReal := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    realizationEGHDist_eq_correspondenceEGHDist]
  have hX : correspondenceEGHDist X PUnit ≠ ⊤ := by
    rw [correspondenceEGHDist_punit_eq]; exact ENNReal.ofReal_ne_top
  have hY : correspondenceEGHDist Y PUnit ≠ ⊤ := by
    rw [correspondenceEGHDist_punit_eq]; exact ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (max_lt_iff.mpr ⟨hX.lt_top, hY.lt_top⟩).ne
    correspondenceEGHDist_le_max_punit).trans_eq ?_
  rcases le_total (correspondenceEGHDist X PUnit) (correspondenceEGHDist Y PUnit) with h | h
  · rw [max_eq_right h, max_eq_right (ENNReal.toReal_mono hY h)]
  · rw [max_eq_left h, max_eq_left (ENNReal.toReal_mono hX h)]

/-- Explicit formula for the maximum distance to `PUnit` in terms of diameters. -/
theorem max_toReal_realizationEGHDist_punit_eq_half_max_diam :
    max (realizationEGHDist X PUnit).toReal (realizationEGHDist Y PUnit).toReal =
      max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) / 2 := by
  rw [toReal_realizationEGHDist_punit, toReal_realizationEGHDist_punit,
    ← Monotone.map_max fun _ _ h ↦ div_le_div_of_nonneg_right h zero_le_two]

end BoundedSpaces

/-- Epsilon-delta metric continuity of `Metric.BoundedGHCloud.homothety`. -/
theorem forall_eps_exists_delta_homothety :
    ∀ p : BoundedGHCloud.{u} × ℝ≥0, ∀ ε > 0, ∃ δ > 0,
      BoundedGHCloud.homothety '' Metric.ball p δ ⊆
        Metric.ball (BoundedGHCloud.homothety p) ε := by
  intro p ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuous_iff.mp BoundedGHCloud.continuous_homothety p ε hε
  exact ⟨δ, hδ, Set.image_subset_iff.mpr fun q hq ↦
    Metric.mem_ball.mpr (hmap q (Metric.mem_ball.mp hq))⟩

/-- Distance from `BoundedGHCloud.homothety (A, a)` to `GHCloud.basepoint` equals
`a * dist A GHCloud.basepoint`. -/
theorem dist_boundedCloud_homothety_basepoint (A : BoundedGHCloud.{u}) (a : ℝ≥0) :
    dist (BoundedGHCloud.homothety (A, a)) GHCloud.basepoint =
      (a : ℝ) * dist A GHCloud.basepoint := by
  nth_rw 1 [← BoundedGHCloud.homothety_zero A]
  rw [BoundedGHCloud.dist_homothety_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg a.coe_nonneg]

/-- Nullhomotopy witnessing the contraction of `BoundedGHCloud.{u}` onto `GHCloud.basepoint`
generated by `BoundedGHCloud.homothety` as the scale tends to `0`. -/
theorem boundedCloud_homothety_nullhomotopic :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id BoundedGHCloud.{u})
      (ContinuousMap.const BoundedGHCloud.{u} GHCloud.basepoint)) := by
  refine ⟨{
    toFun := fun p ↦ BoundedGHCloud.homothety
      (p.2, (⟨1 - (p.1 : ℝ), sub_nonneg.mpr p.1.2.2⟩ : ℝ≥0))
    continuous_toFun := BoundedGHCloud.continuous_homothety.comp <| continuous_snd.prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
    map_zero_left := fun A ↦ by
      have h1 : (⟨1 - ((0 : unitInterval) : ℝ), sub_nonneg.mpr (0 : unitInterval).2.2⟩ : ℝ≥0) =
          (1 : ℝ≥0) := by ext; simp
      change BoundedGHCloud.homothety (A, _) = A
      rw [h1, BoundedGHCloud.homothety_one]
    map_one_left := fun A ↦ by
      have h0 : (⟨1 - ((1 : unitInterval) : ℝ), sub_nonneg.mpr (1 : unitInterval).2.2⟩ : ℝ≥0) =
          (0 : ℝ≥0) := by ext; simp
      change BoundedGHCloud.homothety (A, _) = GHCloud.basepoint
      rw [h0, BoundedGHCloud.homothety_zero] }⟩

/-- Uniform contraction of bounded subsets of `BoundedGHCloud.{u}` toward `GHCloud.basepoint`
under `BoundedGHCloud.homothety` as the scale tends to `0`. -/
theorem boundedCloud_homothety_contraction_ball (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A ∈ Metric.closedBall (GHCloud.basepoint : BoundedGHCloud.{u}) R,
      ∀ a : ℝ≥0, (a : ℝ) < δ →
        BoundedGHCloud.homothety (A, a) ∈ Metric.ball GHCloud.basepoint ε := by
  refine ⟨ε / (max R 0 + 1), div_pos hε (by positivity [le_max_right R 0]), fun A hA a ha ↦ ?_⟩
  rw [Metric.mem_closedBall] at hA
  rw [Metric.mem_ball, dist_boundedCloud_homothety_basepoint]
  have hle : dist A (GHCloud.basepoint : BoundedGHCloud.{u}) ≤ max R 0 := hA.trans (le_max_left R 0)
  have hpos : 0 < max R 0 + 1 := by positivity [le_max_right R 0]
  calc
    (a : ℝ) * dist A (GHCloud.basepoint : BoundedGHCloud.{u}) ≤ (a : ℝ) * max R 0 :=
      mul_le_mul_of_nonneg_left hle a.coe_nonneg
    _ ≤ (a : ℝ) * (max R 0 + 1) := mul_le_mul_of_nonneg_left (by linarith) a.coe_nonneg
    _ < (ε / (max R 0 + 1)) * (max R 0 + 1) := mul_lt_mul_of_pos_right ha hpos
    _ = ε := div_mul_cancel₀ ε hpos.ne'

/-- Geodesic ray distance law along `BoundedGHCloud.homothety`:
`dist (homothety (A, a)) (homothety (A, b)) = |a - b| * dist A GHCloud.basepoint`. -/
theorem boundedCloud_homothety_ray_dist (A : BoundedGHCloud.{u}) (a b : ℝ≥0) :
    dist (BoundedGHCloud.homothety (A, a)) (BoundedGHCloud.homothety (A, b)) =
      |(a : ℝ) - (b : ℝ)| * dist A GHCloud.basepoint :=
  BoundedGHCloud.dist_homothety_eq A a b

/-- On `[0, 1]`, the rescaled homothety ray `s ↦ BoundedGHCloud.homothety (A, (s * T).toNNReal)`
is a `TauCeti.IsGeodesicSegment` from `GHCloud.basepoint` to `BoundedGHCloud.homothety (A, T)`. -/
theorem isGeodesicSegment_boundedCloud_homothety_ray (A : BoundedGHCloud.{u}) (T : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ BoundedGHCloud.homothety (A, Real.toNNReal (s * (T : ℝ))))
      GHCloud.basepoint (BoundedGHCloud.homothety (A, T)) := by
  simpa using BoundedGHCloud.isGeodesicSegment_homothety_of_scales A 0 T

/-- On `[0, 1]`, `s ↦ BoundedGHCloud.homothety (A, ((1 - s) * a + s * b).toNNReal)` is a
`TauCeti.IsGeodesicSegment` joining `BoundedGHCloud.homothety (A, a)` to
`BoundedGHCloud.homothety (A, b)`. -/
theorem isGeodesicSegment_boundedCloud_homothety_between (A : BoundedGHCloud.{u}) (a b : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ BoundedGHCloud.homothety (A, Real.toNNReal ((1 - s) * (a : ℝ) + s * (b : ℝ))))
      (BoundedGHCloud.homothety (A, a)) (BoundedGHCloud.homothety (A, b)) :=
  BoundedGHCloud.isGeodesicSegment_homothety_of_scales A a b

/-- Space-level ultrametric interior obstruction in the bounded cloud: if nonempty bounded metric
spaces `X` and `Y` satisfy $d_{\mathrm{GH}}(X, Y) = d_{\mathrm{GH}}(X, \Delta_1) +
d_{\mathrm{GH}}(\Delta_1, Y)$, then at least one of $d_{\mathrm{GH}}(X, \Delta_1)$ or
$d_{\mathrm{GH}}(Y, \Delta_1)$ vanishes, so $\Delta_1$ (`PUnit`) cannot lie strictly between `X`
and `Y` (paired with `boundedCloud_not_isGeodesicSegment_basepoint_interior`). -/
theorem realizationEGHDist_punit_eq_zero_or_eq_zero_of_add_eq (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X] [MetricSpace Y] [Nonempty Y] [BoundedSpace Y]
    (hadd : (realizationEGHDist X Y).toReal =
      (realizationEGHDist X PUnit).toReal + (realizationEGHDist PUnit Y).toReal) :
    realizationEGHDist X PUnit = 0 ∨ realizationEGHDist Y PUnit = 0 := by
  rw [realizationEGHDist_comm PUnit Y, toReal_realizationEGHDist_punit,
    toReal_realizationEGHDist_punit] at hadd
  have hle : (realizationEGHDist X Y).toReal ≤
      max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) / 2 := by
    have h1 := toReal_realizationEGHDist_le_max_punit.{u, v, 0, 0} X Y
    rwa [max_toReal_realizationEGHDist_punit_eq_half_max_diam.{u, v, 0, 0} X Y] at h1
  have hdX : 0 ≤ Metric.diam (Set.univ : Set X) := Metric.diam_nonneg
  have hdY : 0 ≤ Metric.diam (Set.univ : Set Y) := Metric.diam_nonneg
  rcases le_total (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) with h | h
  · rw [max_eq_right h] at hle
    have h0 : Metric.diam (Set.univ : Set X) = 0 := by linarith
    left
    simp [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_punit_eq, h0]
  · rw [max_eq_left h] at hle
    have h0 : Metric.diam (Set.univ : Set Y) = 0 := by linarith
    right
    simp [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_punit_eq, h0]

/-- As the homothety scale tends to `0`, `BoundedGHCloud.homothety (A, a)` tends to
`GHCloud.basepoint`. -/
theorem boundedCloud_tendsto_homothety_zero (A : BoundedGHCloud.{u}) :
    Filter.Tendsto (fun a : ℝ≥0 ↦ BoundedGHCloud.homothety (A, a)) (𝓝 0)
      (𝓝 GHCloud.basepoint) :=
  BoundedGHCloud.tendsto_homothety_zero A

/-- The bounded Gromov–Hausdorff cloud `BoundedGHCloud.{u}` is contractible. -/
theorem boundedCloud_contractible : ContractibleSpace BoundedGHCloud.{u} :=
  BoundedGHCloud.instContractibleSpace

/-- No nondegenerate geodesic segment in `BoundedGHCloud.{u}` passes through `GHCloud.basepoint`
at an interior parameter `τ ∈ (0, 1)`. -/
theorem boundedCloud_not_isGeodesicSegment_basepoint_interior {x y : BoundedGHCloud.{u}}
    (hxy : x ≠ y) {γ : ℝ → BoundedGHCloud.{u}} (hγ : TauCeti.IsGeodesicSegment γ x y) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : γ τ ≠ GHCloud.basepoint :=
  BoundedGHCloud.not_isGeodesicSegment_basepoint_interior hxy hγ hτ

/-- There is no nondegenerate geodesic segment in `BoundedGHCloud.{u}` having `GHCloud.basepoint`
as an interior point. -/
theorem boundedCloud_not_exists_isGeodesicSegment_basepoint_interior :
    ¬ ∃ (x y : BoundedGHCloud.{u}) (γ : ℝ → BoundedGHCloud.{u}) (τ : ℝ),
      x ≠ y ∧ TauCeti.IsGeodesicSegment γ x y ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ τ = GHCloud.basepoint :=
  BoundedGHCloud.not_exists_isGeodesicSegment_basepoint_interior

end BoundedCloud

end Papers.arxiv_2510_22707
