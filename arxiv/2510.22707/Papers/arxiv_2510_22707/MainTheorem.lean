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

public import Papers.arxiv_2510_22707.SegmentGraph

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geodesic Through the Real Line as an Interior Point in the Gromov–Hausdorff Class

This module formalizes the cross-branch distance formula and main theorem from Section 3
(`Main theorem`) of Ivan N. Mikhailov's preprint *Geodesic in the Gromov–Hausdorff class for which
the real line is an interior point* (`arXiv:2510.22707v1`), under standard Lean axioms.

Given any bounded path-connected metric space $X$ of diameter $1$ and $0 < \delta < 1 / 2$, we
prove $d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R}_d) = d / 2 + 1 / 2 - t$ for
$t \in [1 / 2 - \delta, 1 / 2]$ and $d \in [0, \delta]$, glue the branches $\mathbb{Z}_t$ and
$\mathbb{R}_d$ at $\mathbb{R}$, and prove that the resulting curve is a geodesic segment in the
Gromov–Hausdorff cloud of $\mathbb{R}$ having $[\mathbb{R}]$ as an interior point.

## Main declarations

- `Papers.arxiv_2510_22707.realizationEGHDist_intIntervalUnion_realProdSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_intIntervalUnion_realProdSpace`:
  cross-branch distance formula $d_{\mathrm{GH}}(\mathbb{Z}_t, \mathbb{R}_d) = d / 2 + 1 / 2 - t$.
- `Papers.arxiv_2510_22707.gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_def`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_of_nonpos`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_of_pos`,
  `Papers.arxiv_2510_22707.dist_gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.isometry_gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_zero_eq_basepoint`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_left_end`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_right_end`,
  `Papers.arxiv_2510_22707.zero_mem_interior_gluedDomain`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_reparam_gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.reparam_gluedGeodesicThroughReal_two_thirds_eq_basepoint`:
  universe-polymorphic glued geodesic curve into `GHCloud (ULift ℝ)` and its affine
  `TauCeti.IsGeodesicSegment` reparametrization with $[\mathrm{ULift}\,\mathbb{R}]$ at time $2 / 3$.
- `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0_def`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0_of_nonpos`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0_of_pos`,
  `Papers.arxiv_2510_22707.dist_gluedGeodesicThroughReal0`,
  `Papers.arxiv_2510_22707.isometry_gluedGeodesicThroughReal0`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0_zero_eq_basepoint`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_reparam_gluedGeodesicThroughReal0`,
  `Papers.arxiv_2510_22707.exists_geodesic_through_real_interior`: universe-0 glued geodesic in
  `GHCloud ℝ` and unconditional instantiation on $X = [0, 1]$ with $\delta = 1 / 4$.

## Source correspondence

Correspondence with `GeodesicR_ArXiv.tex` (Section 3,
`arXiv:2510.22707v1`, lines 269–379):

- Lemma 3 (`\label{lemma: innerRmainlemma}`, lines 292–378):
  `Papers.arxiv_2510_22707.realizationEGHDist_intIntervalUnion_realProdSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_intIntervalUnion_realProdSpace`.
- Main theorem (lines 269–271): `Papers.arxiv_2510_22707.gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.isometry_gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal_zero_eq_basepoint`,
  `Papers.arxiv_2510_22707.zero_mem_interior_gluedDomain`,
  `Papers.arxiv_2510_22707.isGeodesicSegment_reparam_gluedGeodesicThroughReal`,
  `Papers.arxiv_2510_22707.gluedGeodesicThroughReal0`,
  `Papers.arxiv_2510_22707.exists_geodesic_through_real_interior`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_22707

open Metric
open scoped ENNReal NNReal Topology

universe u v

/-! ### Cross-Branch Distance Formula ($\mathbb{Z}_t$ vs. $\mathbb{R}_d$) -/

section CrossBranchLemma

private lemma reflect_negFst_correspondence {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R) :
    let e := ProdL1.negFstIsometryEquiv (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))
    let R' : Set (intIntervalUnion t × realProdSpace X d) := {q | (q.1, e.symm q.2) ∈ R}
    IsCorrespondence R' ∧ edistortion R' = edistortion R ∧
      ∀ k : ℤ, ∀ p : realProdSpace X d,
        p ∈ segmentRelImage t d R' k ↔ e.symm p ∈ segmentRelImage t d R k := by
  intro e R'
  refine ⟨⟨fun u ↦ let ⟨y, hy⟩ := hR.1 u
      ⟨e y, by change (u, e.symm (e y)) ∈ R; rwa [e.symm_apply_apply]⟩,
    fun y ↦ hR.2 (e.symm y)⟩, le_antisymm ?_ ?_,
    fun _ _ ↦ by simp only [mem_segmentRelImage_iff]; rfl⟩
  · rw [edistortion_le_iff]; rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂
    change (u₁, e.symm y₁) ∈ R at h₁; change (u₂, e.symm y₂) ∈ R at h₂
    rw [← e.symm.dist_eq y₁ y₂]; exact edist_dist_le_edistortion h₁ h₂
  · rw [edistortion_le_iff]; rintro ⟨u₁, y₁⟩ h₁ ⟨u₂, y₂⟩ h₂
    have h₁' : (u₁, e y₁) ∈ R' := by change (u₁, e.symm (e y₁)) ∈ R; rwa [e.symm_apply_apply]
    have h₂' : (u₂, e y₂) ∈ R' := by change (u₂, e.symm (e y₂)) ∈ R; rwa [e.symm_apply_apply]
    rw [← e.dist_eq y₁ y₂]; exact edist_dist_le_edistortion h₁' h₂'

private def fiberSlice {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    (R : Set (intIntervalUnion t × realProdSpace X d)) (k : ℤ)
    (y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) : Set ℝ :=
  {s : ℝ | (⟨s, y⟩ : realProdSpace X d) ∈ segmentRelImage t d R k}

private lemma nonempty_fiberSlice_of_inter {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} {k : ℤ}
    {y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)}
    (h : (segmentRelImage t d R k ∩ {p : realProdSpace X d | p.snd = y}).Nonempty) :
    ∃ s : ℝ, s ∈ fiberSlice R k y := by
  obtain ⟨p, hp, hpy⟩ := h; change p.snd = y at hpy
  have heq : (⟨p.fst, y⟩ : realProdSpace X d) = p := ProdL1.ext rfl hpy.symm
  exact ⟨p.fst, by change (⟨p.fst, y⟩ : realProdSpace X d) ∈ segmentRelImage t d R k; rwa [heq]⟩

private lemma bddBelow_and_bddAbove_fiberSlice {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hfin : edistortion R ≠ ⊤)
    (k : ℤ) (y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) :
    BddBelow (fiberSlice R k y) ∧ BddAbove (fiberSlice R k y) := by
  rcases (fiberSlice R k y).eq_empty_or_nonempty with h_empty | ⟨s₀, hs₀⟩
  · rw [h_empty]; exact ⟨bddBelow_empty, bddAbove_empty⟩
  · refine ⟨⟨s₀ - (2 * t + distortion R), fun s hs ↦ ?_⟩,
        ⟨s₀ + (2 * t + distortion R), fun s hs ↦ ?_⟩⟩
    · have hle := dist_le_two_mul_add_distortion_of_mem_segmentRelImage hfin hs hs₀
      rw [ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq, abs_le] at hle; linarith
    · have hle := dist_le_two_mul_add_distortion_of_mem_segmentRelImage hfin hs hs₀
      rw [ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq, abs_le] at hle; linarith

private lemma fiberSlice_span_sum_le {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ t d : ℝ}
    (hδ1 : δ < 1 / 2) (ht : t ∈ Set.Icc (1 / 2 - δ) (1 / 2)) (hd : d ∈ Set.Icc 0 δ)
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) (hdis : distortion R < d + 1 - 2 * t)
    {ε ε' : ℝ} (hε_eq : distortion R ≤ d + 1 - 2 * t - 2 * ε)
    {x x' : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)}
    (hxx' : d - ε' < dist x x') (k : ℤ) :
    (sSup (fiberSlice R k x) - sInf (fiberSlice R k x)) +
      (sSup (fiberSlice R k x') - sInf (fiberSlice R k x')) ≤ 2 * (1 - 2 * ε + ε') := by
  obtain ⟨sx, hsx⟩ := nonempty_fiberSlice_of_inter
    (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis k x)
  obtain ⟨sx', hsx'⟩ := nonempty_fiberSlice_of_inter
    (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis k x')
  have hdiff : ∀ s₁ ∈ fiberSlice R k x, ∀ s₂ ∈ fiberSlice R k x',
      |s₁ - s₂| ≤ 1 - 2 * ε + ε' := fun s₁ hs₁ s₂ hs₂ ↦ by
    have hle := dist_le_two_mul_add_distortion_of_mem_segmentRelImage hfin hs₁ hs₂
    rw [ProdL1.dist_eq, Real.dist_eq] at hle
    exact (by linarith : |s₁ - s₂| < 1 - 2 * ε + ε').le
  have h1 : sSup (fiberSlice R k x) - sInf (fiberSlice R k x') ≤ 1 - 2 * ε + ε' := by
    have hle1 : ∀ s₂ ∈ fiberSlice R k x', sSup (fiberSlice R k x) - (1 - 2 * ε + ε') ≤ s₂ :=
      fun s₂ hs₂ ↦ by
        have hsup : sSup (fiberSlice R k x) ≤ s₂ + (1 - 2 * ε + ε') :=
          csSup_le ⟨sx, hsx⟩ fun s₁ hs₁ ↦ by linarith [(abs_le.mp (hdiff s₁ hs₁ s₂ hs₂)).2]
        linarith
    linarith [le_csInf ⟨sx', hsx'⟩ hle1]
  have h2 : sSup (fiberSlice R k x') - sInf (fiberSlice R k x) ≤ 1 - 2 * ε + ε' := by
    have hle2 : ∀ s₁ ∈ fiberSlice R k x, sSup (fiberSlice R k x') - (1 - 2 * ε + ε') ≤ s₁ :=
      fun s₁ hs₁ ↦ by
        have hsup : sSup (fiberSlice R k x') ≤ s₁ + (1 - 2 * ε + ε') :=
          csSup_le ⟨sx', hsx'⟩ fun s₂ hs₂ ↦ by linarith [(abs_le.mp (hdiff s₁ hs₁ s₂ hs₂)).1]
        linarith
    linarith [le_csInf ⟨sx, hsx⟩ hle2]
  linarith

private lemma abs_fst_sub_gt_of_mem_one_n {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ t d : ℝ} (hδ1 : δ < 1 / 2)
    (hd : d ∈ Set.Icc 0 δ) {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hfin : edistortion R ≠ ⊤) (hdis : distortion R < d + 1 - 2 * t)
    {n : ℤ} (hn : 5 ≤ n) {p₁ pₙ : realProdSpace X d}
    (hp₁ : p₁ ∈ segmentRelImage t d R 1) (hpₙ : pₙ ∈ segmentRelImage t d R n) :
    (n : ℝ) - 3 < |pₙ.fst - p₁.fst| := by
  obtain ⟨u₁, hu₁, hu₁R⟩ := mem_segmentRelImage_iff.mp hp₁
  obtain ⟨uₙ, huₙ, huₙR⟩ := mem_segmentRelImage_iff.mp hpₙ
  have hdu : (n : ℝ) - 1 - 2 * t ≤ dist u₁ uₙ := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    have hsub := dist_sub_ge_of_mem_segmentInIntUnion hu₁ huₙ
    rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1n)] at hsub; linarith
  have hdp : dist u₁ uₙ - distortion R ≤ dist p₁ pₙ := by
    linarith [(abs_le.mp (abs_dist_sub_le_distortion hfin hu₁R huₙR)).2]
  have hsnd := dist_separationQuotient_le hdiam hd.1 p₁.snd pₙ.snd
  rw [ProdL1.dist_eq, Real.dist_eq, abs_sub_comm p₁.fst pₙ.fst] at hdp; linarith [hd.2]

private lemma walk_avoids_of_segment_fst {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤)
    (hstep : ∀ u v : ℤ, (intSegmentGraph t d R).Adj u v → |u - v| ≤ 1)
    {y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)}
    {a b bad : ℤ} (hab : a ≤ bad) (hbad : bad ≤ b) (hne_a : a ≠ bad) (hne_b : b ≠ bad)
    {sa sb : ℝ} (hsa : sa ∈ fiberSlice R a y) (hsb : sb ∈ fiberSlice R b y)
    (h_avoid : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (⟨(1 - u) * sa + u * sb, y⟩ : realProdSpace X d) ∉ segmentRelImage t d R bad) : False := by
  let w : ℝ → realProdSpace X d := fun u ↦ ⟨(1 - u) * sa + u * sb, y⟩
  have hw_cont : Continuous w := continuous_prodL1_mk (by fun_prop) continuous_const
  obtain ⟨S, hS⟩ := exists_finset_cover_of_isBounded hR hfin (isCompact_Icc.image hw_cont).isBounded
  let S' : Finset ℤ := (insert a (insert b S)).erase bad
  obtain ⟨walk, hwalk⟩ := exists_walk_of_continuousOn_subset S' hw_cont.continuousOn
    (fun u hu ↦ let ⟨j, hjS, hwj⟩ := hS (w u) ⟨u, hu, rfl⟩
      ⟨j, Finset.mem_erase.mpr ⟨fun hjb ↦ h_avoid u hu (hjb ▸ hwj),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjS)⟩, hwj⟩)
    (Finset.mem_erase.mpr ⟨hne_a, Finset.mem_insert_self _ _⟩)
    (Finset.mem_erase.mpr ⟨hne_b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    (by rwa [show w 0 = ⟨sa, y⟩ from ProdL1.ext (by simp [w]) rfl])
    (by rwa [show w 1 = ⟨sb, y⟩ from ProdL1.ext (by simp [w]) rfl])
  exact (Finset.mem_erase.mp (hwalk bad
    (mem_support_of_walk_of_adj_abs_sub_le_one hstep walk hab hbad))).1 rfl

private lemma intIntervalUnion_realProdSpace_contradiction_oriented {X : Type u} [MetricSpace X]
    [BoundedSpace X] [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1)
    {δ t d : ℝ} (hδ1 : δ < 1 / 2) (ht : t ∈ Set.Icc (1 / 2 - δ) (1 / 2)) (hd : d ∈ Set.Icc 0 δ)
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) (hdis : distortion R < d + 1 - 2 * t)
    {ε ε' : ℝ} (hε_eq : distortion R ≤ d + 1 - 2 * t - 2 * ε)
    {x x' : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)} (hxx' : d - ε' < dist x x')
    {n : ℤ} (hn5 : 5 ≤ n)
    (h_ord : ∀ p₁ ∈ segmentRelImage t d R 1, ∀ pₙ ∈ segmentRelImage t d R n, p₁.fst < pₙ.fst)
    (hn_big : 2 * distortion R + 4 * t - 2 < (4 * ε - 2 * ε') * ((n : ℝ) - 2)) : False := by
  have ht0 : 0 ≤ t := by linarith [ht.1, hδ1]
  have hd1 : d < 1 := by linarith [hd.2, hδ1]
  have hstep : ∀ u v : ℤ, (intSegmentGraph t d R).Adj u v → |u - v| ≤ 1 := fun u v huv ↦ by
    rw [adj_intSegmentGraph_iff ht0 hd1 hR hfin hdis] at huv; exact huv.le
  have h_gap_lb : ∀ y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X),
      (n : ℝ) - 1 - 2 * t - distortion R ≤ sInf (fiberSlice R n y) - sSup (fiberSlice R 1 y) := by
    intro y
    obtain ⟨s₁₀, hs₁₀⟩ := nonempty_fiberSlice_of_inter
      (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis 1 y)
    obtain ⟨sₙ₀, hsₙ₀⟩ := nonempty_fiberSlice_of_inter
      (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis n y)
    have hpair : ∀ s₁ ∈ fiberSlice R 1 y, ∀ sₙ ∈ fiberSlice R n y,
        (n : ℝ) - 1 - 2 * t - distortion R ≤ sₙ - s₁ := fun s₁ hs₁ sₙ hsₙ ↦ by
      obtain ⟨u₁, hu₁, hu₁R⟩ := mem_segmentRelImage_iff.mp hs₁
      obtain ⟨uₙ, huₙ, huₙR⟩ := mem_segmentRelImage_iff.mp hsₙ
      have hdu : (n : ℝ) - 1 - 2 * t ≤ dist u₁ uₙ := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
        have hsub := dist_sub_ge_of_mem_segmentInIntUnion hu₁ huₙ
        rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1n)] at hsub; linarith
      have hdp : dist u₁ uₙ - distortion R ≤ dist (⟨s₁, y⟩ : realProdSpace X d) ⟨sₙ, y⟩ := by
        linarith [(abs_le.mp (abs_dist_sub_le_distortion hfin hu₁R huₙR)).2]
      rw [ProdL1.dist_eq, dist_self, add_zero, Real.dist_eq, abs_sub_comm,
        abs_of_pos (sub_pos.mpr (h_ord ⟨s₁, y⟩ hs₁ ⟨sₙ, y⟩ hsₙ))] at hdp
      linarith
    have hsup : ∀ sₙ ∈ fiberSlice R n y,
        sSup (fiberSlice R 1 y) + ((n : ℝ) - 1 - 2 * t - distortion R) ≤ sₙ := fun sₙ hsₙ ↦ by
      have hle : sSup (fiberSlice R 1 y) ≤ sₙ - ((n : ℝ) - 1 - 2 * t - distortion R) :=
        csSup_le ⟨s₁₀, hs₁₀⟩ fun s₁ hs₁ ↦ by linarith [hpair s₁ hs₁ sₙ hsₙ]
      linarith
    linarith [le_csInf ⟨sₙ₀, hsₙ₀⟩ hsup]
  have h_gap_ub : ∀ y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X),
      sInf (fiberSlice R n y) - sSup (fiberSlice R 1 y) ≤
        ∑ k ∈ Finset.Icc (2 : ℤ) (n - 1),
          (sSup (fiberSlice R k y) - sInf (fiberSlice R k y)) := by
    intro y
    set p : ℝ := sSup (fiberSlice R 1 y)
    set q : ℝ := sInf (fiberSlice R n y)
    have hcov : Set.Ioo p q ⊆ ⋃ k ∈ Finset.Icc (2 : ℤ) (n - 1),
        Set.Icc (sInf (fiberSlice R k y)) (sSup (fiberSlice R k y)) := by
      intro s hs
      have hs_univ : (⟨s, y⟩ : realProdSpace X d) ∈ ⋃ l : ℤ, segmentRelImage t d R l := by
        rw [iUnion_segmentRelImage hR]; trivial
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hs_univ
      have hbl := bddBelow_and_bddAbove_fiberSlice hfin l y
      have hl_ne_one : l ≠ 1 := fun h1 ↦
        hs.1.not_ge (le_csSup (bddBelow_and_bddAbove_fiberSlice hfin 1 y).2 (h1 ▸ hl))
      have hl_ne_n : l ≠ n := fun hn ↦
        hs.2.not_ge (csInf_le (bddBelow_and_bddAbove_fiberSlice hfin n y).1 (hn ▸ hl))
      have hl_ge_two : 2 ≤ l := by
        by_contra hlt
        obtain ⟨sn, hsn⟩ := nonempty_fiberSlice_of_inter
          (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis n y)
        have hs_lt_sn : s < sn :=
          hs.2.trans_le (csInf_le (bddBelow_and_bddAbove_fiberSlice hfin n y).1 hsn)
        exact walk_avoids_of_segment_fst hR hfin hstep (by omega) (by omega) hl_ne_one (by omega)
          hl hsn fun u hu hmem ↦ by
            have hle_p := le_csSup (bddBelow_and_bddAbove_fiberSlice hfin 1 y).2 hmem
            have hs_le : s ≤ (1 - u) * s + u * sn := by nlinarith [hu.1]
            linarith [hs.1]
      have hl_le_n_sub : l ≤ n - 1 := by
        by_contra hgt
        obtain ⟨s1, hs1⟩ := nonempty_fiberSlice_of_inter
          (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis 1 y)
        have hs1_lt_s : s1 < s :=
          (le_csSup (bddBelow_and_bddAbove_fiberSlice hfin 1 y).2 hs1).trans_lt hs.1
        exact walk_avoids_of_segment_fst hR hfin hstep (by omega) (by omega) (by omega) hl_ne_n
          hs1 hl fun u hu hmem ↦ by
            have hq_le := csInf_le (bddBelow_and_bddAbove_fiberSlice hfin n y).1 hmem
            have hle_s : (1 - u) * s1 + u * s ≤ s := by nlinarith [hu.2]
            linarith [hs.2]
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hl_ge_two, hl_le_n_sub⟩)
        ⟨csInf_le hbl.1 hl, le_csSup hbl.2 hl⟩
    have hvol := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hcov).trans
      (MeasureTheory.measure_biUnion_finset_le (Finset.Icc (2 : ℤ) (n - 1))
        fun k ↦ Set.Icc (sInf (fiberSlice R k y)) (sSup (fiberSlice R k y)))
    have hnonneg : ∀ k ∈ Finset.Icc (2 : ℤ) (n - 1),
        0 ≤ sSup (fiberSlice R k y) - sInf (fiberSlice R k y) := fun k _ ↦ by
      obtain ⟨sk, hsk⟩ := nonempty_fiberSlice_of_inter
        (nonempty_segmentRelImage_inter_fiber hdiam hδ1 ht hd hR hfin hdis k y)
      have hbk := bddBelow_and_bddAbove_fiberSlice hfin k y
      exact sub_nonneg.mpr ((csInf_le hbk.1 hsk).trans (le_csSup hbk.2 hsk))
    rw [Real.volume_Ioo] at hvol
    simp only [Real.volume_Icc] at hvol
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnonneg)).mp hvol
  have hineq1 : 2 * (n : ℝ) - 2 * distortion R - 4 * t - 2 ≤
      (sInf (fiberSlice R n x) - sSup (fiberSlice R 1 x)) +
        (sInf (fiberSlice R n x') - sSup (fiberSlice R 1 x')) := by
    linarith [h_gap_lb x, h_gap_lb x']
  have hineq2 : (sInf (fiberSlice R n x) - sSup (fiberSlice R 1 x)) +
        (sInf (fiberSlice R n x') - sSup (fiberSlice R 1 x')) ≤
      ((Finset.Icc (2 : ℤ) (n - 1)).card : ℝ) * (2 * (1 - 2 * ε + ε')) := by
    calc
      (sInf (fiberSlice R n x) - sSup (fiberSlice R 1 x)) +
          (sInf (fiberSlice R n x') - sSup (fiberSlice R 1 x'))
        ≤ ∑ k ∈ Finset.Icc (2 : ℤ) (n - 1),
            ((sSup (fiberSlice R k x) - sInf (fiberSlice R k x)) +
              (sSup (fiberSlice R k x') - sInf (fiberSlice R k x'))) := by
          rw [Finset.sum_add_distrib]; exact add_le_add (h_gap_ub x) (h_gap_ub x')
      _ ≤ ∑ _k ∈ Finset.Icc (2 : ℤ) (n - 1), (2 * (1 - 2 * ε + ε')) :=
          Finset.sum_le_sum fun k _ ↦
            fiberSlice_span_sum_le hdiam hδ1 ht hd hR hfin hdis hε_eq hxx' k
      _ = ((Finset.Icc (2 : ℤ) (n - 1)).card : ℝ) * (2 * (1 - 2 * ε + ε')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc (2 : ℤ) (n - 1)).card : ℝ) = (n : ℝ) - 2 := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [hcard] at hineq2
  linarith

private lemma forall_fst_lt_of_witness_lt {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ t d : ℝ}
    (hδ1 : δ < 1 / 2) (hd : d ∈ Set.Icc 0 δ)
    {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hfin : edistortion R ≠ ⊤) (hdis : distortion R < d + 1 - 2 * t)
    {n : ℤ} (hn5 : 5 ≤ n) {p₁₀ pₙ₀ : realProdSpace X d}
    (hp₁₀ : p₁₀ ∈ segmentRelImage t d R 1) (hpₙ₀ : pₙ₀ ∈ segmentRelImage t d R n)
    (hlt₀ : p₁₀.fst < pₙ₀.fst) :
    ∀ p₁ ∈ segmentRelImage t d R 1, ∀ pₙ ∈ segmentRelImage t d R n, p₁.fst < pₙ.fst := by
  have hsep₀ := abs_fst_sub_gt_of_mem_one_n hdiam hδ1 hd hfin hdis hn5 hp₁₀ hpₙ₀
  rw [abs_of_pos (sub_pos.mpr hlt₀)] at hsep₀
  intro p₁ hp₁ pₙ hpₙ
  have hdiam_1 : |p₁.fst - p₁₀.fst| < 3 / 2 := by
    have hle := dist_le_two_mul_add_distortion_of_mem_segmentRelImage hfin hp₁ hp₁₀
    rw [ProdL1.dist_eq, Real.dist_eq] at hle
    linarith [dist_nonneg (x := p₁.snd) (y := p₁₀.snd), hd.2, hδ1]
  have hdiam_n : |pₙ₀.fst - pₙ.fst| < 3 / 2 := by
    have hle := dist_le_two_mul_add_distortion_of_mem_segmentRelImage hfin hpₙ₀ hpₙ
    rw [ProdL1.dist_eq, Real.dist_eq] at hle
    linarith [dist_nonneg (x := pₙ₀.snd) (y := pₙ.snd), hd.2, hδ1]
  have hsep := abs_fst_sub_gt_of_mem_one_n hdiam hδ1 hd hfin hdis hn5 hp₁ hpₙ
  by_contra hle
  push Not at hle
  have hlt_rev : pₙ.fst < p₁.fst := lt_of_le_of_ne hle fun heq ↦ by
    rw [heq, sub_self, abs_zero] at hsep
    linarith [(by exact_mod_cast hn5 : (5 : ℝ) ≤ n)]
  rw [abs_of_neg (sub_neg.mpr hlt_rev), neg_sub] at hsep
  linarith [(abs_lt.mp hdiam_1).2, (abs_lt.mp hdiam_n).2, (by exact_mod_cast hn5 : (5 : ℝ) ≤ n)]

end CrossBranchLemma

/-- For a bounded path-connected metric space `X` of diameter `1`, `δ < 1 / 2`,
`t ∈ [1 / 2 - δ, 1 / 2]`, and `d ∈ [0, δ]`, the extended realization Gromov–Hausdorff distance
between `intIntervalUnion t` ($\mathbb{Z}_t$) and `realProdSpace X d` ($\mathbb{R}_d$) equals
`ENNReal.ofReal (d / 2 + 1 / 2 - t)`. -/
theorem realizationEGHDist_intIntervalUnion_realProdSpace {X : Type u} [MetricSpace X]
    [BoundedSpace X] [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1)
    {δ t d : ℝ} (hδ1 : δ < 1 / 2) (ht : t ∈ Set.Icc (1 / 2 - δ) (1 / 2))
    (hd : d ∈ Set.Icc 0 δ) :
    realizationEGHDist (intIntervalUnion t) (realProdSpace X d) =
      ENNReal.ofReal (d / 2 + 1 / 2 - t) := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  have ht0 : 0 ≤ t := by linarith [ht.1, hδ1]
  have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
  refine le_antisymm ?_ ?_
  · calc
      correspondenceEGHDist (intIntervalUnion t) (realProdSpace X d)
        ≤ correspondenceEGHDist (intIntervalUnion t) ℝ +
            correspondenceEGHDist ℝ (realProdSpace X d) :=
          correspondenceEGHDist_triangle _ _ _
      _ = ENNReal.ofReal (1 / 2 - t) + ENNReal.ofReal (d / 2) := by
          rw [correspondenceEGHDist_intIntervalUnion_real ht0 ht.2, correspondenceEGHDist_comm ℝ,
            correspondenceEGHDist_realProdSpace_real hdiam hd.1]
      _ = ENNReal.ofReal (d / 2 + 1 / 2 - t) := by
          rw [← ENNReal.ofReal_add (by linarith [ht.2]) (by linarith [hd.1])]
          congr 1; ring
  · rcases eq_or_lt_of_le hd.1 with hd_zero | hd_pos
    · subst hd_zero
      rw [correspondenceEGHDist_isometryEquiv_right (realProdSpaceZeroIsometryEquiv X),
        correspondenceEGHDist_intIntervalUnion_real ht0 ht.2]; norm_num
    · rw [correspondenceEGHDist_def,
        ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      have hmul : ENNReal.ofReal (d / 2 + 1 / 2 - t) * 2 = ENNReal.ofReal (d + 1 - 2 * t) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by linarith [hd.1, ht.2])]; congr 1; ring
      rw [hmul]; refine le_iInf₂ fun R hR ↦ ?_; by_contra hlt; push Not at hlt
      have hfin : edistortion R ≠ ⊤ := hlt.ne_top
      have hdis : distortion R < d + 1 - 2 * t := by
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal (by linarith [hd.1, ht.2]), ← distortion_def] at h1
      set ε : ℝ := (d + 1 - 2 * t - distortion R) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      have hε_eq : distortion R ≤ d + 1 - 2 * t - 2 * ε := by dsimp only [ε]; linarith
      set ε' : ℝ := ε / 2
      have hxx'_ex : ∃ x x' : SeparationQuotient (ScaledMetric (Real.toNNReal d) X),
          d - ε' < dist x x' := by
        rcases lt_or_ge (d - ε') 0 with hneg | _
        · let q₀ : SeparationQuotient (ScaledMetric (Real.toNNReal d) X) :=
            SeparationQuotient.mk ⟨Classical.arbitrary X⟩
          exact ⟨q₀, q₀, by simpa using hneg⟩
        · have hed_lt : ENNReal.ofReal (d - ε') < ediam (Set.univ :
              Set (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))) := by
            have hed_ne : ediam (Set.univ :
                Set (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))) ≠ ⊤ :=
              isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ
            rw [← ENNReal.ofReal_toReal hed_ne, ← Metric.diam,
              diam_univ_separationQuotient_scaledMetric hdiam hd.1]
            exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by dsimp only [ε']; linarith)
          by_contra hno; push Not at hno
          exact hed_lt.not_ge (ediam_le fun x _ x' _ ↦
            edist_dist x x' ▸ ENNReal.ofReal_le_ofReal (hno x x'))
      obtain ⟨x, x', hxx'⟩ := hxx'_ex
      have hrate : 0 < 4 * ε - 2 * ε' := by dsimp only [ε']; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt
        (max 0 ((2 * distortion R + 4 * t - 2) / (4 * ε - 2 * ε')) + 5)
      let n : ℤ := (N : ℤ)
      have hn5 : 5 ≤ n := Int.ofNat_le.mpr (by exact_mod_cast (by
        linarith [le_max_left 0 ((2 * distortion R + 4 * t - 2) / (4 * ε - 2 * ε'))] :
        (5 : ℝ) ≤ (N : ℝ)))
      have hn_big : 2 * distortion R + 4 * t - 2 < (4 * ε - 2 * ε') * ((n : ℝ) - 2) := by
        have hN' : (2 * distortion R + 4 * t - 2) / (4 * ε - 2 * ε') < (N : ℝ) - 5 := by
          linarith [le_max_right 0 ((2 * distortion R + 4 * t - 2) / (4 * ε - 2 * ε'))]
        linarith [(div_lt_iff₀ hrate).mp (by
          have hnN : (n : ℝ) = (N : ℝ) := by simp [n]
          linarith : (2 * distortion R + 4 * t - 2) / (4 * ε - 2 * ε') < (n : ℝ) - 2)]
      obtain ⟨p₁₀, hp₁₀⟩ := nonempty_segmentRelImage ht0 hR 1
      obtain ⟨pₙ₀, hpₙ₀⟩ := nonempty_segmentRelImage ht0 hR n
      have hsep₀ := abs_fst_sub_gt_of_mem_one_n hdiam hδ1 hd hfin hdis hn5 hp₁₀ hpₙ₀
      have hne₀ : p₁₀.fst ≠ pₙ₀.fst := fun heq ↦ by
        rw [heq, sub_self, abs_zero] at hsep₀
        linarith [(by exact_mod_cast hn5 : (5 : ℝ) ≤ n)]
      rcases lt_or_gt_of_ne hne₀ with hlt₀ | hgt₀
      · exact intIntervalUnion_realProdSpace_contradiction_oriented hdiam hδ1 ht hd hR hfin hdis
          hε_eq hxx' hn5
          (forall_fst_lt_of_witness_lt hdiam hδ1 hd hfin hdis hn5 hp₁₀ hpₙ₀ hlt₀) hn_big
      · obtain ⟨hR', hed', hseg'⟩ := reflect_negFst_correspondence hR
        let e := ProdL1.negFstIsometryEquiv (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))
        let R' : Set (intIntervalUnion t × realProdSpace X d) := {q | (q.1, e.symm q.2) ∈ R}
        have hfin' : edistortion R' ≠ ⊤ := by rwa [hed']
        have hdis_eq' : distortion R' = distortion R := by rw [distortion_def, distortion_def, hed']
        have hp₁₀' : e p₁₀ ∈ segmentRelImage t d R' 1 := by
          rw [hseg' 1 (e p₁₀), e.symm_apply_apply]; exact hp₁₀
        have hpₙ₀' : e pₙ₀ ∈ segmentRelImage t d R' n := by
          rw [hseg' n (e pₙ₀), e.symm_apply_apply]; exact hpₙ₀
        exact intIntervalUnion_realProdSpace_contradiction_oriented hdiam hδ1 ht hd hR' hfin'
          (hdis_eq'.symm ▸ hdis) (hdis_eq'.symm ▸ hε_eq) hxx' hn5
          (forall_fst_lt_of_witness_lt hdiam hδ1 hd hfin' (hdis_eq'.symm ▸ hdis) hn5 hp₁₀' hpₙ₀'
            (by change -p₁₀.fst < -pₙ₀.fst; linarith))
          (hdis_eq'.symm ▸ hn_big)

/-- For a bounded path-connected metric space `X` of diameter `1`, `δ < 1 / 2`,
`t ∈ [1 / 2 - δ, 1 / 2]`, and `d ∈ [0, δ]`, the real-valued realization Gromov–Hausdorff distance
between `intIntervalUnion t` ($\mathbb{Z}_t$) and `realProdSpace X d` ($\mathbb{R}_d$) equals
`d / 2 + 1 / 2 - t`. -/
theorem toReal_realizationEGHDist_intIntervalUnion_realProdSpace {X : Type u} [MetricSpace X]
    [BoundedSpace X] [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1)
    {δ t d : ℝ} (hδ1 : δ < 1 / 2) (ht : t ∈ Set.Icc (1 / 2 - δ) (1 / 2))
    (hd : d ∈ Set.Icc 0 δ) :
    (realizationEGHDist (intIntervalUnion t) (realProdSpace X d)).toReal =
      d / 2 + 1 / 2 - t := by
  rw [realizationEGHDist_intIntervalUnion_realProdSpace hdiam hδ1 ht hd,
    ENNReal.toReal_ofReal (by linarith [ht.2, hd.1])]

/-! ### Main Theorem: Glued Geodesic Passing Through $\mathbb{R}$ as an Interior Point -/

section MainTheorem

private def uliftIsometryEquiv (α : Type*) [PseudoMetricSpace α] : ULift.{u} α ≃ᵢ α :=
  ⟨⟨ULift.down, ULift.up, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

private lemma isGeodesicSegment_reparam_of_isometry {M : Type*} [MetricSpace M] {δ : ℝ}
    (hδ0 : 0 < δ) (f : Set.Icc (-δ) (δ / 2) → M)
    (hf : ∀ s₁ s₂ : Set.Icc (-δ) (δ / 2), dist (f s₁) (f s₂) = |(s₁ : ℝ) - (s₂ : ℝ)|) :
    let hdom : -δ ≤ δ / 2 := by linarith [hδ0.le]
    let γ : ℝ → M := fun τ ↦ f (Set.projIcc (-δ) (δ / 2) hdom (-δ + τ * (3 * δ / 2)))
    TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧ dist (γ 0) (γ 1) = 3 * δ / 2 := by
  intro hdom γ
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, -δ + τ * (3 * δ / 2) ∈ Set.Icc (-δ) (δ / 2) :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1, hδ0.le], by nlinarith [hτ.2, hδ0.le]⟩
  have hdist01 : dist (γ 0) (γ 1) = 3 * δ / 2 := by
    dsimp only [γ]
    rw [hf, Set.projIcc_of_mem hdom (hmem 0 (Set.left_mem_Icc.mpr zero_le_one)),
      Set.projIcc_of_mem hdom (hmem 1 (Set.right_mem_Icc.mpr zero_le_one)),
      show -δ + 0 * (3 * δ / 2) - (-δ + 1 * (3 * δ / 2)) = -(3 * δ / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
  refine ⟨⟨rfl, rfl, fun s hs t ht ↦ ?_⟩, hdist01⟩
  dsimp only [γ]
  rw [hf, Set.projIcc_of_mem hdom (hmem s hs), Set.projIcc_of_mem hdom (hmem t ht), hdist01,
    show -δ + s * (3 * δ / 2) - (-δ + t * (3 * δ / 2)) = (s - t) * (3 * δ / 2) by ring,
    abs_mul, abs_of_pos (by linarith : 0 < 3 * δ / 2)]

private lemma projIcc_two_thirds {δ : ℝ} (hδ0 : 0 < δ) :
    Set.projIcc (-δ) (δ / 2) (by linarith [hδ0.le]) (-δ + (2 / 3 : ℝ) * (3 * δ / 2)) =
      ⟨0, ⟨by linarith [hδ0.le], by linarith [hδ0.le]⟩⟩ := by
  ext; rw [Set.projIcc_of_mem (by linarith [hδ0.le]) ⟨by linarith [hδ0.le], by linarith [hδ0.le]⟩]
  ring

private lemma correspondenceEGHDist_glued_pair {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) {s₁ s₂ : Set.Icc (-δ) (δ / 2)} (hle : (s₁ : ℝ) ≤ (s₂ : ℝ))
    {M₁ : Type*} {M₂ : Type*} [MetricSpace M₁] [MetricSpace M₂]
    (h₁ : ((s₁ : ℝ) ≤ 0 → Nonempty (M₁ ≃ᵢ intIntervalUnion (1 / 2 + (s₁ : ℝ)))) ∧
      (0 < (s₁ : ℝ) → Nonempty (M₁ ≃ᵢ realProdSpace X (2 * (s₁ : ℝ)))))
    (h₂ : ((s₂ : ℝ) ≤ 0 → Nonempty (M₂ ≃ᵢ intIntervalUnion (1 / 2 + (s₂ : ℝ)))) ∧
      (0 < (s₂ : ℝ) → Nonempty (M₂ ≃ᵢ realProdSpace X (2 * (s₂ : ℝ))))) :
    (correspondenceEGHDist M₁ M₂).toReal = |(s₁ : ℝ) - (s₂ : ℝ)| := by
  rcases le_or_gt (s₁ : ℝ) 0 with hs₁ | hs₁ <;> rcases le_or_gt (s₂ : ℝ) 0 with hs₂ | hs₂
  · obtain ⟨e₁⟩ := h₁.1 hs₁
    obtain ⟨e₂⟩ := h₂.1 hs₂
    rw [correspondenceEGHDist_isometryEquiv_left e₁, correspondenceEGHDist_isometryEquiv_right e₂,
      ← realizationEGHDist_eq_correspondenceEGHDist,
      toReal_realizationEGHDist_intIntervalUnion_sub hδ1
        ⟨by linarith [s₁.2.1], by linarith⟩ ⟨by linarith [s₂.2.1], by linarith⟩]
    congr 1; ring
  · obtain ⟨e₁⟩ := h₁.1 hs₁
    obtain ⟨e₂⟩ := h₂.2 hs₂
    rw [correspondenceEGHDist_isometryEquiv_left e₁, correspondenceEGHDist_isometryEquiv_right e₂,
      ← realizationEGHDist_eq_correspondenceEGHDist,
      toReal_realizationEGHDist_intIntervalUnion_realProdSpace hdiam hδ1
        ⟨by linarith [s₁.2.1], by linarith⟩ ⟨by linarith, by linarith [s₂.2.2]⟩,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring
  · linarith
  · obtain ⟨e₁⟩ := h₁.2 hs₁
    obtain ⟨e₂⟩ := h₂.2 hs₂
    rw [correspondenceEGHDist_isometryEquiv_left e₁, correspondenceEGHDist_isometryEquiv_right e₂,
      ← realizationEGHDist_eq_correspondenceEGHDist,
      toReal_realizationEGHDist_realProdSpace hdiam (δ := δ)
        ⟨by linarith, by linarith [s₁.2.2]⟩ ⟨by linarith, by linarith [s₂.2.2]⟩,
      show 2 * (s₁ : ℝ) - 2 * (s₂ : ℝ) = 2 * ((s₁ : ℝ) - (s₂ : ℝ)) by ring, abs_mul,
      abs_of_pos zero_lt_two]
    ring

private lemma dist_glued_of_branches {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) {X₀ : Type v} [MetricSpace X₀]
    (f : Set.Icc (-δ) (δ / 2) → GHCloud X₀)
    (hf : ∀ s : Set.Icc (-δ) (δ / 2), ∃ (M : Type v) (instM : MetricSpace M)
        (instN : Nonempty M) (hFin : correspondenceEGHDist M X₀ < ⊤),
        f s = @GHCloud.mkOfFinite X₀ _ M instM instN hFin ∧
          ((s : ℝ) ≤ 0 → Nonempty (M ≃ᵢ intIntervalUnion (1 / 2 + (s : ℝ)))) ∧
          (0 < (s : ℝ) → Nonempty (M ≃ᵢ realProdSpace X (2 * (s : ℝ)))))
    (s₁ s₂ : Set.Icc (-δ) (δ / 2)) :
    dist (f s₁) (f s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := by
  wlog hle : (s₁ : ℝ) ≤ (s₂ : ℝ) generalizing s₁ s₂
  · rw [dist_comm, abs_sub_comm]; exact this s₂ s₁ (le_of_not_ge hle)
  obtain ⟨M₁, inst₁, ne₁, fin₁, eq₁, iso₁⟩ := hf s₁
  obtain ⟨M₂, inst₂, ne₂, fin₂, eq₂, iso₂⟩ := hf s₂
  rw [eq₁, eq₂, GHCloud.dist_mkOfFinite]
  exact correspondenceEGHDist_glued_pair hdiam hδ1 hle iso₁ iso₂

/-- Glued geodesic curve $[-\delta, \delta / 2] \to \mathrm{GHCloud}(\mathrm{ULift}\,\mathbb{R})$
joining $\mathbb{Z}_{1/2 - \delta}$ to $\mathbb{R}_\delta$ through $[\mathbb{R}]$ at $s = 0$. -/
def gluedGeodesicThroughReal {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    (s : Set.Icc (-δ) (δ / 2)) : GHCloud (ULift.{u} ℝ) :=
  if hs : (s : ℝ) ≤ 0 then
    @GHCloud.mkOfFinite (ULift.{u} ℝ) _ (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ)))) _
      ⟨ULift.up ⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
        by linarith [s.2.1, hδ1]⟩⟩⟩
      (correspondenceEGHDist_ulift_intIntervalUnion_lt_top (by linarith [s.2.1, hδ1]) (by linarith))
  else
    have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
    GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ)))
      (correspondenceEGHDist_realProdSpace_ulift_real_lt_top hdiam (by linarith [not_le.mp hs]))

/-- Equational unfolding of `gluedGeodesicThroughReal`. -/
theorem gluedGeodesicThroughReal_def {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    (s : Set.Icc (-δ) (δ / 2)) :
    gluedGeodesicThroughReal hdiam hδ1 s =
      if hs : (s : ℝ) ≤ 0 then
        @GHCloud.mkOfFinite (ULift.{u} ℝ) _ (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ)))) _
          ⟨ULift.up ⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
            by linarith [s.2.1, hδ1]⟩⟩⟩
          (correspondenceEGHDist_ulift_intIntervalUnion_lt_top
            (by linarith [s.2.1, hδ1]) (by linarith))
      else
        have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
        GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ)))
          (correspondenceEGHDist_realProdSpace_ulift_real_lt_top hdiam
            (by linarith [not_le.mp hs])) := by
  exact Eq.symm rfl

/-- Branch value of `gluedGeodesicThroughReal` on $[-\delta, 0]$. -/
theorem gluedGeodesicThroughReal_of_nonpos {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    {s : Set.Icc (-δ) (δ / 2)} (hs : (s : ℝ) ≤ 0)
    (hNe : Nonempty (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ)))))
    (hFin : correspondenceEGHDist (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ))))
      (ULift.{u} ℝ) < ⊤) :
    gluedGeodesicThroughReal hdiam hδ1 s =
      GHCloud.mkOfFinite (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ)))) hFin := by
  rw [gluedGeodesicThroughReal_def]; split_ifs; rfl

/-- Branch value of `gluedGeodesicThroughReal` on $(0, \delta / 2]$. -/
theorem gluedGeodesicThroughReal_of_pos {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    {s : Set.Icc (-δ) (δ / 2)} (hs : 0 < (s : ℝ))
    (hNe : Nonempty (realProdSpace X (2 * (s : ℝ))))
    (hFin : correspondenceEGHDist (realProdSpace X (2 * (s : ℝ))) (ULift.{u} ℝ) < ⊤) :
    gluedGeodesicThroughReal hdiam hδ1 s =
      GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ))) hFin := by
  rw [gluedGeodesicThroughReal_def]; split_ifs with h
  · exact absurd hs (not_lt.mpr h)
  · rfl

/-- Exact pairwise Gromov–Hausdorff distance along `gluedGeodesicThroughReal`. -/
theorem dist_gluedGeodesicThroughReal {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) (s₁ s₂ : Set.Icc (-δ) (δ / 2)) :
    dist (gluedGeodesicThroughReal hdiam hδ1 s₁) (gluedGeodesicThroughReal hdiam hδ1 s₂) =
      |(s₁ : ℝ) - (s₂ : ℝ)| := by
  have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
  refine dist_glued_of_branches hdiam hδ1 (gluedGeodesicThroughReal hdiam hδ1) (fun s ↦ ?_) s₁ s₂
  rcases le_or_gt (s : ℝ) 0 with hs | hs
  · let _ : Nonempty (ULift.{u} (intIntervalUnion (1 / 2 + (s : ℝ)))) :=
      ⟨ULift.up ⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
        by linarith [s.2.1, hδ1]⟩⟩⟩
    exact ⟨_, inferInstance, inferInstance,
      correspondenceEGHDist_ulift_intIntervalUnion_lt_top (by linarith [s.2.1, hδ1]) (by linarith),
      gluedGeodesicThroughReal_of_nonpos hdiam hδ1 hs inferInstance _,
      fun _ ↦ ⟨uliftIsometryEquiv _⟩, fun hgt ↦ absurd hgt (not_lt.mpr hs)⟩
  · exact ⟨_, inferInstance, inferInstance,
      correspondenceEGHDist_realProdSpace_ulift_real_lt_top hdiam (by linarith),
      gluedGeodesicThroughReal_of_pos hdiam hδ1 hs inferInstance _,
      fun hle ↦ absurd hs (not_lt.mpr hle), fun _ ↦ ⟨IsometryEquiv.refl _⟩⟩

/-- The glued curve `gluedGeodesicThroughReal` is an isometric embedding of
$[-\delta, \delta / 2]$ into `GHCloud (ULift ℝ)`. -/
theorem isometry_gluedGeodesicThroughReal {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) : Isometry (gluedGeodesicThroughReal hdiam hδ1) :=
  Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_gluedGeodesicThroughReal hdiam hδ1 s₁ s₂, Subtype.dist_eq, Real.dist_eq]

/-- At $s = 0$, `gluedGeodesicThroughReal` passes through `GHCloud.basepoint` ($[\mathbb{R}]$). -/
theorem gluedGeodesicThroughReal_zero_eq_basepoint {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    gluedGeodesicThroughReal hdiam hδ1 ⟨0, ⟨by linarith [hδ0.le], by linarith [hδ0.le]⟩⟩ =
      GHCloud.basepoint := by
  let _ : Nonempty (ULift.{u} (intIntervalUnion (1 / 2 + (0 : ℝ)))) :=
    ⟨ULift.up ⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by norm_num, by norm_num⟩⟩⟩
  rw [gluedGeodesicThroughReal_of_nonpos hdiam hδ1 (le_refl 0) ‹_›
      (correspondenceEGHDist_ulift_intIntervalUnion_lt_top (by norm_num) (by norm_num)),
    GHCloud.basepoint_def, GHCloud.mkOfFinite_eq_iff,
    correspondenceEGHDist_isometryEquiv_left (uliftIsometryEquiv _),
    correspondenceEGHDist_ulift_right, add_zero,
    correspondenceEGHDist_intIntervalUnion_real (by norm_num) le_rfl]; simp

/-- At the left endpoint $s = -\delta$, `gluedGeodesicThroughReal` evaluates to the cloud
class of $\mathbb{Z}_{1 / 2 - \delta}$. -/
theorem gluedGeodesicThroughReal_left_end {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hNe : Nonempty (ULift.{u} (intIntervalUnion (1 / 2 - δ))))
    (hFin : correspondenceEGHDist (ULift.{u} (intIntervalUnion (1 / 2 - δ))) (ULift.{u} ℝ) < ⊤) :
    gluedGeodesicThroughReal hdiam hδ1 ⟨-δ, ⟨le_rfl, by linarith [hδ0.le]⟩⟩ =
      GHCloud.mkOfFinite (ULift.{u} (intIntervalUnion (1 / 2 - δ))) hFin := by
  have heq : (1 / 2 + (-δ : ℝ)) = 1 / 2 - δ := by ring
  let _ : Nonempty (ULift.{u} (intIntervalUnion (1 / 2 + (-δ : ℝ)))) := by rw [heq]; exact hNe
  rw [gluedGeodesicThroughReal_of_nonpos hdiam hδ1 (by linarith [hδ0.le]) ‹_›
      (correspondenceEGHDist_ulift_intIntervalUnion_lt_top (by linarith) (by linarith [hδ0.le])),
    GHCloud.mkOfFinite_eq_iff, correspondenceEGHDist_isometryEquiv_left (uliftIsometryEquiv _),
    correspondenceEGHDist_isometryEquiv_right (uliftIsometryEquiv _)]
  exact correspondenceEGHDist_eq_zero_of_isometryEquiv
    ⟨⟨fun p ↦ ⟨p.1, by rw [← heq]; exact p.2⟩,
      fun p ↦ ⟨p.1, by change p.1 ∈ intIntervalUnion (1 / 2 + (-δ : ℝ)); rw [heq]; exact p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩

/-- At the right endpoint $s = \delta / 2$, `gluedGeodesicThroughReal` evaluates to the
cloud class of $\mathbb{R}_\delta$. -/
theorem gluedGeodesicThroughReal_right_end {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hNe : Nonempty (realProdSpace X δ))
    (hFin : correspondenceEGHDist (realProdSpace X δ) (ULift.{u} ℝ) < ⊤) :
    gluedGeodesicThroughReal hdiam hδ1 ⟨δ / 2, ⟨by linarith [hδ0.le], le_rfl⟩⟩ =
      GHCloud.mkOfFinite (realProdSpace X δ) hFin := by
  have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
  rw [gluedGeodesicThroughReal_of_pos hdiam hδ1 (half_pos hδ0) inferInstance
      (correspondenceEGHDist_realProdSpace_ulift_real_lt_top hdiam (by linarith [hδ0.le])),
    GHCloud.mkOfFinite_eq_iff, correspondenceEGHDist_realL1Scaled, hdiam, mul_one,
    Real.coe_toNNReal _ (by linarith [hδ0.le]), Real.coe_toNNReal _ hδ0.le]
  simp [show 2 * (δ / 2) - δ = 0 by ring]

/-- For $\delta > 0$, $0$ lies in the interior of the parameter interval $[-\delta, \delta / 2]$. -/
theorem zero_mem_interior_gluedDomain {δ : ℝ} (hδ0 : 0 < δ) :
    (0 : ℝ) ∈ interior (Set.Icc (-δ) (δ / 2)) := by
  rw [interior_Icc]; exact ⟨by linarith, by linarith⟩

/-- Affine reparametrization on $[0, 1]$ of `gluedGeodesicThroughReal` is a
`TauCeti.IsGeodesicSegment` of positive length $3 \delta / 2$ in `GHCloud (ULift ℝ)`. -/
theorem isGeodesicSegment_reparam_gluedGeodesicThroughReal {X : Type u} [MetricSpace X]
    [BoundedSpace X] [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hdom : -δ ≤ δ / 2 := by linarith [hδ0.le]
    let γ : ℝ → GHCloud (ULift.{u} ℝ) := fun τ ↦
      gluedGeodesicThroughReal hdiam hδ1 (Set.projIcc (-δ) (δ / 2) hdom (-δ + τ * (3 * δ / 2)))
    TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧ dist (γ 0) (γ 1) = 3 * δ / 2 :=
  isGeodesicSegment_reparam_of_isometry hδ0 (gluedGeodesicThroughReal hdiam hδ1)
    (dist_gluedGeodesicThroughReal hdiam hδ1)

/-- At the interior parameter $\tau = 2 / 3 \in (0, 1)$, the affine reparametrization of
`gluedGeodesicThroughReal` passes through `GHCloud.basepoint` ($[\mathrm{ULift}\,\mathbb{R}]$). -/
theorem reparam_gluedGeodesicThroughReal_two_thirds_eq_basepoint {X : Type u} [MetricSpace X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    let hdom : -δ ≤ δ / 2 := by linarith [hδ0.le]
    gluedGeodesicThroughReal hdiam hδ1
        (Set.projIcc (-δ) (δ / 2) hdom (-δ + (2 / 3 : ℝ) * (3 * δ / 2))) =
      GHCloud.basepoint := by
  intro hdom; rw [projIcc_two_thirds hδ0, gluedGeodesicThroughReal_zero_eq_basepoint hdiam hδ0 hδ1]

/-- Universe-0 specialization of the glued geodesic curve into `GHCloud ℝ`. -/
def gluedGeodesicThroughReal0 {X : Type} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    (s : Set.Icc (-δ) (δ / 2)) : GHCloud ℝ :=
  if hs : (s : ℝ) ≤ 0 then
    @GHCloud.mkOfFinite ℝ _ (intIntervalUnion (1 / 2 + (s : ℝ))) _
      ⟨⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
        by linarith [s.2.1, hδ1]⟩⟩⟩
      (correspondenceEGHDist_intIntervalUnion_lt_top (by linarith [s.2.1, hδ1]) (by linarith))
  else
    have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
    GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ)))
      (correspondenceEGHDist_realProdSpace_real_lt_top hdiam (by linarith [not_le.mp hs]))

/-- Equational unfolding of `gluedGeodesicThroughReal0`. -/
theorem gluedGeodesicThroughReal0_def {X : Type} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    (s : Set.Icc (-δ) (δ / 2)) :
    gluedGeodesicThroughReal0 hdiam hδ1 s =
      if hs : (s : ℝ) ≤ 0 then
        @GHCloud.mkOfFinite ℝ _ (intIntervalUnion (1 / 2 + (s : ℝ))) _
          ⟨⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
            by linarith [s.2.1, hδ1]⟩⟩⟩
          (correspondenceEGHDist_intIntervalUnion_lt_top
            (by linarith [s.2.1, hδ1]) (by linarith))
      else
        have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
        GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ)))
          (correspondenceEGHDist_realProdSpace_real_lt_top hdiam (by linarith [not_le.mp hs])) := by
  exact Eq.symm rfl

/-- Branch value of `gluedGeodesicThroughReal0` on $[-\delta, 0]$. -/
theorem gluedGeodesicThroughReal0_of_nonpos {X : Type} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    {s : Set.Icc (-δ) (δ / 2)} (hs : (s : ℝ) ≤ 0)
    (hNe : Nonempty (intIntervalUnion (1 / 2 + (s : ℝ))))
    (hFin : correspondenceEGHDist (intIntervalUnion (1 / 2 + (s : ℝ))) ℝ < ⊤) :
    gluedGeodesicThroughReal0 hdiam hδ1 s =
      GHCloud.mkOfFinite (intIntervalUnion (1 / 2 + (s : ℝ))) hFin := by
  rw [gluedGeodesicThroughReal0_def]; split_ifs; rfl

/-- Branch value of `gluedGeodesicThroughReal0` on $(0, \delta / 2]$. -/
theorem gluedGeodesicThroughReal0_of_pos {X : Type} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ1 : δ < 1 / 2)
    {s : Set.Icc (-δ) (δ / 2)} (hs : 0 < (s : ℝ))
    (hNe : Nonempty (realProdSpace X (2 * (s : ℝ))))
    (hFin : correspondenceEGHDist (realProdSpace X (2 * (s : ℝ))) ℝ < ⊤) :
    gluedGeodesicThroughReal0 hdiam hδ1 s =
      GHCloud.mkOfFinite (realProdSpace X (2 * (s : ℝ))) hFin := by
  rw [gluedGeodesicThroughReal0_def]; split_ifs with h
  · exact absurd hs (not_lt.mpr h)
  · rfl

/-- Exact pairwise Gromov–Hausdorff distance along `gluedGeodesicThroughReal0`. -/
theorem dist_gluedGeodesicThroughReal0 {X : Type} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) (s₁ s₂ : Set.Icc (-δ) (δ / 2)) :
    dist (gluedGeodesicThroughReal0 hdiam hδ1 s₁) (gluedGeodesicThroughReal0 hdiam hδ1 s₂) =
      |(s₁ : ℝ) - (s₂ : ℝ)| := by
  have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
  refine dist_glued_of_branches hdiam hδ1 (gluedGeodesicThroughReal0 hdiam hδ1) (fun s ↦ ?_) s₁ s₂
  rcases le_or_gt (s : ℝ) 0 with hs | hs
  · let _ : Nonempty (intIntervalUnion (1 / 2 + (s : ℝ))) :=
      ⟨⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by linarith [s.2.1, hδ1],
        by linarith [s.2.1, hδ1]⟩⟩⟩
    exact ⟨_, inferInstance, inferInstance,
      correspondenceEGHDist_intIntervalUnion_lt_top (by linarith [s.2.1, hδ1]) (by linarith),
      gluedGeodesicThroughReal0_of_nonpos hdiam hδ1 hs inferInstance _,
      fun _ ↦ ⟨IsometryEquiv.refl _⟩, fun hgt ↦ absurd hgt (not_lt.mpr hs)⟩
  · exact ⟨_, inferInstance, inferInstance,
      correspondenceEGHDist_realProdSpace_real_lt_top hdiam (by linarith),
      gluedGeodesicThroughReal0_of_pos hdiam hδ1 hs inferInstance _,
      fun hle ↦ absurd hs (not_lt.mpr hle), fun _ ↦ ⟨IsometryEquiv.refl _⟩⟩

/-- The glued curve `gluedGeodesicThroughReal0` is an isometric embedding of
$[-\delta, \delta / 2]$ into `GHCloud ℝ`. -/
theorem isometry_gluedGeodesicThroughReal0 {X : Type} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ}
    (hδ1 : δ < 1 / 2) : Isometry (gluedGeodesicThroughReal0 hdiam hδ1) :=
  Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_gluedGeodesicThroughReal0 hdiam hδ1 s₁ s₂, Subtype.dist_eq, Real.dist_eq]

/-- At $s = 0$, `gluedGeodesicThroughReal0` passes through `GHCloud.basepoint` ($[\mathbb{R}]$). -/
theorem gluedGeodesicThroughReal0_zero_eq_basepoint {X : Type} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    gluedGeodesicThroughReal0 hdiam hδ1 ⟨0, ⟨by linarith [hδ0.le], by linarith [hδ0.le]⟩⟩ =
      GHCloud.basepoint := by
  let _ : Nonempty (intIntervalUnion (1 / 2 + (0 : ℝ))) :=
    ⟨⟨0, mem_intIntervalUnion_iff.mpr ⟨0, by norm_num, by norm_num⟩⟩⟩
  rw [gluedGeodesicThroughReal0_of_nonpos hdiam hδ1 (le_refl 0) ‹_›
      (correspondenceEGHDist_intIntervalUnion_lt_top (by norm_num) (by norm_num)),
    GHCloud.basepoint_def, GHCloud.mkOfFinite_eq_iff, add_zero,
    correspondenceEGHDist_intIntervalUnion_real (by norm_num) le_rfl]; simp

/-- Affine reparametrization on $[0, 1]$ of `gluedGeodesicThroughReal0` is a
`TauCeti.IsGeodesicSegment` of positive length $3 \delta / 2$ in `GHCloud ℝ` passing through
`GHCloud.basepoint` ($[\mathbb{R}]$) at the interior time $2 / 3 \in (0, 1)$. -/
theorem isGeodesicSegment_reparam_gluedGeodesicThroughReal0 {X : Type} [MetricSpace X]
    [BoundedSpace X] [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hdom : -δ ≤ δ / 2 := by linarith [hδ0.le]
    let γ : ℝ → GHCloud ℝ := fun τ ↦
      gluedGeodesicThroughReal0 hdiam hδ1 (Set.projIcc (-δ) (δ / 2) hdom (-δ + τ * (3 * δ / 2)))
    TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧
      dist (γ 0) (γ 1) = 3 * δ / 2 ∧ γ (2 / 3 : ℝ) = GHCloud.basepoint := by
  intro hdom γ
  obtain ⟨hseg, hlen⟩ := isGeodesicSegment_reparam_of_isometry hδ0
    (gluedGeodesicThroughReal0 hdiam hδ1) (dist_gluedGeodesicThroughReal0 hdiam hδ1)
  refine ⟨hseg, hlen, ?_⟩; dsimp only [γ]
  rw [projIcc_two_thirds hδ0, gluedGeodesicThroughReal0_zero_eq_basepoint hdiam hδ0 hδ1]

/-- Unconditional intended-domain instantiation on $X = [0, 1]$ and $\delta = 1 / 4$: there exists
a nondegenerate geodesic segment in `GHCloud ℝ` passing through `GHCloud.basepoint` ($[\mathbb{R}]$)
at an interior time $\tau \in (0, 1)$. -/
theorem exists_geodesic_through_real_interior :
    ∃ γ : ℝ → GHCloud ℝ,
      TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧
        0 < dist (γ 0) (γ 1) ∧
        ∃ τ ∈ Set.Ioo (0 : ℝ) 1, γ τ = GHCloud.basepoint := by
  let _ : BoundedSpace (Set.Icc (0 : ℝ) 1) :=
    Bornology.isBounded_univ.mp isBounded_of_compactSpace
  let _ : PathConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩, fun a b ↦ ⟨{
      toFun := fun t ↦ ⟨(1 - (t : ℝ)) * a + (t : ℝ) * b,
        ⟨by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2], by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2]⟩⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp
      target' := by ext; simp }⟩⟩
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_) ?_
    · rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    · let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
      have hp : dist p₀ p₁ = 1 := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p₀, p₁]
      linarith [hp ▸ dist_le_diam_of_mem BoundedSpace.bounded_univ
        (Set.mem_univ p₀) (Set.mem_univ p₁)]
  obtain ⟨hseg, hlen, hmid⟩ := isGeodesicSegment_reparam_gluedGeodesicThroughReal0 hdiam
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2)
  exact ⟨_, hseg, by linarith, 2 / 3, ⟨by norm_num, by norm_num⟩, hmid⟩

end MainTheorem

end Papers.arxiv_2510_22707
