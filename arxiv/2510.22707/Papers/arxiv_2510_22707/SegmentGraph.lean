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

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Branch Distance Formulas, Segment Images, and Auxiliary Correspondence Graph

This module formalizes the first part of Section 3 (`Main theorem`) of Ivan N. Mikhailov's preprint
*Geodesic in the Gromov–Hausdorff class for which the real line is an interior point*
(`arXiv:2510.22707v1`), under standard Lean axioms.

Given a bounded path-connected metric space $X$ of diameter $1$ and $0 < \delta < 1 / 2$, we define
the $\ell^1$-stabilized product family $\mathbb{R}_d = \mathbb{R} \times_{\ell^1} (d X)$, establish
the Gromov–Hausdorff distance formulas on the $\mathbb{R}_d$ and $\mathbb{Z}_t$ branches, introduce
the set-to-set infimum distance, the integer interval segments $I_n = [n - t, n + t]$, their
correspondence images $A_n = R(I_n)$, and the auxiliary graph $G$ on $\mathbb{Z}$, and prove
connectedness, exact adjacency $|n - m| = 1$, and fiber surjectivity of every $A_n$.

## Main declarations

- `Papers.arxiv_2510_22707.nonempty_of_diam_univ_eq_one`,
  `Papers.arxiv_2510_22707.realProdSpace`,
  `Papers.arxiv_2510_22707.realProdSpaceZeroIsometryEquiv`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_realProdSpace_real`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_ulift_intIntervalUnion_lt_top`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_intIntervalUnion_lt_top`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_realProdSpace_ulift_real_lt_top`,
  `Papers.arxiv_2510_22707.correspondenceEGHDist_realProdSpace_real_lt_top`: nonemptiness from
  unit diameter, the $\ell^1$-stabilized product family $\mathbb{R}_d$, and finite-distance lemmas.
- `Papers.arxiv_2510_22707.realizationEGHDist_realProdSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realProdSpace`,
  `Papers.arxiv_2510_22707.realizationEGHDist_intIntervalUnion_sub`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_intIntervalUnion_sub`: Gromov–Hausdorff
  distance formulas on the $\mathbb{R}_d$ and $\mathbb{Z}_t$ branches.
- `Papers.arxiv_2510_22707.setInfDist`, `Papers.arxiv_2510_22707.setInfDist_def`,
  `Papers.arxiv_2510_22707.setInfDist_comm`, `Papers.arxiv_2510_22707.setInfDist_nonneg`,
  `Papers.arxiv_2510_22707.setInfDist_le_dist`,
  `Papers.arxiv_2510_22707.setInfDist_eq_zero_iff`: set-to-set infimum distance API.
- `Papers.arxiv_2510_22707.segmentInIntUnion`, `Papers.arxiv_2510_22707.segmentInIntUnion_def`,
  `Papers.arxiv_2510_22707.mem_segmentInIntUnion_iff`,
  `Papers.arxiv_2510_22707.nonempty_segmentInIntUnion`,
  `Papers.arxiv_2510_22707.segmentRelImage`, `Papers.arxiv_2510_22707.segmentRelImage_def`,
  `Papers.arxiv_2510_22707.mem_segmentRelImage_iff`,
  `Papers.arxiv_2510_22707.nonempty_segmentRelImage`,
  `Papers.arxiv_2510_22707.iUnion_segmentRelImage`: integer interval segments $I_n$ and
  correspondence images $A_n = R(I_n)$.
- `Papers.arxiv_2510_22707.intSegmentGraph`, `Papers.arxiv_2510_22707.intSegmentGraph_adj_def`,
  `Papers.arxiv_2510_22707.intSegmentGraph_adj_iff`,
  `Papers.arxiv_2510_22707.connected_intSegmentGraph`,
  `Papers.arxiv_2510_22707.not_adj_intSegmentGraph_of_one_lt_abs_sub`,
  `Papers.arxiv_2510_22707.adj_intSegmentGraph_iff`,
  `Papers.arxiv_2510_22707.nonempty_segmentRelImage_inter_fiber`: auxiliary graph $G$ on
  $\mathbb{Z}$, connectedness, exact adjacency $|n - m| = 1$, and fiber surjectivity.

## Source correspondence

Correspondence with `GeodesicR_ArXiv.tex` (Section 3,
`arXiv:2510.22707v1`, lines 257–333):

- Standing setup (lines 260–266): `Papers.arxiv_2510_22707.nonempty_of_diam_univ_eq_one`,
  `Papers.arxiv_2510_22707.realProdSpace` (paired with `Metric.intIntervalUnion`).
- Lemma 1 (lines 274–280): `Papers.arxiv_2510_22707.realizationEGHDist_realProdSpace`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_realProdSpace`.
- Lemma 2 (lines 282–288): `Papers.arxiv_2510_22707.realizationEGHDist_intIntervalUnion_sub`,
  `Papers.arxiv_2510_22707.toReal_realizationEGHDist_intIntervalUnion_sub`.
- Auxiliary graph $G$ and Lemma 4 (`\label{lemma: routeinG}`, lines 304–321):
  `Papers.arxiv_2510_22707.setInfDist`, `Papers.arxiv_2510_22707.segmentInIntUnion`,
  `Papers.arxiv_2510_22707.segmentRelImage`, `Papers.arxiv_2510_22707.intSegmentGraph`,
  `Papers.arxiv_2510_22707.connected_intSegmentGraph`,
  `Papers.arxiv_2510_22707.not_adj_intSegmentGraph_of_one_lt_abs_sub`,
  `Papers.arxiv_2510_22707.adj_intSegmentGraph_iff`.
- Lemma 5 (`\label{lemma: topologylemma}`, lines 323–333):
  `Papers.arxiv_2510_22707.nonempty_segmentRelImage_inter_fiber`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_22707

open Metric
open scoped ENNReal NNReal Topology

universe u

/-! ### Standing Setup and Branch Distance Formulas -/

/-- A pseudometric space whose universal set has diameter $1$ is nonempty. -/
theorem nonempty_of_diam_univ_eq_one {X : Type*} [PseudoMetricSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) : Nonempty X := by
  by_contra h; rw [not_nonempty_iff] at h
  rw [Set.univ_eq_empty_iff.mpr h, Metric.diam_empty] at hdiam; exact zero_ne_one hdiam

/-- The $\ell^1$-stabilized product space $\mathbb{R}_d = \mathbb{R} \times_{\ell^1} (d X)$
for $d \in \mathbb{R}_{\ge 0}$, realized as a metric space via `Metric.RealL1Scaled`. -/
abbrev realProdSpace (X : Type u) [PseudoMetricSpace X] (d : ℝ) : Type u :=
  Metric.RealL1Scaled X (Real.toNNReal d)

/-- Isometric equivalence between $\mathbb{R}_0 = \mathbb{R} \times_{\ell^1} (0 \cdot X)$ and
$\mathbb{R}$ for any nonempty pseudometric space $X$. -/
def realProdSpaceZeroIsometryEquiv (X : Type u) [PseudoMetricSpace X] [Nonempty X] :
    realProdSpace X 0 ≃ᵢ ℝ where
  toFun p := p.fst
  invFun s := ⟨s, SeparationQuotient.mk ⟨Classical.arbitrary X⟩⟩
  left_inv p := by
    obtain ⟨x, hx⟩ := SeparationQuotient.surjective_mk p.snd
    refine ProdL1.ext rfl (eq_of_dist_eq_zero ?_)
    rw [← hx, SeparationQuotient.dist_mk, ScaledMetric.dist_eq,
      Real.coe_toNNReal _ le_rfl, zero_mul]
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    obtain ⟨x, hx⟩ := SeparationQuotient.surjective_mk p.snd
    obtain ⟨y, hy⟩ := SeparationQuotient.surjective_mk q.snd
    rw [ProdL1.dist_eq, ← hx, ← hy, SeparationQuotient.dist_mk, ScaledMetric.dist_eq,
      Real.coe_toNNReal _ le_rfl, zero_mul, add_zero]

/-- Extended correspondence Gromov–Hausdorff distance between $\mathbb{R}_d$ and $\mathbb{R}$
when $X$ has diameter $1$ and $d \ge 0$. -/
theorem correspondenceEGHDist_realProdSpace_real {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd : 0 ≤ d) :
    correspondenceEGHDist (realProdSpace X d) ℝ = ENNReal.ofReal (d / 2) := by
  have _ : Nonempty X := nonempty_of_diam_univ_eq_one hdiam
  rw [correspondenceEGHDist_isometryEquiv_right (realProdSpaceZeroIsometryEquiv X).symm,
    correspondenceEGHDist_realL1Scaled, hdiam, mul_one,
    Real.coe_toNNReal d hd, Real.coe_toNNReal 0 le_rfl, sub_zero, abs_of_nonneg hd]

/-- Finite Gromov–Hausdorff distance from `ULift (intIntervalUnion t)` to `ULift ℝ`. -/
theorem correspondenceEGHDist_ulift_intIntervalUnion_lt_top {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    correspondenceEGHDist (ULift.{u} (intIntervalUnion t)) (ULift.{u} ℝ) < ⊤ := by
  let e : ULift.{u} (intIntervalUnion t) ≃ᵢ intIntervalUnion t :=
    ⟨⟨ULift.down, ULift.up, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  rw [correspondenceEGHDist_isometryEquiv_left e, correspondenceEGHDist_ulift_right,
    correspondenceEGHDist_intIntervalUnion_real ht0 ht1]; exact ENNReal.ofReal_lt_top

/-- Finite Gromov–Hausdorff distance from `intIntervalUnion t` to $\mathbb{R}$. -/
theorem correspondenceEGHDist_intIntervalUnion_lt_top {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    correspondenceEGHDist (intIntervalUnion t) ℝ < ⊤ := by
  rw [correspondenceEGHDist_intIntervalUnion_real ht0 ht1]; exact ENNReal.ofReal_lt_top

/-- Finite Gromov–Hausdorff distance from `realProdSpace X d` to `ULift ℝ`. -/
theorem correspondenceEGHDist_realProdSpace_ulift_real_lt_top {X : Type u} [MetricSpace X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd : 0 ≤ d) :
    correspondenceEGHDist (realProdSpace X d) (ULift.{u} ℝ) < ⊤ := by
  rw [correspondenceEGHDist_ulift_right, correspondenceEGHDist_realProdSpace_real hdiam hd]
  exact ENNReal.ofReal_lt_top

/-- Finite Gromov–Hausdorff distance from `realProdSpace X d` to $\mathbb{R}$. -/
theorem correspondenceEGHDist_realProdSpace_real_lt_top {X : Type} [MetricSpace X]
    [BoundedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd : 0 ≤ d) :
    correspondenceEGHDist (realProdSpace X d) ℝ < ⊤ := by
  rw [correspondenceEGHDist_realProdSpace_real hdiam hd]; exact ENNReal.ofReal_lt_top

/-- Realization Gromov–Hausdorff distance between $\mathbb{R}_{d_1}$ and $\mathbb{R}_{d_2}$ when
$X$ has diameter $1$ and $d_1, d_2 \in [0, \delta]$. -/
theorem realizationEGHDist_realProdSpace {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ d₁ d₂ : ℝ} (hd₁ : d₁ ∈ Set.Icc 0 δ)
    (hd₂ : d₂ ∈ Set.Icc 0 δ) :
    realizationEGHDist (realProdSpace X d₁) (realProdSpace X d₂) =
      ENNReal.ofReal (|d₁ - d₂| / 2) := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_realL1Scaled,
    hdiam, mul_one, Real.coe_toNNReal _ hd₁.1, Real.coe_toNNReal _ hd₂.1]

/-- Real-valued Gromov–Hausdorff distance between $\mathbb{R}_{d_1}$ and $\mathbb{R}_{d_2}$ when
$X$ has diameter $1$ and $d_1, d_2 \in [0, \delta]$. -/
theorem toReal_realizationEGHDist_realProdSpace {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ d₁ d₂ : ℝ} (hd₁ : d₁ ∈ Set.Icc 0 δ)
    (hd₂ : d₂ ∈ Set.Icc 0 δ) :
    (realizationEGHDist (realProdSpace X d₁) (realProdSpace X d₂)).toReal = |d₁ - d₂| / 2 := by
  rw [realizationEGHDist_realProdSpace hdiam hd₁ hd₂, ENNReal.toReal_ofReal (by positivity)]

/-- Realization Gromov–Hausdorff distance between $\mathbb{Z}_{t_1}$ and $\mathbb{Z}_{t_2}$ for
$t_1, t_2 \in [1 / 2 - \delta, 1 / 2]$ with $\delta < 1 / 2$. -/
theorem realizationEGHDist_intIntervalUnion_sub {δ t₁ t₂ : ℝ} (hδ1 : δ < 1 / 2)
    (ht₁ : t₁ ∈ Set.Icc (1 / 2 - δ) (1 / 2)) (ht₂ : t₂ ∈ Set.Icc (1 / 2 - δ) (1 / 2)) :
    realizationEGHDist (intIntervalUnion t₁) (intIntervalUnion t₂) = ENNReal.ofReal |t₁ - t₂| :=
  realizationEGHDist_eq_correspondenceEGHDist (intIntervalUnion t₁) (intIntervalUnion t₂) ▸
    correspondenceEGHDist_intIntervalUnion
      ⟨by linarith [ht₁.1, hδ1], ht₁.2⟩ ⟨by linarith [ht₂.1, hδ1], ht₂.2⟩

/-- Real-valued Gromov–Hausdorff distance between $\mathbb{Z}_{t_1}$ and $\mathbb{Z}_{t_2}$ for
$t_1, t_2 \in [1 / 2 - \delta, 1 / 2]$ with $\delta < 1 / 2$. -/
theorem toReal_realizationEGHDist_intIntervalUnion_sub {δ t₁ t₂ : ℝ} (hδ1 : δ < 1 / 2)
    (ht₁ : t₁ ∈ Set.Icc (1 / 2 - δ) (1 / 2)) (ht₂ : t₂ ∈ Set.Icc (1 / 2 - δ) (1 / 2)) :
    (realizationEGHDist (intIntervalUnion t₁) (intIntervalUnion t₂)).toReal = |t₁ - t₂| := by
  rw [realizationEGHDist_intIntervalUnion_sub hδ1 ht₁ ht₂, ENNReal.toReal_ofReal (abs_nonneg _)]

/-! ### Infimum Distance Between Sets, Segments, and Auxiliary Correspondence Graph -/

section SetInfDist

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Infimum distance $\mathrm{dist}(A, B) = \inf \{ \mathrm{dist}(a, b) : a \in A, b \in B \}$
between subsets of a pseudometric space. -/
def setInfDist (A B : Set Y) : ℝ :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r}

/-- Equational unfolding of `setInfDist`. -/
theorem setInfDist_def (A B : Set Y) :
    setInfDist A B = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r} := by
  exact Eq.symm rfl

/-- Symmetry of `setInfDist`. -/
theorem setInfDist_comm (A B : Set Y) : setInfDist A B = setInfDist B A := by
  rw [setInfDist_def, setInfDist_def]; congr 1; ext r
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, dist_comm a b ▸ h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, dist_comm b a ▸ h⟩⟩

private lemma bddBelow_setInfDist (A B : Set Y) :
    BddBelow {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r} :=
  ⟨0, by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩

/-- Nonnegativity of `setInfDist` for nonempty subsets. -/
theorem setInfDist_nonneg {A B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ setInfDist A B := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  exact le_csInf ⟨dist a b, a, ha, b, hb, rfl⟩ fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg

/-- Upper bound on `setInfDist` by the distance between any pair of members. -/
theorem setInfDist_le_dist {A B : Set Y} {a b : Y} (ha : a ∈ A) (hb : b ∈ B) :
    setInfDist A B ≤ dist a b := csInf_le (bddBelow_setInfDist A B) ⟨a, ha, b, hb, rfl⟩

/-- Characterization of vanishing `setInfDist` between nonempty sets. -/
theorem setInfDist_eq_zero_iff {A B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfDist A B = 0 ↔ ∀ η > 0, ∃ a ∈ A, ∃ b ∈ B, dist a b < η := by
  constructor
  · intro h0 η hη; obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
    have hlt : sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r} < η := by rwa [← setInfDist_def, h0]
    obtain ⟨r, ⟨a, ha, b, hb, rfl⟩, hr⟩ :=
      (csInf_lt_iff (bddBelow_setInfDist A B) ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩).mp hlt
    exact ⟨a, ha, b, hb, hr⟩
  · intro h; refine le_antisymm ?_ (setInfDist_nonneg hA hB)
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := h (setInfDist A B) hgt
    linarith [setInfDist_le_dist ha hb]

end SetInfDist

section SegmentsAndGraph

/-- The $n$-th closed interval segment $I_n = [n - t, n + t]$ inside $\mathbb{Z}_t$. -/
def segmentInIntUnion (t : ℝ) (n : ℤ) : Set (intIntervalUnion t) :=
  {u | (u : ℝ) ∈ Set.Icc ((n : ℝ) - t) ((n : ℝ) + t)}

/-- Equational unfolding of `segmentInIntUnion`. -/
theorem segmentInIntUnion_def (t : ℝ) (n : ℤ) :
    segmentInIntUnion t n =
      {u : intIntervalUnion t | (u : ℝ) ∈ Set.Icc ((n : ℝ) - t) ((n : ℝ) + t)} := by
  exact Eq.symm rfl

/-- Membership characterization for `segmentInIntUnion`. -/
@[simp, grind =]
theorem mem_segmentInIntUnion_iff {t : ℝ} {n : ℤ} {u : intIntervalUnion t} :
    u ∈ segmentInIntUnion t n ↔ (n : ℝ) - t ≤ (u : ℝ) ∧ (u : ℝ) ≤ (n : ℝ) + t := Iff.rfl

/-- For $t \ge 0$, every segment `segmentInIntUnion t n` is nonempty (containing $n$). -/
theorem nonempty_segmentInIntUnion {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (segmentInIntUnion t n).Nonempty :=
  ⟨⟨(n : ℝ), mem_intIntervalUnion_iff.mpr ⟨n, by linarith, by linarith⟩⟩, by simp [ht]⟩

/-- The image $A_n = R(I_n) \subseteq \mathbb{R}_d$ of `segmentInIntUnion t n` under a relation
$R \subseteq \mathbb{Z}_t \times \mathbb{R}_d$. -/
def segmentRelImage {X : Type u} [PseudoMetricSpace X] (t d : ℝ)
    (R : Set (intIntervalUnion t × realProdSpace X d)) (n : ℤ) : Set (realProdSpace X d) :=
  {y | ∃ u ∈ segmentInIntUnion t n, (u, y) ∈ R}

/-- Equational unfolding of `segmentRelImage`. -/
theorem segmentRelImage_def {X : Type u} [PseudoMetricSpace X] (t d : ℝ)
    (R : Set (intIntervalUnion t × realProdSpace X d)) (n : ℤ) :
    segmentRelImage t d R n = {y | ∃ u ∈ segmentInIntUnion t n, (u, y) ∈ R} := by
  exact Eq.symm rfl

/-- Membership characterization for `segmentRelImage`. -/
@[simp, grind =]
theorem mem_segmentRelImage_iff {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} {n : ℤ} {y : realProdSpace X d} :
    y ∈ segmentRelImage t d R n ↔ ∃ u ∈ segmentInIntUnion t n, (u, y) ∈ R := Iff.rfl

/-- For $t \ge 0$ and any correspondence $R$, every `segmentRelImage t d R n` is nonempty. -/
theorem nonempty_segmentRelImage {X : Type u} [PseudoMetricSpace X] {t d : ℝ} (ht : 0 ≤ t)
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R) (n : ℤ) :
    (segmentRelImage t d R n).Nonempty := by
  obtain ⟨u, hu⟩ := nonempty_segmentInIntUnion ht n; obtain ⟨y, hy⟩ := hR.1 u; exact ⟨y, u, hu, hy⟩

/-- For any correspondence $R$, the images `segmentRelImage t d R n` cover $\mathbb{R}_d$. -/
theorem iUnion_segmentRelImage {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R) :
    (⋃ n : ℤ, segmentRelImage t d R n) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨u, hu⟩ := hR.2 y; obtain ⟨n, hn1, hn2⟩ := mem_intIntervalUnion_iff.mp u.2
  exact Set.mem_iUnion.mpr ⟨n, u, mem_segmentInIntUnion_iff.mpr ⟨hn1, hn2⟩, hu⟩

/-- Auxiliary simple graph on $\mathbb{Z}$ whose edges join $n \ne m$ when
$\mathrm{dist}(A_n, A_m) = 0$. -/
def intSegmentGraph {X : Type u} [PseudoMetricSpace X] (t d : ℝ)
    (R : Set (intIntervalUnion t × realProdSpace X d)) : SimpleGraph ℤ where
  Adj n m := n ≠ m ∧ setInfDist (segmentRelImage t d R n) (segmentRelImage t d R m) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [setInfDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Equational unfolding of adjacency in `intSegmentGraph`. -/
theorem intSegmentGraph_adj_def {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (n m : ℤ) :
    (intSegmentGraph t d R).Adj n m =
      (n ≠ m ∧ setInfDist (segmentRelImage t d R n) (segmentRelImage t d R m) = 0) := by
  exact Eq.symm rfl

/-- Logical characterization of adjacency in `intSegmentGraph`. -/
@[simp, grind =]
theorem intSegmentGraph_adj_iff {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} {n m : ℤ} :
    (intSegmentGraph t d R).Adj n m ↔
      n ≠ m ∧ setInfDist (segmentRelImage t d R n) (segmentRelImage t d R m) = 0 := Iff.rfl

/-- Lower bound on the distance between points in segments `segmentInIntUnion t n` and
`segmentInIntUnion t m`. -/
theorem dist_sub_ge_of_mem_segmentInIntUnion {t : ℝ} {n m : ℤ} {u v : intIntervalUnion t}
    (hu : u ∈ segmentInIntUnion t n) (hv : v ∈ segmentInIntUnion t m) :
    |(n : ℝ) - (m : ℝ)| - 2 * t ≤ dist u v := by
  rw [mem_segmentInIntUnion_iff] at hu hv; rw [Subtype.dist_eq, Real.dist_eq]
  rcases abs_cases ((u : ℝ) - (v : ℝ)) with ⟨huv, _⟩ | ⟨huv, _⟩ <;>
    rcases abs_cases ((n : ℝ) - (m : ℝ)) with ⟨hnm, _⟩ | ⟨hnm, _⟩ <;> linarith

/-- Upper bound on the distance between two points in the same correspondence image
`segmentRelImage t d R n`. -/
theorem dist_le_two_mul_add_distortion_of_mem_segmentRelImage {X : Type u}
    [PseudoMetricSpace X] {t d : ℝ} {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hfin : edistortion R ≠ ⊤) {n : ℤ} {p q : realProdSpace X d}
    (hp : p ∈ segmentRelImage t d R n) (hq : q ∈ segmentRelImage t d R n) :
    dist p q ≤ 2 * t + distortion R := by
  obtain ⟨u, hu, hup⟩ := mem_segmentRelImage_iff.mp hp
  obtain ⟨v, hv, hvq⟩ := mem_segmentRelImage_iff.mp hq
  rw [mem_segmentInIntUnion_iff] at hu hv
  have huv : dist u v ≤ 2 * t := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdis := (abs_le.mp (abs_dist_sub_le_distortion hfin hup hvq)).1
  linarith

/-- Any continuous curve on $[0, 1]$ covered by finitely many correspondence images $A_k$
($k \in S$) induces a walk in `intSegmentGraph` whose vertices lie in $S$. -/
theorem exists_walk_of_continuousOn_subset {X : Type u} [PseudoMetricSpace X]
    {t d : ℝ} {R : Set (intIntervalUnion t × realProdSpace X d)}
    (S : Finset ℤ) {w : ℝ → realProdSpace X d} (hw : ContinuousOn w (Set.Icc 0 1))
    (hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k ∈ S, w s ∈ segmentRelImage t d R k)
    {n₀ n₁ : ℤ} (hn₀ : n₀ ∈ S) (hn₁ : n₁ ∈ S)
    (hw₀ : w 0 ∈ segmentRelImage t d R n₀) (hw₁ : w 1 ∈ segmentRelImage t d R n₁) :
    ∃ p : (intSegmentGraph t d R).Walk n₀ n₁, ∀ v ∈ p.support, v ∈ S := by
  have aux : ∀ N : ℕ, ∀ (S : Finset ℤ), S.card ≤ N →
      ∀ (w : ℝ → realProdSpace X d), ContinuousOn w (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k ∈ S, w s ∈ segmentRelImage t d R k) →
      ∀ {n₀ n₁ : ℤ}, n₀ ∈ S → n₁ ∈ S →
      w 0 ∈ segmentRelImage t d R n₀ → w 1 ∈ segmentRelImage t d R n₁ →
      ∃ p : (intSegmentGraph t d R).Walk n₀ n₁, ∀ v ∈ p.support, v ∈ S := by
    intro N; induction N with
    | zero =>
      intro S hcard _ _ _ n₀ _ hn₀ _ _ _
      exact absurd hcard (Nat.not_le_of_lt (Finset.card_pos.mpr ⟨n₀, hn₀⟩))
    | succ N ih =>
      intro S hcard w hw hcov n₀ n₁ hn₀ hn₁ hw₀ hw₁
      rcases eq_or_ne n₀ n₁ with rfl | hn_ne
      · exact ⟨SimpleGraph.Walk.nil, fun v hv ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hn₀⟩
      let E : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | w s ∈ segmentRelImage t d R n₀}
      have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, hw₀⟩
      have hEbdd : BddAbove E := ⟨1, fun _ hs ↦ hs.1.2⟩
      set τ : ℝ := sSup E
      have h0τ : 0 ≤ τ := le_csSup hEbdd h0E
      have hτ1 : τ ≤ 1 := csSup_le ⟨0, h0E⟩ fun _ hs ↦ hs.1.2
      rcases eq_or_lt_of_le hτ1 with hτ_eq | hτ_lt
      · have hadj : (intSegmentGraph t d R).Adj n₀ n₁ := intSegmentGraph_adj_iff.mpr
          ⟨hn_ne, (setInfDist_eq_zero_iff ⟨w 0, hw₀⟩ ⟨w 1, hw₁⟩).mpr fun η hη ↦ by
            obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp
              (hw 1 (Set.right_mem_Icc.mpr zero_le_one)) η hη
            obtain ⟨u, huE, hult⟩ := exists_lt_of_lt_csSup ⟨0, h0E⟩ (by linarith : τ - δ₁ < τ)
            have hdu : dist u 1 < δ₁ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huE.1.2)]; linarith
            exact ⟨w u, huE.2, w 1, hw₁, hball huE.1 hdu⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun v hv ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl <;> assumption
      · let s : ℕ → ℝ := fun k ↦ min 1 (τ + 1 / ((k : ℝ) + 1))
        have hs_mem : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
          ⟨le_trans h0τ (le_min hτ_lt.le (le_add_of_nonneg_right (by positivity))), min_le_left _ _⟩
        have hs_gt : ∀ k : ℕ, τ < s k := fun k ↦
          lt_min hτ_lt (lt_add_of_pos_right τ (by positivity))
        have hm_ex : ∀ k : ℕ, ∃ m ∈ S.erase n₀, w (s k) ∈ segmentRelImage t d R m := fun k ↦ by
          obtain ⟨m, hmS, hwm⟩ := hcov (s k) (hs_mem k)
          exact ⟨m, Finset.mem_erase.mpr ⟨fun hmeq ↦
            (hs_gt k).not_ge (le_csSup hEbdd ⟨hs_mem k, hmeq ▸ hwm⟩), hmS⟩, hwm⟩
        let f : ℕ → S.erase n₀ := fun k ↦ ⟨(hm_ex k).choose, (hm_ex k).choose_spec.1⟩
        obtain ⟨m, hm_inf⟩ := Finite.exists_infinite_fiber f
        have hm_set_inf : (f ⁻¹' {m}).Infinite := Set.infinite_coe_iff.mp hm_inf
        let m₀ : ℤ := m.1
        have hf_mem : ∀ k ∈ f ⁻¹' {m}, w (s k) ∈ segmentRelImage t d R m₀ := fun k hk ↦ by
          have hfk : (hm_ex k).choose = m₀ := congrArg Subtype.val hk
          simpa only [m₀, hfk] using (hm_ex k).choose_spec.2
        obtain ⟨k₀, hk₀⟩ := hm_set_inf.nonempty
        let sStar : ℝ := s k₀
        have hsStar_mem : sStar ∈ Set.Icc (0 : ℝ) 1 := hs_mem k₀
        have hadj : (intSegmentGraph t d R).Adj n₀ m₀ := intSegmentGraph_adj_iff.mpr
          ⟨(Finset.mem_erase.mp m.2).1.symm,
            (setInfDist_eq_zero_iff ⟨w 0, hw₀⟩ ⟨w sStar, hf_mem k₀ hk₀⟩).mpr fun η hη ↦ by
              obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp
                (hw τ ⟨h0τ, hτ1⟩) (η / 2) (half_pos hη)
              obtain ⟨u, huE, hult⟩ := exists_lt_of_lt_csSup ⟨0, h0E⟩ (by linarith : τ - δ₁ < τ)
              have hu_le : u ≤ τ := le_csSup hEbdd huE
              have hdu : dist u τ < δ₁ := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu_le)]; linarith
              obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ₁)
              obtain ⟨k, hk_fib, hk_gt⟩ := hm_set_inf.exists_gt K
              have hk_inv : 1 / ((k : ℝ) + 1) < δ₁ := by
                have hk_gt' : (K : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
                rw [div_lt_iff₀ (by positivity)]
                nlinarith [(div_lt_iff₀ hδ₁).mp hK]
              have hdk : dist (s k) τ < δ₁ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hs_gt k))]
                linarith [min_le_right 1 (τ + 1 / ((k : ℝ) + 1))]
              exact ⟨w u, huE.2, w (s k), hf_mem k hk_fib, (dist_triangle_right _ _ _).trans_lt
                (by linarith [hball huE.1 hdu, hball (hs_mem k) hdk])⟩⟩
        let φ : ℝ → ℝ := fun u ↦ (1 - sStar) * u + sStar
        have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu ↦ by
          have h1s : 0 ≤ 1 - sStar := sub_nonneg.mpr hsStar_mem.2
          exact ⟨by nlinarith [hsStar_mem.1, hu.1], by nlinarith [hu.2]⟩
        have hcov' : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∃ j ∈ S.erase n₀, (w ∘ φ) u ∈ segmentRelImage t d R j := fun u hu ↦ by
          obtain ⟨j, hjS, hwj⟩ := hcov (φ u) (hφ_maps hu)
          have h1s : 0 ≤ 1 - sStar := sub_nonneg.mpr hsStar_mem.2
          have hτ_lt_φ : τ < φ u := (hs_gt k₀).trans_le (by
            change sStar ≤ (1 - sStar) * u + sStar; nlinarith [hu.1])
          exact ⟨j, Finset.mem_erase.mpr ⟨fun hjn ↦ hτ_lt_φ.not_ge
            (le_csSup hEbdd ⟨hφ_maps hu, hjn ▸ hwj⟩), hjS⟩, hwj⟩
        obtain ⟨q, hq⟩ := ih (S.erase n₀)
          (Nat.lt_succ_iff.mp ((Finset.card_erase_lt_of_mem hn₀).trans_le hcard))
          (w ∘ φ) (hw.comp (by fun_prop : Continuous φ).continuousOn hφ_maps) hcov' m.2
          (Finset.mem_erase.mpr ⟨hn_ne.symm, hn₁⟩)
          (by simpa [φ] using hf_mem k₀ hk₀) (by simpa [φ] using hw₁)
        refine ⟨SimpleGraph.Walk.cons hadj q, fun v hv ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hvq
        · exact hn₀
        · exact (Finset.mem_erase.mp (hq v hvq)).2
  exact aux S.card S le_rfl w hw hcov hn₀ hn₁ hw₀ hw₁

/-- Any bounded subset of $\mathbb{R}_d$ is covered by finitely many correspondence images
`segmentRelImage t d R n` when $R$ has finite distortion. -/
theorem exists_finset_cover_of_isBounded {X : Type u} [PseudoMetricSpace X] {t d : ℝ}
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) {W : Set (realProdSpace X d)} (hW : Bornology.IsBounded W) :
    ∃ S : Finset ℤ, ∀ y ∈ W, ∃ n ∈ S, y ∈ segmentRelImage t d R n := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨∅, fun _ h ↦ h.elim⟩
  obtain ⟨u₀, hu₀⟩ := hR.2 y₀
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hW
  let K : ℤ := ⌈|(u₀ : ℝ)| + max C 0 + distortion R + |t|⌉
  refine ⟨Finset.Icc (-K) K, fun y hy ↦ ?_⟩
  obtain ⟨u, hu⟩ := hR.2 y
  obtain ⟨n, hn1, hn2⟩ := mem_intIntervalUnion_iff.mp u.2
  have hdist_u : dist u u₀ ≤ max C 0 + distortion R := by
    have hdis := (abs_le.mp (abs_dist_sub_le_distortion hfin hu hu₀)).2
    linarith [(hC hy hy₀).trans (le_max_left C 0)]
  have hu_abs : |(u : ℝ)| ≤ |(u₀ : ℝ)| + max C 0 + distortion R := by
    have h1 : |(u : ℝ) - (u₀ : ℝ)| ≤ max C 0 + distortion R := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hdist_u
    have h2 : |(u : ℝ)| ≤ |(u : ℝ) - (u₀ : ℝ)| + |(u₀ : ℝ)| := by
      simpa only [sub_add_cancel] using abs_add_le ((u : ℝ) - (u₀ : ℝ)) (u₀ : ℝ)
    linarith
  have hn_abs : |(n : ℝ)| ≤ (K : ℝ) := by
    have hn_u : |(n : ℝ)| ≤ |(u : ℝ)| + |t| := by
      rw [abs_le]
      rcases abs_cases (u : ℝ) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases t with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
    exact (by linarith :
      |(n : ℝ)| ≤ |(u₀ : ℝ)| + max C 0 + distortion R + |t|).trans (Int.le_ceil _)
  exact ⟨n, Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hn_abs).1,
    by exact_mod_cast (abs_le.mp hn_abs).2⟩, u, mem_segmentInIntUnion_iff.mpr ⟨hn1, hn2⟩, hu⟩

/-- Continuity of the pairing map into `realProdSpace X d` from continuous coordinate maps. -/
theorem continuous_prodL1_mk {X : Type u} [PseudoMetricSpace X] {d : ℝ} {α : Type*}
    [TopologicalSpace α] {f : α → ℝ}
    {g : α → SeparationQuotient (ScaledMetric (Real.toNNReal d) X)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ (⟨f a, g a⟩ : realProdSpace X d)) :=
  (ProdL1.homeomorphProd _ _).symm.continuous.comp (hf.prodMk hg)

private lemma pathConnectedSpace_separationQuotient_scaledMetric {X : Type u}
    [PseudoMetricSpace X] [PathConnectedSpace X] (r : ℝ≥0) :
    PathConnectedSpace (SeparationQuotient (ScaledMetric r X)) :=
  SeparationQuotient.surjective_mk.pathConnectedSpace SeparationQuotient.continuous_mk

/-- Connectedness of the auxiliary correspondence graph `intSegmentGraph` on $\mathbb{Z}$
whenever $X$ is path-connected, $t \ge 0$, and $R$ is a correspondence of finite distortion. -/
theorem connected_intSegmentGraph {X : Type u} [PseudoMetricSpace X] [PathConnectedSpace X]
    {t d : ℝ} (ht : 0 ≤ t) {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hR : IsCorrespondence R) (hfin : edistortion R ≠ ⊤) :
    (intSegmentGraph t d R).Connected := by
  refine { preconnected := fun n m ↦ ?_, nonempty := inferInstance }
  obtain ⟨p, hp⟩ := nonempty_segmentRelImage ht hR n
  obtain ⟨q, hq⟩ := nonempty_segmentRelImage ht hR m
  let _ : PathConnectedSpace (SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) :=
    pathConnectedSpace_separationQuotient_scaledMetric (Real.toNNReal d)
  obtain ⟨γ⟩ := PathConnectedSpace.joined p.snd q.snd
  let w : ℝ → realProdSpace X d := fun s ↦ ⟨(1 - s) * p.fst + s * q.fst, γ.extend s⟩
  have hw_cont : Continuous w := continuous_prodL1_mk (by fun_prop) γ.continuous_extend
  obtain ⟨S, hS⟩ := exists_finset_cover_of_isBounded hR hfin
    (isCompact_Icc.image hw_cont).isBounded
  obtain ⟨walk, _⟩ := exists_walk_of_continuousOn_subset (insert n (insert m S))
    hw_cont.continuousOn
    (fun s hs ↦ let ⟨k, hkS, hwk⟩ := hS (w s) ⟨s, hs, rfl⟩
      ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkS), hwk⟩)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by rwa [show w 0 = p from ProdL1.ext (by simp [w]) (by simp [w])])
    (by rwa [show w 1 = q from ProdL1.ext (by simp [w]) (by simp [w])])
  exact ⟨walk⟩

/-- Non-adjacency in `intSegmentGraph` for vertices with $|n - m| > 1$ whenever
$t \ge 0$, $d < 1$, and $\mathrm{dis}(R) < d + 1 - 2 t$. -/
theorem not_adj_intSegmentGraph_of_one_lt_abs_sub {X : Type u} [PseudoMetricSpace X]
    {t d : ℝ} (ht : 0 ≤ t) (hd : d < 1) {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hR : IsCorrespondence R) (hfin : edistortion R ≠ ⊤)
    (hdis : distortion R < d + 1 - 2 * t) {n m : ℤ} (hnm : 1 < |n - m|) :
    ¬ (intSegmentGraph t d R).Adj n m := by
  intro hadj
  have hne_dist := (intSegmentGraph_adj_iff.mp hadj).2
  let η : ℝ := (2 - 2 * t - distortion R) / 2
  obtain ⟨x, hx, y, hy, hxy⟩ := (setInfDist_eq_zero_iff (nonempty_segmentRelImage ht hR n)
    (nonempty_segmentRelImage ht hR m)).mp hne_dist η (by dsimp only [η]; linarith)
  obtain ⟨p, hp, hpx⟩ := mem_segmentRelImage_iff.mp hx
  obtain ⟨q, hq, hqy⟩ := mem_segmentRelImage_iff.mp hy
  have hnm2 : (2 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    exact_mod_cast (by rcases abs_cases (n - m) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega : (2 : ℤ) ≤ |n - m|)
  have hpq : 2 - 2 * t ≤ dist p q := by linarith [dist_sub_ge_of_mem_segmentInIntUnion hp hq]
  have hdis_pq := (abs_le.mp (abs_dist_sub_le_distortion hfin hpx hqy)).2
  dsimp only [η] at hxy; linarith

/-- Discrete intermediate-value lemma for walks on $\mathbb{Z}$ whose edges change vertices by at
most $1$. -/
theorem mem_support_of_walk_of_adj_abs_sub_le_one {G : SimpleGraph ℤ}
    (hstep : ∀ u v : ℤ, G.Adj u v → |u - v| ≤ 1)
    {a b k : ℤ} (w : G.Walk a b) (hak : a ≤ k) (hkb : k ≤ b) : k ∈ w.support := by
  induction w with
  | nil => rw [le_antisymm hkb hak]; simp
  | @cons a c b hadj q ih =>
    rcases eq_or_ne k a with rfl | hka
    · exact SimpleGraph.Walk.start_mem_support _
    · have hle := abs_le.mp (hstep a c hadj)
      exact List.mem_cons_of_mem a (ih (by omega) hkb)

private lemma adj_succ_of_walk_of_adj_abs_sub_le_one {G : SimpleGraph ℤ}
    (hstep : ∀ u v : ℤ, G.Adj u v → |u - v| ≤ 1)
    {a b k : ℤ} (w : G.Walk a b) (hak : a ≤ k) (hkb : k + 1 ≤ b) : G.Adj k (k + 1) := by
  induction w with
  | nil => omega
  | @cons a c b hadj q ih =>
    have hstep_ac := abs_le.mp (hstep a c hadj)
    rcases le_or_gt c k with hck | hkc
    · exact ih hck hkb
    · have ha_eq : a = k := by omega
      have hc_eq : c = k + 1 := by omega
      subst ha_eq hc_eq; exact hadj

/-- Exact adjacency characterization in `intSegmentGraph`: under path-connectedness of $X$,
$t \ge 0$, $d < 1$, and $\mathrm{dis}(R) < d + 1 - 2 t$, vertices $n$ and $m$ are adjacent if and
only if $|n - m| = 1$. -/
theorem adj_intSegmentGraph_iff {X : Type u} [PseudoMetricSpace X] [PathConnectedSpace X]
    {t d : ℝ} (ht : 0 ≤ t) (hd : d < 1) {R : Set (intIntervalUnion t × realProdSpace X d)}
    (hR : IsCorrespondence R) (hfin : edistortion R ≠ ⊤)
    (hdis : distortion R < d + 1 - 2 * t) {n m : ℤ} :
    (intSegmentGraph t d R).Adj n m ↔ |n - m| = 1 := by
  have hstep : ∀ u v : ℤ, (intSegmentGraph t d R).Adj u v → |u - v| ≤ 1 := fun u v huv ↦ by
    by_contra hgt; push Not at hgt
    exact not_adj_intSegmentGraph_of_one_lt_abs_sub ht hd hR hfin hdis hgt huv
  constructor
  · intro hadj
    have hne := (intSegmentGraph_adj_iff.mp hadj).1
    have hle := abs_le.mp (hstep n m hadj)
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · rw [abs_sub_comm, abs_of_pos (by omega : 0 < m - n), (by omega : m - n = 1)]
    · exact absurd rfl hne
    · rw [abs_of_pos (by omega : 0 < n - m), (by omega : n - m = 1)]
  · intro hnm
    have hconn := connected_intSegmentGraph ht hR hfin
    have hnm' : m = n + 1 ∨ n = m + 1 := by
      rcases abs_cases (n - m) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rcases hnm' with rfl | rfl
    · obtain ⟨w⟩ := hconn n (n + 1)
      exact adj_succ_of_walk_of_adj_abs_sub_le_one hstep w le_rfl le_rfl
    · obtain ⟨w⟩ := hconn m (m + 1)
      exact (adj_succ_of_walk_of_adj_abs_sub_le_one hstep w le_rfl le_rfl).symm

/-- The diameter of the separation quotient of $d X$ equals $d$ when $X$ has diameter $1$ and
$d \ge 0$. -/
theorem diam_univ_separationQuotient_scaledMetric {X : Type u} [MetricSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd : 0 ≤ d) :
    Metric.diam (Set.univ : Set (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))) = d := by
  rw [diam_univ_separationQuotient, ScaledMetric.diam_univ, hdiam, mul_one,
    Real.coe_toNNReal d hd]

/-- Pairwise distance bound in the separation quotient of $d X$ when $X$ is bounded of
diameter $1$ and $d \ge 0$. -/
theorem dist_separationQuotient_le {X : Type u} [MetricSpace X] [BoundedSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) = 1) {d : ℝ} (hd : 0 ≤ d)
    (x y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) : dist x y ≤ d := by
  have hle : dist x y ≤
      Metric.diam (Set.univ : Set (SeparationQuotient (ScaledMetric (Real.toNNReal d) X))) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
  linarith [diam_univ_separationQuotient_scaledMetric hdiam hd]

/-- Fiber surjectivity for correspondence images: when $X$ is bounded, path-connected, and has
diameter $1$, $\delta < 1 / 2$, $t \in [1 / 2 - \delta, 1 / 2]$, $d \in [0, \delta]$, and
$\mathrm{dis}(R) < d + 1 - 2 t$, every `segmentRelImage t d R n` meets every fiber
$\mathbb{R} \times \{x\}$. -/
theorem nonempty_segmentRelImage_inter_fiber {X : Type u} [MetricSpace X] [BoundedSpace X]
    [PathConnectedSpace X] (hdiam : Metric.diam (Set.univ : Set X) = 1) {δ t d : ℝ}
    (hδ1 : δ < 1 / 2) (ht : t ∈ Set.Icc (1 / 2 - δ) (1 / 2)) (hd : d ∈ Set.Icc 0 δ)
    {R : Set (intIntervalUnion t × realProdSpace X d)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) (hdis : distortion R < d + 1 - 2 * t)
    (n : ℤ) (x : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) :
    (segmentRelImage t d R n ∩ {p : realProdSpace X d | p.snd = x}).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have ht0 : 0 ≤ t := by linarith [ht.1, hδ1]
  have hd1 : d < 1 := by linarith [hd.2, hδ1]
  let k : ℤ := n - 5
  let l : ℤ := n + 5
  obtain ⟨p₀, hp₀⟩ := nonempty_segmentRelImage ht0 hR k
  obtain ⟨p₁, hp₁⟩ := nonempty_segmentRelImage ht0 hR l
  let _ : PathConnectedSpace (SeparationQuotient (ScaledMetric (Real.toNNReal d) X)) :=
    pathConnectedSpace_separationQuotient_scaledMetric (Real.toNNReal d)
  obtain ⟨γ₁⟩ := PathConnectedSpace.joined p₀.snd x
  obtain ⟨γ₂⟩ := PathConnectedSpace.joined x p₁.snd
  let w₁ : Path p₀ (⟨p₀.fst, x⟩ : realProdSpace X d) :=
    { toFun := fun s ↦ ⟨p₀.fst, γ₁ s⟩
      continuous_toFun := continuous_prodL1_mk continuous_const γ₁.continuous
      source' := ProdL1.ext rfl γ₁.source
      target' := ProdL1.ext rfl γ₁.target }
  let w₂ : Path (⟨p₀.fst, x⟩ : realProdSpace X d) (⟨p₁.fst, x⟩ : realProdSpace X d) :=
    { toFun := fun s ↦ ⟨(1 - (s : ℝ)) * p₀.fst + (s : ℝ) * p₁.fst, x⟩
      continuous_toFun := continuous_prodL1_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) continuous_const
      source' := ProdL1.ext (by simp) rfl
      target' := ProdL1.ext (by simp) rfl }
  let w₃ : Path (⟨p₁.fst, x⟩ : realProdSpace X d) p₁ :=
    { toFun := fun s ↦ ⟨p₁.fst, γ₂ s⟩
      continuous_toFun := continuous_prodL1_mk continuous_const γ₂.continuous
      source' := ProdL1.ext rfl γ₂.source
      target' := ProdL1.ext rfl γ₂.target }
  let w : Path p₀ p₁ := (w₁.trans w₂).trans w₃
  have hw_disj_end : ∀ {m : ℤ} {pm : realProdSpace X d} (_ : pm ∈ segmentRelImage t d R m)
      (_ : (5 : ℝ) ≤ |(m : ℝ) - (n : ℝ)|)
      (y : SeparationQuotient (ScaledMetric (Real.toNNReal d) X)),
      (⟨pm.fst, y⟩ : realProdSpace X d) ∉ segmentRelImage t d R n := by
    intro m pm hpm hmn y hmem
    obtain ⟨u₁, hu₁, hu₁p⟩ := mem_segmentRelImage_iff.mp hpm
    obtain ⟨u₂, hu₂, hu₂q⟩ := mem_segmentRelImage_iff.mp hmem
    have hdu : 5 - 2 * t ≤ dist u₁ u₂ := by linarith [dist_sub_ge_of_mem_segmentInIntUnion hu₁ hu₂]
    have hdpq : 5 - 2 * t - distortion R ≤ dist pm (⟨pm.fst, y⟩ : realProdSpace X d) := by
      linarith [(abs_le.mp (abs_dist_sub_le_distortion hfin hu₁p hu₂q)).2]
    have hdp_dist : dist pm (⟨pm.fst, y⟩ : realProdSpace X d) ≤ d := by
      rw [ProdL1.dist_eq, dist_self, zero_add]
      exact dist_separationQuotient_le hdiam hd.1 pm.snd y
    linarith [hd.2]
  have hw_avoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, w.extend s ∉ segmentRelImage t d R n := by
    intro s hs hmem
    rw [w.extend_apply hs] at hmem
    have hrange : w ⟨s, hs⟩ ∈ Set.range w₁ ∪ Set.range w₂ ∪ Set.range w₃ := by
      have h1 : w ⟨s, hs⟩ ∈ Set.range w := Set.mem_range_self _
      rwa [show w = (w₁.trans w₂).trans w₃ from rfl, Path.trans_range, Path.trans_range] at h1
    rcases hrange with (⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩) | ⟨s₃, hs₃⟩
    · rw [← hs₁] at hmem
      have h5 : (5 : ℝ) ≤ |(k : ℝ) - (n : ℝ)| := by
        dsimp only [k]; push_cast; rw [show (n : ℝ) - 5 - n = -5 by ring, abs_neg]; norm_num
      exact hw_disj_end hp₀ h5 (γ₁ s₁) hmem
    · have hmem' : w₂ s₂ ∈ segmentRelImage t d R n ∩ {p : realProdSpace X d | p.snd = x} :=
        ⟨hs₂ ▸ hmem, rfl⟩
      rw [h_empty] at hmem'; exact hmem'
    · rw [← hs₃] at hmem
      have h5 : (5 : ℝ) ≤ |(l : ℝ) - (n : ℝ)| := by
        dsimp only [l]; push_cast; rw [show (n : ℝ) + 5 - n = 5 by ring]; norm_num
      exact hw_disj_end hp₁ h5 (γ₂ s₃) hmem
  obtain ⟨S, hS⟩ := exists_finset_cover_of_isBounded hR hfin
    (isCompact_Icc.image_of_continuousOn w.continuous_extend.continuousOn).isBounded
  let S' : Finset ℤ := (insert k (insert l S)).erase n
  obtain ⟨walk, hwalk⟩ := exists_walk_of_continuousOn_subset S' w.continuous_extend.continuousOn
    (fun s hs ↦ let ⟨m, hmS, hwm⟩ := hS (w.extend s) ⟨s, hs, rfl⟩
      ⟨m, Finset.mem_erase.mpr ⟨fun hmeq ↦ hw_avoid s hs (hmeq ▸ hwm),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmS)⟩, hwm⟩)
    (Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_self _ _⟩)
    (Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    (by simpa [w] using hp₀) (by simpa [w] using hp₁)
  have hstep : ∀ u v : ℤ, (intSegmentGraph t d R).Adj u v → |u - v| ≤ 1 := fun u v huv ↦ by
    rw [adj_intSegmentGraph_iff ht0 hd1 hR hfin hdis] at huv; exact huv.le
  exact (Finset.mem_erase.mp (hwalk n
    (mem_support_of_walk_of_adj_abs_sub_le_one hstep walk (by omega) (by omega)))).1 rfl

end SegmentsAndGraph

end Papers.arxiv_2510_22707
