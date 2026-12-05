module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "New geodesic lines in
   the Gromov-Hausdorff class lying in the cloud of the real line", arXiv:2504.14629,
   https://arxiv.org/abs/2504.14629. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Topology.MetricSpace.ScaleStabilizer

/-!
# Preliminaries on Gromov–Hausdorff Distance, Clouds, and $\ell^1$-Products

This module formalizes Section 2 (`Preliminaries`) of Ivan N. Mikhailov, *New geodesic lines in
the Gromov-Hausdorff class lying in the cloud of the real line* (`arXiv:2504.14629`), bridging the
paper's definitions and auxiliary statements directly to the canonical metric-geometry carriers in
`Mathlib`, `TauCeti`, and `PaperLib`:

- Open $r$-neighborhoods `openNeighborhood`, set-to-set distance `setDist`, Hausdorff distance
  characterization (`hausdorffDist_eq_sInf_openNeighborhood`), isometric realizations
  (`Metric.GHRealization`), and real-valued Gromov–Hausdorff distance `ghDistReal`
  (Definitions 1–3).
- Relations, metric correspondences (`Metric.IsCorrespondence`), correspondence distortion
  (`Metric.edistortion`, `Metric.distortion`), and the Burago–Burago–Ivanov correspondence
  formula (`two_mul_realizationEGHDist_eq_iInf_edistortion`,
  `two_mul_ghDistReal_eq_sInf_distortion`; Definitions 4–6 and Proposition 1).
- Generalized pseudometric axioms on nonempty metric spaces (`ghDistReal_self`, `ghDistReal_comm`,
  `ghDistReal_triangle`, `realizationEGHDist_punit_real`; Theorem 1) and Gromov–Hausdorff clouds
  (`InSameCloud`, `inBoundedCloud_iff_boundedSpace`, `Metric.GHCloud`, `Metric.BoundedGHCloud`;
  Definition 7).
- Cartesian $\ell^1$-products (`Metric.ProdL1`), Cartesian products of correspondences
  `prodCorrespondence`, distortion subadditivity (`isCorrespondence_prodCorrespondence`,
  `edistortion_prodCorrespondence_le`, `distortion_prodCorrespondence_le`), and Gromov–Hausdorff
  subadditivity on products (`realizationEGHDist_prodL1_le`, `ghDistReal_prodL1_le`;
  Definitions 8–10 and Lemmas 1–2).
- The Gromov–Hausdorff distance and geodesic formula along homotheties $t \mapsto tX$ of a
  bounded metric space (`realizationEGHDist_scaledMetric_self`,
  `realizationEGHDist_separationQuotient_scaledMetric_self`,
  `isGeodesicSegment_boundedCloud_homothety`; Theorem 2).

## Main declarations

- `openNeighborhood`, `setDist`, `hausdorffDist_eq_sInf_openNeighborhood`, `ghDistReal`,
  `ghDistReal_eq_sInf_realization`: Hausdorff and Gromov–Hausdorff distances via realizations.
- `isCorrespondence_iff_surjective_fst_snd`, `two_mul_realizationEGHDist_eq_iInf_edistortion`,
  `two_mul_ghDistReal_eq_sInf_distortion`: correspondence characterization of $d_{\mathrm{GH}}$.
- `InSameCloud`, `inBoundedCloud_iff_boundedSpace`: cloud membership and the bounded cloud
  $[\Delta_1]$.
- `prodCorrespondence`, `isCorrespondence_prodCorrespondence`,
  `edistortion_prodCorrespondence_le`, `distortion_prodCorrespondence_le`,
  `realizationEGHDist_prodL1_le`, `ghDistReal_prodL1_le`: Cartesian product of correspondences and
  Gromov–Hausdorff product inequality.
- `realizationEGHDist_scaledMetric_self`,
  `realizationEGHDist_separationQuotient_scaledMetric_self`,
  `isGeodesicSegment_boundedCloud_homothety`: rescaling geodesics for bounded spaces.

## Source correspondence

- `main.tex`, Section 2 (`\section{Preliminaries}`):
  - Subsection 2.1 (lines 162–204, Definitions 1–6):
    `openNeighborhood`, `setDist`, `hausdorffDist_eq_sInf_openNeighborhood`, `ghDistReal`,
    `ghDistReal_eq_sInf_realization`, `isCorrespondence_iff_surjective_fst_snd`,
    `two_mul_realizationEGHDist_eq_iInf_edistortion`, `two_mul_ghDistReal_eq_sInf_distortion`.
  - Subsection 2.2 (lines 208–224, Theorem 1, Definition 7):
    `ghDistReal_self`, `ghDistReal_eq_zero_of_isometryEquiv`, `ghDistReal_comm`,
    `ghDistReal_triangle`, `realizationEGHDist_punit_real`, `InSameCloud`,
    `inBoundedCloud_iff_boundedSpace`.
  - Subsection 2.3 (lines 225–256, Definitions 8–10):
    `prodCorrespondence`, `isCorrespondence_prodCorrespondence`,
    `edistortion_prodCorrespondence_le`, `distortion_prodCorrespondence_le`,
    `realizationEGHDist_prodL1_le`, `ghDistReal_prodL1_le`.
  - Subsection 2.4 (lines 257–264):
    `realizationEGHDist_scaledMetric_self`,
    `realizationEGHDist_separationQuotient_scaledMetric_self`,
    `isGeodesicSegment_boundedCloud_homothety`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_14629

open Filter Metric Set Topology
open scoped ENNReal NNReal

universe u v w z

section HausdorffAndRealizations

/-- Open $r$-neighborhood $U_r(A) = \bigcup_{a \in A} U_r(a)$ of a subset $A \subseteq X$ in a
pseudometric space. -/
def openNeighborhood {X : Type*} [PseudoMetricSpace X] (r : ℝ) (A : Set X) : Set X :=
  ⋃ a ∈ A, Metric.ball a r

/-- Equational unfolding of `openNeighborhood`. -/
theorem openNeighborhood_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (A : Set X) :
    openNeighborhood r A = ⋃ a ∈ A, Metric.ball a r :=
  rfl

/-- Membership characterization for `openNeighborhood`. -/
@[simp, grind =]
theorem mem_openNeighborhood_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {A : Set X} {x : X} :
    x ∈ openNeighborhood r A ↔ ∃ a ∈ A, dist x a < r := by
  simp [openNeighborhood_def]

/-- For any $r \in \mathbb{R}$, `openNeighborhood r A` coincides with `Metric.thickening r A`. -/
theorem openNeighborhood_eq_thickening {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (A : Set X) :
    openNeighborhood r A = Metric.thickening r A := by
  ext x
  rw [mem_openNeighborhood_iff, Metric.mem_thickening_iff]

/-- Distance $d(A, B) = \inf \{|ab| : a \in A, b \in B\}$ between subsets $A, B \subseteq X$ of a
pseudometric space. -/
def setDist {X : Type*} [PseudoMetricSpace X] (A B : Set X) : ℝ :=
  sInf (Set.image2 dist A B)

/-- Equational unfolding of `setDist`. -/
theorem setDist_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    setDist A B = sInf (Set.image2 dist A B) :=
  rfl

section
open PaperLib

/-- For nonempty subsets $A, B \subseteq X$, `setDist A B` equals `(Metric.setEDist A B).toReal`. -/
theorem setDist_eq_toReal_setEDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist A B = (Metric.setEDist A B).toReal := by
  rw [setDist_def, Metric.setEDist_eq_ofReal_sInf hA hB]
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hne : (Set.image2 dist A B).Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hbdd : BddBelow (Set.image2 dist A B) :=
    ⟨0, by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩
  exact (ENNReal.toReal_ofReal (le_csInf hne fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg)).symm

end

private lemma subset_openNeighborhood_of_hausdorffDist_lt {Z : Type*} [PseudoMetricSpace Z]
    {A B : Set Z} (hfin : Metric.hausdorffEDist A B ≠ ⊤) {r : ℝ}
    (hr : Metric.hausdorffDist A B < r) :
    A ⊆ openNeighborhood r B ∧ B ⊆ openNeighborhood r A := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hr hfin
    exact mem_openNeighborhood_iff.mpr ⟨b, hb, hab⟩
  · obtain ⟨a, ha, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hr hfin
    exact mem_openNeighborhood_iff.mpr ⟨a, ha, dist_comm b a ▸ hab⟩

/-- Definition 1 (Hausdorff distance): for subsets $A, B \subseteq Z$ at finite extended
Hausdorff distance, $d_H(A, B) = \inf \{r > 0 : A \subset U_r(B),\, B \subset U_r(A)\}$. -/
theorem hausdorffDist_eq_sInf_openNeighborhood {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ⊆ openNeighborhood r B ∧ B ⊆ openNeighborhood r A} := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ A ⊆ openNeighborhood r B ∧ B ⊆ openNeighborhood r A}
  have hd_nn : 0 ≤ Metric.hausdorffDist A B := Metric.hausdorffDist_nonneg
  have hS_ne : S.Nonempty :=
    ⟨Metric.hausdorffDist A B + 1, by linarith,
      subset_openNeighborhood_of_hausdorffDist_lt hfin (by linarith)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r ⟨hr0, hAB, hBA⟩ ↦ ?_
    rw [openNeighborhood_eq_thickening r] at hAB hBA
    have hed : Metric.hausdorffEDist A B ≤ ENNReal.ofReal r := by
      rw [Metric.hausdorffEDist_eq_iInf_thickening]
      exact iInf₂_le_of_le r hr0 (iInf_le _ ⟨hAB, hBA⟩)
    exact (ENNReal.le_ofReal_iff_toReal_le hfin hr0.le).mp hed
  · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le hS_bdd ?_
    exact ⟨by linarith, subset_openNeighborhood_of_hausdorffDist_lt hfin (by linarith)⟩

/-- Real-valued Gromov–Hausdorff distance $d_{\mathrm{GH}}(X, Y) \in \mathbb{R}_{\ge 0}$ between
metric spaces $X$ and $Y$ (returning $0$ when `Metric.realizationEGHDist X Y = ⊤`). -/
def ghDistReal (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ :=
  (Metric.realizationEGHDist X Y).toReal

/-- Equational unfolding of `ghDistReal`. -/
theorem ghDistReal_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghDistReal X Y = (Metric.realizationEGHDist X Y).toReal :=
  rfl

/-- `ghDistReal X Y` agrees with `(Metric.correspondenceEGHDist X Y).toReal`. -/
theorem ghDistReal_eq_toReal_correspondenceEGHDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    ghDistReal X Y = (Metric.correspondenceEGHDist X Y).toReal := by
  rw [ghDistReal_def, Metric.realizationEGHDist_eq_correspondenceEGHDist]

/-- `ghDistReal X Y` is always nonnegative. -/
theorem ghDistReal_nonneg (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    0 ≤ ghDistReal X Y :=
  ENNReal.toReal_nonneg

/-- When `Metric.realizationEGHDist X Y ≠ ⊤`, `ENNReal.ofReal (ghDistReal X Y)` recovers
`Metric.realizationEGHDist X Y`. -/
theorem ofReal_ghDistReal {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hfin : Metric.realizationEGHDist X Y ≠ ⊤) :
    ENNReal.ofReal (ghDistReal X Y) = Metric.realizationEGHDist X Y :=
  ENNReal.ofReal_toReal hfin

/-- Definition 3 (Gromov–Hausdorff distance via isometric realizations): when
$d_{\mathrm{GH}}(X, Y) < \infty$, $d_{\mathrm{GH}}(X, Y)$ is the infimum of $r \ge 0$ admitting a
realization $(X', Y', Z)$ with $d_H(X', Y') \le r$. -/
theorem ghDistReal_eq_sInf_realization {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hfin : Metric.realizationEGHDist X Y < ⊤) :
    ghDistReal X Y =
      sInf {r : ℝ | 0 ≤ r ∧
        ∃ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r} := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧
    ∃ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r}
  have hS_ne : S.Nonempty := by
    have hlt : (⨅ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y') < ⊤ := by
      rwa [← Metric.realizationEGHDist_eq_iInf_hausdorffEDist]
    obtain ⟨M, hM⟩ := iInf_lt_iff.mp hlt
    exact ⟨(Metric.hausdorffEDist M.X' M.Y').toReal, ENNReal.toReal_nonneg, M,
      (ENNReal.ofReal_toReal hM.ne).ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun r ⟨hr0, M, hM⟩ ↦ ?_
    have hle : Metric.realizationEGHDist X Y ≤ ENNReal.ofReal r := by
      rw [Metric.realizationEGHDist_eq_iInf_hausdorffEDist]
      exact (iInf_le _ M).trans hM
    exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne hr0).mp hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le hS_bdd ?_
    have hr0 : 0 ≤ ghDistReal X Y + ε := by linarith [ghDistReal_nonneg X Y]
    have hlt : (⨅ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y') <
        ENNReal.ofReal (ghDistReal X Y + ε) := by
      rw [← Metric.realizationEGHDist_eq_iInf_hausdorffEDist, ← ofReal_ghDistReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ghDistReal_nonneg X Y])).mpr (by linarith)
    obtain ⟨M, hM⟩ := iInf_lt_iff.mp hlt
    exact ⟨hr0, M, hM.le⟩

end HausdorffAndRealizations

section CorrespondencesAndProposition1

/-- Characterization of `Metric.IsCorrespondence R` (Definition 5) via surjectivity of the
coordinate projections restricted to $R$. -/
theorem isCorrespondence_iff_surjective_fst_snd {X Y : Type*} (R : Set (X × Y)) :
    Metric.IsCorrespondence R ↔
      Function.Surjective (fun p : R ↦ p.1.1) ∧ Function.Surjective (fun p : R ↦ p.1.2) := by
  rw [Metric.isCorrespondence_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h x ↦ let ⟨y, hy⟩ := h x; ⟨⟨(x, y), hy⟩, rfl⟩,
      fun h x ↦ let ⟨⟨⟨x', y⟩, hy⟩, hx⟩ := h x; ⟨y, by dsimp at hx; subst hx; exact hy⟩⟩
  · exact ⟨fun h y ↦ let ⟨x, hx⟩ := h y; ⟨⟨(x, y), hx⟩, rfl⟩,
      fun h y ↦ let ⟨⟨⟨x, y'⟩, hy⟩, hy_eq⟩ := h y; ⟨x, by dsimp at hy_eq; subst hy_eq; exact hy⟩⟩

/-- Proposition 1 (`\label{proposition: distGHformula}`, extended form): for arbitrary metric spaces
$X$ and $Y$, $2 d_{\mathrm{GH}}(X, Y) = \inf \{\mathrm{edis}(R) : R \in \mathcal{R}(X, Y)\}$. -/
theorem two_mul_realizationEGHDist_eq_iInf_edistortion (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    2 * Metric.realizationEGHDist X Y =
      ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R :=
  Metric.two_mul_realizationEGHDist_eq_iInf_edistortion X Y

/-- Proposition 1 (`\label{proposition: distGHformula}`, real-valued form): when
$d_{\mathrm{GH}}(X, Y) < \infty$, $2 d_{\mathrm{GH}}(X, Y)$ equals the infimum of $\mathrm{dis}(R)$
over correspondences $R \in \mathcal{R}(X, Y)$ with finite distortion. -/
theorem two_mul_ghDistReal_eq_sInf_distortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (hfin : Metric.realizationEGHDist X Y < ⊤) :
    2 * ghDistReal X Y =
      sInf {d : ℝ | ∃ R : Set (X × Y),
        Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = d} := by
  let S : Set ℝ := {d : ℝ | ∃ R : Set (X × Y),
    Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ ∧ Metric.distortion R = d}
  have h2fin : 2 * Metric.realizationEGHDist X Y < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin
  have hi_lt : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) < ⊤ := by
    rwa [← two_mul_realizationEGHDist_eq_iInf_edistortion]
  have hS_ne : S.Nonempty := by
    obtain ⟨R, hR⟩ := iInf_lt_iff.mp hi_lt
    obtain ⟨hRc, hRed⟩ := iInf_lt_iff.mp hR
    exact ⟨Metric.distortion R, R, hRc, hRed.ne, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨R, _, _, rfl⟩; exact Metric.distortion_nonneg R⟩
  have h2real : (2 * Metric.realizationEGHDist X Y).toReal = 2 * ghDistReal X Y := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ghDistReal_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨R, hRc, hRed, rfl⟩
    have hle : 2 * Metric.realizationEGHDist X Y ≤ Metric.edistortion R := by
      rw [two_mul_realizationEGHDist_eq_iInf_edistortion]
      exact iInf₂_le R hRc
    rw [← h2real, Metric.distortion_def]
    exact ENNReal.toReal_mono hRed hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hr_pos : 0 < 2 * ghDistReal X Y + ε := by linarith [ghDistReal_nonneg X Y]
    have hlt : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) <
        ENNReal.ofReal (2 * ghDistReal X Y + ε) := by
      rw [← two_mul_realizationEGHDist_eq_iInf_edistortion, ← h2real,
        ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal h2fin.ne]
      exact ENNReal.lt_add_right h2fin.ne (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨R, hR⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hRc, hRed⟩ := iInf_lt_iff.mp hR
    have hRed_ne : Metric.edistortion R ≠ ⊤ := ne_top_of_lt hRed
    refine (csInf_le hS_bdd ⟨R, hRc, hRed_ne, rfl⟩).trans ?_
    rw [Metric.distortion_def]
    exact (ENNReal.le_ofReal_iff_toReal_le hRed_ne hr_pos.le).mp hRed.le

end CorrespondencesAndProposition1

section PseudometricAndClouds

/-- Theorem 1 (reflexivity): $d_{\mathrm{GH}}(X, X) = 0$. -/
@[simp]
theorem ghDistReal_self (X : Type u) [MetricSpace X] : ghDistReal X X = 0 := by
  simp [ghDistReal_def]

/-- Theorem 1 (isometric invariance): isometric metric spaces have zero Gromov–Hausdorff
distance. -/
theorem ghDistReal_eq_zero_of_isometryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) :
    ghDistReal X Y = 0 := by
  rw [ghDistReal_eq_toReal_correspondenceEGHDist,
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv e, ENNReal.toReal_zero]

/-- Theorem 1 (symmetry): $d_{\mathrm{GH}}(X, Y) = d_{\mathrm{GH}}(Y, X)$. -/
theorem ghDistReal_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghDistReal X Y = ghDistReal Y X := by
  rw [ghDistReal_def, ghDistReal_def, Metric.realizationEGHDist_comm]

/-- Theorem 1 (triangle inequality): when $d_{\mathrm{GH}}(X, Y) < \infty$ and
$d_{\mathrm{GH}}(Y, Z) < \infty$,
$d_{\mathrm{GH}}(X, Z) \le d_{\mathrm{GH}}(X, Y) + d_{\mathrm{GH}}(Y, Z)$. -/
theorem ghDistReal_triangle {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (hXY : Metric.realizationEGHDist X Y < ⊤) (hYZ : Metric.realizationEGHDist Y Z < ⊤) :
    ghDistReal X Z ≤ ghDistReal X Y + ghDistReal Y Z := by
  rw [ghDistReal_def, ghDistReal_def, ghDistReal_def, ← ENNReal.toReal_add hXY.ne hYZ.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXY.ne, hYZ.ne⟩)
    (Metric.realizationEGHDist_triangle X Y Z)

/-- Theorem 1 (infinite-distance witness): $d_{\mathrm{GH}}(\Delta_1, \mathbb{R}) = \infty$. -/
theorem realizationEGHDist_punit_real : Metric.realizationEGHDist PUnit ℝ = ⊤ := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact Metric.correspondenceEGHDist_punit_real

/-- Definition 7 (cloud membership $X \in [Y]$): two metric spaces lie in the same
Gromov–Hausdorff cloud if their Gromov–Hausdorff distance is finite. -/
def InSameCloud (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : Prop :=
  Metric.realizationEGHDist X Y < ⊤

/-- Equational unfolding of `InSameCloud`. -/
theorem inSameCloud_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    InSameCloud X Y = (Metric.realizationEGHDist X Y < ⊤) :=
  rfl

/-- Logical characterization of `InSameCloud` via `Metric.correspondenceEGHDist`. -/
@[simp, grind =]
theorem inSameCloud_iff {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    InSameCloud X Y ↔ Metric.correspondenceEGHDist X Y < ⊤ := by
  rw [inSameCloud_def, Metric.realizationEGHDist_eq_correspondenceEGHDist]

/-- A nonempty metric space lies in the bounded cloud $[\Delta_1]$ if and only if it is bounded. -/
theorem inBoundedCloud_iff_boundedSpace {X : Type u} [MetricSpace X] [Nonempty X] :
    InSameCloud X (ULift.{u} PUnit) ↔ BoundedSpace X := by
  rw [inSameCloud_iff, Metric.correspondenceEGHDist_ulift_right,
    Metric.correspondenceEGHDist_punit_lt_top_iff]

end PseudometricAndClouds

section ProductOfCorrespondences

/-- Definition 10 (Cartesian product of correspondences): for $R_1 \subseteq A_1 \times A_2$ and
$R_2 \subseteq B_1 \times B_2$, $R_1 \times R_2 \subseteq (A_1 \times_{\ell^1} B_1) \times
(A_2 \times_{\ell^1} B_2)$ relates $(a_1, b_1)$ to $(a_2, b_2)$ iff $(a_1, a_2) \in R_1$ and
$(b_1, b_2) \in R_2$. -/
def prodCorrespondence {A₁ A₂ B₁ B₂ : Type*}
    (R₁ : Set (A₁ × A₂)) (R₂ : Set (B₁ × B₂)) :
    Set (Metric.ProdL1 A₁ B₁ × Metric.ProdL1 A₂ B₂) :=
  {p | (p.1.fst, p.2.fst) ∈ R₁ ∧ (p.1.snd, p.2.snd) ∈ R₂}

/-- Equational unfolding of `prodCorrespondence`. -/
theorem prodCorrespondence_def {A₁ A₂ B₁ B₂ : Type*}
    (R₁ : Set (A₁ × A₂)) (R₂ : Set (B₁ × B₂)) :
    prodCorrespondence R₁ R₂ =
      {p | (p.1.fst, p.2.fst) ∈ R₁ ∧ (p.1.snd, p.2.snd) ∈ R₂} :=
  rfl

/-- Membership characterization for `prodCorrespondence`. -/
@[simp, grind =]
theorem mem_prodCorrespondence_iff {A₁ A₂ B₁ B₂ : Type*}
    {R₁ : Set (A₁ × A₂)} {R₂ : Set (B₁ × B₂)}
    {p : Metric.ProdL1 A₁ B₁ × Metric.ProdL1 A₂ B₂} :
    p ∈ prodCorrespondence R₁ R₂ ↔ (p.1.fst, p.2.fst) ∈ R₁ ∧ (p.1.snd, p.2.snd) ∈ R₂ :=
  Iff.rfl

/-- Lemma 1(1): the Cartesian product of two
correspondences is a correspondence between the $\ell^1$-product spaces. -/
theorem isCorrespondence_prodCorrespondence {A₁ A₂ B₁ B₂ : Type*}
    {R₁ : Set (A₁ × A₂)} {R₂ : Set (B₁ × B₂)}
    (h₁ : Metric.IsCorrespondence R₁) (h₂ : Metric.IsCorrespondence R₂) :
    Metric.IsCorrespondence (prodCorrespondence R₁ R₂) := by
  refine ⟨fun ⟨a₁, b₁⟩ ↦ ?_, fun ⟨a₂, b₂⟩ ↦ ?_⟩
  · obtain ⟨a₂, ha⟩ := h₁.1 a₁
    obtain ⟨b₂, hb⟩ := h₂.1 b₁
    exact ⟨⟨a₂, b₂⟩, ha, hb⟩
  · obtain ⟨a₁, ha⟩ := h₁.2 a₂
    obtain ⟨b₁, hb⟩ := h₂.2 b₂
    exact ⟨⟨a₁, b₁⟩, ha, hb⟩

/-- Lemma 1(2) (`\label{lemma: cartesianproductofcorrespondences}`, extended form):
$\mathrm{edis}(R_1 \times R_2) \le \mathrm{edis}(R_1) + \mathrm{edis}(R_2)$. -/
theorem edistortion_prodCorrespondence_le {A₁ A₂ B₁ B₂ : Type*}
    [PseudoMetricSpace A₁] [PseudoMetricSpace A₂] [PseudoMetricSpace B₁] [PseudoMetricSpace B₂]
    (R₁ : Set (A₁ × A₂)) (R₂ : Set (B₁ × B₂)) :
    Metric.edistortion (prodCorrespondence R₁ R₂) ≤
      Metric.edistortion R₁ + Metric.edistortion R₂ := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨ha, hb⟩ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ ⟨ha', hb'⟩
  have habs :
      |(dist a₁ a₁' + dist b₁ b₁') - (dist a₂ a₂' + dist b₂ b₂')| ≤
        |dist a₁ a₁' - dist a₂ a₂'| + |dist b₁ b₁' - dist b₂ b₂'| := by
    have hsplit :
        (dist a₁ a₁' + dist b₁ b₁') - (dist a₂ a₂' + dist b₂ b₂') =
          (dist a₁ a₁' - dist a₂ a₂') + (dist b₁ b₁' - dist b₂ b₂') := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  calc
    edist (dist (⟨a₁, b₁⟩ : Metric.ProdL1 A₁ B₁) ⟨a₁', b₁'⟩)
        (dist (⟨a₂, b₂⟩ : Metric.ProdL1 A₂ B₂) ⟨a₂', b₂'⟩)
      = ENNReal.ofReal |(dist a₁ a₁' + dist b₁ b₁') - (dist a₂ a₂' + dist b₂ b₂')| := by
        rw [edist_dist, Real.dist_eq, Metric.ProdL1.dist_eq, Metric.ProdL1.dist_eq]
    _ ≤ ENNReal.ofReal (|dist a₁ a₁' - dist a₂ a₂'| + |dist b₁ b₁' - dist b₂ b₂'|) :=
        ENNReal.ofReal_le_ofReal habs
    _ = edist (dist a₁ a₁') (dist a₂ a₂') + edist (dist b₁ b₁') (dist b₂ b₂') := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), edist_dist, edist_dist,
          Real.dist_eq, Real.dist_eq]
    _ ≤ Metric.edistortion R₁ + Metric.edistortion R₂ :=
        add_le_add (Metric.edist_dist_le_edistortion ha ha')
          (Metric.edist_dist_le_edistortion hb hb')

/-- Lemma 1(2) (`\label{lemma: cartesianproductofcorrespondences}`, real-valued form): when
$R_1$ and $R_2$ have finite distortion, $\mathrm{dis}(R_1 \times R_2) \le \mathrm{dis}(R_1) +
\mathrm{dis}(R_2)$. -/
theorem distortion_prodCorrespondence_le {A₁ A₂ B₁ B₂ : Type*}
    [PseudoMetricSpace A₁] [PseudoMetricSpace A₂] [PseudoMetricSpace B₁] [PseudoMetricSpace B₂]
    {R₁ : Set (A₁ × A₂)} {R₂ : Set (B₁ × B₂)}
    (h₁ : Metric.edistortion R₁ ≠ ⊤) (h₂ : Metric.edistortion R₂ ≠ ⊤) :
    Metric.distortion (prodCorrespondence R₁ R₂) ≤
      Metric.distortion R₁ + Metric.distortion R₂ := by
  rw [Metric.distortion_def, Metric.distortion_def, Metric.distortion_def,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
    (edistortion_prodCorrespondence_le R₁ R₂)

private lemma exists_correspondence_edistortion_div_two_lt {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ≥0} (hε : 0 < ε)
    (hfin : Metric.correspondenceEGHDist X Y ≠ ⊤) :
    ∃ R : Set (X × Y), Metric.IsCorrespondence R ∧
      Metric.edistortion R / 2 < Metric.correspondenceEGHDist X Y + (ε : ℝ≥0∞) / 2 := by
  have h2fin : 2 * Metric.correspondenceEGHDist X Y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  rw [Metric.correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at h2fin
  have hlt : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) <
      2 * Metric.correspondenceEGHDist X Y + (ε : ℝ≥0∞) := by
    rw [Metric.correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.lt_add_right h2fin (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hRc, hRed⟩ := iInf_lt_iff.mp hR
  refine ⟨R, hRc, ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), add_mul,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
  exact hRed

/-- Lemma 2 (`\label{correctprod}`, extended form): for arbitrary metric spaces $A_1, A_2, B_1,
B_2$, $d_{\mathrm{GH}}(A_1 \times_{\ell^1} B_1, A_2 \times_{\ell^1} B_2) \le
d_{\mathrm{GH}}(A_1, A_2) + d_{\mathrm{GH}}(B_1, B_2)$. -/
theorem realizationEGHDist_prodL1_le {A₁ : Type u} {A₂ : Type v} {B₁ : Type w} {B₂ : Type z}
    [MetricSpace A₁] [MetricSpace A₂] [MetricSpace B₁] [MetricSpace B₂] :
    Metric.realizationEGHDist (Metric.ProdL1 A₁ B₁) (Metric.ProdL1 A₂ B₂) ≤
      Metric.realizationEGHDist A₁ A₂ + Metric.realizationEGHDist B₁ B₂ := by
  simp only [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  by_cases hA : Metric.correspondenceEGHDist A₁ A₂ = ⊤
  · simp [hA]
  by_cases hB : Metric.correspondenceEGHDist B₁ B₂ = ⊤
  · simp [hB]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_correspondence_edistortion_div_two_lt hε hA
  obtain ⟨R₂, hR₂, hd₂⟩ := exists_correspondence_edistortion_div_two_lt hε hB
  have hprod_le : Metric.correspondenceEGHDist (Metric.ProdL1 A₁ B₁) (Metric.ProdL1 A₂ B₂) ≤
      Metric.edistortion (prodCorrespondence R₁ R₂) / 2 := by
    rw [Metric.correspondenceEGHDist_def]
    exact ENNReal.div_le_div_right
      (iInf₂_le (prodCorrespondence R₁ R₂) (isCorrespondence_prodCorrespondence hR₁ hR₂)) 2
  have hdiv :
      (Metric.edistortion R₁ + Metric.edistortion R₂) / 2 =
        Metric.edistortion R₁ / 2 + Metric.edistortion R₂ / 2 := by
    simp only [div_eq_mul_inv, add_mul]
  calc
    Metric.correspondenceEGHDist (Metric.ProdL1 A₁ B₁) (Metric.ProdL1 A₂ B₂)
      ≤ Metric.edistortion (prodCorrespondence R₁ R₂) / 2 := hprod_le
    _ ≤ (Metric.edistortion R₁ + Metric.edistortion R₂) / 2 :=
        ENNReal.div_le_div_right (edistortion_prodCorrespondence_le R₁ R₂) 2
    _ = Metric.edistortion R₁ / 2 + Metric.edistortion R₂ / 2 := hdiv
    _ ≤ (Metric.correspondenceEGHDist A₁ A₂ + (ε : ℝ≥0∞) / 2) +
          (Metric.correspondenceEGHDist B₁ B₂ + (ε : ℝ≥0∞) / 2) :=
        add_le_add hd₁.le hd₂.le
    _ = (Metric.correspondenceEGHDist A₁ A₂ + Metric.correspondenceEGHDist B₁ B₂) +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
        ac_rfl
    _ = Metric.correspondenceEGHDist A₁ A₂ + Metric.correspondenceEGHDist B₁ B₂ + (ε : ℝ≥0∞) := by
        rw [ENNReal.add_halves]

/-- Lemma 2 (`\label{correctprod}`, real-valued cloud form): for $A_1, A_2 \in [X]$ and
$B_1, B_2 \in [Y]$, $d_{\mathrm{GH}}(A_1 \times_{\ell^1} B_1, A_2 \times_{\ell^1} B_2) \le
d_{\mathrm{GH}}(A_1, A_2) + d_{\mathrm{GH}}(B_1, B_2)$. -/
theorem ghDistReal_prodL1_le {X : Type*} {Y : Type*}
    {A₁ : Type u} {A₂ : Type v} {B₁ : Type w} {B₂ : Type z}
    [MetricSpace X] [MetricSpace Y]
    [MetricSpace A₁] [MetricSpace A₂] [MetricSpace B₁] [MetricSpace B₂]
    (hA₁ : InSameCloud A₁ X) (hA₂ : InSameCloud A₂ X)
    (hB₁ : InSameCloud B₁ Y) (hB₂ : InSameCloud B₂ Y) :
    ghDistReal (Metric.ProdL1 A₁ B₁) (Metric.ProdL1 A₂ B₂) ≤
      ghDistReal A₁ A₂ + ghDistReal B₁ B₂ := by
  have hA12 : Metric.realizationEGHDist A₁ A₂ ≠ ⊤ := by
    have h2 : Metric.realizationEGHDist X A₂ < ⊤ := by
      rwa [Metric.realizationEGHDist_comm]
    exact ((Metric.realizationEGHDist_triangle A₁ X A₂).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hA₁, h2⟩)).ne
  have hB12 : Metric.realizationEGHDist B₁ B₂ ≠ ⊤ := by
    have h2 : Metric.realizationEGHDist Y B₂ < ⊤ := by
      rwa [Metric.realizationEGHDist_comm]
    exact ((Metric.realizationEGHDist_triangle B₁ Y B₂).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hB₁, h2⟩)).ne
  rw [ghDistReal_def, ghDistReal_def, ghDistReal_def, ← ENNReal.toReal_add hA12 hB12]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA12, hB12⟩) realizationEGHDist_prodL1_le

end ProductOfCorrespondences

section BoundedScalingGeodesic

/-- Theorem 2 (`\label{theorem: geodesicinboundedspaces}`, positive-scale form): for a bounded
metric space $X$ and $t_1, t_2 > 0$,
$d_{\mathrm{GH}}(t_1 X, t_2 X) = \frac{|t_1 - t_2|}{2} \mathrm{diam}\,X$. -/
theorem realizationEGHDist_scaledMetric_self {X : Type u} [MetricSpace X] [BoundedSpace X]
    (t₁ t₂ : ℝ≥0) [NeZero t₁] [NeZero t₂] :
    Metric.realizationEGHDist (Metric.ScaledMetric t₁ X) (Metric.ScaledMetric t₂ X) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact Metric.correspondenceEGHDist_scaledMetric_self t₁ t₂

/-- Theorem 2 (`\label{theorem: geodesicinboundedspaces}`, all $t_1, t_2 \ge 0$ via metric
identification at $0$): $d_{\mathrm{GH}}(t_1 X, t_2 X) = \frac{|t_1 - t_2|}{2} \mathrm{diam}\,X$. -/
theorem realizationEGHDist_separationQuotient_scaledMetric_self {X : Type u} [MetricSpace X]
    [BoundedSpace X] (t₁ t₂ : ℝ≥0) :
    Metric.realizationEGHDist (SeparationQuotient (Metric.ScaledMetric t₁ X))
        (SeparationQuotient (Metric.ScaledMetric t₂ X)) =
      ENNReal.ofReal (|(t₁ : ℝ) - (t₂ : ℝ)| * Metric.diam (Set.univ : Set X) / 2) := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
    Metric.correspondenceEGHDist_eq_of_zero_left
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_eq_of_zero_right
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_scaledMetric_self t₁ t₂]

/-- Theorem 2 (`\label{theorem: geodesicinboundedspaces}`, geodesic curve in $[\Delta_1]$): for
any bounded space class $A \in [\Delta_1]$ and $a, b \ge 0$, the rescaling curve $t \mapsto tA$
is a geodesic segment in `Metric.BoundedGHCloud`. -/
theorem isGeodesicSegment_boundedCloud_homothety (A : Metric.BoundedGHCloud.{u}) (a b : ℝ≥0) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ Metric.BoundedGHCloud.homothety (A, ((1 - t) * (a : ℝ) + t * (b : ℝ)).toNNReal))
      (Metric.BoundedGHCloud.homothety (A, a)) (Metric.BoundedGHCloud.homothety (A, b)) :=
  Metric.BoundedGHCloud.isGeodesicSegment_homothety_of_scales A a b

end BoundedScalingGeodesic

end Papers.arxiv_2504_14629
