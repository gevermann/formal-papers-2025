module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16999.ElasticityEnergy
public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.SplineLayer

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Heterogeneous Perforated Plate and Biaxial Symmetry Reduction

Formalization of Section 5.2 (`\label{fig:heterogeneous_plate_model}`, lines 835–958) of Yanpeng
Gong, Yida He, Yue Mei,
Xiaoying Zhuang, Fei Qin, and Timon Rabczuk, *Physics-Informed Kolmogorov-Arnold Networks for
multi-material elasticity problems in electronic packaging*
(`PIKAN_manuscritp.tex`, `arXiv:2508.16999`,
*Applied Mathematical Modelling* **156** (2026), 116793), verified under standard Lean axioms:

- **Full and quarter-plate geometry, boundary segments, and material partition**:
  full perforated square `plateFullDomain` and first-quadrant quarter-plate `plateQuarterDomain`,
  quarter-plate boundary subsets (`plateQuarterLeftEdge`, `plateQuarterBottomEdge`,
  `plateQuarterRightEdge`, `plateQuarterHoleBoundary`), circular material interface partition
  (`plateInnerRegion`, `plateOuterRegion`) at `R₁ = 5`, `R₂ = 13`, `L = 21`, admissibility of
  Material 1 (`E₁ = 10,000` MPa, `ν₁ = 0.3`) and Material 2 (`E₂ = 1,000` MPa, `ν₂ = 0.4`),
  uniform tensile traction vector `plateTractionVec Tbar = !₂[Tbar, 0]` (`\bar{T} = 120` N/mm), and
  two-material potential energy additivity `plateQuarter_potentialEnergyLoss_eq_sum` via
  `multiMaterialPotentialEnergy_eq_sum`.
- **Diagonal analysis ray, hard symmetry masking, and four-quadrant parity reflection**:
  `θ = 45°` diagonal ray parametrization `plateDiagonalRay`, split-component symmetry distance mask
  `plateSymmetryMask` enforcing `u_x(0, y) = 0` and `u_y(x, 0) = 0` for arbitrary networks,
  biaxial coordinate reflections `reflectX` and `reflectY`, continuous four-quadrant parity
  extension `biaxialSymmetricDisp`, and exact four-quadrant `lameStrainEnergyDensity` invariance
  (`lameStrainEnergyDensity_biaxialSymmetricDisp_reflect`).
- **KAN and CENN parameter accounting**:
  verification of the `[2, 5, 5, 5, 2]` KAN parameter count (`1,750` at `G = 20`, `k = 3`)
  alongside the CENN subdomain MLP parameter-count clarification (`4,802` per
  `[2, 30, 30, 30, 30, 30, 30, 2]` MLP versus `9,604` across two subdomain MLPs).

## Main declarations

- `Papers.arxiv_2508_16999.plateFullDomain`, `Papers.arxiv_2508_16999.plateQuarterDomain`,
  `Papers.arxiv_2508_16999.plateQuarterLeftEdge`,
  `Papers.arxiv_2508_16999.plateQuarterBottomEdge`,
  `Papers.arxiv_2508_16999.plateQuarterRightEdge`,
  `Papers.arxiv_2508_16999.plateQuarterHoleBoundary`,
  `Papers.arxiv_2508_16999.plateInnerRegion`, `Papers.arxiv_2508_16999.plateOuterRegion`,
  `Papers.arxiv_2508_16999.plateMat1Moduli`, `Papers.arxiv_2508_16999.plateMat2Moduli`,
  `Papers.arxiv_2508_16999.plateTractionVec`,
  `Papers.arxiv_2508_16999.plateQuarter_potentialEnergyLoss_eq_sum`,
  `Papers.arxiv_2508_16999.plateDiagonalRay`, `Papers.arxiv_2508_16999.plateSymmetryMask`,
  `Papers.arxiv_2508_16999.reflectX`, `Papers.arxiv_2508_16999.reflectY`,
  `Papers.arxiv_2508_16999.biaxialSymmetricDisp`,
  `Papers.arxiv_2508_16999.continuous_biaxialSymmetricDisp`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity_reflectX`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity_reflectY`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity_biaxialSymmetricDisp_reflect`,
  `Papers.arxiv_2508_16999.plate_kan_paramCount`,
  `Papers.arxiv_2508_16999.cennPlateSubdomainMLP`,
  `Papers.arxiv_2508_16999.paramCount_cennPlateSubdomainMLP`,
  `Papers.arxiv_2508_16999.two_subdomain_cenn_paramCount_eq_9604`.

## Formalization notes

- **Section 5.2, line 860 (`arXiv:2508.16999`) — CENN parameter-count note**: Line 860 states
  that in CENN, each of the two material domains employs a separate MLP with `6` hidden layers of
  `30` neurons (`[2, 30, 30, 30, 30, 30, 30, 2]`), `"totaling 4,802 trainable parameters"`. A
  single such MLP has `30 * 3 + 5 * (30 * 31) + 2 * 31 = 4,802` parameters
  (`paramCount_cennPlateSubdomainMLP`), whereas the two-subdomain CENN pair has
  `2 * 4,802 = 9,604` total trainable parameters (`two_subdomain_cenn_paramCount_eq_9604`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16999

open MeasureTheory Metric Set
open PaperLib

section PerforatedPlate

/-- Full perforated square plate `[-L, L]² \ B(0, R₁)` with central circular hole of radius `R₁`. -/
def plateFullDomain (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ L ∧ |x 1| ≤ L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2}

theorem plateFullDomain_def (L R1 : ℝ) :
    plateFullDomain L R1 = {x | |x 0| ≤ L ∧ |x 1| ≤ L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2} := rfl

@[simp, grind =] lemma mem_plateFullDomain_iff {L R1 : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateFullDomain L R1 ↔ |x 0| ≤ L ∧ |x 1| ≤ L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2 := Iff.rfl

/-- First-quadrant quarter-plate `[0, L]² \ B(0, R₁)` analyzed by biaxial symmetry reduction. -/
def plateQuarterDomain (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2}

theorem plateQuarterDomain_def (L R1 : ℝ) :
    plateQuarterDomain L R1 = {x | x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2} := rfl

@[simp, grind =] lemma mem_plateQuarterDomain_iff {L R1 : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateQuarterDomain L R1 ↔ x 0 ∈ Set.Icc 0 L ∧ x 1 ∈ Set.Icc 0 L ∧ R1 ^ 2 ≤ ‖x‖ ^ 2 :=
  Iff.rfl

/-- Inclusion of `plateQuarterDomain L R1` in `plateFullDomain L R1`. -/
theorem plateQuarterDomain_subset_plateFullDomain (L R1 : ℝ) :
    plateQuarterDomain L R1 ⊆ plateFullDomain L R1 := by
  rintro x ⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩, hr⟩
  exact ⟨abs_le.mpr ⟨by linarith, hxL⟩, abs_le.mpr ⟨by linarith, hyL⟩, hr⟩

/-- Left symmetry edge `{x ∈ plateQuarterDomain L R1 | x 0 = 0}` (`x = 0`, `y ∈ [R₁, L]`). -/
def plateQuarterLeftEdge (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | x 0 = 0}

theorem plateQuarterLeftEdge_def (L R1 : ℝ) :
    plateQuarterLeftEdge L R1 = {x ∈ plateQuarterDomain L R1 | x 0 = 0} := rfl

@[simp, grind =] lemma mem_plateQuarterLeftEdge_iff {L R1 : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateQuarterLeftEdge L R1 ↔ x ∈ plateQuarterDomain L R1 ∧ x 0 = 0 := Iff.rfl

/-- Bottom symmetry edge `{x ∈ plateQuarterDomain L R1 | x 1 = 0}` (`y = 0`, `x ∈ [R₁, L]`). -/
def plateQuarterBottomEdge (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | x 1 = 0}

theorem plateQuarterBottomEdge_def (L R1 : ℝ) :
    plateQuarterBottomEdge L R1 = {x ∈ plateQuarterDomain L R1 | x 1 = 0} := rfl

@[simp, grind =] lemma mem_plateQuarterBottomEdge_iff {L R1 : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateQuarterBottomEdge L R1 ↔ x ∈ plateQuarterDomain L R1 ∧ x 1 = 0 := Iff.rfl

/-- Loaded right boundary `{x ∈ plateQuarterDomain L R1 | x 0 = L}` (`x = L`, `y ∈ [0, L]`). -/
def plateQuarterRightEdge (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | x 0 = L}

theorem plateQuarterRightEdge_def (L R1 : ℝ) :
    plateQuarterRightEdge L R1 = {x ∈ plateQuarterDomain L R1 | x 0 = L} := rfl

@[simp, grind =] lemma mem_plateQuarterRightEdge_iff {L R1 : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateQuarterRightEdge L R1 ↔ x ∈ plateQuarterDomain L R1 ∧ x 0 = L := Iff.rfl

/-- Traction-free central circular hole arc `{x ∈ plateQuarterDomain L R1 | ‖x‖² = R₁²}`. -/
def plateQuarterHoleBoundary (L R1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | ‖x‖ ^ 2 = R1 ^ 2}

theorem plateQuarterHoleBoundary_def (L R1 : ℝ) :
    plateQuarterHoleBoundary L R1 = {x ∈ plateQuarterDomain L R1 | ‖x‖ ^ 2 = R1 ^ 2} := rfl

@[simp, grind =] lemma mem_plateQuarterHoleBoundary_iff {L R1 : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ plateQuarterHoleBoundary L R1 ↔ x ∈ plateQuarterDomain L R1 ∧ ‖x‖ ^ 2 = R1 ^ 2 :=
  Iff.rfl

private lemma euclid2_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma euclid2_norm_sq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Explicit coordinate characterizations of the left, bottom, and right quarter-plate edges when
`0 ≤ R1 ≤ L`. -/
theorem plateQuarterEdges_iff_Icc {L R1 : ℝ} (hR1 : 0 ≤ R1) (hR1L : R1 ≤ L)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ plateQuarterLeftEdge L R1 ↔ x 0 = 0 ∧ x 1 ∈ Set.Icc R1 L) ∧
      (x ∈ plateQuarterBottomEdge L R1 ↔ x 1 = 0 ∧ x 0 ∈ Set.Icc R1 L) ∧
      (x ∈ plateQuarterRightEdge L R1 ↔ x 0 = L ∧ x 1 ∈ Set.Icc 0 L) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_plateQuarterLeftEdge_iff, mem_plateQuarterDomain_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, ⟨hy0, hyL⟩, hr⟩, hx0⟩
      rw [euclid2_norm_sq_coords, hx0] at hr
      have hyR : R1 ≤ x 1 := by nlinarith
      exact ⟨hx0, hyR, hyL⟩
    · rintro ⟨hx0, hyR, hyL⟩
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, hyL⟩, ?_⟩, hx0⟩
      rw [euclid2_norm_sq_coords, hx0]
      nlinarith
  · simp only [mem_plateQuarterBottomEdge_iff, mem_plateQuarterDomain_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hx0, hxL⟩, _, hr⟩, hy0⟩
      rw [euclid2_norm_sq_coords, hy0] at hr
      have hxR : R1 ≤ x 0 := by nlinarith
      exact ⟨hy0, hxR, hxL⟩
    · rintro ⟨hy0, hxR, hxL⟩
      refine ⟨⟨⟨by linarith, hxL⟩, ⟨by linarith, by linarith⟩, ?_⟩, hy0⟩
      rw [euclid2_norm_sq_coords, hy0]
      nlinarith
  · simp only [mem_plateQuarterRightEdge_iff, mem_plateQuarterDomain_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, hy, _⟩, hxL⟩
      exact ⟨hxL, hy⟩
    · rintro ⟨hxL, hy0, hyL⟩
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨hy0, hyL⟩, ?_⟩, hxL⟩
      rw [euclid2_norm_sq_coords, hxL]
      nlinarith [sq_nonneg (x 1)]

/-- Incidence of the hole endpoints `(R₁, 0)` and `(0, R₁)` with the symmetry edges and strict
disjointness of the hole arc from the loaded right edge when `0 ≤ R1 < L`. -/
theorem plateQuarter_boundary_incidence {L R1 : ℝ} (hR1 : 0 ≤ R1) (hR1L : R1 < L) :
    WithLp.toLp 2 ![R1, 0] ∈ plateQuarterBottomEdge L R1 ∩ plateQuarterHoleBoundary L R1 ∧
      WithLp.toLp 2 ![0, R1] ∈ plateQuarterLeftEdge L R1 ∩ plateQuarterHoleBoundary L R1 ∧
      Disjoint (plateQuarterHoleBoundary L R1) (plateQuarterRightEdge L R1) := by
  have hL0 : 0 ≤ L := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Set.disjoint_left.mpr fun x hh hr ↦ ?_⟩
  · simp [mem_plateQuarterBottomEdge_iff, mem_plateQuarterDomain_iff, euclid2_norm_sq, hR1,
      hR1L.le, hL0]
  · simp [mem_plateQuarterHoleBoundary_iff, mem_plateQuarterDomain_iff, euclid2_norm_sq, hR1,
      hR1L.le, hL0]
  · simp [mem_plateQuarterLeftEdge_iff, mem_plateQuarterDomain_iff, euclid2_norm_sq, hR1,
      hR1L.le, hL0]
  · simp [mem_plateQuarterHoleBoundary_iff, mem_plateQuarterDomain_iff, euclid2_norm_sq, hR1,
      hR1L.le, hL0]
  · have hnorm : ‖x‖ ^ 2 = R1 ^ 2 := hh.2
    have hxL : x 0 = L := hr.2
    have hy0 : 0 ≤ x 1 := hr.1.2.1.1
    rw [euclid2_norm_sq_coords, hxL] at hnorm
    nlinarith [sq_nonneg (x 1)]

/-- Inner Material 1 annular sector `{x ∈ plateQuarterDomain L R1 | ‖x‖² ≤ R₂²}`. -/
def plateInnerRegion (L R1 R2 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | ‖x‖ ^ 2 ≤ R2 ^ 2}

/-- Outer Material 2 region `{x ∈ plateQuarterDomain L R1 | R₂² < ‖x‖²}`. -/
def plateOuterRegion (L R1 R2 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ plateQuarterDomain L R1 | R2 ^ 2 < ‖x‖ ^ 2}

/-- Disjointness of `plateInnerRegion` and `plateOuterRegion`. -/
theorem disjoint_plateInnerRegion_plateOuterRegion (L R1 R2 : ℝ) :
    Disjoint (plateInnerRegion L R1 R2) (plateOuterRegion L R1 R2) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.2

/-- Exact partition of `plateQuarterDomain L R1` into inner and outer material subdomains. -/
theorem plateInnerRegion_union_plateOuterRegion (L R1 R2 : ℝ) :
    plateInnerRegion L R1 R2 ∪ plateOuterRegion L R1 R2 = plateQuarterDomain L R1 := by
  ext x
  simp only [Set.mem_union, plateInnerRegion, plateOuterRegion, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (le_or_gt (‖x‖ ^ 2) (R2 ^ 2)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩

/-- Nonemptiness of both material subdomains when `0 ≤ R1 ≤ R2 < L`. -/
theorem plateRegions_nonempty {L R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2) (hR2L : R2 < L) :
    (plateInnerRegion L R1 R2).Nonempty ∧ (plateOuterRegion L R1 R2).Nonempty := by
  refine ⟨⟨WithLp.toLp 2 ![R1, 0], ?_⟩, ⟨WithLp.toLp 2 ![L, 0], ?_⟩⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Set.mem_Icc, Matrix.cons_val_zero]; exact ⟨hR1, by linarith⟩
    · simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨le_rfl, by linarith⟩
    · rw [euclid2_norm_sq]; nlinarith
    · rw [euclid2_norm_sq]; nlinarith
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Set.mem_Icc, Matrix.cons_val_zero]; exact ⟨by linarith, le_rfl⟩
    · simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨le_rfl, by linarith⟩
    · rw [euclid2_norm_sq]; nlinarith
    · rw [euclid2_norm_sq]; nlinarith

private lemma measurableSet_plateQuarterDomain (L R1 : ℝ) :
    MeasurableSet (plateQuarterDomain L R1) := by
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 L} :=
    measurableSet_Icc.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Icc 0 L} :=
    measurableSet_Icc.preimage ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).measurable
  have h3 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | R1 ^ 2 ≤ ‖x‖ ^ 2} :=
    isClosed_le continuous_const (continuous_norm.pow 2) |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma measurableSet_plateInnerRegion (L R1 R2 : ℝ) :
    MeasurableSet (plateInnerRegion L R1 R2) :=
  (measurableSet_plateQuarterDomain L R1).inter
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet

private lemma measurableSet_plateOuterRegion (L R1 R2 : ℝ) :
    MeasurableSet (plateOuterRegion L R1 R2) :=
  (measurableSet_plateQuarterDomain L R1).inter
    (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet

/-- Inner stiffer Material 1 moduli (`E₁ = 10,000` MPa, `ν₁ = 0.3`). -/
def plateMat1Moduli : IsotropicModuli := ⟨10000, 3 / 10⟩

/-- Outer softer Material 2 moduli (`E₂ = 1,000` MPa, `ν₂ = 0.4`). -/
def plateMat2Moduli : IsotropicModuli := ⟨1000, 4 / 10⟩

/-- Plane-stress and three-dimensional admissibility of both perforated-plate materials. -/
theorem admissible_plateMaterials :
    plateMat1Moduli.IsPlaneStressAdmissible ∧ plateMat1Moduli.IsThreeDimAdmissible ∧
      plateMat2Moduli.IsPlaneStressAdmissible ∧ plateMat2Moduli.IsThreeDimAdmissible := by
  simp only [IsotropicModuli.isPlaneStressAdmissible_iff,
    IsotropicModuli.isThreeDimAdmissible_iff, plateMat1Moduli, plateMat2Moduli]
  norm_num

/-- Uniform horizontal tensile traction vector `!₂[Tbar, 0]` applied to the right boundary of the
quarter-plate (`\bar{T} = 120` N/mm in Section 5.2). -/
def plateTractionVec (Tbar : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Tbar, 0]

theorem plateTractionVec_def (Tbar : ℝ) :
    plateTractionVec Tbar = WithLp.toLp 2 ![Tbar, 0] := rfl

@[simp, grind =] lemma plateTractionVec_zero (Tbar : ℝ) :
    (plateTractionVec Tbar) 0 = Tbar := rfl

@[simp, grind =] lemma plateTractionVec_one (Tbar : ℝ) :
    (plateTractionVec Tbar) 1 = 0 := rfl

/-- Benchmark evaluation of `plateTractionVec 120` (`\bar{T} = 120` N/mm). -/
theorem plateTractionVec_benchmark :
    (plateTractionVec 120) 0 = 120 ∧ (plateTractionVec 120) 1 = 0 ∧
      ‖plateTractionVec 120‖ = 120 := by
  refine ⟨rfl, rfl, ?_⟩
  have hsq : ‖plateTractionVec 120‖ ^ 2 = (120 : ℝ) ^ 2 := by
    rw [plateTractionVec_def, euclid2_norm_sq]; ring
  nlinarith [norm_nonneg (plateTractionVec 120)]

/-- **Two-material potential energy additivity on the quarter-plate**: across
`plateQuarterDomain L R1 = plateInnerRegion L R1 R2 ∪ plateOuterRegion L R1 R2` with natural
boundary `plateQuarterRightEdge L R1`, the Deep Energy Method potential energy loss decomposes
exactly into the sum of Material 1 and Material 2 internal strain energies minus external tensile
work (`multiMaterialPotentialEnergy_eq_sum`). -/
theorem plateQuarter_potentialEnergyLoss_eq_sum
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    {lamField muField : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (L R1 R2 : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hint₁ : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (plateInnerRegion L R1 R2) μ)
    (hint₂ : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (plateOuterRegion L R1 R2) μ) :
    potentialEnergyLoss μ ν lamField muField pBar
        (plateQuarterDomain L R1) (plateQuarterRightEdge L R1) u =
      internalStrainEnergy μ lamField muField (plateInnerRegion L R1 R2) u +
        internalStrainEnergy μ lamField muField (plateOuterRegion L R1 R2) u -
        externalWork ν pBar (plateQuarterRightEdge L R1) u := by
  let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![plateInnerRegion L R1 R2, plateOuterRegion L R1 R2]
  have hunion : (⋃ i : Fin 2, Ωs i) = plateQuarterDomain L R1 := by
    rw [← plateInnerRegion_union_plateOuterRegion L R1 R2]
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
    rfl
  have hmeas : ∀ i : Fin 2, NullMeasurableSet (Ωs i) μ := by
    intro i
    fin_cases i
    · exact (measurableSet_plateInnerRegion L R1 R2).nullMeasurableSet
    · exact (measurableSet_plateOuterRegion L R1 R2).nullMeasurableSet
  have hdisj : Pairwise (fun i j ↦ AEDisjoint μ (Ωs i) (Ωs j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (disjoint_plateInnerRegion_plateOuterRegion L R1 R2).aedisjoint
    · exact (disjoint_plateInnerRegion_plateOuterRegion L R1 R2).symm.aedisjoint
    · exact absurd rfl hij
  have hint : ∀ i : Fin 2, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (Ωs i) μ := by
    intro i; fin_cases i <;> assumption
  rw [← hunion, multiMaterialPotentialEnergy_eq_sum hmeas hdisj u hint, Fin.sum_univ_two]
  rfl

/-- Diagonal ray `t ↦ (t / √2, t / √2)` at `θ = 45°` across the quarter-plate. -/
noncomputable def plateDiagonalRay (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t / Real.sqrt 2, t / Real.sqrt 2]

theorem plateDiagonalRay_def (t : ℝ) :
    plateDiagonalRay t = WithLp.toLp 2 ![t / Real.sqrt 2, t / Real.sqrt 2] := rfl

/-- Exact radial distance `‖plateDiagonalRay t‖² = t²` along the `θ = 45°` ray. -/
@[simp, grind =] theorem norm_sq_plateDiagonalRay (t : ℝ) :
    ‖plateDiagonalRay t‖ ^ 2 = t ^ 2 := by
  rw [plateDiagonalRay_def, euclid2_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Benchmark `θ = 45°` ray crossings on `[21, 5, 13]`: `t = 5` lies on the hole edge in
Material 1, `t = 13` lies on the circular interface `‖x‖ = 13`, and the outer corner
`t = 21 * √2` (`(21, 21)`) lies in Material 2. -/
theorem plateDiagonalRay_benchmarks :
    plateDiagonalRay 5 ∈ plateInnerRegion 21 5 13 ∧
      plateDiagonalRay 13 ∈ plateInnerRegion 21 5 13 ∧
      ‖plateDiagonalRay 13‖ ^ 2 = 13 ^ 2 ∧
      plateDiagonalRay (21 * Real.sqrt 2) ∈ plateOuterRegion 21 5 13 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, norm_sq_plateDiagonalRay 13, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [plateDiagonalRay_def, Set.mem_Icc, Matrix.cons_val_zero]
      exact ⟨by positivity, (div_le_iff₀ hsqrt_pos).mpr (by nlinarith)⟩
    · simp only [plateDiagonalRay_def, Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by positivity, (div_le_iff₀ hsqrt_pos).mpr (by nlinarith)⟩
    · rw [norm_sq_plateDiagonalRay]
    · rw [norm_sq_plateDiagonalRay]; norm_num
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [plateDiagonalRay_def, Set.mem_Icc, Matrix.cons_val_zero]
      exact ⟨by positivity, (div_le_iff₀ hsqrt_pos).mpr (by nlinarith)⟩
    · simp only [plateDiagonalRay_def, Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by positivity, (div_le_iff₀ hsqrt_pos).mpr (by nlinarith)⟩
    · rw [norm_sq_plateDiagonalRay]; norm_num
    · rw [norm_sq_plateDiagonalRay]
  · have hcoord : (21 * Real.sqrt 2) / Real.sqrt 2 = 21 :=
      mul_div_cancel_right₀ 21 hsqrt_pos.ne'
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [plateDiagonalRay_def, hcoord]
    · simp [plateDiagonalRay_def, hcoord]
    · rw [norm_sq_plateDiagonalRay, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [norm_sq_plateDiagonalRay, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Split-component symmetry distance mask `D(x, y) = (x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def plateSymmetryMask (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

@[simp, grind =] lemma plateSymmetryMask_apply (x : EuclideanSpace ℝ (Fin 2)) :
    plateSymmetryMask x = x := rfl

/-- Left symmetry condition `u_x(0, y) = 0` for `admissibleDisp 0 plateSymmetryMask F` and any
network `F`. -/
theorem admissibleDisp_plateSymmetryMask_left
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    (admissibleDisp 0 plateSymmetryMask F x) 0 = 0 := by
  let Γc : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{z | z 0 = 0}, {z | z 1 = 0}]
  have hD : ∀ i, ∀ z ∈ Γc i, (plateSymmetryMask z).ofLp i = 0 := by
    intro i z hz
    fin_cases i
    · exact hz
    · exact hz
  exact admissibleDisp_coord_eq_of_mem (P := 0) hD (i := 0) hx

/-- Bottom symmetry condition `u_y(x, 0) = 0` for `admissibleDisp 0 plateSymmetryMask F` and any
network `F`. -/
theorem admissibleDisp_plateSymmetryMask_bottom
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hy : x 1 = 0) :
    (admissibleDisp 0 plateSymmetryMask F x) 1 = 0 := by
  let Γc : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{z | z 0 = 0}, {z | z 1 = 0}]
  have hD : ∀ i, ∀ z ∈ Γc i, (plateSymmetryMask z).ofLp i = 0 := by
    intro i z hz
    fin_cases i
    · exact hz
    · exact hz
  exact admissibleDisp_coord_eq_of_mem (P := 0) hD (i := 1) hy

/-- Simultaneous hard symmetry boundary satisfaction along `plateQuarterLeftEdge L R1` and
`plateQuarterBottomEdge L R1`. -/
theorem admissibleDisp_plateSymmetryMask_quarter_edges
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L R1 : ℝ) :
    (∀ x ∈ plateQuarterLeftEdge L R1, (admissibleDisp 0 plateSymmetryMask F x) 0 = 0) ∧
      (∀ x ∈ plateQuarterBottomEdge L R1, (admissibleDisp 0 plateSymmetryMask F x) 1 = 0) :=
  ⟨fun _ hx ↦ admissibleDisp_plateSymmetryMask_left F hx.2,
    fun _ hx ↦ admissibleDisp_plateSymmetryMask_bottom F hx.2⟩

/-- Horizontal reflection `(x, y) ↦ (-x, y)` as a linear isometric equivalence on `ℝ²`. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero]; ring
    · simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Vertical reflection `(x, y) ↦ (x, -y)` as a linear isometric equivalence on `ℝ²`. -/
noncomputable def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

@[simp, grind =] lemma reflectX_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectX x) 0 = -x 0 := rfl
@[simp, grind =] lemma reflectX_one (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectX x) 1 = x 1 := rfl
@[simp, grind =] lemma reflectY_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectY x) 0 = x 0 := rfl
@[simp, grind =] lemma reflectY_one (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectY x) 1 = -x 1 := rfl

@[simp, grind =] lemma reflectX_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    reflectX (reflectX x) = x := reflectX.left_inv x
@[simp, grind =] lemma reflectY_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    reflectY (reflectY x) = x := reflectY.left_inv x

/-- Invariance of `plateFullDomain L R1` under both coordinate reflections `reflectX` and
`reflectY`. -/
theorem mem_plateFullDomain_reflect (L R1 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectX x ∈ plateFullDomain L R1 ↔ x ∈ plateFullDomain L R1) ∧
      (reflectY x ∈ plateFullDomain L R1 ↔ x ∈ plateFullDomain L R1) := by
  simp [plateFullDomain, reflectX.norm_map, reflectY.norm_map]

/-- Four-quadrant biaxial odd/even parity displacement extension of a first-quadrant field `u`:
`u_ext(x, y) = (sgn±(x) u_x(|x|, |y|), sgn±(y) u_y(|x|, |y|))`. -/
def biaxialSymmetricDisp (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(if 0 ≤ x 0 then 1 else -1) * (u (WithLp.toLp 2 ![|x 0|, |x 1|])) 0,
      (if 0 ≤ x 1 then 1 else -1) * (u (WithLp.toLp 2 ![|x 0|, |x 1|])) 1]

/-- Agreement of `biaxialSymmetricDisp u` with `u` on the first quadrant `x 0 ≥ 0 ∧ x 1 ≥ 0`. -/
theorem biaxialSymmetricDisp_of_nonneg
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) (hy : 0 ≤ x 1) :
    biaxialSymmetricDisp u x = u x := by
  have habs : (WithLp.toLp 2 ![|x 0|, |x 1|] : EuclideanSpace ℝ (Fin 2)) = x := by
    ext i; fin_cases i <;> simp [abs_of_nonneg hx, abs_of_nonneg hy]
  ext i; fin_cases i <;> simp [biaxialSymmetricDisp, hx, hy, habs]

/-- Exact biaxial equivariance of `biaxialSymmetricDisp u` under `reflectX` and `reflectY`
whenever `u_x(0, y) = 0` and `u_y(x, 0) = 0`. -/
theorem biaxialSymmetricDisp_equivariant
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hx0 : ∀ y : ℝ, (u (WithLp.toLp 2 ![0, y])) 0 = 0)
    (hy0 : ∀ x : ℝ, (u (WithLp.toLp 2 ![x, 0])) 1 = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    biaxialSymmetricDisp u (reflectX x) = reflectX (biaxialSymmetricDisp u x) ∧
      biaxialSymmetricDisp u (reflectY x) = reflectY (biaxialSymmetricDisp u x) := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · simp only [biaxialSymmetricDisp, reflectX_zero, abs_neg]
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · have h1 : ¬ 0 ≤ x 0 := not_le.mpr hlt
        have h2 : 0 ≤ -x 0 := by linarith
        simp [h1, h2]
      · simp [heq, hx0 |x 1|]
      · have h1 : 0 ≤ x 0 := hgt.le
        have h2 : ¬ 0 ≤ -x 0 := by linarith
        simp [h1, h2]
    · by_cases h : 0 ≤ x 1 <;> simp [Fin.mk_one, biaxialSymmetricDisp, h]
  · ext i; fin_cases i
    · by_cases h : 0 ≤ x 0 <;> simp [Fin.zero_eta, biaxialSymmetricDisp, h]
    · simp only [biaxialSymmetricDisp, reflectY_one, abs_neg]
      rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
      · have h1 : ¬ 0 ≤ x 1 := not_le.mpr hlt
        have h2 : 0 ≤ -x 1 := by linarith
        simp [h1, h2]
      · simp [heq, hy0 |x 0|]
      · have h1 : 0 ≤ x 1 := hgt.le
        have h2 : ¬ 0 ≤ -x 1 := by linarith
        simp [h1, h2]

private lemma continuous_sign_mul_of_vanish {i : Fin 2}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g)
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2), x i = 0 → g x = 0) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (if 0 ≤ x i then (1 : ℝ) else -1) * g x) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  rcases lt_trichotomy (p i) 0 with hlt | heq | hgt
  · have hmem : {x : EuclideanSpace ℝ (Fin 2) | x i < 0} ∈ nhds p :=
      (isOpen_lt hproj continuous_const).mem_nhds hlt
    refine (hg.neg.continuousAt).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem hmem fun x hx ↦ by
      have hxi : x i < 0 := hx
      simp [not_le.mpr hxi]
  · have hgp : g p = 0 := h0 p heq
    have hpval : (if 0 ≤ p i then (1 : ℝ) else -1) * g p = 0 := by simp [hgp]
    rw [ContinuousAt, hpval, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x, ‖(if 0 ≤ x i then (1 : ℝ) else -1) * g x‖ = ‖g x - g p‖ := by
      intro x
      rw [hgp, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      split_ifs <;> simp
    simp_rw [hnorm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hg.continuousAt
  · have hmem : {x : EuclideanSpace ℝ (Fin 2) | 0 < x i} ∈ nhds p :=
      (isOpen_lt continuous_const hproj).mem_nhds hgt
    refine hg.continuousAt.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem hmem fun x hx ↦ by
      have hxi : 0 < x i := hx
      simp [hxi.le]

/-- Global continuity of `biaxialSymmetricDisp u` across both symmetry axes `x = 0` and `y = 0`
whenever `u` is continuous and satisfies `u_x(0, y) = 0` and `u_y(x, 0) = 0`. -/
theorem continuous_biaxialSymmetricDisp
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : Continuous u)
    (hx0 : ∀ y : ℝ, (u (WithLp.toLp 2 ![0, y])) 0 = 0)
    (hy0 : ∀ x : ℝ, (u (WithLp.toLp 2 ![x, 0])) 1 = 0) :
    Continuous (biaxialSymmetricDisp u) := by
  have habsMap : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![|x 0|, |x 1|] : EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_abs.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    · exact continuous_abs.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  have hg₀ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (u (WithLp.toLp 2 ![|x 0|, |x 1|])) 0) :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp (hu.comp habsMap)
  have hg₁ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (u (WithLp.toLp 2 ![|x 0|, |x 1|])) 1) :=
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp (hu.comp habsMap)
  have hc₀ := continuous_sign_mul_of_vanish (i := 0) hg₀ fun x hx ↦ by simp [hx, hx0]
  have hc₁ := continuous_sign_mul_of_vanish (i := 1) hg₁ fun x hy ↦ by simp [hy, hy0]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hc₀
  · exact hc₁

private lemma lameStrainEnergyDensity_diagSign_conj (lam mu sx sy : ℝ) (hsx : sx ^ 2 = 1)
    (hsy : sy ^ 2 = 1) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    lameStrainEnergyDensity lam mu
        (Matrix.diagonal ![sx, sy] * ε * Matrix.diagonal ![sx, sy]) =
      lameStrainEnergyDensity lam mu ε := by
  rw [lameStrainEnergyDensity_def, lameStrainEnergyDensity_def, strainEnergyDensity_def,
    strainEnergyDensity_def]
  simp only [Fin.sum_univ_two, lameStressTensor_apply, Matrix.trace, Matrix.diag_apply,
    Fin.isValue, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (1 / 2 : ℝ) *
        (((lam * (sx * ε 0 0 * sx + sy * ε 1 1 * sy) * 1 + 2 * mu * (sx * ε 0 0 * sx)) *
              (sx * ε 0 0 * sx) +
            (lam * (sx * ε 0 0 * sx + sy * ε 1 1 * sy) * 0 + 2 * mu * (sx * ε 0 1 * sy)) *
              (sx * ε 0 1 * sy)) +
          ((lam * (sx * ε 0 0 * sx + sy * ε 1 1 * sy) * 0 + 2 * mu * (sy * ε 1 0 * sx)) *
              (sy * ε 1 0 * sx) +
            (lam * (sx * ε 0 0 * sx + sy * ε 1 1 * sy) * 1 + 2 * mu * (sy * ε 1 1 * sy)) *
              (sy * ε 1 1 * sy))) =
      (1 / 2 : ℝ) *
        (((lam * (sx ^ 2 * ε 0 0 + sy ^ 2 * ε 1 1) + 2 * mu * (sx ^ 2 * ε 0 0)) *
              (sx ^ 2 * ε 0 0) +
            2 * mu * sx ^ 2 * sy ^ 2 * ε 0 1 ^ 2) +
          (2 * mu * sx ^ 2 * sy ^ 2 * ε 1 0 ^ 2 +
            (lam * (sx ^ 2 * ε 0 0 + sy ^ 2 * ε 1 1) + 2 * mu * (sy ^ 2 * ε 1 1)) *
              (sy ^ 2 * ε 1 1))) := by ring
    _ = _ := by rw [hsx, hsy]; ring

/-- Reflection invariance of `lameStrainEnergyDensity` under horizontal parity conjugation
`x ↦ reflectX (u (reflectX x))`. -/
theorem lameStrainEnergyDensity_reflectX (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (reflectX x)) :
    lameStrainEnergyDensity lam mu (dispStrainField (fun y ↦ reflectX (u (reflectX y))) x) =
      lameStrainEnergyDensity lam mu (dispStrainField u (reflectX x)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  have hgrad : dispGradMatrix (fun y ↦ reflectX (u (reflectX y))) x =
      S * dispGradMatrix u (reflectX x) * S := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [dispGradMatrix_toEuclideanLin]
    have hf₁ : HasFDerivAt (fun y ↦ u (reflectX y))
        ((fderiv ℝ u (reflectX x)).comp reflectX.toContinuousLinearMap) x :=
      hu.hasFDerivAt.comp x reflectX.toContinuousLinearMap.hasFDerivAt
    have hf₂ : HasFDerivAt (fun y ↦ reflectX (u (reflectX y)))
        (reflectX.toContinuousLinearMap.comp
          ((fderiv ℝ u (reflectX x)).comp reflectX.toContinuousLinearMap)) x :=
      reflectX.toContinuousLinearMap.hasFDerivAt.comp x hf₁
    rw [hf₂.fderiv]
    change (reflectX (fderiv ℝ u (reflectX x) (reflectX v))).ofLp i =
      ((S * dispGradMatrix u (reflectX x) * S).toEuclideanLin v).ofLp i
    rw [← dispGradMatrix_toEuclideanLin]
    fin_cases i <;>
      simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstrain : dispStrainField (fun y ↦ reflectX (u (reflectX y))) x =
      S * dispStrainField u (reflectX x) * S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dispStrainField_apply, hgrad, S] <;> ring
  rw [hstrain]
  exact lameStrainEnergyDensity_diagSign_conj lam mu (-1) 1 (by norm_num) (by norm_num) _

/-- Reflection invariance of `lameStrainEnergyDensity` under vertical parity conjugation
`x ↦ reflectY (u (reflectY x))`. -/
theorem lameStrainEnergyDensity_reflectY (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (reflectY x)) :
    lameStrainEnergyDensity lam mu (dispStrainField (fun y ↦ reflectY (u (reflectY y))) x) =
      lameStrainEnergyDensity lam mu (dispStrainField u (reflectY x)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hgrad : dispGradMatrix (fun y ↦ reflectY (u (reflectY y))) x =
      S * dispGradMatrix u (reflectY x) * S := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [dispGradMatrix_toEuclideanLin]
    have hf₁ : HasFDerivAt (fun y ↦ u (reflectY y))
        ((fderiv ℝ u (reflectY x)).comp reflectY.toContinuousLinearMap) x :=
      hu.hasFDerivAt.comp x reflectY.toContinuousLinearMap.hasFDerivAt
    have hf₂ : HasFDerivAt (fun y ↦ reflectY (u (reflectY y)))
        (reflectY.toContinuousLinearMap.comp
          ((fderiv ℝ u (reflectY x)).comp reflectY.toContinuousLinearMap)) x :=
      reflectY.toContinuousLinearMap.hasFDerivAt.comp x hf₁
    rw [hf₂.fderiv]
    change (reflectY (fderiv ℝ u (reflectY x) (reflectY v))).ofLp i =
      ((S * dispGradMatrix u (reflectY x) * S).toEuclideanLin v).ofLp i
    rw [← dispGradMatrix_toEuclideanLin]
    fin_cases i <;>
      simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstrain : dispStrainField (fun y ↦ reflectY (u (reflectY y))) x =
      S * dispStrainField u (reflectY x) * S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dispStrainField_apply, hgrad, S] <;> ring
  rw [hstrain]
  exact lameStrainEnergyDensity_diagSign_conj lam mu 1 (-1) (by norm_num) (by norm_num) _

/-- **Four-quadrant Lamé strain energy density invariance of `biaxialSymmetricDisp u`** under
horizontal reflection `reflectX`, vertical reflection `reflectY`, and central inversion
`reflectX (reflectY x)` whenever `u_x(0, y) = 0` and `u_y(x, 0) = 0`. -/
theorem lameStrainEnergyDensity_biaxialSymmetricDisp_reflect (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hx0 : ∀ y : ℝ, (u (WithLp.toLp 2 ![0, y])) 0 = 0)
    (hy0 : ∀ x : ℝ, (u (WithLp.toLp 2 ![x, 0])) 1 = 0)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hdiffX : DifferentiableAt ℝ (biaxialSymmetricDisp u) (reflectX x))
    (hdiffY : DifferentiableAt ℝ (biaxialSymmetricDisp u) (reflectY x))
    (hdiffXY : DifferentiableAt ℝ (biaxialSymmetricDisp u) (reflectX (reflectY x))) :
    lameStrainEnergyDensity lam mu
        (dispStrainField (biaxialSymmetricDisp u) (reflectX x)) =
      lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) ∧
    lameStrainEnergyDensity lam mu
        (dispStrainField (biaxialSymmetricDisp u) (reflectY x)) =
      lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) ∧
    lameStrainEnergyDensity lam mu
        (dispStrainField (biaxialSymmetricDisp u) (reflectX (reflectY x))) =
      lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) := by
  have hconjX : (fun y ↦ reflectX (biaxialSymmetricDisp u (reflectX y))) =
      biaxialSymmetricDisp u := by
    ext y
    rw [(biaxialSymmetricDisp_equivariant hx0 hy0 y).1, reflectX_involutive]
  have hconjY : (fun y ↦ reflectY (biaxialSymmetricDisp u (reflectY y))) =
      biaxialSymmetricDisp u := by
    ext y
    rw [(biaxialSymmetricDisp_equivariant hx0 hy0 y).2, reflectY_involutive]
  have hX :
      lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) (reflectX x)) =
        lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) := by
    have h := lameStrainEnergyDensity_reflectX lam mu (u := biaxialSymmetricDisp u) (x := x) hdiffX
    rw [hconjX] at h
    exact h.symm
  have hY :
      lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) (reflectY x)) =
        lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) := by
    have h := lameStrainEnergyDensity_reflectY lam mu (u := biaxialSymmetricDisp u) (x := x) hdiffY
    rw [hconjY] at h
    exact h.symm
  have hXY :
      lameStrainEnergyDensity lam mu
          (dispStrainField (biaxialSymmetricDisp u) (reflectX (reflectY x))) =
        lameStrainEnergyDensity lam mu (dispStrainField (biaxialSymmetricDisp u) x) := by
    have h := lameStrainEnergyDensity_reflectX lam mu (u := biaxialSymmetricDisp u)
      (x := reflectY x) hdiffXY
    rw [hconjX] at h
    exact h.symm.trans hY
  exact ⟨hX, hY, hXY⟩

/-- KAN trainable parameter count (`1,750`) for the `[2, 5, 5, 5, 2]` heterogeneous perforated
plate configuration (`G = 20`, `k = 3`). -/
theorem plate_kan_paramCount : NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 20 3 = 1750 :=
  NeuralNetwork.kanChainParams_two_five_twenty_three

/-- Canonical CENN subdomain MLP architecture `[2, 30, 30, 30, 30, 30, 30, 2]` (`6` hidden layers
of `30` neurons each). -/
def cennPlateSubdomainMLP : NeuralNetwork.ANN :=
  let z2_30 : NeuralNetwork.AffineLayer 2 30 := ⟨0, 0⟩
  let z30_30 : NeuralNetwork.AffineLayer 30 30 := ⟨0, 0⟩
  let z30_2 : NeuralNetwork.AffineLayer 30 2 := ⟨0, 0⟩
  ⟨2, 2,
    NeuralNetwork.ANNChain.cons z2_30
      (NeuralNetwork.ANNChain.cons z30_30
        (NeuralNetwork.ANNChain.cons z30_30
          (NeuralNetwork.ANNChain.cons z30_30
            (NeuralNetwork.ANNChain.cons z30_30
              (NeuralNetwork.ANNChain.cons z30_30
                (NeuralNetwork.ANNChain.single z30_2))))))⟩

/-- Dimension list and hidden-layer count of `cennPlateSubdomainMLP`. -/
@[simp] theorem dims_cennPlateSubdomainMLP :
    cennPlateSubdomainMLP.dims = [2, 30, 30, 30, 30, 30, 30, 2] ∧
      cennPlateSubdomainMLP.hiddenLength = 6 := by
  simp [cennPlateSubdomainMLP, NeuralNetwork.ANN.hiddenLength_def]

/-- Exact parameter count `4,802` of a single `[2, 30, 30, 30, 30, 30, 30, 2]` subdomain MLP. -/
@[simp] theorem paramCount_cennPlateSubdomainMLP :
    cennPlateSubdomainMLP.paramCount = 4802 := by
  simp [cennPlateSubdomainMLP]

/-- Two-subdomain CENN parameter-count accounting: any pair `(m₁, m₂)` of separate subdomain MLPs
with architecture `[2, 30, 30, 30, 30, 30, 30, 2]` has `4,802` parameters per subdomain and
`9,604 ≠ 4,802` combined parameters across both material domains. -/
theorem two_subdomain_cenn_paramCount_eq_9604 (m₁ m₂ : NeuralNetwork.ANN)
    (hm₁ : m₁.dims = [2, 30, 30, 30, 30, 30, 30, 2])
    (hm₂ : m₂.dims = [2, 30, 30, 30, 30, 30, 30, 2]) :
    m₁.paramCount = 4802 ∧ m₂.paramCount = 4802 ∧
      m₁.paramCount + m₂.paramCount = 9604 ∧
      m₁.paramCount + m₂.paramCount ≠ 4802 := by
  have href : cennPlateSubdomainMLP.dims = [2, 30, 30, 30, 30, 30, 30, 2] :=
    dims_cennPlateSubdomainMLP.1
  have hp₁ : m₁.paramCount = 4802 := by
    rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq (hm₁.trans href.symm)]
    exact paramCount_cennPlateSubdomainMLP
  have hp₂ : m₂.paramCount = 4802 := by
    rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq (hm₂.trans href.symm)]
    exact paramCount_cennPlateSubdomainMLP
  omega

end PerforatedPlate

end Papers.arxiv_2508_16999

end
