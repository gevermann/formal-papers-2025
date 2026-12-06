module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2508_01065.Defs

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Water-Leveling Construction and Constant-Diagonal Optimality

This module formalizes Section 4 and Section 5.1 of Patrone and Kearsley
(`arXiv:2508.01065v1`), establishing:
- Optimal binary classification domains and boundary-splitting measures (Definition 4),
- Monotonicity of the binary diagonal mass difference `Δ(t) = μ_1(t) - μ_2(t)`,
- Optimality of the balanced water-leveling partition for minimizing the maximum Gershgorin
  radius in binary classification (Lemma 2), together with existence of balanced boundary
  partitions under atomless reference measures,
- Existence of a constant-diagonal minimizer among optimal multiclass partitions (Lemma 3), and
- Optimality of equal-diagonal Bayes partitions in the multiclass setting (Definition 5 and
  Lemma 4).

## Main declarations

- `Papers.«arxiv-2508.01065».binaryStrictSet₁`, `Papers.«arxiv-2508.01065».binaryStrictSet₂`,
  `Papers.«arxiv-2508.01065».binaryBoundarySet`: Likelihood-ratio regions (Eqs. 29a–29c).
- `Papers.«arxiv-2508.01065».binaryDomain₁`, `Papers.«arxiv-2508.01065».binaryDomain₂`,
  `Papers.«arxiv-2508.01065».binaryPartition`: Binary decision domains and partition (Definition 4).
- `Papers.«arxiv-2508.01065».binaryMassDiff_antitone`: Antitonicity of `Δ(t)` for `t ≥ 0`.
- `Papers.«arxiv-2508.01065».waterLeveling_minimizes_maxGershgorinRadius`: Balanced binary
  water-leveling partitions minimize `maxGershgorinRadius` (Lemma 2).
- `Papers.«arxiv-2508.01065».exists_balanced_boundary_partition`: Existence of a balanced boundary
  split for atomless reference measures.
- `Papers.«arxiv-2508.01065».exists_constant_diag_minimizer`: Existence of a constant-diagonal
  minimizer of `maxGershgorinRadius` (Lemma 3).
- `Papers.«arxiv-2508.01065».bayesStrictDomain`, `Papers.«arxiv-2508.01065».IsBayesPartition`,
  `Papers.«arxiv-2508.01065».multiclass_equal_diag_bayes_minimizes_maxGershgorinRadius`:
  Multiclass Bayes partitions with equal diagonals minimize `maxGershgorinRadius` (Definition 5,
  Lemma 4).

## Source correspondence

- `sec:minrho`, Definition 4 (`Assay_Inequalities_7_02.tex`, lines 379–397): `binaryStrictSet₁`,
  `binaryStrictSet₂`, `binaryBoundarySet`, `binaryDomain₁`, `binaryDomain₂`, `binaryPartition`,
  `isMeasurablePartition_binaryPartition`, `binaryMass₁`, `binaryMass₂`, `binaryBoundaryMass₁`,
  `binaryBoundaryMass₂`, `binaryMassDiff`.
- Lemma 2 (lines 398–437): `binaryMassDiff_antitone`,
  `waterLeveling_minimizes_maxGershgorinRadius`,
  `waterLeveling_minimizes_maxGershgorinRadius_of_pdf_measure_zero`,
  `waterLeveling_minimizes_maxGershgorinRadius_of_measure_zero`,
  `exists_balanced_boundary_partition`.
- `sec:discussion`, Lemma 3 (lines 513–549): `exists_constant_diag_minimizer`.
- Definition 5 and Lemma 4 (lines 569–608):
  `bayesStrictDomain`, `IsBayesPartition`,
  `multiclass_equal_diag_bayes_minimizes_maxGershgorinRadius`.
-/

public section

open Function Matrix MeasureTheory Set

namespace Papers.arxiv_2508_01065

/-! ### Definition 4: Optimal Binary Classification Domains -/

/-- Strict decision region `{r | t * p₂ r < p₁ r}` for class `1` (Eq. 29a). -/
@[nolint defsWithUnderscore]
def binaryStrictSet₁ {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) : Set Γ :=
  {r | t * p₂ r < p₁ r}

/-- Unfolding lemma for `binaryStrictSet₁`. -/
lemma binaryStrictSet₁_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryStrictSet₁ p₁ p₂ t = {r | t * p₂ r < p₁ r} := by
  unfold binaryStrictSet₁
  rfl

/-- Membership characterization for `binaryStrictSet₁`. -/
@[simp]
lemma mem_binaryStrictSet₁_iff {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (r : Γ) :
    r ∈ binaryStrictSet₁ p₁ p₂ t ↔ t * p₂ r < p₁ r := by
  rw [binaryStrictSet₁_def]
  rfl

/-- Strict decision region `{r | p₁ r < t * p₂ r}` for class `2` (Eq. 29b). -/
@[nolint defsWithUnderscore]
def binaryStrictSet₂ {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) : Set Γ :=
  {r | p₁ r < t * p₂ r}

/-- Unfolding lemma for `binaryStrictSet₂`. -/
lemma binaryStrictSet₂_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryStrictSet₂ p₁ p₂ t = {r | p₁ r < t * p₂ r} := by
  unfold binaryStrictSet₂
  rfl

/-- Membership characterization for `binaryStrictSet₂`. -/
@[simp]
lemma mem_binaryStrictSet₂_iff {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (r : Γ) :
    r ∈ binaryStrictSet₂ p₁ p₂ t ↔ p₁ r < t * p₂ r := by
  rw [binaryStrictSet₂_def]
  rfl

/-- Boundary set `{r | p₁ r = t * p₂ r}` (Eq. 29c). -/
@[nolint defsWithUnderscore]
def binaryBoundarySet {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) : Set Γ :=
  {r | p₁ r = t * p₂ r}

/-- Unfolding lemma for `binaryBoundarySet`. -/
lemma binaryBoundarySet_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryBoundarySet p₁ p₂ t = {r | p₁ r = t * p₂ r} := by
  unfold binaryBoundarySet
  rfl

/-- Membership characterization for `binaryBoundarySet`. -/
@[simp]
lemma mem_binaryBoundarySet_iff {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (r : Γ) :
    r ∈ binaryBoundarySet p₁ p₂ t ↔ p₁ r = t * p₂ r := by
  rw [binaryBoundarySet_def]
  rfl

/-- Binary classification domain `D₁(t) = {r | t * p₂ r < p₁ r} ∪ B₁` (Eq. 29a). -/
@[nolint defsWithUnderscore]
def binaryDomain₁ {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ : Set Γ) : Set Γ :=
  binaryStrictSet₁ p₁ p₂ t ∪ B₁

/-- Unfolding lemma for `binaryDomain₁`. -/
lemma binaryDomain₁_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ : Set Γ) :
    binaryDomain₁ p₁ p₂ t B₁ = binaryStrictSet₁ p₁ p₂ t ∪ B₁ := by
  unfold binaryDomain₁
  rfl

/-- Membership characterization for `binaryDomain₁`. -/
@[simp]
lemma mem_binaryDomain₁_iff {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ : Set Γ) (r : Γ) :
    r ∈ binaryDomain₁ p₁ p₂ t B₁ ↔ t * p₂ r < p₁ r ∨ r ∈ B₁ := by
  rw [binaryDomain₁_def, mem_union, mem_binaryStrictSet₁_iff]

/-- Binary classification domain `D₂(t) = {r | p₁ r < t * p₂ r} ∪ B₂` (Eq. 29b). -/
@[nolint defsWithUnderscore]
def binaryDomain₂ {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₂ : Set Γ) : Set Γ :=
  binaryStrictSet₂ p₁ p₂ t ∪ B₂

/-- Unfolding lemma for `binaryDomain₂`. -/
lemma binaryDomain₂_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₂ : Set Γ) :
    binaryDomain₂ p₁ p₂ t B₂ = binaryStrictSet₂ p₁ p₂ t ∪ B₂ := by
  unfold binaryDomain₂
  rfl

/-- Membership characterization for `binaryDomain₂`. -/
@[simp]
lemma mem_binaryDomain₂_iff {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₂ : Set Γ) (r : Γ) :
    r ∈ binaryDomain₂ p₁ p₂ t B₂ ↔ p₁ r < t * p₂ r ∨ r ∈ B₂ := by
  rw [binaryDomain₂_def, mem_union, mem_binaryStrictSet₂_iff]

/-- The two-class partition `Fin 2 → Set Γ` formed by `binaryDomain₁` and `binaryDomain₂`. -/
@[nolint defsWithUnderscore]
def binaryPartition {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ B₂ : Set Γ) : Fin 2 → Set Γ :=
  ![binaryDomain₁ p₁ p₂ t B₁, binaryDomain₂ p₁ p₂ t B₂]

/-- Unfolding lemma for `binaryPartition`. -/
lemma binaryPartition_def {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ B₂ : Set Γ) :
    binaryPartition p₁ p₂ t B₁ B₂ = ![binaryDomain₁ p₁ p₂ t B₁, binaryDomain₂ p₁ p₂ t B₂] := by
  unfold binaryPartition
  rfl

/-- Evaluation of `binaryPartition` at index `0`. -/
@[simp]
lemma binaryPartition_zero {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ B₂ : Set Γ) :
    binaryPartition p₁ p₂ t B₁ B₂ 0 = binaryDomain₁ p₁ p₂ t B₁ := by
  rw [binaryPartition_def]
  rfl

/-- Evaluation of `binaryPartition` at index `1`. -/
@[simp]
lemma binaryPartition_one {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) (B₁ B₂ : Set Γ) :
    binaryPartition p₁ p₂ t B₁ B₂ 1 = binaryDomain₂ p₁ p₂ t B₂ := by
  rw [binaryPartition_def]
  rfl

private lemma measurableSet_binaryStrictSet₁ {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryStrictSet₁ p₁ p₂ t) := by
  rw [binaryStrictSet₁_def]
  exact measurableSet_lt (measurable_const.mul hp₂) hp₁

private lemma measurableSet_binaryStrictSet₂ {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryStrictSet₂ p₁ p₂ t) := by
  rw [binaryStrictSet₂_def]
  exact measurableSet_lt hp₁ (measurable_const.mul hp₂)

private lemma measurableSet_binaryBoundarySet {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) :
    MeasurableSet (binaryBoundarySet p₁ p₂ t) := by
  rw [binaryBoundarySet_def]
  exact measurableSet_eq_fun hp₁ (measurable_const.mul hp₂)

private lemma disjoint_binaryStrictSet₁_binaryBoundarySet {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    Disjoint (binaryStrictSet₁ p₁ p₂ t) (binaryBoundarySet p₁ p₂ t) := by
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  simp only [mem_binaryStrictSet₁_iff, mem_binaryBoundarySet_iff] at hr₁ hr₂
  linarith

private lemma disjoint_binaryStrictSet₂_binaryBoundarySet {Γ : Type*} (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    Disjoint (binaryStrictSet₂ p₁ p₂ t) (binaryBoundarySet p₁ p₂ t) := by
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  simp only [mem_binaryStrictSet₂_iff, mem_binaryBoundarySet_iff] at hr₁ hr₂
  linarith

private lemma disjoint_binaryDomain₁_binaryDomain₂ {Γ : Type*} {p₁ p₂ : Γ → ℝ} {t : ℝ}
    {B₁ B₂ : Set Γ} (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t) :
    Disjoint (binaryDomain₁ p₁ p₂ t B₁) (binaryDomain₂ p₁ p₂ t B₂) := by
  have hB₁sub : B₁ ⊆ binaryBoundarySet p₁ p₂ t := hcov ▸ subset_union_left
  have hB₂sub : B₂ ⊆ binaryBoundarySet p₁ p₂ t := hcov ▸ subset_union_right
  rw [Set.disjoint_left]
  intro r hr₁ hr₂
  simp only [mem_binaryDomain₁_iff, mem_binaryDomain₂_iff] at hr₁ hr₂
  rcases hr₁ with hlt₁ | hB₁
  · rcases hr₂ with hlt₂ | hB₂
    · linarith
    · exact Set.disjoint_left.mp (disjoint_binaryStrictSet₁_binaryBoundarySet p₁ p₂ t)
        hlt₁ (hB₂sub hB₂)
  · rcases hr₂ with hlt₂ | hB₂
    · exact Set.disjoint_left.mp (disjoint_binaryStrictSet₂_binaryBoundarySet p₁ p₂ t)
        hlt₂ (hB₁sub hB₁)
    · exact Set.disjoint_left.mp hdisj hB₁ hB₂

/-- If `B₁` and `B₂` form a measurable partition of `binaryBoundarySet p₁ p₂ t`, then
`binaryPartition p₁ p₂ t B₁ B₂` is a measurable partition of `Γ` (Definition 4). -/
theorem isMeasurablePartition_binaryPartition {Γ : Type*} [MeasurableSpace Γ] {p₁ p₂ : Γ → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) (t : ℝ) {B₁ B₂ : Set Γ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t) :
    IsMeasurablePartition (binaryPartition p₁ p₂ t B₁ B₂) := by
  rw [isMeasurablePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · change MeasurableSet (binaryPartition p₁ p₂ t B₁ B₂ 0)
      rw [binaryPartition_zero, binaryDomain₁_def]
      exact (measurableSet_binaryStrictSet₁ hp₁ hp₂ t).union hB₁
    · change MeasurableSet (binaryPartition p₁ p₂ t B₁ B₂ 1)
      rw [binaryPartition_one, binaryDomain₂_def]
      exact (measurableSet_binaryStrictSet₂ hp₁ hp₂ t).union hB₂
  · intro i j hij
    have hd := disjoint_binaryDomain₁_binaryDomain₂ hdisj hcov
    fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · ext r
    simp only [mem_iUnion, Fin.exists_fin_two, binaryPartition_zero, binaryPartition_one,
      mem_binaryDomain₁_iff, mem_binaryDomain₂_iff, mem_univ, iff_true]
    rcases lt_trichotomy (p₁ r) (t * p₂ r) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · have hmem : r ∈ B₁ ∪ B₂ := hcov ▸ heq
      rcases hmem with hb₁ | hb₂
      · exact Or.inl (Or.inr hb₁)
      · exact Or.inr (Or.inr hb₂)
    · exact Or.inl (Or.inl hgt)

/-- Strict class-1 mass `μ₁(t) = ∫_{D₁(t)} p₁ dμ` (Eq. 30). -/
@[nolint defsWithUnderscore]
noncomputable def binaryMass₁ {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in binaryStrictSet₁ p₁ p₂ t, p₁ r ∂μ

/-- Unfolding lemma for `binaryMass₁`. -/
lemma binaryMass₁_def {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryMass₁ μ p₁ p₂ t = ∫ r in binaryStrictSet₁ p₁ p₂ t, p₁ r ∂μ := by
  unfold binaryMass₁
  rfl

/-- Strict class-2 mass `μ₂(t) = ∫_{D₂(t)} p₂ dμ` (Eq. 30). -/
@[nolint defsWithUnderscore]
noncomputable def binaryMass₂ {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in binaryStrictSet₂ p₁ p₂ t, p₂ r ∂μ

/-- Unfolding lemma for `binaryMass₂`. -/
lemma binaryMass₂_def {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryMass₂ μ p₁ p₂ t = ∫ r in binaryStrictSet₂ p₁ p₂ t, p₂ r ∂μ := by
  unfold binaryMass₂
  rfl

/-- Boundary class-1 mass `μ_{b,1} = ∫_{B₁} p₁ dμ` (Eq. 30). -/
@[nolint defsWithUnderscore]
noncomputable def binaryBoundaryMass₁ {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ : Γ → ℝ) (B₁ : Set Γ) : ℝ :=
  ∫ r in B₁, p₁ r ∂μ

/-- Unfolding lemma for `binaryBoundaryMass₁`. -/
lemma binaryBoundaryMass₁_def {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ : Γ → ℝ) (B₁ : Set Γ) :
    binaryBoundaryMass₁ μ p₁ B₁ = ∫ r in B₁, p₁ r ∂μ := by
  unfold binaryBoundaryMass₁
  rfl

/-- Boundary class-2 mass `μ_{b,2} = ∫_{B₂} p₂ dμ` (Eq. 30). -/
@[nolint defsWithUnderscore]
noncomputable def binaryBoundaryMass₂ {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₂ : Γ → ℝ) (B₂ : Set Γ) : ℝ :=
  ∫ r in B₂, p₂ r ∂μ

/-- Unfolding lemma for `binaryBoundaryMass₂`. -/
lemma binaryBoundaryMass₂_def {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₂ : Γ → ℝ) (B₂ : Set Γ) :
    binaryBoundaryMass₂ μ p₂ B₂ = ∫ r in B₂, p₂ r ∂μ := by
  unfold binaryBoundaryMass₂
  rfl

/-- Diagonal mass difference `Δ(t) = μ₁(t) - μ₂(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def binaryMassDiff {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) : ℝ :=
  binaryMass₁ μ p₁ p₂ t - binaryMass₂ μ p₁ p₂ t

/-- Unfolding lemma for `binaryMassDiff`. -/
lemma binaryMassDiff_def {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (p₁ p₂ : Γ → ℝ) (t : ℝ) :
    binaryMassDiff μ p₁ p₂ t = binaryMass₁ μ p₁ p₂ t - binaryMass₂ μ p₁ p₂ t := by
  unfold binaryMassDiff
  rfl

/-! ### Monotonicity of `Δ(t)` and Lemma 2: Water-Leveling Construction -/

/-- `Δ(t) = μ₁(t) - μ₂(t)` is monotone decreasing on `[0, ∞)` (Section 4, proof of Lemma 2). -/
theorem binaryMassDiff_antitone {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    {t₁ t₂ : ℝ} (_ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    binaryMassDiff μ p₁ p₂ t₂ ≤ binaryMassDiff μ p₁ p₂ t₁ := by
  have hsub₁ : binaryStrictSet₁ p₁ p₂ t₂ ⊆ binaryStrictSet₁ p₁ p₂ t₁ := by
    intro r hr
    simp only [mem_binaryStrictSet₁_iff] at hr ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (hp₂.nonneg r)) hr
  have hsub₂ : binaryStrictSet₂ p₁ p₂ t₁ ⊆ binaryStrictSet₂ p₁ p₂ t₂ := by
    intro r hr
    simp only [mem_binaryStrictSet₂_iff] at hr ⊢
    exact lt_of_lt_of_le hr (mul_le_mul_of_nonneg_right ht (hp₂.nonneg r))
  have hm₁ : binaryMass₁ μ p₁ p₂ t₂ ≤ binaryMass₁ μ p₁ p₂ t₁ := by
    rw [binaryMass₁_def, binaryMass₁_def]
    exact setIntegral_mono_set (hp₁.integrableOn _) (ae_of_all _ hp₁.nonneg)
      (Filter.Eventually.of_forall hsub₁)
  have hm₂ : binaryMass₂ μ p₁ p₂ t₁ ≤ binaryMass₂ μ p₁ p₂ t₂ := by
    rw [binaryMass₂_def, binaryMass₂_def]
    exact setIntegral_mono_set (hp₂.integrableOn _) (ae_of_all _ hp₂.nonneg)
      (Filter.Eventually.of_forall hsub₂)
  rw [binaryMassDiff_def, binaryMassDiff_def]
  linarith

private lemma confusionMatrix_binaryPartition_zero_zero {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁)
    (t : ℝ) {B₁ B₂ : Set Γ} (hB₁ : MeasurableSet B₁)
    (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t) :
    confusionMatrix μ ![p₁, p₂] (binaryPartition p₁ p₂ t B₁ B₂) 0 0 =
      binaryMass₁ μ p₁ p₂ t + binaryBoundaryMass₁ μ p₁ B₁ := by
  have hB₁sub : B₁ ⊆ binaryBoundarySet p₁ p₂ t := hcov ▸ subset_union_left
  have hdisj : Disjoint (binaryStrictSet₁ p₁ p₂ t) B₁ :=
    (disjoint_binaryStrictSet₁_binaryBoundarySet p₁ p₂ t).mono_right hB₁sub
  simp only [confusionMatrix_apply, binaryPartition_zero, Matrix.cons_val_zero]
  rw [binaryDomain₁_def, setIntegral_union hdisj hB₁ (hp₁.integrableOn _) (hp₁.integrableOn _),
    binaryMass₁_def, binaryBoundaryMass₁_def]

private lemma confusionMatrix_binaryPartition_one_one {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p₁ p₂ : Γ → ℝ} (hp₂ : IsCondPDF μ p₂)
    (t : ℝ) {B₁ B₂ : Set Γ} (hB₂ : MeasurableSet B₂)
    (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ t) :
    confusionMatrix μ ![p₁, p₂] (binaryPartition p₁ p₂ t B₁ B₂) 1 1 =
      binaryMass₂ μ p₁ p₂ t + binaryBoundaryMass₂ μ p₂ B₂ := by
  have hB₂sub : B₂ ⊆ binaryBoundarySet p₁ p₂ t := hcov ▸ subset_union_right
  have hdisj : Disjoint (binaryStrictSet₂ p₁ p₂ t) B₂ :=
    (disjoint_binaryStrictSet₂_binaryBoundarySet p₁ p₂ t).mono_right hB₂sub
  simp only [confusionMatrix_apply, binaryPartition_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [binaryDomain₂_def, setIntegral_union hdisj hB₂ (hp₂.integrableOn _) (hp₂.integrableOn _),
    binaryMass₂_def, binaryBoundaryMass₂_def]

private lemma setIntegral_sub_setIntegral_eq_sdiff {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {f : Γ → ℝ} (hf : Integrable f μ) {A B : Set Γ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ r in A, f r ∂μ) - (∫ r in B, f r ∂μ) =
      (∫ r in A \ B, f r ∂μ) - (∫ r in B \ A, f r ∂μ) := by
  have hA_eq : A = (A ∩ B) ∪ (A \ B) := (inter_union_sdiff A B).symm
  have hB_eq : B = (A ∩ B) ∪ (B \ A) := by
    rw [inter_comm]
    exact (inter_union_sdiff B A).symm
  have hdisj_BA : Disjoint (A ∩ B) (B \ A) :=
    (disjoint_sdiff_self_right (x := A) (y := B)).mono_left inter_subset_left
  have hA_int : ∫ r in A, f r ∂μ = (∫ r in A ∩ B, f r ∂μ) + ∫ r in A \ B, f r ∂μ := by
    conv_lhs => rw [hA_eq]
    exact setIntegral_union disjoint_inf_sdiff (hA.diff hB) hf.integrableOn hf.integrableOn
  have hB_int : ∫ r in B, f r ∂μ = (∫ r in A ∩ B, f r ∂μ) + ∫ r in B \ A, f r ∂μ := by
    conv_lhs => rw [hB_eq]
    exact setIntegral_union hdisj_BA (hB.diff hA) hf.integrableOn hf.integrableOn
  linarith

private lemma sdiff_eq_sdiff_of_fin2_partition {Γ : Type*} [MeasurableSpace Γ]
    {U V : Fin 2 → Set Γ} (hU : IsMeasurablePartition U) (hV : IsMeasurablePartition V) :
    U 1 \ V 1 = V 0 \ U 0 ∧ V 1 \ U 1 = U 0 \ V 0 := by
  have hU1 : U 1 = (U 0)ᶜ := by
    ext r
    have hcov : r ∈ ⋃ j : Fin 2, U j := hU.iUnion_eq_univ ▸ mem_univ r
    simp only [mem_iUnion, Fin.exists_fin_two] at hcov
    have hdisj := Set.disjoint_left.mp (hU.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1))
    constructor
    · intro hr1 hr0
      exact hdisj hr0 hr1
    · intro hnot0
      exact hcov.resolve_left hnot0
  have hV1 : V 1 = (V 0)ᶜ := by
    ext r
    have hcov : r ∈ ⋃ j : Fin 2, V j := hV.iUnion_eq_univ ▸ mem_univ r
    simp only [mem_iUnion, Fin.exists_fin_two] at hcov
    have hdisj := Set.disjoint_left.mp (hV.pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1))
    constructor
    · intro hr1 hr0
      exact hdisj hr0 hr1
    · intro hnot0
      exact hcov.resolve_left hnot0
  rw [hU1, hV1]
  refine ⟨?_, ?_⟩ <;> ext r <;> simp [and_comm]

/-- **Lemma 2 (Water-Leveling Construction)**: If `0 < tStar` and `(B₁, B₂)` is a measurable
partition of `binaryBoundarySet p₁ p₂ tStar` balancing the two diagonal probability masses
`μ₁(tStar) + μ_{b,1} = μ₂(tStar) + μ_{b,2}` (Eq. 32), then the induced confusion matrix is
symmetric (Eq. 33) and minimizes `maxGershgorinRadius` over all measurable partitions of `Γ`. -/
theorem waterLeveling_minimizes_maxGershgorinRadius {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    {tStar : ℝ} (ht : 0 < tStar) {B₁ B₂ : Set Γ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar)
    (hbal : binaryMass₁ μ p₁ p₂ tStar + binaryBoundaryMass₁ μ p₁ B₁ =
      binaryMass₂ μ p₁ p₂ tStar + binaryBoundaryMass₂ μ p₂ B₂) :
    let UStar := binaryPartition p₁ p₂ tStar B₁ B₂
    let p : Fin 2 → Γ → ℝ := ![p₁, p₂]
    (confusionMatrix μ p UStar).IsSymm ∧
      ∀ U' : Fin 2 → Set Γ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix μ p UStar) ≤
          maxGershgorinRadius (confusionMatrix μ p U') := by
  intro UStar p
  have hp : ∀ k : Fin 2, IsCondPDF μ (p k) := by
    intro k
    fin_cases k <;> assumption
  have hUStar : IsMeasurablePartition UStar :=
    isMeasurablePartition_binaryPartition hp₁.measurable hp₂.measurable tStar hB₁ hB₂ hdisj hcov
  let PStar := confusionMatrix μ p UStar
  have hPStar_stoch : IsLeftStochastic PStar := confusionMatrix_isLeftStochastic hp hUStar
  have hdiag : PStar 0 0 = PStar 1 1 := by
    dsimp [PStar, UStar, p]
    rw [confusionMatrix_binaryPartition_zero_zero hp₁ tStar hB₁ hcov,
      confusionMatrix_binaryPartition_one_one hp₂ tStar hB₂ hcov, hbal]
  have hoff : PStar 1 0 = PStar 0 1 := by
    have hc0 := hPStar_stoch.col_sum 0
    have hc1 := hPStar_stoch.col_sum 1
    simp only [Fin.sum_univ_two] at hc0 hc1
    linarith
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.transpose_apply]
    · exact hoff
    · exact hoff.symm
  · intro U' hU'
    let P' := confusionMatrix μ p U'
    have hB₁sub : B₁ ⊆ binaryBoundarySet p₁ p₂ tStar := hcov ▸ subset_union_left
    have hB₂sub : B₂ ⊆ binaryBoundarySet p₁ p₂ tStar := hcov ▸ subset_union_right
    have hsdiff := sdiff_eq_sdiff_of_fin2_partition hUStar hU'
    have hdiff0 : PStar 0 0 - P' 0 0 =
        (∫ r in UStar 0 \ U' 0, p₁ r ∂μ) - (∫ r in U' 0 \ UStar 0, p₁ r ∂μ) := by
      simpa [PStar, P', p] using setIntegral_sub_setIntegral_eq_sdiff hp₁.integrable
        (hUStar.measurableSet 0) (hU'.measurableSet 0)
    have hdiff1 : PStar 1 1 - P' 1 1 =
        (∫ r in U' 0 \ UStar 0, p₂ r ∂μ) - (∫ r in UStar 0 \ U' 0, p₂ r ∂μ) := by
      have h1 := setIntegral_sub_setIntegral_eq_sdiff hp₂.integrable
        (hUStar.measurableSet 1) (hU'.measurableSet 1)
      rw [hsdiff.1, hsdiff.2] at h1
      simpa [PStar, P', p] using h1
    have hle_left : tStar * (∫ r in UStar 0 \ U' 0, p₂ r ∂μ) ≤
        ∫ r in UStar 0 \ U' 0, p₁ r ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hp₂.integrableOn _ |>.const_mul tStar) (hp₁.integrableOn _)
        ((hUStar.measurableSet 0).diff (hU'.measurableSet 0)) fun r hr ↦ ?_
      have hr0 : r ∈ binaryDomain₁ p₁ p₂ tStar B₁ := hr.1
      simp only [mem_binaryDomain₁_iff] at hr0
      rcases hr0 with hlt | hb₁
      · exact hlt.le
      · have heq := hB₁sub hb₁
        simp only [mem_binaryBoundarySet_iff] at heq
        exact heq.symm.le
    have hle_right : ∫ r in U' 0 \ UStar 0, p₁ r ∂μ ≤
        tStar * (∫ r in U' 0 \ UStar 0, p₂ r ∂μ) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hp₁.integrableOn _) (hp₂.integrableOn _ |>.const_mul tStar)
        ((hU'.measurableSet 0).diff (hUStar.measurableSet 0)) fun r hr ↦ ?_
      have hr1 : r ∈ UStar 1 := by
        have hcov' : r ∈ ⋃ j : Fin 2, UStar j := hUStar.iUnion_eq_univ ▸ mem_univ r
        simp only [mem_iUnion, Fin.exists_fin_two] at hcov'
        exact hcov'.resolve_left hr.2
      have hr1' : r ∈ binaryDomain₂ p₁ p₂ tStar B₂ := hr1
      simp only [mem_binaryDomain₂_iff] at hr1'
      rcases hr1' with hlt | hb₂
      · exact hlt.le
      · have heq := hB₂sub hb₂
        simp only [mem_binaryBoundarySet_iff] at heq
        exact heq.le
    have hcomb : 0 ≤ (PStar 0 0 - P' 0 0) + tStar * (PStar 1 1 - P' 1 1) := by
      rw [hdiff0, hdiff1]
      linarith
    have hbranch : P' 0 0 ≤ PStar 0 0 ∨ P' 1 1 ≤ PStar 0 0 := by
      by_contra hnot
      push Not at hnot
      have hneg0 : PStar 0 0 - P' 0 0 < 0 := sub_neg.mpr hnot.1
      have hneg1 : PStar 1 1 - P' 1 1 < 0 := sub_neg.mpr (hdiag ▸ hnot.2)
      have hmul : tStar * (PStar 1 1 - P' 1 1) < 0 := mul_neg_of_pos_of_neg ht hneg1
      linarith
    have hmaxStar : maxGershgorinRadius PStar = 1 - PStar 0 0 := by
      apply le_antisymm
      · rw [maxGershgorinRadius_le_iff]
        intro j
        fin_cases j
        · simp [gershgorinColRadius_apply]
        · simp [gershgorinColRadius_apply, hdiag]
      · simpa [gershgorinColRadius_apply] using gershgorinColRadius_le_maxGershgorinRadius PStar 0
    rw [hmaxStar]
    rcases hbranch with h0 | h1
    · calc
        1 - PStar 0 0 ≤ 1 - P' 0 0 := sub_le_sub_left h0 1
        _ = gershgorinColRadius P' 0 := (gershgorinColRadius_apply P' 0).symm
        _ ≤ maxGershgorinRadius P' := gershgorinColRadius_le_maxGershgorinRadius P' 0
    · calc
        1 - PStar 0 0 ≤ 1 - P' 1 1 := sub_le_sub_left h1 1
        _ = gershgorinColRadius P' 1 := (gershgorinColRadius_apply P' 1).symm
        _ ≤ maxGershgorinRadius P' := gershgorinColRadius_le_maxGershgorinRadius P' 1

/-- Special case of Lemma 2 (`lem:water`, first branch) when `Δ(tStar) = 0` and the boundary set
`binaryBoundarySet p₁ p₂ tStar` has zero measure with respect to both `p₁` and `p₂`: any measurable
partition `(B₁, B₂)` of the boundary minimizes `maxGershgorinRadius`. -/
theorem waterLeveling_minimizes_maxGershgorinRadius_of_pdf_measure_zero {Γ : Type*}
    [MeasurableSpace Γ] {μ : Measure Γ} {p₁ p₂ : Γ → ℝ}
    (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    {tStar : ℝ} (ht : 0 < tStar)
    (hdiff : binaryMassDiff μ p₁ p₂ tStar = 0)
    (hzero₁ : binaryBoundaryMass₁ μ p₁ (binaryBoundarySet p₁ p₂ tStar) = 0)
    (hzero₂ : binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar) = 0)
    {B₁ B₂ : Set Γ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar) :
    (confusionMatrix μ ![p₁, p₂] (binaryPartition p₁ p₂ tStar B₁ B₂)).IsSymm ∧
      ∀ U' : Fin 2 → Set Γ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix μ ![p₁, p₂] (binaryPartition p₁ p₂ tStar B₁ B₂)) ≤
          maxGershgorinRadius (confusionMatrix μ ![p₁, p₂] U') := by
  have hB₁_sub : B₁ ⊆ binaryBoundarySet p₁ p₂ tStar := hcov ▸ subset_union_left
  have hB₂_sub : B₂ ⊆ binaryBoundarySet p₁ p₂ tStar := hcov ▸ subset_union_right
  have hb₁ : binaryBoundaryMass₁ μ p₁ B₁ = 0 := by
    apply le_antisymm _ (hp₁.setIntegral_nonneg B₁)
    calc
      binaryBoundaryMass₁ μ p₁ B₁
        = ∫ r in B₁, p₁ r ∂μ := binaryBoundaryMass₁_def μ p₁ B₁
      _ ≤ ∫ r in binaryBoundarySet p₁ p₂ tStar, p₁ r ∂μ :=
          setIntegral_mono_set (hp₁.integrableOn _) (ae_of_all _ hp₁.nonneg)
            (Filter.Eventually.of_forall fun _ hx ↦ hB₁_sub hx)
      _ = 0 := hzero₁
  have hb₂ : binaryBoundaryMass₂ μ p₂ B₂ = 0 := by
    apply le_antisymm _ (hp₂.setIntegral_nonneg B₂)
    calc
      binaryBoundaryMass₂ μ p₂ B₂
        = ∫ r in B₂, p₂ r ∂μ := binaryBoundaryMass₂_def μ p₂ B₂
      _ ≤ ∫ r in binaryBoundarySet p₁ p₂ tStar, p₂ r ∂μ :=
          setIntegral_mono_set (hp₂.integrableOn _) (ae_of_all _ hp₂.nonneg)
            (Filter.Eventually.of_forall fun _ hx ↦ hB₂_sub hx)
      _ = 0 := hzero₂
  have hm : binaryMass₁ μ p₁ p₂ tStar = binaryMass₂ μ p₁ p₂ tStar :=
    sub_eq_zero.mp hdiff
  exact waterLeveling_minimizes_maxGershgorinRadius hp₁ hp₂ ht hB₁ hB₂ hdisj hcov
    (by linarith)

/-- Special case of Lemma 2 when `Δ(tStar) = 0` and the boundary set `binaryBoundarySet p₁ p₂ tStar`
has `μ`-measure zero: any measurable partition `(B₁, B₂)` of the boundary minimizes
`maxGershgorinRadius`. -/
theorem waterLeveling_minimizes_maxGershgorinRadius_of_measure_zero {Γ : Type*}
    [MeasurableSpace Γ] {μ : Measure Γ} {p₁ p₂ : Γ → ℝ}
    (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂)
    {tStar : ℝ} (ht : 0 < tStar)
    (hdiff : binaryMassDiff μ p₁ p₂ tStar = 0)
    (hzero : μ (binaryBoundarySet p₁ p₂ tStar) = 0)
    {B₁ B₂ : Set Γ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar) :
    let UStar := binaryPartition p₁ p₂ tStar B₁ B₂
    let p : Fin 2 → Γ → ℝ := ![p₁, p₂]
    (confusionMatrix μ p UStar).IsSymm ∧
      ∀ U' : Fin 2 → Set Γ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix μ p UStar) ≤
          maxGershgorinRadius (confusionMatrix μ p U') :=
  waterLeveling_minimizes_maxGershgorinRadius_of_pdf_measure_zero hp₁ hp₂ ht hdiff
    (IsCondPDF.setIntegral_eq_zero_of_measure_zero p₁ hzero)
    (IsCondPDF.setIntegral_eq_zero_of_measure_zero p₂ hzero)
    hB₁ hB₂ hdisj hcov

/-- Under a `σ`-finite atomless reference measure `μ`, whenever `Δ(tStar)` straddles `0` across
the boundary set `binaryBoundarySet p₁ p₂ tStar`, there exists a measurable partition `(B₁, B₂)`
of the boundary satisfying the balanced water-leveling equation (Eq. 32). -/
theorem exists_balanced_boundary_partition {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} [SigmaFinite μ] [IsAtomless μ]
    {p₁ p₂ : Γ → ℝ} (hp₁ : IsCondPDF μ p₁) (hp₂ : IsCondPDF μ p₂) (tStar : ℝ)
    (hle₁ : binaryMass₁ μ p₁ p₂ tStar ≤
      binaryMass₂ μ p₁ p₂ tStar +
        binaryBoundaryMass₂ μ p₂ (binaryBoundarySet p₁ p₂ tStar))
    (hle₂ : binaryMass₂ μ p₁ p₂ tStar ≤
      binaryMass₁ μ p₁ p₂ tStar +
        binaryBoundaryMass₁ μ p₁ (binaryBoundarySet p₁ p₂ tStar)) :
    ∃ B₁ B₂ : Set Γ, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = binaryBoundarySet p₁ p₂ tStar ∧
      binaryMass₁ μ p₁ p₂ tStar + binaryBoundaryMass₁ μ p₁ B₁ =
        binaryMass₂ μ p₁ p₂ tStar + binaryBoundaryMass₂ μ p₂ B₂ := by
  let Db := binaryBoundarySet p₁ p₂ tStar
  have hDb : MeasurableSet Db := measurableSet_binaryBoundarySet hp₁.measurable hp₂.measurable tStar
  let g : Γ → ℝ := fun r ↦ p₁ r + p₂ r
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ add_nonneg (hp₁.nonneg r) (hp₂.nonneg r)
  have hg_int : Integrable g μ := hp₁.integrable.add hp₂.integrable
  let μDb : Measure Γ := μ.restrict Db
  let ν : Measure Γ := μDb.withDensity fun r ↦ ENNReal.ofReal (g r)
  have hν_fin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal hg_int.restrict.hasFiniteIntegral
  have hμDb_atomless : IsAtomless μDb := IsAtomless.restrict hDb
  have hν_atomless : IsAtomless ν :=
    IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous μDb _)
  have hν_apply : ∀ {B : Set Γ}, MeasurableSet B → B ⊆ Db →
      ν B = ENNReal.ofReal (binaryBoundaryMass₁ μ p₁ B + binaryBoundaryMass₂ μ p₂ B) := by
    intro B hB hBsub
    rw [withDensity_apply _ hB, Measure.restrict_restrict_of_subset hBsub,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
      integral_add (hp₁.integrableOn B) (hp₂.integrableOn B),
      binaryBoundaryMass₁_def, binaryBoundaryMass₂_def]
  let target : ℝ :=
    binaryMass₂ μ p₁ p₂ tStar + binaryBoundaryMass₂ μ p₂ Db - binaryMass₁ μ p₁ p₂ tStar
  have htarget_nn : 0 ≤ target := sub_nonneg.mpr hle₁
  have htarget_le : target ≤ binaryBoundaryMass₁ μ p₁ Db + binaryBoundaryMass₂ μ p₂ Db := by
    dsimp [target]
    linarith
  have hENN_le : ENNReal.ofReal target ≤ ν Db := by
    rw [hν_apply hDb Subset.rfl]
    exact ENNReal.ofReal_le_ofReal htarget_le
  obtain ⟨B₁, hB₁, hB₁sub, hνB₁⟩ := IsAtomless.exists_subset_measure_eq hDb hENN_le
  have hsum_nn : 0 ≤ binaryBoundaryMass₁ μ p₁ B₁ + binaryBoundaryMass₂ μ p₂ B₁ :=
    add_nonneg (hp₁.setIntegral_nonneg B₁) (hp₂.setIntegral_nonneg B₁)
  have hB₁_eq : binaryBoundaryMass₁ μ p₁ B₁ + binaryBoundaryMass₂ μ p₂ B₁ = target := by
    rw [hν_apply hB₁ hB₁sub] at hνB₁
    exact (ENNReal.ofReal_eq_ofReal_iff hsum_nn htarget_nn).mp hνB₁
  refine ⟨B₁, Db \ B₁, hB₁, hDb.diff hB₁, disjoint_sdiff_self_right,
    Set.union_sdiff_cancel hB₁sub, ?_⟩
  have hDb_split : binaryBoundaryMass₂ μ p₂ Db =
      binaryBoundaryMass₂ μ p₂ B₁ + binaryBoundaryMass₂ μ p₂ (Db \ B₁) := by
    rw [binaryBoundaryMass₂_def, binaryBoundaryMass₂_def, binaryBoundaryMass₂_def]
    conv_lhs => rw [← Set.union_sdiff_cancel hB₁sub]
    exact setIntegral_union disjoint_sdiff_self_right (hDb.diff hB₁)
      (hp₂.integrableOn _) (hp₂.integrableOn _)
  dsimp [target] at hB₁_eq
  linarith

/-! ### Lemma 3: Constant Diagonal Matrix in Optimal Set -/

private lemma maxGershgorinRadius_eq_one_sub_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) :
    maxGershgorinRadius P =
      1 - Finset.univ.inf' Finset.univ_nonempty (fun k ↦ P k k) := by
  let m₀ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ P k k)
  apply le_antisymm
  · rw [maxGershgorinRadius_le_iff]
    intro j
    rw [gershgorinColRadius_apply]
    exact sub_le_sub_left (Finset.inf'_le (fun k ↦ P k k) (Finset.mem_univ j)) 1
  · obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ P k k)
    have hk₀_eq : P k₀ k₀ = m₀ := hk₀.symm
    calc
      1 - m₀ = gershgorinColRadius P k₀ := by simp [gershgorinColRadius_apply, hk₀_eq]
      _ ≤ maxGershgorinRadius P := gershgorinColRadius_le_maxGershgorinRadius P k₀

private lemma exists_subset_pos_and_sum_le {ι Γ : Type*} [Finite ι] [MeasurableSpace Γ]
    {μ : Measure Γ} [SigmaFinite μ] [IsAtomless μ] {p : ι → Γ → ℝ}
    (hp : ∀ n, IsCondPDF μ (p n)) (k : ι) {E : Set Γ} (hE : MeasurableSet E)
    (hpos : 0 < ∫ r in E, p k r ∂μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set Γ, MeasurableSet B ∧ B ⊆ E ∧
      0 < ∫ r in B, p k r ∂μ ∧ ∀ n : ι, ∫ r in B, p n r ∂μ ≤ δ := by
  cases nonempty_fintype ι
  let g : Γ → ℝ := fun r ↦ ∑ n : ι, p n r
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ Finset.sum_nonneg fun n _ ↦ (hp n).nonneg r
  have hg_int : Integrable g μ := by
    have hsum : ∀ s : Finset ι, Integrable (fun r ↦ ∑ n ∈ s, p n r) μ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hp a).integrable.add ih
    exact hsum Finset.univ
  let ν : Measure Γ := μ.withDensity fun r ↦ ENNReal.ofReal (g r)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hg_int.hasFiniteIntegral
  have hν_atomless : IsAtomless ν :=
    IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous μ _)
  have hν_apply : ∀ {A : Set Γ}, MeasurableSet A →
      ν A = ENNReal.ofReal (∑ n : ι, ∫ r in A, p n r ∂μ) := by
    intro A hA
    have hint_sum : ∫ r in A, g r ∂μ = ∑ n : ι, ∫ r in A, p n r ∂μ := by
      have hsub : ∀ s : Finset ι,
          IntegrableOn (fun r ↦ ∑ n ∈ s, p n r) A μ ∧
          ∫ r in A, ∑ n ∈ s, p n r ∂μ = ∑ n ∈ s, ∫ r in A, p n r ∂μ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ⟨((hp a).integrableOn A).add ih.1,
            by rw [integral_add ((hp a).integrableOn A) ih.1, ih.2]⟩
      exact (hsub Finset.univ).2
    rw [withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn), hint_sum]
  let M : ℝ := ∑ n : ι, ∫ r in E, p n r ∂μ
  have hM_ge : ∫ r in E, p k r ∂μ ≤ M :=
    Finset.single_le_sum (fun n _ ↦ (hp n).setIntegral_nonneg E) (Finset.mem_univ k)
  have hM_pos : 0 < M := lt_of_lt_of_le hpos hM_ge
  let N : ℕ := Nat.ceil (M / δ) + 1
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hdiv_le : M / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    have hceil : M / δ ≤ (N : ℝ) :=
      (Nat.le_ceil (M / δ)).trans (by exact_mod_cast Nat.le_succ _)
    calc
      M = (M / δ) * δ := (div_mul_cancel₀ M hδ.ne').symm
      _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hceil hδ.le
      _ = δ * (N : ℝ) := mul_comm _ _
  have hN_ne : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hN_top : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  let t : Fin N → ENNReal := fun _ ↦ ν E / (N : ENNReal)
  have hsum_t : ∑ i : Fin N, t i = ν E := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel hN_ne hN_top
  obtain ⟨B, hBm, hBdisj, hBunion, hBmeas⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hE (measure_ne_top ν E).lt_top
      (Finset.univ_nonempty (α := Fin N)) hsum_t
  have hsum_pk : ∑ i : Fin N, ∫ r in B i, p k r ∂μ = ∫ r in E, p k r ∂μ := by
    rw [← integral_biUnion_finset Finset.univ (fun i _ ↦ hBm i (Finset.mem_univ i))
      (fun i _ j _ hij ↦ hBdisj (Finset.mem_univ i) (Finset.mem_univ j) hij)
      (fun i _ ↦ (hp k).integrableOn _), hBunion]
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin N)), 0 < ∫ r in B i, p k r ∂μ := by
    by_contra hno
    push Not at hno
    have hle0 : ∑ i : Fin N, ∫ r in B i, p k r ∂μ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hno i (Finset.mem_univ i)
    linarith
  obtain ⟨i₀, _, hi₀⟩ := hex
  have hBi₀_sub : B i₀ ⊆ E := hBunion ▸ subset_biUnion_of_mem (Finset.mem_univ i₀)
  refine ⟨B i₀, hBm i₀ (Finset.mem_univ i₀), hBi₀_sub, hi₀, fun n ↦ ?_⟩
  have hM_nn : 0 ≤ M := hM_pos.le
  have hνBi₀ : ν (B i₀) = ENNReal.ofReal (M / (N : ℝ)) := by
    rw [hBmeas i₀ (Finset.mem_univ i₀)]
    dsimp [t]
    rw [hν_apply hE, ← ENNReal.ofReal_natCast N, ENNReal.ofReal_div_of_pos hN_pos]
  have hsum_Bi₀ : ∑ m : ι, ∫ r in B i₀, p m r ∂μ = M / (N : ℝ) := by
    rw [hν_apply (hBm i₀ (Finset.mem_univ i₀))] at hνBi₀
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun m _ ↦ (hp m).setIntegral_nonneg _)
      (div_nonneg hM_nn hN_pos.le)).mp hνBi₀
  calc
    ∫ r in B i₀, p n r ∂μ ≤ ∑ m : ι, ∫ r in B i₀, p m r ∂μ :=
      Finset.single_le_sum (fun m _ ↦ (hp m).setIntegral_nonneg _) (Finset.mem_univ n)
    _ = M / (N : ℝ) := hsum_Bi₀
    _ ≤ δ := hdiv_le

private lemma exists_disjoint_witness_family {ι Γ : Type*} [Fintype ι]
    [MeasurableSpace Γ] {μ : Measure Γ} [SigmaFinite μ] [IsAtomless μ]
    {p : ι → Γ → ℝ} (hp : ∀ n, IsCondPDF μ (p n)) {U : ι → Set Γ}
    (hU : IsMeasurablePartition U) (K : Finset ι) (jOf : ι → ι) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ k ∈ K, 2 * (Fintype.card ι : ℝ) * δ ≤ ∫ r in U (jOf k), p k r ∂μ) :
    ∀ S : Finset ι, S ⊆ K →
      ∃ D : ι → Set Γ,
        (∀ k ∈ S, MeasurableSet (D k) ∧ D k ⊆ U (jOf k) ∧
          0 < ∫ r in D k, p k r ∂μ ∧ ∀ n, ∫ r in D k, p n r ∂μ ≤ δ) ∧
        (∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → Disjoint (D k₁) (D k₂)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | @insert k S hkS ih =>
    intro hSK
    obtain ⟨D, hD_prop, hD_disj⟩ := ih (Finset.Subset.trans (Finset.subset_insert k S) hSK)
    have hkK : k ∈ K := hSK (Finset.mem_insert_self k S)
    let W : Set Γ := ⋃ i ∈ S, D i
    have hW_meas : MeasurableSet W :=
      Finset.measurableSet_biUnion S fun i hi ↦ (hD_prop i hi).1
    let E : Set Γ := U (jOf k) \ W
    have hE_meas : MeasurableSet E := (hU.measurableSet (jOf k)).diff hW_meas
    have hW_int : ∫ r in W, p k r ∂μ ≤ (Fintype.card ι : ℝ) * δ := by
      have hunion_eq : ∫ r in W, p k r ∂μ = ∑ i ∈ S, ∫ r in D i, p k r ∂μ :=
        integral_biUnion_finset S (fun i hi ↦ (hD_prop i hi).1)
          (fun i hi j hj hij ↦ hD_disj i hi j hj hij)
          (fun _ _ ↦ (hp k).integrableOn _)
      rw [hunion_eq]
      calc
        ∑ i ∈ S, ∫ r in D i, p k r ∂μ ≤ ∑ _i ∈ S, δ :=
          Finset.sum_le_sum fun i hi ↦ (hD_prop i hi).2.2.2 k
        _ = (S.card : ℝ) * δ := by simp
        _ ≤ (Fintype.card ι : ℝ) * δ := by
          gcongr
          exact Finset.card_le_univ S
    have hUW_le : ∫ r in U (jOf k) ∩ W, p k r ∂μ ≤ ∫ r in W, p k r ∂μ :=
      setIntegral_mono_set ((hp k).integrableOn _) (ae_of_all _ (hp k).nonneg)
        (Filter.Eventually.of_forall inter_subset_right)
    have hU_split : ∫ r in U (jOf k), p k r ∂μ =
        (∫ r in U (jOf k) ∩ W, p k r ∂μ) + ∫ r in E, p k r ∂μ := by
      conv_lhs => rw [← inter_union_sdiff (U (jOf k)) W]
      exact setIntegral_union disjoint_inf_sdiff hE_meas
        ((hp k).integrableOn _) ((hp k).integrableOn _)
    have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
      have : Nonempty ι := ⟨k⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hE_pos : 0 < ∫ r in E, p k r ∂μ := by
      have hk_bound := hpos k hkK
      linarith [mul_pos hcard_pos hδ]
    obtain ⟨B, hB_meas, hB_subE, hB_pos, hB_le⟩ :=
      exists_subset_pos_and_sum_le hp k hE_meas hE_pos hδ
    have hdisj_BW : Disjoint B W := disjoint_sdiff_self_left.mono_left hB_subE
    refine ⟨Function.update D k B, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hik | hiS
      · subst hik
        simp only [Function.update_self]
        exact ⟨hB_meas, hB_subE.trans sdiff_subset, hB_pos, hB_le⟩
      · have hne : i ≠ k := fun h ↦ hkS (h ▸ hiS)
        simp only [Function.update_of_ne hne]
        exact hD_prop i hiS
    · intro k₁ hk₁ k₂ hk₂ hne
      rcases Finset.mem_insert.mp hk₁ with hk₁_eq | hk₁S <;>
        rcases Finset.mem_insert.mp hk₂ with hk₂_eq | hk₂S
      · exact absurd (hk₁_eq.trans hk₂_eq.symm) hne
      · subst hk₁_eq
        have hne₂ : k₂ ≠ k₁ := fun h ↦ hkS (h ▸ hk₂S)
        simp only [Function.update_self, Function.update_of_ne hne₂]
        exact hdisj_BW.mono_right (subset_biUnion_of_mem hk₂S)
      · subst hk₂_eq
        have hne₁ : k₁ ≠ k₂ := fun h ↦ hkS (h ▸ hk₁S)
        simp only [Function.update_self, Function.update_of_ne hne₁]
        exact (hdisj_BW.mono_right (subset_biUnion_of_mem hk₁S)).symm
      · have hne₁ : k₁ ≠ k := fun h ↦ hkS (h ▸ hk₁S)
        have hne₂ : k₂ ≠ k := fun h ↦ hkS (h ▸ hk₂S)
        simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact hD_disj k₁ hk₁S k₂ hk₂S hne

/-- **Lemma 3 (Constant Diagonal Matrix)**: Under a `σ`-finite atomless reference measure `μ`,
among all measurable partitions of `Γ` that minimize `maxGershgorinRadius`, there exists a
measurable partition whose induced confusion matrix has identical diagonal entries. -/
theorem exists_constant_diag_minimizer {ι Γ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Γ] {μ : Measure Γ} [SigmaFinite μ] [IsAtomless μ]
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U)
    (hmin : ∀ U' : ι → Set Γ, IsMeasurablePartition U' →
      maxGershgorinRadius (confusionMatrix μ p U) ≤
        maxGershgorinRadius (confusionMatrix μ p U')) :
    ∃ U' : ι → Set Γ, IsMeasurablePartition U' ∧
      maxGershgorinRadius (confusionMatrix μ p U') =
        maxGershgorinRadius (confusionMatrix μ p U) ∧
      ∀ j k, confusionMatrix μ p U' j j = confusionMatrix μ p U' k k := by
  classical
  let P := confusionMatrix μ p U
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ P k k)
  let K : Finset ι := Finset.univ.filter fun k ↦ P k k = m₀
  have hm₀_le : ∀ n, m₀ ≤ P n n := fun n ↦ Finset.inf'_le (fun k ↦ P k k) (Finset.mem_univ n)
  have hK_nonempty : K.Nonempty := by
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ P k k)
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀.symm⟩⟩
  by_cases hK_all : K = Finset.univ
  · refine ⟨U, hU, rfl, fun j k ↦ ?_⟩
    have hjK : j ∈ K := hK_all ▸ Finset.mem_univ j
    have hkK : k ∈ K := hK_all ▸ Finset.mem_univ k
    have hj : P j j = m₀ := (Finset.mem_filter.mp hjK).2
    have hk : P k k = m₀ := (Finset.mem_filter.mp hkK).2
    exact hj.trans hk.symm
  · let Kc : Finset ι := Finset.univ \ K
    have hKc_nonempty : Kc.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hK_all (Finset.Subset.antisymm (Finset.subset_univ K) hsub)
    have hKc_gt : ∀ j ∈ Kc, m₀ < P j j := by
      intro j hj
      have hj_notK : j ∉ K := (Finset.mem_sdiff.mp hj).2
      have hne : P j j ≠ m₀ := fun heq ↦ hj_notK (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      exact lt_of_le_of_ne (hm₀_le j) hne.symm
    let ε : ℝ := Kc.inf' hKc_nonempty (fun j ↦ P j j - m₀)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      exact sub_pos.mpr (hKc_gt j hj)
    have hε_le : ∀ j ∈ Kc, m₀ + ε ≤ P j j := by
      intro j hj
      have hle := Finset.inf'_le (fun i ↦ P i i - m₀) hj
      linarith
    have hstep1 : ∃ kStar ∈ K, ∀ j ∈ Kc, ∫ r in U j, p kStar r ∂μ = 0 := by
      by_contra hno
      push Not at hno
      have hex_j : ∀ k ∈ K, ∃ j ∈ Kc, 0 < ∫ r in U j, p k r ∂μ := by
        intro k hk
        obtain ⟨j, hjKc, hjne⟩ := hno k hk
        exact ⟨j, hjKc, lt_of_le_of_ne ((hp k).setIntegral_nonneg (U j)) hjne.symm⟩
      let jOf : ι → ι := fun k ↦ if hk : k ∈ K then Classical.choose (hex_j k hk) else k
      have hjOf_eq : ∀ {k} (hk : k ∈ K), jOf k = Classical.choose (hex_j k hk) := by
        intro k hk
        dsimp [jOf]
        split_ifs
        rfl
      have hjOf_mem : ∀ k ∈ K, jOf k ∈ Kc := by
        intro k hk
        rw [hjOf_eq hk]
        exact (Classical.choose_spec (hex_j k hk)).1
      have hjOf_pos : ∀ k ∈ K, 0 < ∫ r in U (jOf k), p k r ∂μ := by
        intro k hk
        rw [hjOf_eq hk]
        exact (Classical.choose_spec (hex_j k hk)).2
      let c2 : ℝ := 2 * (Fintype.card ι : ℝ)
      have hc2_pos : 0 < c2 := by
        have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        linarith
      let δ : ℝ := K.inf' hK_nonempty fun k ↦ min (ε / c2) ((∫ r in U (jOf k), p k r ∂μ) / c2)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact lt_min (div_pos hε_pos hc2_pos) (div_pos (hjOf_pos k hk) hc2_pos)
      have hδ_le_eps : c2 * δ ≤ ε := by
        obtain ⟨k₀, hk₀⟩ := hK_nonempty
        have h1 : δ ≤ ε / c2 := (Finset.inf'_le _ hk₀).trans (min_le_left _ _)
        calc
          c2 * δ ≤ c2 * (ε / c2) := mul_le_mul_of_nonneg_left h1 hc2_pos.le
          _ = ε := mul_div_cancel₀ ε hc2_pos.ne'
      have hδ_le_pk : ∀ k ∈ K, c2 * δ ≤ ∫ r in U (jOf k), p k r ∂μ := by
        intro k hk
        have h1 : δ ≤ (∫ r in U (jOf k), p k r ∂μ) / c2 :=
          (Finset.inf'_le _ hk).trans (min_le_right _ _)
        calc
          c2 * δ ≤ c2 * ((∫ r in U (jOf k), p k r ∂μ) / c2) :=
            mul_le_mul_of_nonneg_left h1 hc2_pos.le
          _ = ∫ r in U (jOf k), p k r ∂μ := mul_div_cancel₀ _ hc2_pos.ne'
      obtain ⟨D, hD_prop, hD_disj⟩ :=
        exists_disjoint_witness_family hp hU K jOf hδ_pos hδ_le_pk K (Finset.Subset.refl K)
      let Dtot : Set Γ := ⋃ k ∈ K, D k
      have hDtot_meas : MeasurableSet Dtot :=
        Finset.measurableSet_biUnion K fun k hk ↦ (hD_prop k hk).1
      let Utilde : ι → Set Γ := fun n ↦ if n ∈ K then U n ∪ D n else U n \ Dtot
      have hUtilde_pos : ∀ {n}, n ∈ K → Utilde n = U n ∪ D n := fun hn ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hn h
      have hUtilde_neg : ∀ {n}, n ∉ K → Utilde n = U n \ Dtot := fun hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hn
      have hUtilde : IsMeasurablePartition Utilde := by
        rw [isMeasurablePartition_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro n
          by_cases hn : n ∈ K
          · rw [hUtilde_pos hn]
            exact (hU.measurableSet n).union (hD_prop n hn).1
          · rw [hUtilde_neg hn]
            exact (hU.measurableSet n).diff hDtot_meas
        · intro n₁ n₂ hne
          change Disjoint (Utilde n₁) (Utilde n₂)
          rw [Set.disjoint_left]
          intro r hr₁ hr₂
          by_cases hn₁ : n₁ ∈ K <;> by_cases hn₂ : n₂ ∈ K
          · rw [hUtilde_pos hn₁, mem_union] at hr₁
            rw [hUtilde_pos hn₂, mem_union] at hr₂
            rcases hr₁ with hu₁ | hd₁ <;> rcases hr₂ with hu₂ | hd₂
            · exact Set.disjoint_left.mp (hU.pairwise_disjoint hne) hu₁ hu₂
            · have hd₂U : r ∈ U (jOf n₂) := (hD_prop n₂ hn₂).2.1 hd₂
              have hj₂_ne : n₁ ≠ jOf n₂ := by
                intro heq
                have hj₂_notK : jOf n₂ ∉ K := (Finset.mem_sdiff.mp (hjOf_mem n₂ hn₂)).2
                exact hj₂_notK (heq ▸ hn₁)
              exact Set.disjoint_left.mp (hU.pairwise_disjoint hj₂_ne) hu₁ hd₂U
            · have hd₁U : r ∈ U (jOf n₁) := (hD_prop n₁ hn₁).2.1 hd₁
              have hj₁_ne : jOf n₁ ≠ n₂ := by
                intro heq
                have hj₁_notK : jOf n₁ ∉ K := (Finset.mem_sdiff.mp (hjOf_mem n₁ hn₁)).2
                exact hj₁_notK (heq.symm ▸ hn₂)
              exact Set.disjoint_left.mp (hU.pairwise_disjoint hj₁_ne) hd₁U hu₂
            · exact Set.disjoint_left.mp (hD_disj n₁ hn₁ n₂ hn₂ hne) hd₁ hd₂
          · rw [hUtilde_pos hn₁, mem_union] at hr₁
            rw [hUtilde_neg hn₂, mem_sdiff] at hr₂
            rcases hr₁ with hu₁ | hd₁
            · exact Set.disjoint_left.mp (hU.pairwise_disjoint hne) hu₁ hr₂.1
            · exact hr₂.2 (mem_biUnion hn₁ hd₁)
          · rw [hUtilde_neg hn₁, mem_sdiff] at hr₁
            rw [hUtilde_pos hn₂, mem_union] at hr₂
            rcases hr₂ with hu₂ | hd₂
            · exact Set.disjoint_left.mp (hU.pairwise_disjoint hne) hr₁.1 hu₂
            · exact hr₁.2 (mem_biUnion hn₂ hd₂)
          · rw [hUtilde_neg hn₁, mem_sdiff] at hr₁
            rw [hUtilde_neg hn₂, mem_sdiff] at hr₂
            exact Set.disjoint_left.mp (hU.pairwise_disjoint hne) hr₁.1 hr₂.1
        · ext r
          simp only [mem_iUnion, mem_univ, iff_true]
          have hcov : r ∈ ⋃ n, U n := hU.iUnion_eq_univ ▸ mem_univ r
          obtain ⟨n, hnU⟩ := mem_iUnion.mp hcov
          by_cases hnK : n ∈ K
          · exact ⟨n, by rw [hUtilde_pos hnK]; exact Or.inl hnU⟩
          · by_cases hrD : r ∈ Dtot
            · obtain ⟨k, hkK, hrDk⟩ := mem_iUnion₂.mp hrD
              exact ⟨k, by rw [hUtilde_pos hkK]; exact Or.inr hrDk⟩
            · exact ⟨n, by rw [hUtilde_neg hnK]; exact ⟨hnU, hrD⟩⟩
      let Ptilde := confusionMatrix μ p Utilde
      have hgt_m₀ : ∀ n : ι, m₀ < Ptilde n n := by
        intro n
        by_cases hnK : n ∈ K
        · have hdisj_UD : Disjoint (U n) (D n) := by
            have hj_ne : n ≠ jOf n := fun h ↦
              (Finset.mem_sdiff.mp (hjOf_mem n hnK)).2 (h ▸ hnK)
            exact (hU.pairwise_disjoint hj_ne).mono_right (hD_prop n hnK).2.1
          have hPn : Ptilde n n = P n n + ∫ r in D n, p n r ∂μ := by
            simp only [Ptilde, P, confusionMatrix_apply, hUtilde_pos hnK]
            exact setIntegral_union hdisj_UD (hD_prop n hnK).1
              ((hp n).integrableOn _) ((hp n).integrableOn _)
          have hPnn : P n n = m₀ := (Finset.mem_filter.mp hnK).2
          linarith [(hD_prop n hnK).2.2.1]
        · have hnKc : n ∈ Kc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, hnK⟩
          have hU_split : P n n =
              (∫ r in U n ∩ Dtot, p n r ∂μ) + Ptilde n n := by
            simp only [Ptilde, P, confusionMatrix_apply, hUtilde_neg hnK]
            conv_lhs => rw [← inter_union_sdiff (U n) Dtot]
            exact setIntegral_union disjoint_inf_sdiff ((hU.measurableSet n).diff hDtot_meas)
              ((hp n).integrableOn _) ((hp n).integrableOn _)
          have hinter_le : ∫ r in U n ∩ Dtot, p n r ∂μ ≤ ∫ r in Dtot, p n r ∂μ :=
            setIntegral_mono_set ((hp n).integrableOn _) (ae_of_all _ (hp n).nonneg)
              (Filter.Eventually.of_forall inter_subset_right)
          have hDtot_int : ∫ r in Dtot, p n r ∂μ = ∑ k ∈ K, ∫ r in D k, p n r ∂μ :=
            integral_biUnion_finset K (fun k hk ↦ (hD_prop k hk).1)
              (fun k₁ hk₁ k₂ hk₂ hne ↦ hD_disj k₁ hk₁ k₂ hk₂ hne)
              (fun _ _ ↦ (hp n).integrableOn _)
          have hsum_le : ∑ k ∈ K, ∫ r in D k, p n r ∂μ ≤ ε / 2 := by
            calc
              ∑ k ∈ K, ∫ r in D k, p n r ∂μ ≤ ∑ _k ∈ K, δ :=
                Finset.sum_le_sum fun k hk ↦ (hD_prop k hk).2.2.2 n
              _ = (K.card : ℝ) * δ := by simp
              _ ≤ (Fintype.card ι : ℝ) * δ := by
                gcongr
                exact Finset.card_le_univ K
              _ = (c2 * δ) / 2 := by dsimp [c2]; ring
              _ ≤ ε / 2 := div_le_div_of_nonneg_right hδ_le_eps (by norm_num)
          have hPn_ge := hε_le n hnKc
          linarith
      have hinf_gt : m₀ < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ Ptilde n n) := by
        rw [Finset.lt_inf'_iff]
        intro n _
        exact hgt_m₀ n
      have hmax_lt : maxGershgorinRadius Ptilde < maxGershgorinRadius P := by
        rw [maxGershgorinRadius_eq_one_sub_inf' Ptilde, maxGershgorinRadius_eq_one_sub_inf' P]
        linarith
      exact not_lt_of_ge (hmin Utilde hUtilde) hmax_lt
    obtain ⟨kStar, hkStar_K, hkStar_zero⟩ := hstep1
    have hex_Dhat : ∀ j ∈ Kc, ∃ B : Set Γ, MeasurableSet B ∧ B ⊆ U j ∧
        ∫ r in B, p j r ∂μ = P j j - m₀ := by
      intro j hjKc
      let μUj : Measure Γ := μ.restrict (U j)
      let νj : Measure Γ := μUj.withDensity fun r ↦ ENNReal.ofReal (p j r)
      have hνj_fin : IsFiniteMeasure νj :=
        isFiniteMeasure_withDensity_ofReal (hp j).integrable.restrict.hasFiniteIntegral
      have hμUj_atomless : IsAtomless μUj := IsAtomless.restrict (hU.measurableSet j)
      have hνj_atomless : IsAtomless νj :=
        IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous μUj _)
      have hνj_apply : ∀ {B : Set Γ}, MeasurableSet B → B ⊆ U j →
          νj B = ENNReal.ofReal (∫ r in B, p j r ∂μ) := by
        intro B hB hBsub
        rw [withDensity_apply _ hB, Measure.restrict_restrict_of_subset hBsub,
          ← ofReal_integral_eq_lintegral_ofReal ((hp j).integrableOn B)
            (ae_of_all _ (hp j).nonneg)]
      have hle_Pj : ENNReal.ofReal (P j j - m₀) ≤ νj (U j) := by
        rw [hνj_apply (hU.measurableSet j) Subset.rfl]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm₀_nn : 0 ≤ m₀ := by
          obtain ⟨k₀, hk₀K⟩ := hK_nonempty
          have hk₀_eq : m₀ = P k₀ k₀ := ((Finset.mem_filter.mp hk₀K).2).symm
          rw [hk₀_eq]
          simp only [P, confusionMatrix_apply]
          exact (hp k₀).setIntegral_nonneg (U k₀)
        simp only [P, confusionMatrix_apply]
        linarith
      obtain ⟨B, hBm, hBsub, hνB⟩ :=
        IsAtomless.exists_subset_measure_eq (hU.measurableSet j) hle_Pj
      rw [hνj_apply hBm hBsub] at hνB
      have heq := (ENNReal.ofReal_eq_ofReal_iff ((hp j).setIntegral_nonneg B)
        (sub_nonneg.mpr (hm₀_le j))).mp hνB
      exact ⟨B, hBm, hBsub, heq⟩
    let Dhat : ι → Set Γ := fun j ↦ if hj : j ∈ Kc then Classical.choose (hex_Dhat j hj) else ∅
    have hDhat_eq : ∀ {j} (hj : j ∈ Kc), Dhat j = Classical.choose (hex_Dhat j hj) := by
      intro j hj
      dsimp [Dhat]
      split_ifs
      rfl
    have hDhat_meas : ∀ j ∈ Kc, MeasurableSet (Dhat j) := by
      intro j hj
      rw [hDhat_eq hj]
      exact (Classical.choose_spec (hex_Dhat j hj)).1
    have hDhat_sub : ∀ j ∈ Kc, Dhat j ⊆ U j := by
      intro j hj
      rw [hDhat_eq hj]
      exact (Classical.choose_spec (hex_Dhat j hj)).2.1
    have hDhat_int : ∀ j ∈ Kc, ∫ r in Dhat j, p j r ∂μ = P j j - m₀ := by
      intro j hj
      rw [hDhat_eq hj]
      exact (Classical.choose_spec (hex_Dhat j hj)).2.2
    have hDhat_pkStar : ∀ j ∈ Kc, ∫ r in Dhat j, p kStar r ∂μ = 0 := by
      intro j hj
      apply le_antisymm _ ((hp kStar).setIntegral_nonneg (Dhat j))
      calc
        ∫ r in Dhat j, p kStar r ∂μ ≤ ∫ r in U j, p kStar r ∂μ :=
          setIntegral_mono_set ((hp kStar).integrableOn _) (ae_of_all _ (hp kStar).nonneg)
            (Filter.Eventually.of_forall (hDhat_sub j hj))
        _ = 0 := hkStar_zero j hj
    let DhatUnion : Set Γ := ⋃ j ∈ Kc, Dhat j
    have hDhatUnion_meas : MeasurableSet DhatUnion :=
      Finset.measurableSet_biUnion Kc hDhat_meas
    let U' : ι → Set Γ := fun n ↦
      if n = kStar then U kStar ∪ DhatUnion
      else if n ∈ Kc then U n \ Dhat n
      else U n
    have hkStar_notKc : kStar ∉ Kc := fun h ↦ (Finset.mem_sdiff.mp h).2 hkStar_K
    have hU'_kStar : U' kStar = U kStar ∪ DhatUnion :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hU'_Kc : ∀ {n}, n ∈ Kc → U' n = U n \ Dhat n := by
      intro n hn
      have hnk : n ≠ kStar := fun h ↦ hkStar_notKc (h ▸ hn)
      dsimp [U']
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk), ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    have hU'_other : ∀ {n}, n ≠ kStar → n ∉ Kc → U' n = U n := by
      intro n hnk hnKc
      dsimp [U']
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk), ite_eq_right_iff.mpr (fun h ↦ absurd h hnKc)]
    have hU' : IsMeasurablePartition U' := by
      rw [isMeasurablePartition_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro n
        by_cases hnk : n = kStar
        · rw [hnk, hU'_kStar]
          exact (hU.measurableSet kStar).union hDhatUnion_meas
        · by_cases hnKc : n ∈ Kc
          · rw [hU'_Kc hnKc]
            exact (hU.measurableSet n).diff (hDhat_meas n hnKc)
          · rw [hU'_other hnk hnKc]
            exact hU.measurableSet n
      · intro n₁ n₂ hne
        change Disjoint (U' n₁) (U' n₂)
        rw [Set.disjoint_left]
        intro r hr₁ hr₂
        have hmem_orig : ∀ n, r ∈ U' n → r ∈ U n ∨ (n = kStar ∧ r ∈ DhatUnion) := by
          intro n hr
          by_cases hnk : n = kStar
          · rw [hnk, hU'_kStar, mem_union] at hr
            rcases hr with hu | hd
            · exact Or.inl (hnk ▸ hu)
            · exact Or.inr ⟨hnk, hd⟩
          · by_cases hnKc : n ∈ Kc
            · rw [hU'_Kc hnKc, mem_sdiff] at hr
              exact Or.inl hr.1
            · rw [hU'_other hnk hnKc] at hr
              exact Or.inl hr
        rcases hmem_orig n₁ hr₁ with hu₁ | ⟨rfl, hd₁⟩
        · rcases hmem_orig n₂ hr₂ with hu₂ | ⟨rfl, hd₂⟩
          · exact Set.disjoint_left.mp (hU.pairwise_disjoint hne) hu₁ hu₂
          · obtain ⟨j, hjKc, hrDj⟩ := mem_iUnion₂.mp hd₂
            have hrUj : r ∈ U j := hDhat_sub j hjKc hrDj
            by_cases hnj : n₁ = j
            · subst hnj
              rw [hU'_Kc hjKc, mem_sdiff] at hr₁
              exact hr₁.2 hrDj
            · exact Set.disjoint_left.mp (hU.pairwise_disjoint hnj) hu₁ hrUj
        · rcases hmem_orig n₂ hr₂ with hu₂ | ⟨heq, _⟩
          · obtain ⟨j, hjKc, hrDj⟩ := mem_iUnion₂.mp hd₁
            have hrUj : r ∈ U j := hDhat_sub j hjKc hrDj
            by_cases hnj : j = n₂
            · subst hnj
              rw [hU'_Kc hjKc, mem_sdiff] at hr₂
              exact hr₂.2 hrDj
            · exact Set.disjoint_left.mp (hU.pairwise_disjoint hnj) hrUj hu₂
          · exact hne heq.symm
      · ext r
        simp only [mem_iUnion, mem_univ, iff_true]
        have hcov : r ∈ ⋃ n, U n := hU.iUnion_eq_univ ▸ mem_univ r
        obtain ⟨n, hnU⟩ := mem_iUnion.mp hcov
        by_cases hnk : n = kStar
        · subst hnk
          exact ⟨n, by rw [hU'_kStar]; exact Or.inl hnU⟩
        · by_cases hnKc : n ∈ Kc
          · by_cases hrDn : r ∈ Dhat n
            · refine ⟨kStar, ?_⟩
              rw [hU'_kStar]
              exact Or.inr (mem_biUnion hnKc hrDn)
            · refine ⟨n, ?_⟩
              rw [hU'_Kc hnKc]
              exact ⟨hnU, hrDn⟩
          · refine ⟨n, ?_⟩
            rw [hU'_other hnk hnKc]
            exact hnU
    let P' := confusionMatrix μ p U'
    have hP'_diag : ∀ n : ι, P' n n = m₀ := by
      intro n
      by_cases hnk : n = kStar
      · subst hnk
        have hdisj_UD : Disjoint (U n) DhatUnion := by
          rw [Set.disjoint_left]
          intro r hrU hrD
          obtain ⟨j, hjKc, hrDj⟩ := mem_iUnion₂.mp hrD
          have hnj : n ≠ j := fun h ↦ hkStar_notKc (h ▸ hjKc)
          exact Set.disjoint_left.mp (hU.pairwise_disjoint hnj) hrU (hDhat_sub j hjKc hrDj)
        have hDhat_disj : (Kc : Set ι).PairwiseDisjoint Dhat := by
          intro j₁ hj₁ j₂ hj₂ hne
          exact (hU.pairwise_disjoint hne).mono (hDhat_sub j₁ hj₁) (hDhat_sub j₂ hj₂)
        have hDhat_sum : ∫ r in DhatUnion, p n r ∂μ = ∑ j ∈ Kc, ∫ r in Dhat j, p n r ∂μ :=
          integral_biUnion_finset Kc hDhat_meas hDhat_disj (fun _ _ ↦ (hp n).integrableOn _)
        have hPkStar : P' n n = P n n + ∑ j ∈ Kc, ∫ r in Dhat j, p n r ∂μ := by
          simp only [P', P, confusionMatrix_apply, hU'_kStar]
          rw [setIntegral_union hdisj_UD hDhatUnion_meas
            ((hp n).integrableOn _) ((hp n).integrableOn _), hDhat_sum]
        have hsum0 : ∑ j ∈ Kc, ∫ r in Dhat j, p n r ∂μ = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hDhat_pkStar j hj
        have hPnn : P n n = m₀ := (Finset.mem_filter.mp hkStar_K).2
        linarith
      · by_cases hnKc : n ∈ Kc
        · have hU_split : P n n = (∫ r in Dhat n, p n r ∂μ) + P' n n := by
            simp only [P', P, confusionMatrix_apply, hU'_Kc hnKc]
            conv_lhs => rw [← Set.union_sdiff_cancel (hDhat_sub n hnKc)]
            exact setIntegral_union disjoint_sdiff_self_right
              ((hU.measurableSet n).diff (hDhat_meas n hnKc))
              ((hp n).integrableOn _) ((hp n).integrableOn _)
          have hDn := hDhat_int n hnKc
          linarith
        · have hnK : n ∈ K := by
            by_contra hnot
            exact hnKc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, hnot⟩)
          have hPnn : P n n = m₀ := (Finset.mem_filter.mp hnK).2
          simpa [P', P, confusionMatrix_apply, hU'_other hnk hnKc] using hPnn
    refine ⟨U', hU', ?_, fun j k ↦ (hP'_diag j).trans (hP'_diag k).symm⟩
    rw [maxGershgorinRadius_eq_one_sub_inf' P', maxGershgorinRadius_eq_one_sub_inf' P]
    congr 1
    apply le_antisymm
    · obtain ⟨k₀⟩ := ‹Nonempty ι›
      exact (Finset.inf'_le (fun n ↦ P' n n) (Finset.mem_univ k₀)).trans (le_of_eq (hP'_diag k₀))
    · refine Finset.le_inf' Finset.univ_nonempty _ fun n _ ↦ ?_
      rw [hP'_diag n]

/-! ### Definition 5 and Lemma 4: Multiclass Optimal Classification Domains -/

/-- Strict multiclass Bayes decision domain `{r | ∀ j, j ≠ k → q j * p j r < q k * p k r}`
associated with prevalence `q` and conditional PDFs `p` (Definition 5, Eq. 51). -/
@[nolint defsWithUnderscore]
def bayesStrictDomain {ι Γ : Type*} (q : ι → ℝ) (p : ι → Γ → ℝ) (k : ι) : Set Γ :=
  {r | ∀ j, j ≠ k → q j * p j r < q k * p k r}

/-- Unfolding lemma for `bayesStrictDomain`. -/
lemma bayesStrictDomain_def {ι Γ : Type*} (q : ι → ℝ) (p : ι → Γ → ℝ) (k : ι) :
    bayesStrictDomain q p k = {r | ∀ j, j ≠ k → q j * p j r < q k * p k r} := by
  unfold bayesStrictDomain
  rfl

/-- Membership characterization for `bayesStrictDomain`. -/
@[simp]
lemma mem_bayesStrictDomain_iff {ι Γ : Type*} (q : ι → ℝ) (p : ι → Γ → ℝ)
    (k : ι) (r : Γ) :
    r ∈ bayesStrictDomain q p k ↔ ∀ j, j ≠ k → q j * p j r < q k * p k r := by
  rw [bayesStrictDomain_def]
  rfl

/-- A measurable partition `U : ι → Set Γ` is a Bayes partition for prevalence `q` and
conditional PDFs `p` if `q_k p_k(r)` is maximal on `U k` for every `k` (Definition 5). -/
@[nolint defsWithUnderscore]
def IsBayesPartition {ι Γ : Type*} [MeasurableSpace Γ]
    (q : ι → ℝ) (p : ι → Γ → ℝ) (U : ι → Set Γ) : Prop :=
  IsMeasurablePartition U ∧ ∀ k, ∀ r ∈ U k, ∀ j, q j * p j r ≤ q k * p k r

/-- Unfolding lemma for `IsBayesPartition`. -/
@[grind =]
lemma isBayesPartition_iff {ι Γ : Type*} [MeasurableSpace Γ]
    (q : ι → ℝ) (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    IsBayesPartition q p U ↔
      IsMeasurablePartition U ∧ ∀ k, ∀ r ∈ U k, ∀ j, q j * p j r ≤ q k * p k r :=
  Iff.rfl

/-- Underlying measurable partition of a Bayes partition. -/
lemma IsBayesPartition.isMeasurablePartition {ι Γ : Type*} [MeasurableSpace Γ]
    {q : ι → ℝ} {p : ι → Γ → ℝ} {U : ι → Set Γ} (hU : IsBayesPartition q p U) :
    IsMeasurablePartition U :=
  hU.1

/-- Posterior-weighted density maximality on each cell of a Bayes partition. -/
lemma IsBayesPartition.le_of_mem {ι Γ : Type*} [MeasurableSpace Γ]
    {q : ι → ℝ} {p : ι → Γ → ℝ} {U : ι → Set Γ} (hU : IsBayesPartition q p U)
    (k : ι) {r : Γ} (hr : r ∈ U k) (j : ι) :
    q j * p j r ≤ q k * p k r :=
  hU.2 k r hr j

/-- When the strict Bayes domains `bayesStrictDomain q p` cover `Γ`, they form an
`IsBayesPartition`. -/
theorem isBayesPartition_bayesStrictDomain {ι Γ : Type*} [Finite ι] [MeasurableSpace Γ]
    {q : ι → ℝ} {p : ι → Γ → ℝ} (hp : ∀ k, Measurable (p k))
    (hcov : ∀ r, ∃ k, r ∈ bayesStrictDomain q p k) :
    IsBayesPartition q p (bayesStrictDomain q p) := by
  cases nonempty_fintype ι
  classical
  refine ⟨?_, ?_⟩
  · rw [isMeasurablePartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have heq : bayesStrictDomain q p k =
          ⋂ j ∈ Finset.univ.erase k, {r | q j * p j r < q k * p k r} := by
        ext r
        simp only [mem_bayesStrictDomain_iff, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_iInter]
        rfl
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_lt (measurable_const.mul (hp j)) (measurable_const.mul (hp k))
    · intro k₁ k₂ hne
      change Disjoint (bayesStrictDomain q p k₁) (bayesStrictDomain q p k₂)
      rw [Set.disjoint_left]
      intro r hr₁ hr₂
      exact lt_asymm (hr₁ k₂ hne.symm) (hr₂ k₁ hne)
    · ext r
      simp only [mem_iUnion, mem_univ, iff_true]
      exact hcov r
  · intro k r hr j
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact (hr j hjk).le

private lemma weighted_diag_sum_le_of_ae_bayes {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    {μ : Measure Γ} {p : ι → Γ → ℝ} {q : ι → ℝ}
    (hp : ∀ k, IsCondPDF μ (p k)) {UStar : ι → Set Γ} (hUStar : IsMeasurablePartition UStar)
    (hae : ∀ k, ∀ᵐ r ∂μ, r ∈ UStar k → ∀ j, q j * p j r ≤ q k * p k r)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    ∑ k, q k * confusionMatrix μ p U' k k ≤ ∑ k, q k * confusionMatrix μ p UStar k k := by
  have hrew : ∀ V : ι → Set Γ, IsMeasurablePartition V →
      ∑ k, q k * confusionMatrix μ p V k k =
        ∑ k, ∑ j, ∫ r in V k ∩ UStar j, q k * p k r ∂μ := by
    intro V hV
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [confusionMatrix_apply]
    rw [← integral_const_mul]
    have hVk : V k = ⋃ j ∈ (Finset.univ : Finset ι), (V k ∩ UStar j) := by
      ext r
      constructor
      · intro hrV
        have hcov : r ∈ ⋃ j, UStar j := hUStar.iUnion_eq_univ ▸ mem_univ r
        obtain ⟨j, hrU⟩ := mem_iUnion.mp hcov
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hrV, hrU⟩
      · intro hr
        obtain ⟨j, _, hrV, _⟩ := mem_iUnion₂.mp hr
        exact hrV
    conv_lhs => rw [hVk]
    exact integral_biUnion_finset Finset.univ
      (fun j _ ↦ (hV.measurableSet k).inter (hUStar.measurableSet j))
      (fun j₁ _ j₂ _ hne ↦
        (hUStar.pairwise_disjoint hne).mono inter_subset_right inter_subset_right)
      (fun _ _ ↦ ((hp k).integrableOn _).const_mul (q k))
  rw [hrew U' hU']
  calc
    ∑ k, ∑ j, ∫ r in U' k ∩ UStar j, q k * p k r ∂μ ≤
        ∑ k, ∑ j, ∫ r in U' k ∩ UStar j, q j * p j r ∂μ := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine setIntegral_mono_on_ae (((hp k).integrableOn _).const_mul (q k))
        (((hp j).integrableOn _).const_mul (q j))
        ((hU'.measurableSet k).inter (hUStar.measurableSet j)) ?_
      filter_upwards [hae j] with r hr hjr
      exact hr hjr.2 k
    _ = ∑ j, ∑ k, ∫ r in U' k ∩ UStar j, q j * p j r ∂μ := Finset.sum_comm
    _ = ∑ j, ∑ k, ∫ r in UStar j ∩ U' k, q j * p j r ∂μ := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inter_comm]
    _ = ∑ j, q j * confusionMatrix μ p UStar j j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [confusionMatrix_apply]
      rw [← integral_const_mul]
      have hUj : UStar j = ⋃ k ∈ (Finset.univ : Finset ι), (UStar j ∩ U' k) := by
        ext r
        constructor
        · intro hrU
          have hcov : r ∈ ⋃ k, U' k := hU'.iUnion_eq_univ ▸ mem_univ r
          obtain ⟨k, hrV⟩ := mem_iUnion.mp hcov
          exact mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hrU, hrV⟩
        · intro hr
          obtain ⟨k, _, hrU, _⟩ := mem_iUnion₂.mp hr
          exact hrU
      conv_rhs => rw [hUj]
      exact (integral_biUnion_finset Finset.univ
        (fun k _ ↦ (hUStar.measurableSet j).inter (hU'.measurableSet k))
        (fun k₁ _ k₂ _ hne ↦
          (hU'.pairwise_disjoint hne).mono inter_subset_right inter_subset_right)
        (fun _ _ ↦ ((hp j).integrableOn _).const_mul (q j))).symm

private lemma maxGershgorinRadius_le_of_equal_diag_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ} (hq : IsPrevalence q) {PStar P' : Matrix ι ι ℝ}
    (hdiag : ∀ j k, PStar j j = PStar k k)
    (hsum_le : ∑ k, q k * P' k k ≤ ∑ k, q k * PStar k k) :
    maxGershgorinRadius PStar ≤ maxGershgorinRadius P' := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hStar_sum : ∑ k, q k * PStar k k = 1 - maxGershgorinRadius PStar := by
    have hdiag_eq : ∀ k, PStar k k = PStar j₀ j₀ := fun k ↦ hdiag k j₀
    simp_rw [hdiag_eq]
    rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
    have hmax : maxGershgorinRadius PStar = 1 - PStar j₀ j₀ := by
      apply le_antisymm
      · rw [maxGershgorinRadius_le_iff]
        intro k
        rw [gershgorinColRadius_apply, hdiag k j₀]
      · simpa [gershgorinColRadius_apply] using
          gershgorinColRadius_le_maxGershgorinRadius PStar j₀
    linarith
  have h'_sum : 1 - maxGershgorinRadius P' ≤ ∑ k, q k * P' k k := by
    calc
      1 - maxGershgorinRadius P' = (∑ k, q k) * (1 - maxGershgorinRadius P') := by
        rw [hq.sum_eq_one, one_mul]
      _ = ∑ k, q k * (1 - maxGershgorinRadius P') := Finset.sum_mul _ _ _
      _ ≤ ∑ k, q k * P' k k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := gershgorinColRadius_le_maxGershgorinRadius P' k
        rw [gershgorinColRadius_apply] at hk
        exact mul_le_mul_of_nonneg_left (by linarith) (hq.nonneg k)
  linarith

/-- **Lemma 4 (Multiclass Optimality of Equal-Diagonal Bayes Partitions)**: If `UStar` is a
Bayes partition for a prevalence vector `q` and conditional PDFs `p` whose induced confusion
matrix has constant diagonal entries (`P*_{j,j} = P*_{k,k}`), then `UStar` minimizes
`maxGershgorinRadius` over all measurable partitions `U'` of `Γ`. -/
theorem multiclass_equal_diag_bayes_minimizes_maxGershgorinRadius {ι Γ : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsBayesPartition q p UStar)
    (hdiag : ∀ j k, confusionMatrix μ p UStar j j = confusionMatrix μ p UStar k k)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    maxGershgorinRadius (confusionMatrix μ p UStar) ≤
      maxGershgorinRadius (confusionMatrix μ p U') :=
  maxGershgorinRadius_le_of_equal_diag_sum_le hq hdiag
    (weighted_diag_sum_le_of_ae_bayes hp hUStar.isMeasurablePartition
      (fun k ↦ Filter.Eventually.of_forall fun _ hr j ↦ hUStar.le_of_mem k hr j) hU')

/-- Version of Lemma 4 when `UStar` agrees up to `μ`-null sets with `bayesStrictDomain q p`. -/
theorem multiclass_equal_diag_bayes_minimizes_maxGershgorinRadius_of_ae_eq {ι Γ : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Γ] {μ : Measure Γ}
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {UStar : ι → Set Γ} (hUStar : IsMeasurablePartition UStar)
    (hae : ∀ k, UStar k =ᵐ[μ] bayesStrictDomain q p k)
    (hdiag : ∀ j k, confusionMatrix μ p UStar j j = confusionMatrix μ p UStar k k)
    {U' : ι → Set Γ} (hU' : IsMeasurablePartition U') :
    maxGershgorinRadius (confusionMatrix μ p UStar) ≤
      maxGershgorinRadius (confusionMatrix μ p U') := by
  have hae_le : ∀ k, ∀ᵐ r ∂μ, r ∈ UStar k → ∀ j, q j * p j r ≤ q k * p k r := by
    intro k
    filter_upwards [hae k] with r hr hmem j
    have hstrict : r ∈ bayesStrictDomain q p k := hr.mp hmem
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact (hstrict j hjk).le
  exact maxGershgorinRadius_le_of_equal_diag_sum_le hq hdiag
    (weighted_diag_sum_le_of_ae_bayes hp hUStar hae_le hU')

end Papers.arxiv_2508_01065
