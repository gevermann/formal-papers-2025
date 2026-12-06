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

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Core Definitions for Classification and Prevalence Bounds

This module defines the basic probabilistic, measure-theoretic, and matrix objects from Section 2
of Patrone and Kearsley (`arXiv:2508.01065v1`), including discrete class prevalences,
class-conditional probability density functions, measurable partitions of an input space,
classification error, induced confusion matrices, column-wise Gershgorin radii, and properties
(P1)–(P3).

## Main declarations

- `Papers.«arxiv-2508.01065».IsPrevalence`: Discrete probability vector over classes (Definition 1).
- `Papers.«arxiv-2508.01065».IsCondPDF`: Measurable nonnegative density integrating to `1`.
- `Papers.«arxiv-2508.01065».mixturePDF`: Unconditional measurement density `∑ k, q k * p k r`.
- `Papers.«arxiv-2508.01065».IsMeasurablePartition`: Pairwise disjoint measurable cover of `Γ`.
- `Papers.«arxiv-2508.01065».classificationError`: Misclassification probability `ℰ`.
- `Papers.«arxiv-2508.01065».confusionMatrix`: Induced confusion matrix `P_{j,k} = ∫_{D_j} p_k`
  (Definition 2).
- `Papers.«arxiv-2508.01065».gershgorinColRadius` and
  `Papers.«arxiv-2508.01065».maxGershgorinRadius`: Column-wise and maximum Gershgorin radii
  (Definition 3).
- `Papers.«arxiv-2508.01065».IsLeftStochastic`: Left-stochastic property (P1), together with
  column-sum identity (P2) and strict diagonal dominance equivalences (P3).

## Source correspondence

- `sec:background`, Definition 1 (`Assay_Inequalities_7_02.tex`, lines 123–125): `IsPrevalence`.
- Eq. (1) (line 150): `mixturePDF`.
- Eq. (2) (line 156) and Eq. (4) (line 176):
  `classificationError`, `classificationError_eq_trace`.
- Definition 2 (lines 162–168): `confusionMatrix`.
- Definition 3 (lines 196–202): `gershgorinColRadius`, `maxGershgorinRadius`.
- Properties (P1)–(P3) (Eqs. 7–8, lines 210–218): `confusionMatrix_isLeftStochastic`,
  `IsLeftStochastic.one_sub_diag_eq_offDiagColSum`,
  `IsLeftStochastic.offDiagColSum_eq`,
  `IsLeftStochastic.offDiagColSum_one_sub`,
  `IsLeftStochastic.isStrictlyColDiagDominant_iff_half_lt_diag`,
  `IsLeftStochastic.isStrictlyColDiagDominant_iff_maxGershgorinRadius_lt_half`.
-/

public section

namespace Papers.arxiv_2508_01065

open Function Matrix MeasureTheory Set

/-! ### Discrete Prevalences -/

/-- A discrete prevalence vector `q : ι → ℝ` over a finite class index type `ι` has nonnegative
entries summing to `1` (Definition 1). -/
@[nolint defsWithUnderscore]
def IsPrevalence {ι : Type*} [Fintype ι] (q : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1

/-- Unfolding lemma for `IsPrevalence`. -/
@[grind =]
lemma isPrevalence_iff {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    IsPrevalence q ↔ (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 := by
  rfl

/-- Each entry of a prevalence vector is nonnegative. -/
lemma IsPrevalence.nonneg {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : IsPrevalence q) (k : ι) :
    0 ≤ q k :=
  hq.1 k

/-- The entries of a prevalence vector sum to `1`. -/
lemma IsPrevalence.sum_eq_one {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : IsPrevalence q) :
    ∑ k, q k = 1 :=
  hq.2

/-- Each entry of a prevalence vector is at most `1`. -/
lemma IsPrevalence.le_one {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : IsPrevalence q) (k : ι) :
    q k ≤ 1 := by
  calc
    q k ≤ ∑ j, q j := Finset.single_le_sum (fun j _ ↦ hq.nonneg j) (Finset.mem_univ k)
    _ = 1 := hq.sum_eq_one

/-- Convert a real prevalence vector into a `Convexity.StdSimplex NNReal ι` element. -/
@[nolint defsWithUnderscore]
noncomputable def IsPrevalence.toNNRealSimplex {ι : Type*} [Fintype ι]
    {q : ι → ℝ} (hq : IsPrevalence q) : Convexity.StdSimplex NNReal ι where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ Real.toNNReal (q k)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.coe_injective
    push_cast
    have hsum : ∑ k, ((Finsupp.equivFunOnFinite.symm (fun j ↦ Real.toNNReal (q j))) k : ℝ) =
        ∑ k, q k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Real.coe_toNNReal (q k) (hq.nonneg k)]
    rw [hsum, hq.sum_eq_one]

/-- Evaluation of `IsPrevalence.toNNRealSimplex` at a class index. -/
@[simp]
lemma IsPrevalence.coe_toNNRealSimplex_weights {ι : Type*} [Fintype ι]
    {q : ι → ℝ} (hq : IsPrevalence q) (k : ι) :
    (hq.toNNRealSimplex.weights k : ℝ) = q k := by
  simp [IsPrevalence.toNNRealSimplex, Real.coe_toNNReal (q k) (hq.nonneg k)]

/-- A real vector on a finite index type is a prevalence vector if and only if it belongs to the
range of weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem isPrevalence_iff_mem_stdSimplex {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    IsPrevalence q ↔
      q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  rw [isPrevalence_iff, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

/-! ### Conditional Probability Density Functions and Partitions -/

/-- A function `p : Γ → ℝ` is a conditional probability density function with respect to a
measure `μ` if it is measurable, pointwise nonnegative, and integrates to `1` over `Γ`. -/
@[nolint defsWithUnderscore]
def IsCondPDF {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ) (p : Γ → ℝ) : Prop :=
  Measurable p ∧ (∀ r, 0 ≤ p r) ∧ ∫ r, p r ∂μ = 1

/-- Unfolding lemma for `IsCondPDF`. -/
@[grind =]
lemma isCondPDF_iff {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ) (p : Γ → ℝ) :
    IsCondPDF μ p ↔ Measurable p ∧ (∀ r, 0 ≤ p r) ∧ ∫ r, p r ∂μ = 1 := by
  rfl

/-- A conditional PDF is measurable. -/
lemma IsCondPDF.measurable {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) : Measurable p :=
  hp.1

/-- A conditional PDF is pointwise nonnegative. -/
lemma IsCondPDF.nonneg {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) (r : Γ) : 0 ≤ p r :=
  hp.2.1 r

/-- A conditional PDF integrates to `1`. -/
lemma IsCondPDF.integral_eq_one {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) : ∫ r, p r ∂μ = 1 :=
  hp.2.2

/-- A conditional PDF is Bochner integrable with respect to `μ`. -/
lemma IsCondPDF.integrable {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) : Integrable p μ :=
  integrable_of_integral_eq_one hp.integral_eq_one

/-- A conditional PDF is integrable on any subset `D`. -/
lemma IsCondPDF.integrableOn {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) (D : Set Γ) : IntegrableOn p D μ :=
  hp.integrable.integrableOn

/-- Set integrals of a conditional PDF are nonnegative. -/
lemma IsCondPDF.setIntegral_nonneg {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) (D : Set Γ) : 0 ≤ ∫ r in D, p r ∂μ :=
  MeasureTheory.setIntegral_nonneg_of_ae (ae_of_all _ hp.nonneg)

/-- Set integrals of a conditional PDF are at most `1`. -/
lemma IsCondPDF.setIntegral_le_one {Γ : Type*} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → ℝ}
    (hp : IsCondPDF μ p) (D : Set Γ) : ∫ r in D, p r ∂μ ≤ 1 := by
  calc
    ∫ r in D, p r ∂μ ≤ ∫ r, p r ∂μ :=
      setIntegral_le_integral hp.integrable (ae_of_all _ hp.nonneg)
    _ = 1 := hp.integral_eq_one

/-- Absolute continuity of set integrals with respect to the reference measure `μ`. -/
lemma IsCondPDF.setIntegral_eq_zero_of_measure_zero {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} (p : Γ → ℝ) {D : Set Γ} (hD : μ D = 0) :
    ∫ r in D, p r ∂μ = 0 := by
  rw [Measure.restrict_eq_zero.mpr hD, integral_zero_measure]

/-- The measure with density `ENNReal.ofReal (p r)` relative to `μ` induced by a conditional PDF
`p` is a probability measure. -/
theorem IsCondPDF.isProbabilityMeasure_withDensity {Γ : Type*} [MeasurableSpace Γ]
    {μ : Measure Γ} {p : Γ → ℝ} (hp : IsCondPDF μ p) :
    IsProbabilityMeasure (μ.withDensity fun r ↦ ENNReal.ofReal (p r)) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
    hp.integral_eq_one, ENNReal.ofReal_one]

/-- The unconditional measurement density `𝒬(r) = ∑ k, q_k p_k(r)` (Eq. 1). -/
@[nolint defsWithUnderscore]
def mixturePDF {ι Γ : Type*} [Fintype ι] (q : ι → ℝ) (p : ι → Γ → ℝ) (r : Γ) : ℝ :=
  ∑ k, q k * p k r

/-- Unfolding lemma for `mixturePDF`. -/
lemma mixturePDF_def {ι Γ : Type*} [Fintype ι] (q : ι → ℝ) (p : ι → Γ → ℝ) :
    mixturePDF q p = fun r ↦ ∑ k, q k * p k r := by
  rfl

/-- Pointwise evaluation of `mixturePDF`. -/
@[simp]
lemma mixturePDF_apply {ι Γ : Type*} [Fintype ι] (q : ι → ℝ) (p : ι → Γ → ℝ) (r : Γ) :
    mixturePDF q p r = ∑ k, q k * p k r := by
  rfl

/-- The mixture of conditional PDFs weighted by a prevalence vector is a conditional PDF. -/
lemma isCondPDF_mixturePDF {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ] {μ : Measure Γ}
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k)) :
    IsCondPDF μ (mixturePDF q p) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (hp k).measurable
  · intro r
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq.nonneg k) ((hp k).nonneg r)
  · simp_rw [mixturePDF_apply]
    have hsum : ∀ s : Finset ι,
        Integrable (fun r ↦ ∑ k ∈ s, q k * p k r) μ ∧
        ∫ r, ∑ k ∈ s, q k * p k r ∂μ = ∑ k ∈ s, ∫ r, q k * p k r ∂μ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨((hp a).integrable.const_mul (q a)).add ih.1,
          by rw [integral_add ((hp a).integrable.const_mul (q a)) ih.1, ih.2]⟩
    rw [(hsum Finset.univ).2]
    simp_rw [integral_const_mul, (hp _).integral_eq_one, mul_one]
    exact hq.sum_eq_one

/-- An indexed family `U : ι → Set Γ` is a measurable partition of `Γ` if every `U j` is
measurable, the sets are pairwise disjoint, and their union is `Set.univ`. -/
@[nolint defsWithUnderscore]
def IsMeasurablePartition {ι Γ : Type*} [MeasurableSpace Γ] (U : ι → Set Γ) : Prop :=
  (∀ j, MeasurableSet (U j)) ∧ Pairwise (Disjoint on U) ∧ (⋃ j, U j) = Set.univ

/-- Unfolding lemma for `IsMeasurablePartition`. -/
@[grind =]
lemma isMeasurablePartition_iff {ι Γ : Type*} [MeasurableSpace Γ] (U : ι → Set Γ) :
    IsMeasurablePartition U ↔
      (∀ j, MeasurableSet (U j)) ∧ Pairwise (Disjoint on U) ∧ (⋃ j, U j) = Set.univ := by
  rfl

/-- Measurability of each cell in a measurable partition. -/
lemma IsMeasurablePartition.measurableSet {ι Γ : Type*} [MeasurableSpace Γ] {U : ι → Set Γ}
    (hU : IsMeasurablePartition U) (j : ι) : MeasurableSet (U j) :=
  hU.1 j

/-- Pairwise disjointness of cells in a measurable partition. -/
lemma IsMeasurablePartition.pairwise_disjoint {ι Γ : Type*} [MeasurableSpace Γ] {U : ι → Set Γ}
    (hU : IsMeasurablePartition U) : Pairwise (Disjoint on U) :=
  hU.2.1

/-- Union of cells in a measurable partition equals `Set.univ`. -/
lemma IsMeasurablePartition.iUnion_eq_univ {ι Γ : Type*} [MeasurableSpace Γ] {U : ι → Set Γ}
    (hU : IsMeasurablePartition U) : (⋃ j, U j) = Set.univ :=
  hU.2.2

/-- Total integral over a measurable partition equals the integral over the whole space. -/
lemma IsMeasurablePartition.sum_setIntegral {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    {μ : Measure Γ} {U : ι → Set Γ} (hU : IsMeasurablePartition U) {f : Γ → ℝ}
    (hf : Integrable f μ) :
    ∑ j, ∫ r in U j, f r ∂μ = ∫ r, f r ∂μ := by
  rw [← integral_biUnion_finset Finset.univ (fun j _ ↦ hU.measurableSet j)
    (hU.pairwise_disjoint.set_pairwise _) (fun _ _ ↦ hf.integrableOn)]
  have huniv : (⋃ j ∈ (Finset.univ : Finset ι), U j) = Set.univ := by
    simpa using hU.iUnion_eq_univ
  rw [huniv, setIntegral_univ]

/-! ### Classification Error, Confusion Matrix, and Gershgorin Radii -/

/-- The misclassification probability `ℰ = 1 - ∑ j, ∫_{D_j} q_j p_j(r) dμ` associated with
prevalence `q`, conditional PDFs `p`, and decision partition `U` (Eq. 2). -/
@[nolint defsWithUnderscore]
noncomputable def classificationError {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) (U : ι → Set Γ) : ℝ :=
  1 - ∑ j, ∫ r in U j, q j * p j r ∂μ

/-- Unfolding lemma for `classificationError`. -/
lemma classificationError_def {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    classificationError μ q p U = 1 - ∑ j, ∫ r in U j, q j * p j r ∂μ := by
  rfl

/-- The confusion matrix `P` induced by a partition `U` and conditional PDFs `p`, with entries
`P_{j,k} = ∫_{D_j} p_k(r) dμ` (Definition 2, Eq. 3). -/
@[nolint defsWithUnderscore]
noncomputable def confusionMatrix {ι Γ : Type*} [MeasurableSpace Γ]
    (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ r in U j, p k r ∂μ

/-- Unfolding lemma for `confusionMatrix`. -/
lemma confusionMatrix_def {ι Γ : Type*} [MeasurableSpace Γ]
    (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    confusionMatrix μ p U = Matrix.of fun j k ↦ ∫ r in U j, p k r ∂μ := by
  rfl

/-- Entrywise evaluation of `confusionMatrix`. -/
@[simp]
lemma confusionMatrix_apply {ι Γ : Type*} [MeasurableSpace Γ]
    (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) (j k : ι) :
    confusionMatrix μ p U j k = ∫ r in U j, p k r ∂μ := by
  rfl

/-- Trace expression `ℰ = Tr[(I - P) diag(q)]` for the classification error (Eq. 4). -/
theorem classificationError_eq_trace {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    classificationError μ q p U =
      ((1 - confusionMatrix μ p U) * Matrix.diagonal q).trace := by
  rw [classificationError_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    confusionMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_mul, one_mul, Finset.sum_sub_distrib, hq.sum_eq_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-- The `j`-th column-wise Gershgorin radius `ρ_j = 1 - P_{j,j}` (Definition 3). -/
@[nolint defsWithUnderscore]
def gershgorinColRadius {ι : Type*} (P : Matrix ι ι ℝ) (j : ι) : ℝ :=
  1 - P j j

/-- Unfolding lemma for `gershgorinColRadius`. -/
lemma gershgorinColRadius_def {ι : Type*} (P : Matrix ι ι ℝ) (j : ι) :
    gershgorinColRadius P j = 1 - P j j := by
  rfl

/-- Evaluation of `gershgorinColRadius`. -/
@[simp]
lemma gershgorinColRadius_apply {ι : Type*} (P : Matrix ι ι ℝ) (j : ι) :
    gershgorinColRadius P j = 1 - P j j := by
  rfl

/-- The largest column-wise Gershgorin radius `ρ_max = max_j {1 - P_{j,j}}` (Definition 3,
Eq. 6). -/
@[nolint defsWithUnderscore]
def maxGershgorinRadius {ι : Type*} [Fintype ι] [Nonempty ι] (P : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (gershgorinColRadius P)

/-- Unfolding lemma for `maxGershgorinRadius`. -/
lemma maxGershgorinRadius_def {ι : Type*} [Fintype ι] [Nonempty ι] (P : Matrix ι ι ℝ) :
    maxGershgorinRadius P = Finset.univ.sup' Finset.univ_nonempty (gershgorinColRadius P) := by
  rfl

/-- Each column Gershgorin radius is bounded above by `maxGershgorinRadius`. -/
lemma gershgorinColRadius_le_maxGershgorinRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (j : ι) :
    gershgorinColRadius P j ≤ maxGershgorinRadius P :=
  Finset.le_sup' (gershgorinColRadius P) (Finset.mem_univ j)

/-- `maxGershgorinRadius P ≤ r` iff every column Gershgorin radius is at most `r`. -/
lemma maxGershgorinRadius_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) {r : ℝ} :
    maxGershgorinRadius P ≤ r ↔ ∀ j, gershgorinColRadius P j ≤ r := by
  simp [maxGershgorinRadius_def]

/-- `maxGershgorinRadius P < r` iff every column Gershgorin radius is strictly less than `r`. -/
lemma maxGershgorinRadius_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) {r : ℝ} :
    maxGershgorinRadius P < r ↔ ∀ j, gershgorinColRadius P j < r := by
  simp [maxGershgorinRadius_def]

/-- There exists a column index attaining `maxGershgorinRadius`. -/
lemma exists_gershgorinColRadius_eq_maxGershgorinRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) :
    ∃ j, gershgorinColRadius P j = maxGershgorinRadius P := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (gershgorinColRadius P)
  exact ⟨j, hj.symm⟩

/-! ### Left-Stochastic Matrices and Properties (P1)–(P3) -/

/-- A square real matrix `P` is left-stochastic (column-stochastic) if its transpose is
row-stochastic (`ProbabilityTheory.IsStochasticMatrix Pᵀ`), i.e., all entries are nonnegative and
every column sums to `1` (Property P1). -/
@[nolint defsWithUnderscore]
def IsLeftStochastic {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  ProbabilityTheory.IsStochasticMatrix Pᵀ

/-- Unfolding lemma for `IsLeftStochastic`. -/
@[grind =]
lemma isLeftStochastic_iff {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    IsLeftStochastic P ↔ (∀ j k, 0 ≤ P j k) ∧ ∀ k, ∑ j, P j k = 1 := by
  simp only [IsLeftStochastic, ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j k ↦ h1 k j, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun k j ↦ h1 j k, h2⟩⟩

/-- Every entry of a left-stochastic matrix is nonnegative. -/
lemma IsLeftStochastic.nonneg {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (j k : ι) : 0 ≤ P j k :=
  hP.1 k j

/-- Every column of a left-stochastic matrix sums to `1`. -/
lemma IsLeftStochastic.col_sum {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (k : ι) : ∑ j, P j k = 1 :=
  hP.2 k

/-- Every entry of a left-stochastic matrix is at most `1`. -/
lemma IsLeftStochastic.le_one {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (j k : ι) : P j k ≤ 1 := by
  calc
    P j k ≤ ∑ i, P i k := Finset.single_le_sum (fun i _ ↦ hP.nonneg i k) (Finset.mem_univ j)
    _ = 1 := hP.col_sum k

/-- A square real matrix is left-stochastic iff it belongs to `Matrix.colStochastic ℝ ι`. -/
theorem isLeftStochastic_iff_mem_colStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) :
    IsLeftStochastic P ↔ P ∈ Matrix.colStochastic ℝ ι := by
  rw [isLeftStochastic_iff, Matrix.mem_colStochastic_iff_sum]

/-- Pushforward of a prevalence vector by a left-stochastic matrix (`Q = P q`, Section 2). -/
theorem IsLeftStochastic.mulVec_isPrevalence {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) {q : ι → ℝ} (hq : IsPrevalence q) :
    IsPrevalence (P *ᵥ q) := by
  classical
  have hP' : P ∈ Matrix.colStochastic ℝ ι := (isLeftStochastic_iff_mem_colStochastic P).mp hP
  rw [isPrevalence_iff]
  exact ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hP' hq.nonneg,
    (Matrix.sum_mulVec_of_mem_colStochastic hP').trans hq.sum_eq_one⟩

/-- Every column Gershgorin radius of a left-stochastic matrix lies in `[0, 1]`. -/
lemma IsLeftStochastic.gershgorinColRadius_nonneg {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (j : ι) : 0 ≤ gershgorinColRadius P j :=
  sub_nonneg.mpr (hP.le_one j j)

/-- Every column Gershgorin radius of a left-stochastic matrix is at most `1`. -/
lemma IsLeftStochastic.gershgorinColRadius_le_one {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (j : ι) : gershgorinColRadius P j ≤ 1 :=
  sub_le_self 1 (hP.nonneg j j)

/-- The maximum Gershgorin radius of a left-stochastic matrix is nonnegative. -/
lemma IsLeftStochastic.maxGershgorinRadius_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) : 0 ≤ maxGershgorinRadius P := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (hP.gershgorinColRadius_nonneg j).trans (gershgorinColRadius_le_maxGershgorinRadius P j)

/-- The maximum Gershgorin radius of a left-stochastic matrix is at most `1`. -/
lemma IsLeftStochastic.maxGershgorinRadius_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) : maxGershgorinRadius P ≤ 1 :=
  (maxGershgorinRadius_le_iff P).mpr hP.gershgorinColRadius_le_one

/-- Property (P1): The confusion matrix induced by a measurable partition and conditional PDFs is
left-stochastic. -/
theorem confusionMatrix_isLeftStochastic {ι Γ : Type*} [Fintype ι] [MeasurableSpace Γ]
    {μ : Measure Γ} {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    IsLeftStochastic (confusionMatrix μ p U) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun j k ↦ (hp k).setIntegral_nonneg (U j), fun k ↦ ?_⟩
  simp only [confusionMatrix_apply]
  rw [hU.sum_setIntegral (hp k).integrable, (hp k).integral_eq_one]

/-- Property (P2): For a left-stochastic matrix `P`, the diagonal entry
`(I - P)_{k,k} = 1 - P_{k,k}` equals the off-diagonal column sum `∑_{j ≠ k} P_{j,k}`. -/
theorem IsLeftStochastic.one_sub_diag_eq_offDiagColSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k : ι) :
    1 - P k k = ∑ j ∈ Finset.univ.erase k, P j k := by
  have hsum := hP.col_sum k
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P j k) (Finset.mem_univ k)] at hsum
  linarith

/-- Off-diagonal column sum of `P` equals `1 - P k k` for left-stochastic `P` (Property P2). -/
theorem IsLeftStochastic.offDiagColSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k : ι) :
    P.offDiagColSum k = 1 - P k k := by
  rw [Matrix.offDiagColSum_def, hP.one_sub_diag_eq_offDiagColSum k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_of_nonneg (hP.nonneg j k)]

/-- Off-diagonal column sum of `1 - P` equals `1 - P k k` for left-stochastic `P` (Property P2). -/
theorem IsLeftStochastic.offDiagColSum_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k : ι) :
    (1 - P).offDiagColSum k = 1 - P k k := by
  rw [Matrix.offDiagColSum_def, hP.one_sub_diag_eq_offDiagColSum k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [Matrix.one_apply_ne hne, Real.norm_of_nonneg (hP.nonneg j k)]

/-- Property (P3): A left-stochastic matrix `P` is strictly column diagonally dominant if and
only if every diagonal entry satisfies `1 / 2 < P k k`. -/
theorem IsLeftStochastic.isStrictlyColDiagDominant_iff_half_lt_diag {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    P.IsStrictlyColDiagDominant ↔ ∀ k, (1 / 2 : ℝ) < P k k := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  refine forall_congr' fun k ↦ ?_
  rw [hP.offDiagColSum_eq k, Real.norm_of_nonneg (hP.nonneg k k)]
  constructor <;> intro h <;> linarith

/-- Property (P3): For a left-stochastic matrix `P` on a nonempty finite index type, strict column
diagonal dominance is equivalent to `maxGershgorinRadius P < 1 / 2`. -/
theorem IsLeftStochastic.isStrictlyColDiagDominant_iff_maxGershgorinRadius_lt_half {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    P.IsStrictlyColDiagDominant ↔ maxGershgorinRadius P < 1 / 2 := by
  rw [hP.isStrictlyColDiagDominant_iff_half_lt_diag, maxGershgorinRadius_lt_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [gershgorinColRadius_apply]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2508_01065
