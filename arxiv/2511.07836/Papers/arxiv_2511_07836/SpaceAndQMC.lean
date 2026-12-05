module

/-
Source paper attribution (adapted work):
  Author: Julian G. Soltes.
  Title: "Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
    High-Dimensional Numerical Optimization", arXiv:2511.07836 (2026-08-11 revision),
    https://arxiv.org/abs/2511.07836.
  Copyright (c) 2026 Julian G. Soltes, retained under Creative Commons Attribution 4.0
    International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
    https://creativecommons.org/licenses/by/4.0/legalcode (including the Section 5
    disclaimer of warranties).
  Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by the original author is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hypercube Concentration, Search-Box Normalization, and QMC Allocation for HDS

This module formalizes the geometric search-space foundations, power-of-two initial quasi-Monte
Carlo (QMC) sample sizing, optional Gaussian prior spatial weighting, and proportional cluster
sample allocation from Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences
to Accelerate High-Dimensional Numerical Optimization* (arXiv:2511.07836, 2026-08-11 revision),
proved under standard Lean axioms.

## Main declarations

- **Hypercube corner concentration (`section HypercubeConcentration`)**:
  - `unitClosedCube`, `interiorSubcube`, `mem_unitClosedCube`, `mem_interiorSubcube`,
    `measurableSet_unitClosedCube`, `measurableSet_interiorSubcube`,
    `interiorSubcube_subset_unitClosedCube`, `center_mem_interiorSubcube`.
  - Exact Lebesgue hypervolumes `volume_real_unitClosedCube`, `volume_real_interiorSubcube`,
    `volume_real_cornerShell`, and high-dimensional limits
    `tendsto_volume_real_interiorSubcube_zero` and `tendsto_volume_real_cornerShell_one`.
- **Search-box normalization and Hadamard denormalization (`section SearchBoxNormalization`)**:
  - `boxSpan`, `searchBox`, `denormalizeSample`, `normalizeSample`, `denormalizeBatch`,
    `normalizeBatch`, `denormalizeBatch_eq_hadamard`.
  - Inverse identities `normalizeSample_denormalizeSample` and `denormalizeSample_normalizeSample`,
    homeomorphism `denormalizeHomeomorph`, box bijection `bijOn_denormalizeSample_unitClosedCube`,
    and Lebesgue scaling formulas `volume_real_searchBox`, `volume_image_denormalizeSample`, and
    `volume_real_image_denormalizeSample`.
  - CEC2017 benchmark bounds `cec2017Min`, `cec2017Max`, `cec2017Min_lt_cec2017Max`,
    `boxSpan_cec2017`, and `denormalizeSample_cec2017_center`.
- **Initial QMC power-of-two sample sizing (`section InitialQMCSizing`)**:
  - `uncappedInitQmcCount`, `initQmcCount`, `initQmcCount_eq_two_pow`,
    `two_hundred_mul_le_uncappedInitQmcCount`, `uncappedInitQmcCount_lt_four_hundred_mul`,
    `two_hundred_mul_le_two_pow_iff`, `isLeast_uncappedInitQmcCount`,
    `ceil_logb_two_two_hundred_mul`, `initQmcCount_eq_uncapped_iff`, and benchmark evaluations
    `initQmcCount_ten`, `initQmcCount_thirty`, `initQmcCount_fifty`, `initQmcCount_hundred`,
    `initQmcCount_thousand`.
- **Gaussian prior spatial weighting (`section GaussianPriorWeighting`)**:
  - `gaussianPriorWeight`, `gaussianPairBarycenter`, `gaussianPriorWeight_pos`,
    `gaussianPriorWeight_self`, `gaussianPriorWeight_le_one`,
    `gaussianPriorWeight_lt_of_norm_sub_lt`,
    `norm_gaussianPairBarycenter_sub_lt_norm_midpoint_sub`, and `fig2Target`.
- **Proportional cluster sample allocation (`section ClusterSampleAllocation`)**:
  - `roundHalfUp`, `allocatedClusterSamples`, `roundHalfUp_allocated_nonneg`,
    `natCast_allocatedClusterSamples_int`, `allocatedClusterSamples_mono`,
    `allocatedClusterSamples_fin_one`, `sum_allocatedClusterSamples_eq_of_dvd`,
    `abs_sum_allocatedClusterSamples_sub_le`, and concrete
    $D = 10, N = 64, N_{\mathrm{init}} = 2048$ under-rounding and over-rounding witnesses
    `sum_allocatedClusterSamples_underRounding` and `sum_allocatedClusterSamples_overRounding`.

## Source correspondence

References to arXiv:2511.07836 (2026-08-11 revision):
- Section 1 (ll. 37–41): `unitClosedCube`, `interiorSubcube`, `volume_real_unitClosedCube`,
  `volume_real_interiorSubcube`, `volume_real_cornerShell`,
  `tendsto_volume_real_interiorSubcube_zero`, `tendsto_volume_real_cornerShell_one`.
- Sections 2.1.1, 2.2.1, and 2.2.14 Eq. (1) (`\label{fig:hds_distributions}` neighborhood,
  ll. 61, 77–79, 178–183): `boxSpan`, `searchBox`, `denormalizeSample`, `normalizeSample`,
  `denormalizeBatch`, `normalizeBatch`, `denormalizeHomeomorph`,
  `bijOn_denormalizeSample_unitClosedCube`, `volume_real_searchBox`,
  `volume_image_denormalizeSample`, `volume_real_image_denormalizeSample`, `cec2017Min`,
  `cec2017Max`.
- Section 2.2.2 (ll. 80–84): `uncappedInitQmcCount`, `initQmcCount`, `initQmcCount_eq_two_pow`,
  `isLeast_uncappedInitQmcCount`, `ceil_logb_two_two_hundred_mul`, `initQmcCount_eq_uncapped_iff`.
- Section 2.2.3 (`\label{fig:hds_weighted}`, ll. 85–93): `gaussianPriorWeight`,
  `gaussianPairBarycenter`, `norm_gaussianPairBarycenter_sub_lt_norm_midpoint_sub`, `fig2Target`.
- Section 2.2.8 (ll. 124–129): `roundHalfUp`, `allocatedClusterSamples`,
  `sum_allocatedClusterSamples_eq_of_dvd`, `abs_sum_allocatedClusterSamples_sub_le`,
  `sum_allocatedClusterSamples_underRounding`, `sum_allocatedClusterSamples_overRounding`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2511_07836

/-! ### 1. High-Dimensional Hypercube Corner Concentration -/

section HypercubeConcentration

/-- The normalized $D$-dimensional closed unit hypercube $[0, 1]^D \subseteq \mathbb{R}^D$. -/
def unitClosedCube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `unitClosedCube`. -/
lemma unitClosedCube_def (D : ℕ) :
    unitClosedCube D = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_unitClosedCube {D : ℕ} {x : Fin D → ℝ} :
    x ∈ unitClosedCube D ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitClosedCube_def, Set.mem_univ_pi]

/-- The concentric interior subcube $[\delta, 1 - \delta]^D \subseteq \mathbb{R}^D$ separated from
every boundary face of $[0, 1]^D$ by margin $\delta$. -/
def interiorSubcube (D : ℕ) (δ : ℝ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc δ (1 - δ)

/-- Definitional expansion of `interiorSubcube`. -/
lemma interiorSubcube_def (D : ℕ) (δ : ℝ) :
    interiorSubcube D δ = Set.univ.pi fun _ ↦ Set.Icc δ (1 - δ) := rfl

@[simp, grind =]
theorem mem_interiorSubcube {D : ℕ} {δ : ℝ} {x : Fin D → ℝ} :
    x ∈ interiorSubcube D δ ↔ ∀ i, x i ∈ Set.Icc δ (1 - δ) := by
  simp only [interiorSubcube_def, Set.mem_univ_pi]

@[simp]
theorem interiorSubcube_zero (D : ℕ) : interiorSubcube D 0 = unitClosedCube D := by
  ext x; simp

/-- The closed unit hypercube $[0, 1]^D$ is Borel measurable. -/
theorem measurableSet_unitClosedCube (D : ℕ) : MeasurableSet (unitClosedCube D) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every interior subcube $[\delta, 1 - \delta]^D$ is Borel measurable. -/
theorem measurableSet_interiorSubcube (D : ℕ) (δ : ℝ) : MeasurableSet (interiorSubcube D δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The closed unit hypercube $[0, 1]^D$ is compact. -/
theorem isCompact_unitClosedCube (D : ℕ) : IsCompact (unitClosedCube D) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every interior subcube $[\delta, 1 - \delta]^D$ is compact. -/
theorem isCompact_interiorSubcube (D : ℕ) (δ : ℝ) : IsCompact (interiorSubcube D δ) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For any nonnegative margin $\delta \ge 0$, the interior subcube $[\delta, 1 - \delta]^D$ lies
inside $[0, 1]^D$. -/
theorem interiorSubcube_subset_unitClosedCube {D : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    interiorSubcube D δ ⊆ unitClosedCube D := by
  intro x hx
  rw [mem_interiorSubcube] at hx
  rw [mem_unitClosedCube]
  intro i
  obtain ⟨h₁, h₂⟩ := hx i
  exact ⟨hδ.trans h₁, h₂.trans (by linarith)⟩

/-- The geometric center $(1/2, \dots, 1/2)$ belongs to $[0, 1]^D$. -/
theorem center_mem_unitClosedCube (D : ℕ) : (fun _ : Fin D ↦ (1 / 2 : ℝ)) ∈ unitClosedCube D := by
  rw [mem_unitClosedCube]
  intro _
  constructor <;> norm_num

/-- Whenever $\delta \le 1 / 2$, the geometric center $(1/2, \dots, 1/2)$ belongs to the interior
subcube $[\delta, 1 - \delta]^D$. -/
theorem center_mem_interiorSubcube {D : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    (fun _ : Fin D ↦ (1 / 2 : ℝ)) ∈ interiorSubcube D δ := by
  rw [mem_interiorSubcube]
  exact fun _ ↦ ⟨hδ, by linarith⟩

/-- Extended-real Lebesgue volume of the unit hypercube $[0, 1]^D$. -/
theorem volume_unitClosedCube (D : ℕ) : volume (unitClosedCube D) = 1 := by
  rw [unitClosedCube_def, volume_pi_pi]
  simp [Real.volume_Icc]

/-- The real-valued Lebesgue hypervolume of $[0, 1]^D$ equals $1$ in every dimension $D$. -/
theorem volume_real_unitClosedCube (D : ℕ) : volume.real (unitClosedCube D) = 1 := by
  rw [Measure.real, volume_unitClosedCube, ENNReal.toReal_one]

/-- Extended-real Lebesgue volume of the interior subcube $[\delta, 1 - \delta]^D$. -/
theorem volume_interiorSubcube (D : ℕ) (δ : ℝ) :
    volume (interiorSubcube D δ) = ENNReal.ofReal (1 - 2 * δ) ^ D := by
  rw [interiorSubcube_def, volume_pi_pi]
  have hsub : (1 - δ) - δ = 1 - 2 * δ := by ring
  simp [Real.volume_Icc, hsub]

/-- For $\delta \le 1 / 2$, the real-valued Lebesgue hypervolume of the interior subcube
$[\delta, 1 - \delta]^D$ equals $(1 - 2\delta)^D$. -/
theorem volume_real_interiorSubcube (D : ℕ) {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    volume.real (interiorSubcube D δ) = (1 - 2 * δ) ^ D := by
  have hnonneg : 0 ≤ 1 - 2 * δ := by linarith
  rw [Measure.real, volume_interiorSubcube, ← ENNReal.ofReal_pow hnonneg,
    ENNReal.toReal_ofReal (pow_nonneg hnonneg D)]

/-- For $0 \le \delta \le 1 / 2$, the boundary and corner shell
$[0, 1]^D \setminus [\delta, 1 - \delta]^D$ has real-valued Lebesgue hypervolume
$1 - (1 - 2\delta)^D$. -/
theorem volume_real_cornerShell (D : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    volume.real (unitClosedCube D \ interiorSubcube D δ) = 1 - (1 - 2 * δ) ^ D := by
  have hsub : interiorSubcube D δ ⊆ unitClosedCube D := interiorSubcube_subset_unitClosedCube hδ₀
  have hle : volume (interiorSubcube D δ) ≤ volume (unitClosedCube D) := measure_mono hsub
  have hfin_unit : volume (unitClosedCube D) ≠ ⊤ := by
    rw [volume_unitClosedCube]; exact ENNReal.one_ne_top
  have hfin_int : volume (interiorSubcube D δ) ≠ ⊤ := ne_top_of_le_ne_top hfin_unit hle
  rw [Measure.real, measure_sdiff hsub (measurableSet_interiorSubcube D δ).nullMeasurableSet
    hfin_int, ENNReal.toReal_sub_of_le hle hfin_unit, ← Measure.real, ← Measure.real,
    volume_real_unitClosedCube, volume_real_interiorSubcube D hδ₁]

/-- For any fixed positive margin $0 < \delta \le 1 / 2$, the hypervolume of the interior subcube
$[\delta, 1 - \delta]^D$ converges to $0$ as the dimension $D \to \infty$. -/
theorem tendsto_volume_real_interiorSubcube_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    Tendsto (fun D : ℕ ↦ volume.real (interiorSubcube D δ)) atTop (𝓝 0) := by
  simp_rw [volume_real_interiorSubcube _ hδ₁]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- For any fixed positive margin $0 < \delta \le 1 / 2$, the hypervolume fraction in the boundary
and corner shell $[0, 1]^D \setminus [\delta, 1 - \delta]^D$ converges to $1$ as $D \to \infty$. -/
theorem tendsto_volume_real_cornerShell_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    Tendsto (fun D : ℕ ↦ volume.real (unitClosedCube D \ interiorSubcube D δ)) atTop (𝓝 1) := by
  simp_rw [volume_real_cornerShell _ hδ₀.le hδ₁]
  have hlim : Tendsto (fun D : ℕ ↦ (1 - 2 * δ) ^ D) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using tendsto_const_nhds.sub hlim

end HypercubeConcentration

/-! ### 2. Search-Box Normalization and Hadamard Denormalization -/

section SearchBoxNormalization

/-- Coordinatewise span vector $\Delta \mathbf{B} = \mathbf{B}_{\max} - \mathbf{B}_{\min}$ of a
$D$-dimensional rectangular search box. -/
def boxSpan {D : ℕ} (bMin bMax : Fin D → ℝ) : Fin D → ℝ := bMax - bMin

/-- Definitional expansion of `boxSpan`. -/
lemma boxSpan_def {D : ℕ} (bMin bMax : Fin D → ℝ) : boxSpan bMin bMax = bMax - bMin := rfl

@[simp, grind =]
theorem boxSpan_apply {D : ℕ} (bMin bMax : Fin D → ℝ) (i : Fin D) :
    boxSpan bMin bMax i = bMax i - bMin i := rfl

/-- Under strict coordinatewise bounds $B_{\min,i} < B_{\max,i}$, every span component is strictly
positive. -/
theorem boxSpan_pos {D : ℕ} {bMin bMax : Fin D → ℝ} (hB : ∀ i, bMin i < bMax i) (i : Fin D) :
    0 < boxSpan bMin bMax i :=
  sub_pos.mpr (hB i)

/-- Under strict coordinatewise bounds $B_{\min,i} < B_{\max,i}$, every span component is
nonzero. -/
theorem boxSpan_ne_zero {D : ℕ} {bMin bMax : Fin D → ℝ} (hB : ∀ i, bMin i < bMax i) (i : Fin D) :
    boxSpan bMin bMax i ≠ 0 :=
  (boxSpan_pos hB i).ne'

/-- Rectangular parameter search box
$\prod_{i=1}^D [B_{\min,i}, B_{\max,i}] \subseteq \mathbb{R}^D$. -/
def searchBox {D : ℕ} (bMin bMax : Fin D → ℝ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (bMin i) (bMax i)

/-- Definitional expansion of `searchBox`. -/
lemma searchBox_def {D : ℕ} (bMin bMax : Fin D → ℝ) :
    searchBox bMin bMax = Set.univ.pi fun i ↦ Set.Icc (bMin i) (bMax i) := rfl

@[simp, grind =]
theorem mem_searchBox {D : ℕ} {bMin bMax x : Fin D → ℝ} :
    x ∈ searchBox bMin bMax ↔ ∀ i, x i ∈ Set.Icc (bMin i) (bMax i) := by
  simp only [searchBox_def, Set.mem_univ_pi]

/-- Every rectangular search box is Borel measurable. -/
theorem measurableSet_searchBox {D : ℕ} (bMin bMax : Fin D → ℝ) :
    MeasurableSet (searchBox bMin bMax) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

@[simp]
theorem searchBox_zero_one (D : ℕ) : searchBox (0 : Fin D → ℝ) 1 = unitClosedCube D := by
  ext x; simp

/-- Element-wise (Hadamard) denormalization map
$\hat{x} \odot \Delta \mathbf{B} + \mathbf{B}_{\min}$ sending normalized samples in $[0, 1]^D$
back to the search box $[\mathbf{B}_{\min}, \mathbf{B}_{\max}]$. -/
def denormalizeSample {D : ℕ} (bMin bMax xHat : Fin D → ℝ) : Fin D → ℝ :=
  xHat * boxSpan bMin bMax + bMin

/-- Definitional expansion of `denormalizeSample`. -/
lemma denormalizeSample_def {D : ℕ} (bMin bMax xHat : Fin D → ℝ) :
    denormalizeSample bMin bMax xHat = xHat * boxSpan bMin bMax + bMin := rfl

@[simp, grind =]
theorem denormalizeSample_apply {D : ℕ} (bMin bMax xHat : Fin D → ℝ) (i : Fin D) :
    denormalizeSample bMin bMax xHat i = xHat i * boxSpan bMin bMax i + bMin i := rfl

/-- Coordinatewise normalization map $(x - \mathbf{B}_{\min}) / \Delta \mathbf{B}$ sending points of
the search box $[\mathbf{B}_{\min}, \mathbf{B}_{\max}]$ into $[0, 1]^D$. -/
noncomputable def normalizeSample {D : ℕ} (bMin bMax x : Fin D → ℝ) : Fin D → ℝ :=
  fun i ↦ (x i - bMin i) / boxSpan bMin bMax i

/-- Definitional expansion of `normalizeSample`. -/
lemma normalizeSample_def {D : ℕ} (bMin bMax x : Fin D → ℝ) :
    normalizeSample bMin bMax x = fun i ↦ (x i - bMin i) / boxSpan bMin bMax i := rfl

@[simp, grind =]
theorem normalizeSample_apply {D : ℕ} (bMin bMax x : Fin D → ℝ) (i : Fin D) :
    normalizeSample bMin bMax x i = (x i - bMin i) / boxSpan bMin bMax i := rfl

/-- Batch matrix denormalization
$\mathbf{H} = \hat{\mathbf{H}} \odot \Delta \mathbf{B} + \mathbf{B}_{\min}$ acting row-wise on an
$N \times D$ sample matrix. -/
def denormalizeBatch {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (hHat : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun r ↦ denormalizeSample bMin bMax (hHat r)

/-- Definitional expansion of `denormalizeBatch`. -/
lemma denormalizeBatch_def {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (hHat : Matrix (Fin N) (Fin D) ℝ) :
    denormalizeBatch bMin bMax hHat = Matrix.of fun r ↦ denormalizeSample bMin bMax (hHat r) := rfl

@[simp, grind =]
theorem denormalizeBatch_apply {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (hHat : Matrix (Fin N) (Fin D) ℝ) (r : Fin N) (i : Fin D) :
    denormalizeBatch bMin bMax hHat r i = hHat r i * boxSpan bMin bMax i + bMin i := rfl

/-- Matrix Hadamard representation of `denormalizeBatch` matching
$\mathbf{H} = \hat{\mathbf{H}} \odot \Delta \mathbf{B} + \mathbf{B}_{\min}$ with row-broadcast
span and lower-bound matrices. -/
theorem denormalizeBatch_eq_hadamard {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (hHat : Matrix (Fin N) (Fin D) ℝ) :
    denormalizeBatch bMin bMax hHat =
      hHat ⊙ Matrix.of (fun _ : Fin N ↦ boxSpan bMin bMax) +
        Matrix.of (fun _ : Fin N ↦ bMin) := by
  ext r i; simp

/-- Batch matrix normalization acting row-wise on an $N \times D$ sample matrix. -/
noncomputable def normalizeBatch {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (h : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun r ↦ normalizeSample bMin bMax (h r)

/-- Definitional expansion of `normalizeBatch`. -/
lemma normalizeBatch_def {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (h : Matrix (Fin N) (Fin D) ℝ) :
    normalizeBatch bMin bMax h = Matrix.of fun r ↦ normalizeSample bMin bMax (h r) := rfl

@[simp, grind =]
theorem normalizeBatch_apply {N D : ℕ} (bMin bMax : Fin D → ℝ)
    (h : Matrix (Fin N) (Fin D) ℝ) (r : Fin N) (i : Fin D) :
    normalizeBatch bMin bMax h r i = (h r i - bMin i) / boxSpan bMin bMax i := rfl

/-- Normalizing a denormalized sample recovers the original normalized sample whenever
$B_{\min,i} < B_{\max,i}$ for every coordinate $i$. -/
theorem normalizeSample_denormalizeSample {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (xHat : Fin D → ℝ) :
    normalizeSample bMin bMax (denormalizeSample bMin bMax xHat) = xHat := by
  ext i
  have hne : bMax i - bMin i ≠ 0 := boxSpan_ne_zero hB i
  rw [normalizeSample_apply, denormalizeSample_apply, boxSpan_apply, add_sub_cancel_right,
    mul_div_cancel_right₀ _ hne]

/-- Denormalizing a normalized sample recovers the original point whenever
$B_{\min,i} < B_{\max,i}$ for every coordinate $i$. -/
theorem denormalizeSample_normalizeSample {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (x : Fin D → ℝ) :
    denormalizeSample bMin bMax (normalizeSample bMin bMax x) = x := by
  ext i
  have hne : bMax i - bMin i ≠ 0 := boxSpan_ne_zero hB i
  rw [denormalizeSample_apply, normalizeSample_apply, boxSpan_apply, div_mul_cancel₀ _ hne,
    sub_add_cancel]

/-- Batch matrix left-inverse identity for `normalizeBatch` and `denormalizeBatch`. -/
theorem normalizeBatch_denormalizeBatch {N D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (hHat : Matrix (Fin N) (Fin D) ℝ) :
    normalizeBatch bMin bMax (denormalizeBatch bMin bMax hHat) = hHat := by
  ext r i
  exact congr_fun (normalizeSample_denormalizeSample hB (hHat r)) i

/-- Batch matrix right-inverse identity for `denormalizeBatch` and `normalizeBatch`. -/
theorem denormalizeBatch_normalizeBatch {N D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (h : Matrix (Fin N) (Fin D) ℝ) :
    denormalizeBatch bMin bMax (normalizeBatch bMin bMax h) = h := by
  ext r i
  exact congr_fun (denormalizeSample_normalizeSample hB (h r)) i

/-- Coordinatewise affine denormalization bundled as a self-homeomorphism of $\mathbb{R}^D$ when
$B_{\min,i} < B_{\max,i}$ for all $i$. -/
noncomputable def denormalizeHomeomorph {D : ℕ} (bMin bMax : Fin D → ℝ)
    (hB : ∀ i, bMin i < bMax i) : (Fin D → ℝ) ≃ₜ (Fin D → ℝ) where
  toFun := denormalizeSample bMin bMax
  invFun := normalizeSample bMin bMax
  left_inv := normalizeSample_denormalizeSample hB
  right_inv := denormalizeSample_normalizeSample hB
  continuous_toFun := continuous_pi fun i ↦
    ((continuous_apply i).mul continuous_const).add continuous_const
  continuous_invFun := continuous_pi fun i ↦
    ((continuous_apply i).sub continuous_const).div_const _

@[simp, grind =]
theorem denormalizeHomeomorph_apply {D : ℕ} (bMin bMax : Fin D → ℝ)
    (hB : ∀ i, bMin i < bMax i) (xHat : Fin D → ℝ) :
    denormalizeHomeomorph bMin bMax hB xHat = denormalizeSample bMin bMax xHat := rfl

@[simp, grind =]
theorem denormalizeHomeomorph_symm_apply {D : ℕ} (bMin bMax : Fin D → ℝ)
    (hB : ∀ i, bMin i < bMax i) (x : Fin D → ℝ) :
    (denormalizeHomeomorph bMin bMax hB).symm x = normalizeSample bMin bMax x := rfl

/-- Under $B_{\min,i} < B_{\max,i}$, a denormalized vector lies in the search box if and only if
its normalized preimage lies in $[0, 1]^D$. -/
theorem denormalizeSample_mem_searchBox_iff {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) {xHat : Fin D → ℝ} :
    denormalizeSample bMin bMax xHat ∈ searchBox bMin bMax ↔ xHat ∈ unitClosedCube D := by
  rw [mem_searchBox, mem_unitClosedCube]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < bMax i - bMin i := boxSpan_pos hB i
  simp only [Set.mem_Icc, denormalizeSample_apply, boxSpan_apply]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Under $B_{\min,i} < B_{\max,i}$, `denormalizeSample` restricts to a bijection from the unit
hypercube $[0, 1]^D$ onto `searchBox bMin bMax`. -/
theorem bijOn_denormalizeSample_unitClosedCube {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) :
    Set.BijOn (denormalizeSample bMin bMax) (unitClosedCube D) (searchBox bMin bMax) := by
  refine ⟨fun xHat hx ↦ (denormalizeSample_mem_searchBox_iff hB).mpr hx,
    (denormalizeHomeomorph bMin bMax hB).injective.injOn, fun x hx ↦ ?_⟩
  refine ⟨normalizeSample bMin bMax x, ?_, denormalizeSample_normalizeSample hB x⟩
  rwa [← denormalizeSample_mem_searchBox_iff hB, denormalizeSample_normalizeSample hB]

/-- Extended-real Lebesgue volume of `searchBox bMin bMax`. -/
theorem volume_searchBox {D : ℕ} (bMin bMax : Fin D → ℝ) :
    volume (searchBox bMin bMax) = ∏ i : Fin D, ENNReal.ofReal (boxSpan bMin bMax i) := by
  rw [searchBox_def, volume_pi_pi]
  simp [Real.volume_Icc, boxSpan_apply]

/-- For coordinatewise ordered bounds $B_{\min,i} \le B_{\max,i}$, the real-valued Lebesgue
hypervolume of `searchBox bMin bMax` equals $\prod_{i=1}^D \Delta B_i$. -/
theorem volume_real_searchBox {D : ℕ} {bMin bMax : Fin D → ℝ} (hB : ∀ i, bMin i ≤ bMax i) :
    volume.real (searchBox bMin bMax) = ∏ i : Fin D, boxSpan bMin bMax i := by
  rw [Measure.real, volume_searchBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hB i))

/-- Under $B_{\min,i} < B_{\max,i}$, denormalization scales the extended-real Lebesgue measure of
every subset $s \subseteq \mathbb{R}^D$ by the Jacobian factor $\prod_{i=1}^D \Delta B_i$. -/
theorem volume_image_denormalizeSample {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (s : Set (Fin D → ℝ)) :
    volume (denormalizeSample bMin bMax '' s) =
      ENNReal.ofReal (∏ i : Fin D, boxSpan bMin bMax i) * volume s := by
  let invSpan : Fin D → ℝ := fun i ↦ (boxSpan bMin bMax i)⁻¹
  let scaleHomeo : (Fin D → ℝ) ≃ₜ (Fin D → ℝ) :=
    { toFun := fun x i ↦ boxSpan bMin bMax i * x i
      invFun := fun y i ↦ invSpan i * y i
      left_inv := fun x ↦ funext fun i ↦ inv_mul_cancel_left₀ (boxSpan_ne_zero hB i) (x i)
      right_inv := fun y ↦ funext fun i ↦ mul_inv_cancel_left₀ (boxSpan_ne_zero hB i) (y i)
      continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i) }
  have himg : denormalizeSample bMin bMax '' s = (· + (-bMin)) ⁻¹' (scaleHomeo '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    refine exists_congr fun x ↦ and_congr_right' ⟨?_, ?_⟩
    · rintro rfl
      ext i
      change boxSpan bMin bMax i * x i = denormalizeSample bMin bMax x i + (-bMin) i
      rw [denormalizeSample_apply, Pi.neg_apply]; ring
    · intro h
      ext i
      have hi := congr_fun h i
      change boxSpan bMin bMax i * x i = y i + (-bMin) i at hi
      rw [Pi.neg_apply] at hi
      rw [denormalizeSample_apply]; linarith
  have hdet_ne : Matrix.det (Matrix.diagonal invSpan) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (boxSpan_ne_zero hB i)
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  have hscale : volume (scaleHomeo '' s) =
      ENNReal.ofReal (∏ i : Fin D, boxSpan bMin bMax i) * volume s := by
    rw [scaleHomeo.image_eq_preimage_symm]
    have hme : volume (scaleHomeo.symm ⁻¹' s) = Measure.map scaleHomeo.symm volume s :=
      (scaleHomeo.symm.toMeasurableEquiv.map_apply s).symm
    have hfn : (scaleHomeo.symm : (Fin D → ℝ) → (Fin D → ℝ)) =
        Matrix.toLin' (Matrix.diagonal invSpan) := by
      ext y i; simp [scaleHomeo, Matrix.diagonal_toLin']
    rw [hme, hfn, hmap, smul_apply, smul_eq_mul]
    congr 2
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib, inv_inv,
      abs_of_pos (Finset.prod_pos fun i _ ↦ boxSpan_pos hB i)]
  rw [himg, measure_preimage_add_right, hscale]

/-- Under $B_{\min,i} < B_{\max,i}$, denormalization scales the real-valued Lebesgue volume of
every subset $s \subseteq \mathbb{R}^D$ by $\prod_{i=1}^D \Delta B_i$. -/
theorem volume_real_image_denormalizeSample {D : ℕ} {bMin bMax : Fin D → ℝ}
    (hB : ∀ i, bMin i < bMax i) (s : Set (Fin D → ℝ)) :
    volume.real (denormalizeSample bMin bMax '' s) =
      (∏ i : Fin D, boxSpan bMin bMax i) * volume.real s := by
  have hpos : 0 ≤ ∏ i : Fin D, boxSpan bMin bMax i :=
    Finset.prod_nonneg fun i _ ↦ (boxSpan_pos hB i).le
  rw [Measure.real, Measure.real, volume_image_denormalizeSample hB s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpos]

/-- Lower bound vector $(-100, \dots, -100)$ of the $D$-dimensional CEC2017 benchmark box
$[-100, 100]^D$. -/
def cec2017Min (D : ℕ) : Fin D → ℝ := fun _ ↦ -100

/-- Definitional expansion of `cec2017Min`. -/
lemma cec2017Min_def (D : ℕ) : cec2017Min D = fun _ ↦ -100 := rfl

@[simp, grind =]
theorem cec2017Min_apply (D : ℕ) (i : Fin D) : cec2017Min D i = -100 := rfl

/-- Upper bound vector $(100, \dots, 100)$ of the $D$-dimensional CEC2017 benchmark box
$[-100, 100]^D$. -/
def cec2017Max (D : ℕ) : Fin D → ℝ := fun _ ↦ 100

/-- Definitional expansion of `cec2017Max`. -/
lemma cec2017Max_def (D : ℕ) : cec2017Max D = fun _ ↦ 100 := rfl

@[simp, grind =]
theorem cec2017Max_apply (D : ℕ) (i : Fin D) : cec2017Max D i = 100 := rfl

/-- Strict coordinatewise bound $-100 < 100$ for the CEC2017 benchmark box. -/
theorem cec2017Min_lt_cec2017Max (D : ℕ) (i : Fin D) : cec2017Min D i < cec2017Max D i := by
  norm_num [cec2017Min_apply, cec2017Max_apply]

@[simp]
theorem boxSpan_cec2017 (D : ℕ) : boxSpan (cec2017Min D) (cec2017Max D) = fun _ ↦ 200 := by
  ext i; norm_num

@[simp]
theorem denormalizeSample_cec2017_center (D : ℕ) :
    denormalizeSample (cec2017Min D) (cec2017Max D) (fun _ ↦ (2⁻¹ : ℝ)) = 0 := by
  ext i; norm_num

end SearchBoxNormalization

/-! ### 3. Initial QMC Power-of-Two Sample Sizing -/

section InitialQMCSizing

/-- Uncapped initial QMC power-of-two sample count $2^{\lceil \log_2(200 D) \rceil}$ expressed via
`Nat.clog`. -/
def uncappedInitQmcCount (D : ℕ) : ℕ := 2 ^ Nat.clog 2 (200 * D)

/-- Definitional expansion of `uncappedInitQmcCount`. -/
lemma uncappedInitQmcCount_def (D : ℕ) : uncappedInitQmcCount D = 2 ^ Nat.clog 2 (200 * D) := rfl

/-- Default HDS initial Sobol QMC sample count
$N_{\mathrm{init}}(D) = \min(2^{\lceil \log_2(200 D) \rceil}, 2^{15})$. -/
def initQmcCount (D : ℕ) : ℕ := min (uncappedInitQmcCount D) (2 ^ 15)

/-- Definitional expansion of `initQmcCount`. -/
lemma initQmcCount_def (D : ℕ) : initQmcCount D = min (uncappedInitQmcCount D) (2 ^ 15) := rfl

/-- `initQmcCount D` is always an exact power of two $2^{\min(\lceil \log_2(200 D) \rceil, 15)}$,
preserving Sobol net balance. -/
theorem initQmcCount_eq_two_pow (D : ℕ) :
    initQmcCount D = 2 ^ min (Nat.clog 2 (200 * D)) 15 := by
  rw [initQmcCount_def, uncappedInitQmcCount_def]
  rcases le_total (Nat.clog 2 (200 * D)) 15 with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2) h)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)]

/-- The uncapped power-of-two count always covers at least $200 D$ initial samples. -/
theorem two_hundred_mul_le_uncappedInitQmcCount (D : ℕ) : 200 * D ≤ uncappedInitQmcCount D :=
  Nat.le_pow_clog (by decide : 1 < 2) (200 * D)

/-- For every positive dimension $D > 0$, `uncappedInitQmcCount D` is strictly less than $400 D$. -/
theorem uncappedInitQmcCount_lt_four_hundred_mul {D : ℕ} (hD : 0 < D) :
    uncappedInitQmcCount D < 400 * D := by
  rw [uncappedInitQmcCount_def]
  have hgt : 1 < 200 * D := by omega
  have hclog_pos : 0 < Nat.clog 2 (200 * D) := Nat.clog_pos (by decide : 1 < 2) hgt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hclog_pos.ne'
  rw [hk, pow_succ]
  have hlt : 2 ^ k < 200 * D := by
    by_contra! hle
    have hclog_le : Nat.clog 2 (200 * D) ≤ k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  omega

/-- A power of two $2^k$ dominates $200 D$ if and only if it dominates `uncappedInitQmcCount D`. -/
theorem two_hundred_mul_le_two_pow_iff {D k : ℕ} :
    200 * D ≤ 2 ^ k ↔ uncappedInitQmcCount D ≤ 2 ^ k := by
  rw [uncappedInitQmcCount_def, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

/-- `uncappedInitQmcCount D` is the least power of two greater than or equal to $200 D$. -/
theorem isLeast_uncappedInitQmcCount (D : ℕ) :
    IsLeast {m : ℕ | (∃ k : ℕ, m = 2 ^ k) ∧ 200 * D ≤ m} (uncappedInitQmcCount D) := by
  refine ⟨⟨⟨Nat.clog 2 (200 * D), rfl⟩, two_hundred_mul_le_uncappedInitQmcCount D⟩, ?_⟩
  rintro m ⟨⟨k, rfl⟩, hm⟩
  exact two_hundred_mul_le_two_pow_iff.mp hm

/-- For every positive dimension $D > 0$, the real base-$2$ ceiling $\lceil \log_2(200 D) \rceil$
agrees with `Nat.clog 2 (200 * D)`. -/
theorem ceil_logb_two_two_hundred_mul {D : ℕ} (hD : 0 < D) :
    ⌈Real.logb 2 (200 * (D : ℝ))⌉ = (Nat.clog 2 (200 * D) : ℤ) := by
  have hgt : 1 < 200 * D := by omega
  have hclog_pos : 0 < Nat.clog 2 (200 * D) := Nat.clog_pos (by decide : 1 < 2) hgt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hclog_pos.ne'
  change Nat.clog 2 (200 * D) = k + 1 at hk
  have hpos : (0 : ℝ) < 200 * (D : ℝ) := by positivity
  have hlt_nat : 2 ^ k < 200 * D := by
    by_contra! hle
    have hclog_le : Nat.clog 2 (200 * D) ≤ k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  have hle_nat : 200 * D ≤ 2 ^ (k + 1) := by
    rw [← hk]; exact two_hundred_mul_le_uncappedInitQmcCount D
  rw [hk, Int.ceil_eq_iff]
  push_cast
  rw [add_sub_cancel_right]
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos, Real.rpow_natCast]
    exact_mod_cast hlt_nat
  · rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1 : ℕ) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow]
    exact_mod_cast hle_nat

/-- The $2^{15} = 32768$ cap leaves the uncapped power-of-two size unchanged if and only if
$D \le 163$. -/
theorem initQmcCount_eq_uncapped_iff {D : ℕ} :
    initQmcCount D = uncappedInitQmcCount D ↔ D ≤ 163 := by
  rw [initQmcCount_def, min_eq_left_iff, ← two_hundred_mul_le_two_pow_iff]; omega

@[simp] theorem initQmcCount_ten : initQmcCount 10 = 2048 := by decide

@[simp] theorem initQmcCount_thirty : initQmcCount 30 = 8192 := by decide

@[simp] theorem initQmcCount_fifty : initQmcCount 50 = 16384 := by decide

@[simp] theorem initQmcCount_hundred : initQmcCount 100 = 32768 := by decide

@[simp] theorem initQmcCount_thousand : initQmcCount 1000 = 32768 := by decide

end InitialQMCSizing

/-! ### 4. Gaussian Prior Spatial Weighting -/

section GaussianPriorWeighting

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Isotropic Gaussian prior weight $\exp(-\|x - \mu\|^2 / (2 \sigma^2))$ centered at a prior
target $\mu$ with bandwidth $\sigma$. -/
noncomputable def gaussianPriorWeight (μ : E) (σ : ℝ) (x : E) : ℝ :=
  Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `gaussianPriorWeight`. -/
lemma gaussianPriorWeight_def (μ : E) (σ : ℝ) (x : E) :
    gaussianPriorWeight μ σ x = Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Every Gaussian prior weight is strictly positive. -/
theorem gaussianPriorWeight_pos (μ : E) (σ : ℝ) (x : E) : 0 < gaussianPriorWeight μ σ x :=
  Real.exp_pos _

@[simp, grind =]
theorem gaussianPriorWeight_self (μ : E) (σ : ℝ) : gaussianPriorWeight μ σ μ = 1 := by
  simp [gaussianPriorWeight_def]

/-- For $\sigma > 0$, every Gaussian prior weight is bounded above by $1$. -/
theorem gaussianPriorWeight_le_one (μ : E) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    gaussianPriorWeight μ σ x ≤ 1 := by
  rw [gaussianPriorWeight_def, Real.exp_le_one_iff]
  have hden : 0 < 2 * σ ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le

/-- For $\sigma > 0$, samples strictly closer in norm to the prior target $\mu$ receive strictly
larger Gaussian weight. -/
theorem gaussianPriorWeight_lt_of_norm_sub_lt {μ x y : E} {σ : ℝ} (hσ : 0 < σ)
    (hxy : ‖x - μ‖ < ‖y - μ‖) :
    gaussianPriorWeight μ σ y < gaussianPriorWeight μ σ x := by
  rw [gaussianPriorWeight_def, gaussianPriorWeight_def, Real.exp_lt_exp]
  have hsq : ‖x - μ‖ ^ 2 < ‖y - μ‖ ^ 2 :=
    sq_lt_sq.mpr (by simpa only [abs_norm] using hxy)
  have hden : 0 < 2 * σ ^ 2 := by positivity
  exact div_lt_div_of_pos_right (neg_lt_neg hsq) hden

end NormedGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sample Gaussian-weighted barycenter
$\frac{w(x)}{w(x) + w(y)} x + \frac{w(y)}{w(x) + w(y)} y$. -/
noncomputable def gaussianPairBarycenter (μ : E) (σ : ℝ) (x y : E) : E :=
  let wx := gaussianPriorWeight μ σ x
  let wy := gaussianPriorWeight μ σ y
  (wx / (wx + wy)) • x + (wy / (wx + wy)) • y

/-- Definitional expansion of `gaussianPairBarycenter`. -/
lemma gaussianPairBarycenter_def (μ : E) (σ : ℝ) (x y : E) :
    gaussianPairBarycenter μ σ x y =
      (gaussianPriorWeight μ σ x / (gaussianPriorWeight μ σ x + gaussianPriorWeight μ σ y)) • x +
        (gaussianPriorWeight μ σ y / (gaussianPriorWeight μ σ x + gaussianPriorWeight μ σ y)) • y :=
  rfl

@[simp]
theorem gaussianPairBarycenter_self (μ : E) (σ : ℝ) (x : E) :
    gaussianPairBarycenter μ σ x x = x := by
  rw [gaussianPairBarycenter_def, ← add_smul, ← add_div,
    div_self (by linarith [gaussianPriorWeight_pos μ σ x]), one_smul]

/-- Whenever $\sigma > 0$ and sample $x$ lies strictly closer to the prior target $\mu$ than the
unweighted midpoint of $x$ and $y$, the Gaussian-weighted pair barycenter is shifted strictly closer
to $\mu$ than the unweighted midpoint. -/
theorem norm_gaussianPairBarycenter_sub_lt_norm_midpoint_sub {μ x y : E} {σ : ℝ} (hσ : 0 < σ)
    (hm : ‖x - μ‖ < ‖midpoint ℝ x y - μ‖) :
    ‖gaussianPairBarycenter μ σ x y - μ‖ < ‖midpoint ℝ x y - μ‖ := by
  have hmid_eq : midpoint ℝ x y - μ = (2⁻¹ : ℝ) • (x - μ) + (2⁻¹ : ℝ) • (y - μ) := by
    have hμ : μ = (2⁻¹ : ℝ) • μ + (2⁻¹ : ℝ) • μ := by rw [← add_smul]; norm_num
    calc
      midpoint ℝ x y - μ
          = ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) - ((2⁻¹ : ℝ) • μ + (2⁻¹ : ℝ) • μ) := by
            rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, ← hμ]
      _ = (2⁻¹ : ℝ) • (x - μ) + (2⁻¹ : ℝ) • (y - μ) := by rw [smul_sub, smul_sub]; abel
  have hxy : ‖x - μ‖ < ‖y - μ‖ := by
    have htri : ‖midpoint ℝ x y - μ‖ ≤ (2⁻¹ : ℝ) * ‖x - μ‖ + (2⁻¹ : ℝ) * ‖y - μ‖ := by
      rw [hmid_eq]
      refine (norm_add_le _ _).trans ?_
      simp [norm_smul]
    linarith
  set wx := gaussianPriorWeight μ σ x
  set wy := gaussianPriorWeight μ σ y
  have hwy_pos : 0 < wy := gaussianPriorWeight_pos μ σ y
  have hsum_pos : 0 < wx + wy := add_pos (gaussianPriorWeight_pos μ σ x) hwy_pos
  have hwy_lt_wx : wy < wx := gaussianPriorWeight_lt_of_norm_sub_lt hσ hxy
  set α : ℝ := (wx - wy) / (wx + wy)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hwy_lt_wx) hsum_pos
  have h1α : 1 - α = 2 * wy / (wx + wy) := by dsimp [α]; field_simp [hsum_pos.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α]; positivity
  have hbary_eq :
      gaussianPairBarycenter μ σ x y - μ =
        α • (x - μ) + (1 - α) • (midpoint ℝ x y - μ) := by
    have hμ : μ = (wx / (wx + wy)) • μ + (wy / (wx + wy)) • μ := by
      rw [← add_smul, ← add_div, div_self hsum_pos.ne', one_smul]
    have hc1 : α + (1 - α) * 2⁻¹ = wx / (wx + wy) := by
      rw [h1α]; dsimp [α]; field_simp [hsum_pos.ne']; ring
    have hc2 : (1 - α) * 2⁻¹ = wy / (wx + wy) := by rw [h1α]; field_simp [hsum_pos.ne']
    calc
      gaussianPairBarycenter μ σ x y - μ
          = ((wx / (wx + wy)) • x + (wy / (wx + wy)) • y) -
              ((wx / (wx + wy)) • μ + (wy / (wx + wy)) • μ) := by
            rw [gaussianPairBarycenter_def, ← hμ]
      _ = (wx / (wx + wy)) • (x - μ) + (wy / (wx + wy)) • (y - μ) := by
            rw [smul_sub, smul_sub]; abel
      _ = (α + (1 - α) * 2⁻¹) • (x - μ) + ((1 - α) * 2⁻¹) • (y - μ) := by rw [hc1, hc2]
      _ = α • (x - μ) + (1 - α) • (midpoint ℝ x y - μ) := by
            rw [add_smul, hmid_eq, smul_add, smul_smul, smul_smul, add_assoc]
  rw [hbary_eq]
  calc
    ‖α • (x - μ) + (1 - α) • (midpoint ℝ x y - μ)‖
        ≤ ‖α • (x - μ)‖ + ‖(1 - α) • (midpoint ℝ x y - μ)‖ := norm_add_le _ _
    _ = α * ‖x - μ‖ + (1 - α) * ‖midpoint ℝ x y - μ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg h1α_pos.le]
    _ < α * ‖midpoint ℝ x y - μ‖ + (1 - α) * ‖midpoint ℝ x y - μ‖ := by nlinarith
    _ = ‖midpoint ℝ x y - μ‖ := by ring

end NormedSpace

/-- Two-dimensional prior target $(0.25, 0.25) \in \mathbb{R}^2$ illustrated in Figure 2 of Soltes
(arXiv:2511.07836, Section 2.2.3). -/
noncomputable def fig2Target : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (0.25 : ℝ)

/-- Definitional expansion of `fig2Target`. -/
lemma fig2Target_def : fig2Target = WithLp.toLp 2 fun _ ↦ (0.25 : ℝ) := rfl

@[simp, grind =]
theorem fig2Target_apply (i : Fin 2) : fig2Target i = 1 / 4 := by
  change (0.25 : ℝ) = 1 / 4; norm_num

end GaussianPriorWeighting

/-! ### 5. Proportional Cluster Sample Allocation -/

section ClusterSampleAllocation

/-- Half-up rounding $\lfloor x + 1/2 \rfloor$ from $\mathbb{R}$ to $\mathbb{Z}$. -/
noncomputable def roundHalfUp (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Definitional expansion of `roundHalfUp`. -/
lemma roundHalfUp_def (x : ℝ) : roundHalfUp x = ⌊x + 1 / 2⌋ := rfl

/-- `roundHalfUp` is monotone on $\mathbb{R}$. -/
theorem roundHalfUp_mono : Monotone roundHalfUp := fun _ _ h ↦ Int.floor_mono (by linarith)

@[simp, grind =]
theorem roundHalfUp_intCast (m : ℤ) : roundHalfUp (m : ℝ) = m := by
  rw [roundHalfUp_def, Int.floor_intCast_add]
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  omega

@[simp, grind =]
theorem roundHalfUp_natCast (m : ℕ) : roundHalfUp (m : ℝ) = m := roundHalfUp_intCast (m : ℤ)

/-- Every real number lies within distance $1 / 2$ of its half-up integer rounding. -/
theorem abs_roundHalfUp_sub_le_half (x : ℝ) : |(roundHalfUp x : ℝ) - x| ≤ 1 / 2 := by
  rw [roundHalfUp_def, abs_le]
  have hle : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

/-- Number of samples $N_k = \mathrm{round}(N n_k / \sum_{i=1}^K n_i)$ allocated to cluster $k$
from a target budget $N$ and initial cluster counts $n$. -/
noncomputable def allocatedClusterSamples {K : ℕ} (N : ℕ) (n : Fin K → ℕ) (k : Fin K) : ℕ :=
  Int.toNat (roundHalfUp ((N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ)))

/-- Definitional expansion of `allocatedClusterSamples`. -/
lemma allocatedClusterSamples_def {K : ℕ} (N : ℕ) (n : Fin K → ℕ) (k : Fin K) :
    allocatedClusterSamples N n k =
      Int.toNat (roundHalfUp ((N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ))) := rfl

/-- Nonnegativity guard ensuring `Int.toNat` in `allocatedClusterSamples` never truncates negative
integers. -/
theorem roundHalfUp_allocated_nonneg {K : ℕ} (N : ℕ) (n : Fin K → ℕ) (k : Fin K) :
    0 ≤ roundHalfUp ((N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ)) := by
  rw [roundHalfUp_def]
  refine Int.floor_nonneg.mpr ?_
  have hden : 0 ≤ ∑ i : Fin K, (n i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (n i)
  have hnum : 0 ≤ (N : ℝ) * (n k : ℝ) := mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg (n k))
  have hquot : 0 ≤ (N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ) := div_nonneg hnum hden
  linarith

@[simp]
theorem natCast_allocatedClusterSamples_int {K : ℕ} (N : ℕ) (n : Fin K → ℕ) (k : Fin K) :
    (allocatedClusterSamples N n k : ℤ) =
      roundHalfUp ((N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ)) :=
  Int.toNat_of_nonneg (roundHalfUp_allocated_nonneg N n k)

/-- Clusters with larger initial QMC counts $n_j \le n_k$ receive at least as many allocated
samples $N_j \le N_k$. -/
theorem allocatedClusterSamples_mono {K : ℕ} (N : ℕ) (n : Fin K → ℕ) {j k : Fin K}
    (h : n j ≤ n k) :
    allocatedClusterSamples N n j ≤ allocatedClusterSamples N n k := by
  rw [← Int.ofNat_le, natCast_allocatedClusterSamples_int, natCast_allocatedClusterSamples_int]
  refine roundHalfUp_mono ?_
  have hcast : (n j : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr h
  have hden : 0 ≤ ∑ i : Fin K, (n i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (n i)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg N)) hden

/-- For a single nonempty cluster ($K = 1$ with $n_0 > 0$), all $N$ samples are allocated to that
cluster. -/
theorem allocatedClusterSamples_fin_one (N : ℕ) {n : Fin 1 → ℕ} (hn : 0 < n 0) (k : Fin 1) :
    allocatedClusterSamples N n k = N := by
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  have hne : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Int.ofNat_inj, natCast_allocatedClusterSamples_int, Fin.sum_univ_one,
    mul_div_cancel_right₀ _ hne, roundHalfUp_natCast]

/-- Whenever the positive total count $\sum_{i=1}^K n_i$ divides $N n_k$ for every cluster $k$,
proportional allocation conserves the exact sample budget $\sum_{k=1}^K N_k = N$. -/
theorem sum_allocatedClusterSamples_eq_of_dvd {K : ℕ} (N : ℕ) {n : Fin K → ℕ}
    (hn : 0 < ∑ i : Fin K, n i) (hdvd : ∀ k : Fin K, (∑ i : Fin K, n i) ∣ N * n k) :
    ∑ k : Fin K, allocatedClusterSamples N n k = N := by
  set M := ∑ i : Fin K, n i
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_cast : (∑ i : Fin K, (n i : ℝ)) = (M : ℝ) := (Nat.cast_sum Finset.univ n).symm
  have hterm : ∀ k : Fin K, allocatedClusterSamples N n k = N * n k / M := by
    intro k
    obtain ⟨q, hq⟩ := hdvd k
    have hq_div : N * n k / M = q := by rw [hq, Nat.mul_div_right q hn]
    have hq_real : (N : ℝ) * (n k : ℝ) / ∑ i : Fin K, (n i : ℝ) = (q : ℝ) := by
      rw [hsum_cast, div_eq_iff hM_real]
      exact_mod_cast hq.trans (mul_comm M q)
    rw [hq_div, ← Int.ofNat_inj, natCast_allocatedClusterSamples_int, hq_real, roundHalfUp_natCast]
  have hmul : M * ∑ k : Fin K, allocatedClusterSamples N n k = M * N := by
    rw [Finset.mul_sum]
    calc
      ∑ k : Fin K, M * allocatedClusterSamples N n k
          = ∑ k : Fin K, N * n k := Finset.sum_congr rfl fun k _ ↦ by
            rw [hterm k]; exact Nat.mul_div_cancel' (hdvd k)
      _ = N * M := by rw [← Finset.mul_sum]
      _ = M * N := mul_comm N M
  exact Nat.eq_of_mul_eq_mul_left hn hmul

/-- Sharp apportionment error bound: for any positive total initial count $\sum_{i=1}^K n_i > 0$,
the sum of rounded cluster allocations deviates from $N$ by at most $K / 2$. -/
theorem abs_sum_allocatedClusterSamples_sub_le {K : ℕ} (N : ℕ) {n : Fin K → ℕ}
    (hn : 0 < ∑ i : Fin K, n i) :
    |(∑ k : Fin K, (allocatedClusterSamples N n k : ℝ)) - (N : ℝ)| ≤ (K : ℝ) / 2 := by
  set S : ℝ := ∑ i : Fin K, (n i : ℝ)
  have hS_pos : 0 < S := by
    have hcast : ((∑ i : Fin K, n i : ℕ) : ℝ) = S := Nat.cast_sum Finset.univ n
    rw [← hcast]; exact Nat.cast_pos.mpr hn
  have hquota_sum : ∑ k : Fin K, (N : ℝ) * (n k : ℝ) / S = (N : ℝ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hS_pos.ne']
  rw [← hquota_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ k : Fin K, ((allocatedClusterSamples N n k : ℝ) - (N : ℝ) * (n k : ℝ) / S)|
        ≤ ∑ k : Fin K, |(allocatedClusterSamples N n k : ℝ) - (N : ℝ) * (n k : ℝ) / S| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, (1 / 2 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have hint : (allocatedClusterSamples N n k : ℝ) =
              (roundHalfUp ((N : ℝ) * (n k : ℝ) / S) : ℝ) := by
            rw [← Int.cast_natCast, natCast_allocatedClusterSamples_int]
          rw [hint]; exact abs_roundHalfUp_sub_le_half _
    _ = (K : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- At the CEC2017 $D = 10$ initial QMC count $N_{\mathrm{init}} = 2048$ and target budget $N = 64$,
cluster counts $(683, 683, 682)$ partition $2048$ and under-allocate to $63 < 64$ total samples. -/
theorem sum_allocatedClusterSamples_underRounding :
    (∑ i : Fin 3, (![683, 683, 682] : Fin 3 → ℕ) i = initQmcCount 10) ∧
      ∑ k : Fin 3, allocatedClusterSamples 64 ![683, 683, 682] k = 63 := by
  refine ⟨by simp [Fin.sum_univ_three], ?_⟩
  have hsum : (∑ i : Fin 3, ((![683, 683, 682] : Fin 3 → ℕ) i : ℝ)) = 2048 := by
    norm_num [Fin.sum_univ_three]
  have h683 : ∀ k : Fin 3, (![683, 683, 682] : Fin 3 → ℕ) k = 683 →
      allocatedClusterSamples 64 ![683, 683, 682] k = 21 := fun k hk ↦ by
    rw [← Int.ofNat_inj, natCast_allocatedClusterSamples_int, hsum, hk, roundHalfUp_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : allocatedClusterSamples 64 ![683, 683, 682] 2 = 21 := by
    rw [← Int.ofNat_inj, natCast_allocatedClusterSamples_int, hsum, roundHalfUp_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Fin.sum_univ_three, h683 0 rfl, h683 1 rfl, h2]

/-- At the CEC2017 $D = 10$ initial QMC count $N_{\mathrm{init}} = 2048$ and target budget $N = 64$,
cluster counts $(534, 534, 534, 446)$ partition $2048$ and over-allocate to $65 > 64$ total
samples. -/
theorem sum_allocatedClusterSamples_overRounding :
    (∑ i : Fin 4, (![534, 534, 534, 446] : Fin 4 → ℕ) i = initQmcCount 10) ∧
      ∑ k : Fin 4, allocatedClusterSamples 64 ![534, 534, 534, 446] k = 65 := by
  refine ⟨by simp [Fin.sum_univ_four], ?_⟩
  have hsum : (∑ i : Fin 4, ((![534, 534, 534, 446] : Fin 4 → ℕ) i : ℝ)) = 2048 := by
    norm_num [Fin.sum_univ_four]
  have h534 : ∀ k : Fin 4, (![534, 534, 534, 446] : Fin 4 → ℕ) k = 534 →
      allocatedClusterSamples 64 ![534, 534, 534, 446] k = 17 := fun k hk ↦ by
    rw [← Int.ofNat_inj, natCast_allocatedClusterSamples_int, hsum, hk, roundHalfUp_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : allocatedClusterSamples 64 ![534, 534, 534, 446] 3 = 14 := by
    rw [← Int.ofNat_inj, natCast_allocatedClusterSamples_int, hsum, roundHalfUp_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Fin.sum_univ_four, h534 0 rfl, h534 1 rfl, h534 2 rfl, h3]

end ClusterSampleAllocation

end Papers.arxiv_2511_07836
