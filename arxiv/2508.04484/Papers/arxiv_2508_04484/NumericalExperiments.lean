module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pia Stammer, Niklas Wahl, Jonas Kusch,
   and Danny Lathouwers, "A high-order deterministic dynamical low-rank method for proton
   transport in heterogeneous media", arXiv:2508.04484 (2025-08-06),
   https://arxiv.org/abs/2508.04484. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, models, discretizations, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04484.DynamicalLowRank
public import Papers.arxiv_2508_04484.TransportModel

import Mathlib.Algebra.Order.Chebyshev

/-!
# Benchmark Phantom Geometries, Discretization Scales, and DLRA Complexity Guarantees

Formalizes the three-dimensional proton-therapy benchmark configurations, phase-space discretization
dimensions, and dynamical low-rank approximation (DLRA) runtime and memory complexity guarantees
from Sections 4 and 5 of Stammer, Wahl, Kusch, and Lathouwers (`arXiv:2508.04484v1`):

1. **Benchmark 3D spatial domains and beam-interface geometry**: axis-aligned boxes
   `axisAlignedBox` in `SpaceVec` (`EuclideanSpace ℝ (Fin 3)`) with exact Lebesgue volume formulas;
   homogeneous single-beam phantom `singleBeamDomain` (`[0, 2] × [0, 2] × [0, 7]` cm, volume `28`),
   heterogeneous lung-insert subdomain `lungInsertDomain ⊂ singleBeamDomain` (`-400` HU), and
   orthogonal two-beam phantom `twoBeamDomain` (`[0, 2] × [0, 4] × [0, 4]` cm, volume `32`);
   midpoint beam centerline `singleBeamCenterRay` and topological interface membership
   `center_mem_lungInsert_boundary`; transverse Gaussian beam profile (`0.3` cm standard deviation),
   `1%` initial energy standard deviations at `90`, `80`, and `50` MeV, `0` HU water-like density
   `1.018` g/cm³, and SVD rank-adaptation tolerance `dlraTruncTolerance = 0.01`.
2. **Spatial grid cell counts and spherical-harmonic $P_N$ mode counts**: `gridCellCount` and
   `pnModeCount N = (N + 1) ^ 2` (derived from `∑_{ℓ=0}^N (2ℓ + 1)`), proving all coarse (`1` mm)
   and fine (`0.25` mm) cell counts (`28000`, `1792000`, `32000`), Boltzmann and Fokker–Planck
   angular mode counts (`5776`, `13456`, `12100`, `400`), and full-rank phase-space degrees of
   freedom (`161728000`, `11200000`, `24113152000`).
3. **DLRA runtime and memory complexity, discrete Jensen bound, and reduction regimes**:
   `fullRankCost`, `dlraMemoryCost`, `dlraRuntimeCost`, matrix index-cardinality bridges to
   `LowRankFactorization`, time-averaged step functionals `avgRank`, `avgDlraMemoryCost`, and
   `avgDlraRuntimeCost`, exact linearity of average memory cost, the discrete Jensen /
   Cauchy–Schwarz lower bound `dlraRuntimeCost_avgRank_le_avgDlraRuntimeCost` (with strictness on
   varying rank sequences), and exact break-even threshold characterizations via
   `dlraReductionThreshold n m = n m / (n + m)`.
4. **Table 1 verifications and intended-domain non-vacuity**: exact rational and rounding checks for
   all Boltzmann (`r = 4.7734`) and Fokker–Planck (`r = 19.99`) theoretical and measured binary
   GiB/TiB ratios, fine-grid runtime crossover for Fokker–Planck (`n = 1792000, m = 5776`), and a
   concrete orthonormal `LowRankFactorization 28000 400 20` coupled with a 100-step rank trajectory
   realizing `avgRank = 19.99` and sharp separation across the coarse runtime threshold.

## Main declarations

* `Papers.«arxiv-2508.04484».axisAlignedBox`,
  `Papers.«arxiv-2508.04484».singleBeamDomain`,
  `Papers.«arxiv-2508.04484».lungInsertDomain`,
  `Papers.«arxiv-2508.04484».twoBeamDomain`,
  `Papers.«arxiv-2508.04484».volume_real_singleBeamDomain`,
  `Papers.«arxiv-2508.04484».volume_real_twoBeamDomain`,
  `Papers.«arxiv-2508.04484».lungInsertDomain_ssubset_singleBeamDomain`,
  `Papers.«arxiv-2508.04484».singleBeamCenterRay`,
  `Papers.«arxiv-2508.04484».center_mem_lungInsert_boundary`.
* `Papers.«arxiv-2508.04484».beamSpatialSigmaCm`,
  `Papers.«arxiv-2508.04484».transverseBeamGaussian`,
  `Papers.«arxiv-2508.04484».beamEnergySigma`,
  `Papers.«arxiv-2508.04484».waterLikeMassDensity`,
  `Papers.«arxiv-2508.04484».dlraTruncTolerance`,
  `Papers.«arxiv-2508.04484».gridCellCount`,
  `Papers.«arxiv-2508.04484».pnModeCount`,
  `Papers.«arxiv-2508.04484».sum_harmonics_per_degree_eq_pnModeCount`,
  `Papers.«arxiv-2508.04484».dof_boltzmann_coarse`,
  `Papers.«arxiv-2508.04484».dof_fokkerPlanck_coarse`,
  `Papers.«arxiv-2508.04484».dof_boltzmann_fine`.
* `Papers.«arxiv-2508.04484».fullRankCost`, `Papers.«arxiv-2508.04484».avgRank`,
  `Papers.«arxiv-2508.04484».dlraMemoryCost`,
  `Papers.«arxiv-2508.04484».dlraRuntimeCost`,
  `Papers.«arxiv-2508.04484».avgDlraMemoryCost`,
  `Papers.«arxiv-2508.04484».avgDlraRuntimeCost`,
  `Papers.«arxiv-2508.04484».avgDlraMemoryCost_eq_dlraMemoryCost_avgRank`,
  `Papers.«arxiv-2508.04484».dlraRuntimeCost_avgRank_le_avgDlraRuntimeCost`,
  `Papers.«arxiv-2508.04484».dlraReductionThreshold`,
  `Papers.«arxiv-2508.04484».dlraMemoryCost_lt_fullRankCost_iff`,
  `Papers.«arxiv-2508.04484».dlraRuntimeCost_lt_fullRankCost_iff`.
* `Papers.«arxiv-2508.04484».gibibyte_div_tebibyte`,
  `Papers.«arxiv-2508.04484».table1_boltzmann_theoretical_costs`,
  `Papers.«arxiv-2508.04484».table1_boltzmann_measured_ratios`,
  `Papers.«arxiv-2508.04484».table1_fokkerPlanck_theoretical_costs`,
  `Papers.«arxiv-2508.04484».table1_fokkerPlanck_measured_ratios`,
  `Papers.«arxiv-2508.04484».fokkerPlanck_fine_runtime_reduction`,
  `Papers.«arxiv-2508.04484».witness_fokkerPlanck_lowRank_and_stepTrajectory`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2508.04484v1`):
  * Section 4 (`\label{sec:numResults}`, lines 580–894): benchmark 3D phantom domains
    (`\label{fig:testCases}`, line 600), transverse Gaussian beam width and `1%` energy spread
    (line 582), coarse/fine spatial mesh sizes and $P_N$ expansion orders (lines 603, 616–626,
    672–682, 732–742, 773–783), `90` MeV homogeneous `0` HU water-like case with density
    `1.018` g/cm³ (line 646), `80` MeV heterogeneous `-400` HU lung-insert case with centerline
    material interface (line 762), and `50` MeV perpendicular two-beam case (lines 600, 808).
  * Section 5 (`\label{sec:complexity}`, lines 895–924): asymptotic and exact DLRA vs. full-rank
    runtime and memory scaling (line 897), step-averaged rank evaluation and binary GiB/TiB memory
    conventions (line 899), fine-grid Fokker–Planck runtime scaling discussion (line 901), and
    Table 1 (`\label{tab:timememory}`, lines 902–922).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Real RealInnerProductSpace Topology Matrix.Norms.Frobenius

namespace Papers.arxiv_2508_04484

/-! ### Section 1: Benchmark 3D Domains, Beam Sources, and Physical Parameters -/

/-- Closed axis-aligned 3D rectangular box $[x_0, x_1] \times [y_0, y_1] \times [z_0, z_1]$ in
three-dimensional Euclidean position space `SpaceVec`. -/
def axisAlignedBox (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : Set SpaceVec :=
  {r : SpaceVec | r 0 ∈ Set.Icc x₀ x₁ ∧ r 1 ∈ Set.Icc y₀ y₁ ∧ r 2 ∈ Set.Icc z₀ z₁}

lemma axisAlignedBox_def (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁ =
      {r : SpaceVec | r 0 ∈ Set.Icc x₀ x₁ ∧ r 1 ∈ Set.Icc y₀ y₁ ∧ r 2 ∈ Set.Icc z₀ z₁} := rfl

@[simp, grind =] theorem mem_axisAlignedBox {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ} {r : SpaceVec} :
    r ∈ axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁ ↔
      (x₀ ≤ r 0 ∧ r 0 ≤ x₁) ∧ (y₀ ≤ r 1 ∧ r 1 ≤ y₁) ∧ (z₀ ≤ r 2 ∧ r 2 ≤ z₁) := Iff.rfl

private lemma axisAlignedBox_eq_preimage_Icc (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁ =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc ![x₀, y₀, z₀] ![x₁, y₁, z₁] := by
  ext r; simp only [mem_axisAlignedBox, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩ ↦
      ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩, ⟨hlo 2, hhi 2⟩⟩⟩

/-- Every `axisAlignedBox` is closed in `SpaceVec`. -/
theorem isClosed_axisAlignedBox (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    IsClosed (axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁) := by
  rw [axisAlignedBox_eq_preimage_Icc]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 fun _ : Fin 3 ↦ ℝ)

/-- Every `axisAlignedBox` is Borel measurable in `SpaceVec`. -/
theorem measurableSet_axisAlignedBox (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    MeasurableSet (axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁) :=
  (isClosed_axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁).measurableSet

/-- Exact `ℝ≥0∞`-valued Lebesgue volume of an axis-aligned 3D box in `SpaceVec`. -/
theorem volume_axisAlignedBox {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    volume (axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁) =
      ENNReal.ofReal ((x₁ - x₀) * (y₁ - y₀) * (z₁ - z₀)) := by
  rw [axisAlignedBox_eq_preimage_Icc,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_three]
  change ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) * ENNReal.ofReal (z₁ - z₀) = _
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hx),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

/-- Exact real-valued Lebesgue volume of an axis-aligned 3D box in `SpaceVec`. -/
theorem volume_real_axisAlignedBox {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (hz : z₀ ≤ z₁) :
    volume.real (axisAlignedBox x₀ x₁ y₀ y₁ z₀ z₁) = (x₁ - x₀) * (y₁ - y₀) * (z₁ - z₀) := by
  rw [Measure.real, volume_axisAlignedBox hx hy, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (sub_nonneg.mpr hz))]

/-- Single-beam 3D benchmark phantom $[0, 2] \times [0, 2] \times [0, 7]$ (in cm) used for both the
homogeneous water-like test case and the heterogeneous lung-insert test case. -/
def singleBeamDomain : Set SpaceVec := axisAlignedBox 0 2 0 2 0 7

lemma singleBeamDomain_def : singleBeamDomain = axisAlignedBox 0 2 0 2 0 7 := rfl

@[simp, grind =] theorem mem_singleBeamDomain {r : SpaceVec} :
    r ∈ singleBeamDomain ↔ (0 ≤ r 0 ∧ r 0 ≤ 2) ∧ (0 ≤ r 1 ∧ r 1 ≤ 2) ∧ (0 ≤ r 2 ∧ r 2 ≤ 7) :=
  Iff.rfl

/-- Heterogeneous lower-density lung-insert box $[1, 2] \times [0, 2] \times [1, 5]$ (in cm) inside
`singleBeamDomain`, whose lateral material interface $x = 1$ contains the single-beam centerline
$(1, 1, z)$ (compiled text specifies a $-400$ HU box inside $[0, 2] \times [0, 2] \times [0, 7]$
intersected along its material interface by the beam center; general depth intervals $[z_0, z_1]$
are covered by `center_mem_lateralBox_frontier`). -/
def lungInsertDomain : Set SpaceVec := axisAlignedBox 1 2 0 2 1 5

lemma lungInsertDomain_def : lungInsertDomain = axisAlignedBox 1 2 0 2 1 5 := rfl

@[simp, grind =] theorem mem_lungInsertDomain {r : SpaceVec} :
    r ∈ lungInsertDomain ↔ (1 ≤ r 0 ∧ r 0 ≤ 2) ∧ (0 ≤ r 1 ∧ r 1 ≤ 2) ∧ (1 ≤ r 2 ∧ r 2 ≤ 5) :=
  Iff.rfl

/-- Two-beam 3D benchmark phantom $[0, 2] \times [0, 4] \times [0, 4]$ (in cm) used for the
perpendicular two-beam test case. -/
def twoBeamDomain : Set SpaceVec := axisAlignedBox 0 2 0 4 0 4

lemma twoBeamDomain_def : twoBeamDomain = axisAlignedBox 0 2 0 4 0 4 := rfl

@[simp, grind =] theorem mem_twoBeamDomain {r : SpaceVec} :
    r ∈ twoBeamDomain ↔ (0 ≤ r 0 ∧ r 0 ≤ 2) ∧ (0 ≤ r 1 ∧ r 1 ≤ 4) ∧ (0 ≤ r 2 ∧ r 2 ≤ 4) :=
  Iff.rfl

/-- Exact `ℝ≥0∞` volume of `singleBeamDomain` equals $2 \times 2 \times 7 = 28$ cm³. -/
theorem volume_singleBeamDomain : volume singleBeamDomain = 28 := by
  rw [singleBeamDomain_def, volume_axisAlignedBox (by norm_num) (by norm_num)]; norm_num

/-- Exact real-valued volume of `singleBeamDomain` equals $28$ cm³. -/
theorem volume_real_singleBeamDomain : volume.real singleBeamDomain = 28 := by
  rw [singleBeamDomain_def, volume_real_axisAlignedBox (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact `ℝ≥0∞` volume of `twoBeamDomain` equals $2 \times 4 \times 4 = 32$ cm³. -/
theorem volume_twoBeamDomain : volume twoBeamDomain = 32 := by
  rw [twoBeamDomain_def, volume_axisAlignedBox (by norm_num) (by norm_num)]; norm_num

/-- Exact real-valued volume of `twoBeamDomain` equals $32$ cm³. -/
theorem volume_real_twoBeamDomain : volume.real twoBeamDomain = 32 := by
  rw [twoBeamDomain_def, volume_real_axisAlignedBox (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact real-valued volume of `lungInsertDomain` equals $8$ cm³. -/
theorem volume_real_lungInsertDomain : volume.real lungInsertDomain = 8 := by
  rw [lungInsertDomain_def, volume_real_axisAlignedBox (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The lung insert `lungInsertDomain` is a strict subset of `singleBeamDomain`. -/
theorem lungInsertDomain_ssubset_singleBeamDomain : lungInsertDomain ⊂ singleBeamDomain := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun h ↦ ?_⟩
  · rcases hr with ⟨⟨hx0, hx1⟩, hy, ⟨hz0, hz1⟩⟩
    exact ⟨⟨by linarith, hx1⟩, hy, ⟨by linarith, by linarith⟩⟩
  · have hmem : (WithLp.toLp 2 ![0, 1, 0] : SpaceVec) ∈ singleBeamDomain := by
      simp only [mem_singleBeamDomain]
      exact ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
    rw [← h] at hmem
    have h0 : (1 : ℝ) ≤ 0 := hmem.1.1
    norm_num at h0

/-- Centerline ray $z \mapsto (1, 1, z)$ of the single proton beam entering at the midpoint $(1, 1)$
of the $[0, 2] \times [0, 2]$ $x$-$y$ plane and propagating in the $+z$-direction. -/
def singleBeamCenterRay (z : ℝ) : SpaceVec :=
  WithLp.toLp 2 ![1, 1, z]

lemma singleBeamCenterRay_def (z : ℝ) :
    singleBeamCenterRay z = WithLp.toLp 2 ![1, 1, z] := rfl

@[simp, grind =] theorem singleBeamCenterRay_apply_zero (z : ℝ) : singleBeamCenterRay z 0 = 1 := rfl
@[simp, grind =] theorem singleBeamCenterRay_apply_one (z : ℝ) : singleBeamCenterRay z 1 = 1 := rfl
@[simp, grind =] theorem singleBeamCenterRay_apply_two (z : ℝ) : singleBeamCenterRay z 2 = z := rfl

/-- Unit direction vector $(0, 0, 1) \in \mathbb{S}^2$ of a beam in the $+z$-direction. -/
def beamDirPosZ : UnitSphere :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    have hsq : ‖(WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : SpaceVec)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    have hn : ‖(WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : SpaceVec)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    simp [hn]⟩

/-- Unit direction vector $(0, -1, 0) \in \mathbb{S}^2$ of the second beam propagating in the
negative $y$-direction in the two-beam benchmark. -/
def beamDirNegY : UnitSphere :=
  ⟨WithLp.toLp 2 ![0, -1, 0], by
    have hsq : ‖(WithLp.toLp 2 (![0, -1, 0] : Fin 3 → ℝ) : SpaceVec)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    have hn : ‖(WithLp.toLp 2 (![0, -1, 0] : Fin 3 → ℝ) : SpaceVec)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    simp [hn]⟩

/-- Orthogonality of the two incoming beam directions $(0, 0, 1)$ and $(0, -1, 0)$ in the two-beam
test case. -/
theorem inner_beamDirPosZ_beamDirNegY :
    ⟪(beamDirPosZ : SpaceVec), (beamDirNegY : SpaceVec)⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [beamDirPosZ, beamDirNegY]

/-- Parametric ray decomposition $(1, 1, z) = (1, 1, 0) + z\,(0, 0, 1)$ along `beamDirPosZ`. -/
theorem singleBeamCenterRay_eq_entry_add (z : ℝ) :
    singleBeamCenterRay z = singleBeamCenterRay 0 + z • (beamDirPosZ : SpaceVec) := by
  ext i; fin_cases i <;> simp [singleBeamCenterRay_def, beamDirPosZ]

/-- For any lateral insert box $[1, x_1] \times [y_0, y_1] \times [z_0, z_1]$ with $1 \le x_1$ and
$y_0 \le 1 \le y_1$, every point $(1, 1, z)$ with $z \in [z_0, z_1]$ along the single-beam
centerline lies on the topological boundary `frontier` of the insert. -/
theorem center_mem_lateralBox_frontier {x₁ y₀ y₁ z₀ z₁ z : ℝ}
    (hx₁ : 1 ≤ x₁) (hy : y₀ ≤ 1 ∧ 1 ≤ y₁) (hz : z ∈ Set.Icc z₀ z₁) :
    singleBeamCenterRay z ∈ frontier (axisAlignedBox 1 x₁ y₀ y₁ z₀ z₁) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure ⟨⟨le_rfl, hx₁⟩, hy, hz⟩, fun hint ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
  let q : SpaceVec := WithLp.toLp 2 ![1 - ε / 2, 1, z]
  have hq0 : q 0 = 1 - ε / 2 := rfl
  have hq1 : q 1 = 1 := rfl
  have hq2 : q 2 = z := rfl
  have hsq : ‖q - singleBeamCenterRay z‖ ^ 2 = (ε / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hq0, hq1, hq2,
      singleBeamCenterRay_apply_zero, singleBeamCenterRay_apply_one, singleBeamCenterRay_apply_two]
    ring
  have hdist : dist q (singleBeamCenterRay z) = ε / 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by linarith)]
  have hq_ge : 1 ≤ 1 - ε / 2 := (hball (Metric.mem_ball.mpr (by linarith))).1.1
  linarith

/-- **Midpoint beam-interface theorem**: for every depth $z \in [1, 5]$, the single-beam centerline
point `singleBeamCenterRay z` lies on the topological boundary `frontier lungInsertDomain`. -/
theorem center_mem_lungInsert_boundary {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 5) :
    singleBeamCenterRay z ∈ frontier lungInsertDomain := by
  rw [lungInsertDomain_def]; exact center_mem_lateralBox_frontier (by norm_num) (by norm_num) hz

/-- Every metric ball around `singleBeamCenterRay z` ($z \in [1, 5]$) intersects both the lung
insert `lungInsertDomain` and the surrounding water region `singleBeamDomain \ lungInsertDomain`. -/
theorem center_inter_lung_and_water {z ε : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 5) (hε : 0 < ε) :
    (Metric.ball (singleBeamCenterRay z) ε ∩ lungInsertDomain).Nonempty ∧
      (Metric.ball (singleBeamCenterRay z) ε ∩ (singleBeamDomain \ lungInsertDomain)).Nonempty := by
  refine ⟨⟨singleBeamCenterRay z, Metric.mem_ball_self hε,
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hz⟩, ?_⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let q : SpaceVec := WithLp.toLp 2 ![1 - δ, 1, z]
  have hq0 : q 0 = 1 - δ := rfl
  have hq1 : q 1 = 1 := rfl
  have hq2 : q 2 = z := rfl
  refine ⟨q, Metric.mem_ball.mpr ?_, ⟨?_, fun hq ↦ by linarith [hq.1.1]⟩⟩
  · have hsq : ‖q - singleBeamCenterRay z‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hq0, hq1, hq2,
        singleBeamCenterRay_apply_zero, singleBeamCenterRay_apply_one,
        singleBeamCenterRay_apply_two]; ring
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hδ_pos.le]
    exact hδ_lt_eps
  · exact ⟨⟨by rw [hq0]; linarith, by rw [hq0]; linarith⟩,
      ⟨by rw [hq1]; norm_num, by rw [hq1]; norm_num⟩,
      ⟨by rw [hq2]; linarith [hz.1], by rw [hq2]; linarith [hz.2]⟩⟩

/-- Transverse spatial Gaussian standard deviation $\sigma_{xy} = 0.3$ cm ($3$ mm) common to all
benchmark proton beams. -/
def beamSpatialSigmaCm : ℝ := 3 / 10

lemma beamSpatialSigmaCm_def : beamSpatialSigmaCm = 3 / 10 := rfl

/-- Normalized 2D Gaussian spatial beam profile in the plane perpendicular to the beam direction:
$$G(x, y) = \frac{1}{2\pi\sigma^2}
  \exp\left(-\frac{(x - x_0)^2 + (y - y_0)^2}{2\sigma^2}\right).$$ -/
def transverseBeamGaussian (x₀ y₀ σ x y : ℝ) : ℝ :=
  (1 / (2 * π * σ ^ 2)) * Real.exp (-(((x - x₀) ^ 2 + (y - y₀) ^ 2) / (2 * σ ^ 2)))

lemma transverseBeamGaussian_def (x₀ y₀ σ x y : ℝ) :
    transverseBeamGaussian x₀ y₀ σ x y =
      (1 / (2 * π * σ ^ 2)) * Real.exp (-(((x - x₀) ^ 2 + (y - y₀) ^ 2) / (2 * σ ^ 2))) := rfl

/-- Strict positivity of `transverseBeamGaussian` for nonzero standard deviation $\sigma \ne 0$. -/
theorem transverseBeamGaussian_pos (x₀ y₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x y : ℝ) :
    0 < transverseBeamGaussian x₀ y₀ σ x y := by
  rw [transverseBeamGaussian_def]; have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; positivity

/-- `transverseBeamGaussian` attains its global maximum at the beam center $(x_0, y_0)$. -/
theorem transverseBeamGaussian_le_center (x₀ y₀ σ x y : ℝ) :
    transverseBeamGaussian x₀ y₀ σ x y ≤ transverseBeamGaussian x₀ y₀ σ x₀ y₀ := by
  rw [transverseBeamGaussian_def, transverseBeamGaussian_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hnn : 0 ≤ ((x - x₀) ^ 2 + (y - y₀) ^ 2) / (2 * σ ^ 2) := by positivity
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_div, neg_zero]; linarith

/-- Initial Gaussian energy standard deviation $\sigma_E = 0.01\,E_{\mathrm{mean}}$ ($1\%$ of the
mean beam energy). -/
def beamEnergySigma (meanEnergy : ℝ) : ℝ := (1 / 100) * meanEnergy

lemma beamEnergySigma_def (meanEnergy : ℝ) : beamEnergySigma meanEnergy = (1 / 100) * meanEnergy :=
  rfl

/-- Mean initial proton energy $90$ MeV in the homogeneous single-beam benchmark. -/
def homSingleBeamEnergyMeV : ℝ := 90

/-- Mean initial proton energy $80$ MeV in the heterogeneous lung-insert benchmark. -/
def hetLungBeamEnergyMeV : ℝ := 80

/-- Mean initial proton energy $50$ MeV of each beam in the homogeneous two-beam benchmark. -/
def twoBeamEnergyMeV : ℝ := 50

@[simp, grind =] theorem beamEnergySigma_homSingle :
    beamEnergySigma homSingleBeamEnergyMeV = 9 / 10 := by
  norm_num [beamEnergySigma_def, homSingleBeamEnergyMeV]

@[simp, grind =] theorem beamEnergySigma_hetLung :
    beamEnergySigma hetLungBeamEnergyMeV = 4 / 5 := by
  norm_num [beamEnergySigma_def, hetLungBeamEnergyMeV]

@[simp, grind =] theorem beamEnergySigma_twoBeam :
    beamEnergySigma twoBeamEnergyMeV = 1 / 2 := by
  norm_num [beamEnergySigma_def, twoBeamEnergyMeV]

/-- Hounsfield Unit value ($0$ HU) of the homogeneous water-like phantom material. -/
def waterHounsfieldUnits : ℝ := 0

/-- Mass density $1.018\;\mathrm{g}/\mathrm{cm}^3$ corresponding to $0$ HU water-like tissue under
the stoichiometric CT conversion. -/
def waterLikeMassDensity : ℝ := 1018 / 1000

/-- Hounsfield Unit value ($-400$ HU) of the lower-density lung insert. -/
def lungInsertHounsfieldUnits : ℝ := -400

/-- Spatial Hounsfield-Unit field of the heterogeneous single-beam phantom (`-400` HU inside
`lungInsertDomain` and `0` HU elsewhere). -/
def heterogeneousPhantomHU (r : SpaceVec) : ℝ := by
  classical
  exact if r ∈ lungInsertDomain then lungInsertHounsfieldUnits else waterHounsfieldUnits

lemma heterogeneousPhantomHU_def (r : SpaceVec) :
    heterogeneousPhantomHU r = by
      classical
      exact if r ∈ lungInsertDomain then lungInsertHounsfieldUnits else waterHounsfieldUnits := rfl

@[simp, grind =] theorem heterogeneousPhantomHU_of_mem {r : SpaceVec} (hr : r ∈ lungInsertDomain) :
    heterogeneousPhantomHU r = -400 := by
  classical
  simp only [heterogeneousPhantomHU_def, hr, ↓reduceIte, lungInsertHounsfieldUnits]

@[simp, grind =] theorem heterogeneousPhantomHU_of_notMem {r : SpaceVec}
    (hr : r ∉ lungInsertDomain) : heterogeneousPhantomHU r = 0 := by
  classical
  simp only [heterogeneousPhantomHU_def, hr, ↓reduceIte, waterHounsfieldUnits]

/-- Rank-adaptive SVD truncation tolerance $\vartheta = 0.01$ used across all DLRA numerical
experiments. -/
def dlraTruncTolerance : ℝ := 1 / 100

lemma dlraTruncTolerance_def : dlraTruncTolerance = 1 / 100 := rfl

/-- Strict positivity of `dlraTruncTolerance`. -/
theorem dlraTruncTolerance_pos : 0 < dlraTruncTolerance := by norm_num [dlraTruncTolerance_def]

/-- Direct instantiation of the augmented BUG SVD truncation bound at the benchmark tolerance
`dlraTruncTolerance = 0.01`. -/
theorem frobeniusNorm_sub_svdTruncateFactor_le_dlraTruncTolerance {n m rHat k : ℕ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hU : Uhat.IsUnitaryCols) (hV : Vhat.IsUnitaryCols) (hD : D.IsCompactSVD Shat) :
    ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D dlraTruncTolerance).eval‖ ≤
      1 / 100 := by
  rw [← dlraTruncTolerance_def]
  exact frobeniusNorm_sub_svdTruncateFactor_le hU hV hD dlraTruncTolerance_pos.le

/-! ### Section 2: Spatial Grid Cell Counts, Spherical-Harmonic Mode Counts, and DOFs -/

/-- Total number of structured 3D rectangular spatial grid cells
$n = \lfloor \ell_x / \Delta_x \rfloor \cdot \lfloor \ell_y / \Delta_y \rfloor \cdot
\lfloor \ell_z / \Delta_z \rfloor$ for box side lengths $(\ell_x, \ell_y, \ell_z)$ and mesh sizes
$(\Delta_x, \Delta_y, \Delta_z)$. -/
def gridCellCount (lx ly lz dx dy dz : ℝ) : ℕ :=
  ⌊lx / dx⌋₊ * ⌊ly / dy⌋₊ * ⌊lz / dz⌋₊

lemma gridCellCount_def (lx ly lz dx dy dz : ℝ) :
    gridCellCount lx ly lz dx dy dz = ⌊lx / dx⌋₊ * ⌊ly / dy⌋₊ * ⌊lz / dz⌋₊ := rfl

/-- On an exact uniform subdivision $\ell_x = n_x \Delta_x$, $\ell_y = n_y \Delta_y$,
$\ell_z = n_z \Delta_z$ with positive spacings, `gridCellCount` equals $n_x n_y n_z$. -/
theorem gridCellCount_of_mul (nx ny nz : ℕ) {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    gridCellCount (nx * dx) (ny * dy) (nz * dz) dx dy dz = nx * ny * nz := by
  rw [gridCellCount_def, mul_div_cancel_right₀ _ hdx.ne', mul_div_cancel_right₀ _ hdy.ne',
    mul_div_cancel_right₀ _ hdz.ne', Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

/-- Exact volume-partition identity: for a uniform subdivision of $[0, \ell_x] \times [0, \ell_y]
\times [0, \ell_z]$ into cells of dimensions $(\Delta_x, \Delta_y, \Delta_z)$, the cell count times
cell volume $\Delta_x \Delta_y \Delta_z$ equals `volume.real` of the domain box. -/
theorem gridCellCount_mul_cellVolume_eq_volume_real (nx ny nz : ℕ) {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    (gridCellCount (nx * dx) (ny * dy) (nz * dz) dx dy dz : ℝ) * (dx * dy * dz) =
      volume.real (axisAlignedBox 0 (nx * dx) 0 (ny * dy) 0 (nz * dz)) := by
  rw [gridCellCount_of_mul nx ny nz hdx hdy hdz,
    volume_real_axisAlignedBox (by positivity) (by positivity) (by positivity)]
  push_cast
  ring

/-- Uniform $k$-fold mesh refinement in each coordinate scales `gridCellCount` by $k^3$. -/
theorem gridCellCount_refinement_scale (nx ny nz : ℕ) {k : ℕ} (hk : 0 < k)
    {dx dy dz : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    gridCellCount (nx * dx) (ny * dy) (nz * dz) (dx / k) (dy / k) (dz / k) =
      k ^ 3 * gridCellCount (nx * dx) (ny * dy) (nz * dz) dx dy dz := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmul : ∀ (n : ℕ) (d : ℝ), (n : ℝ) * d = ((k * n : ℕ) : ℝ) * (d / k) := fun n d ↦ by
    push_cast; field_simp [hkR.ne']
  rw [hmul nx dx, hmul ny dy, hmul nz dz,
    gridCellCount_of_mul (k * nx) (k * ny) (k * nz) (div_pos hdx hkR) (div_pos hdy hkR)
      (div_pos hdz hkR),
    ← hmul nx dx, ← hmul ny dy, ← hmul nz dz, gridCellCount_of_mul nx ny nz hdx hdy hdz]
  ring

/-- Number of real-valued spherical harmonics basis modes $m = (N + 1)^2$ up to degree $N$ in the
modal $P_N$ angular discretization. -/
def pnModeCount (N : ℕ) : ℕ := (N + 1) ^ 2

lemma pnModeCount_def (N : ℕ) : pnModeCount N = (N + 1) ^ 2 := rfl

@[simp, grind =] theorem pnModeCount_zero : pnModeCount 0 = 1 := rfl

/-- Strict positivity of `pnModeCount N` for every expansion order $N$. -/
theorem pnModeCount_pos (N : ℕ) : 0 < pnModeCount N := by rw [pnModeCount_def]; positivity

/-- Strict monotonicity of `pnModeCount` with respect to the $P_N$ degree $N$. -/
theorem strictMono_pnModeCount : StrictMono pnModeCount := fun a b hab ↦ by
  rw [pnModeCount_def, pnModeCount_def]; nlinarith

/-- Summing the $2\ell + 1$ real spherical harmonics $m_\ell^k$ ($-\ell \le k \le \ell$) over
degrees $0 \le \ell \le N$ yields `pnModeCount N = (N + 1) ^ 2`. -/
theorem sum_harmonics_per_degree_eq_pnModeCount (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1), (2 * l + 1) = pnModeCount N := by
  rw [pnModeCount_def]
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Coarse spatial cell count ($1$ mm = $0.1$ cm grid) on the $2 \times 2 \times 7$ cm single-beam
domain equals $28{,}000$. -/
@[simp, grind =] theorem gridCellCount_singleBeam_coarse :
    gridCellCount 2 2 7 10⁻¹ 10⁻¹ 10⁻¹ = 28000 := by norm_num [gridCellCount_def]

/-- Fine spatial cell count ($0.25$ mm = $0.025$ cm grid) on the $2 \times 2 \times 7$ cm
single-beam domain equals $1{,}792{,}000$. -/
@[simp, grind =] theorem gridCellCount_singleBeam_fine :
    gridCellCount 2 2 7 40⁻¹ 40⁻¹ 40⁻¹ = 1792000 := by norm_num [gridCellCount_def]

/-- Coarse spatial cell count ($1$ mm = $0.1$ cm grid) on the $2 \times 4 \times 4$ cm two-beam
domain equals $32{,}000$. -/
@[simp, grind =] theorem gridCellCount_twoBeam_coarse :
    gridCellCount 2 4 4 10⁻¹ 10⁻¹ 10⁻¹ = 32000 := by norm_num [gridCellCount_def]

/-- Angular mode count for $P_{75}$ (Boltzmann coarse and Fokker–Planck fine): $m = 5{,}776$. -/
@[simp, grind =] theorem pnModeCount_75 : pnModeCount 75 = 5776 := by decide

/-- Angular mode count for $P_{115}$ (Boltzmann homogeneous fine): $m = 13{,}456$. -/
@[simp, grind =] theorem pnModeCount_115 : pnModeCount 115 = 13456 := by decide

/-- Angular mode count for $P_{109}$ (Boltzmann heterogeneous fine): $m = 12{,}100$. -/
@[simp, grind =] theorem pnModeCount_109 : pnModeCount 109 = 12100 := by decide

/-- Angular mode count for $P_{19}$ (Fokker–Planck coarse): $m = 400$. -/
@[simp, grind =] theorem pnModeCount_19 : pnModeCount 19 = 400 := by decide

/-- Full-rank phase-space degrees of freedom $n \cdot m = 161{,}728{,}000$ for the coarse Boltzmann
single-beam discretization ($\Delta_x = 1$ mm, $P_{75}$). -/
theorem dof_boltzmann_coarse :
    gridCellCount 2 2 7 (1 / 10) (1 / 10) (1 / 10) * pnModeCount 75 = 161728000 := by
  simp only [one_div, gridCellCount_singleBeam_coarse, pnModeCount_75]

/-- Full-rank phase-space degrees of freedom $n \cdot m = 11{,}200{,}000$ for the coarse
Fokker–Planck single-beam discretization ($\Delta_x = 1$ mm, $P_{19}$). -/
theorem dof_fokkerPlanck_coarse :
    gridCellCount 2 2 7 (1 / 10) (1 / 10) (1 / 10) * pnModeCount 19 = 11200000 := by
  simp only [one_div, gridCellCount_singleBeam_coarse, pnModeCount_19]

/-- Full-rank phase-space degrees of freedom $n \cdot m = 24{,}113{,}152{,}000$ for the fine
homogeneous Boltzmann discretization ($\Delta_x = 0.25$ mm, $P_{115}$). -/
theorem dof_boltzmann_fine :
    gridCellCount 2 2 7 (1 / 40) (1 / 40) (1 / 40) * pnModeCount 115 = 24113152000 := by
  simp only [one_div, gridCellCount_singleBeam_fine, pnModeCount_115]

/-- Full-rank phase-space degrees of freedom $n \cdot m = 21{,}683{,}200{,}000$ for the fine
heterogeneous Boltzmann discretization ($\Delta_x = 0.25$ mm, $P_{109}$). -/
theorem dof_het_boltzmann_fine :
    gridCellCount 2 2 7 (1 / 40) (1 / 40) (1 / 40) * pnModeCount 109 = 21683200000 := by
  simp only [one_div, gridCellCount_singleBeam_fine, pnModeCount_109]

/-- Full-rank phase-space degrees of freedom $n \cdot m = 10{,}350{,}592{,}000$ for the fine
Fokker–Planck discretization ($\Delta_x = 0.25$ mm, $P_{75}$). -/
theorem dof_fokkerPlanck_fine :
    gridCellCount 2 2 7 (1 / 40) (1 / 40) (1 / 40) * pnModeCount 75 = 10350592000 := by
  simp only [one_div, gridCellCount_singleBeam_fine, pnModeCount_75]

/-! ### Section 3: DLRA Complexity, Time-Averaged Jensen Bound, and Reduction Thresholds -/

/-- Theoretical full-rank runtime and memory cost functional $n \cdot m$. -/
def fullRankCost (n m : ℕ) : ℝ := (n : ℝ) * (m : ℝ)

lemma fullRankCost_def (n m : ℕ) : fullRankCost n m = (n : ℝ) * (m : ℝ) := rfl

@[simp, grind =] theorem fullRankCost_zero_left (m : ℕ) : fullRankCost 0 m = 0 := by
  simp [fullRankCost_def]

@[simp, grind =] theorem fullRankCost_zero_right (n : ℕ) : fullRankCost n 0 = 0 := by
  simp [fullRankCost_def]

/-- Strict positivity of `fullRankCost n m` when $0 < n$ and $0 < m$. -/
theorem fullRankCost_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : 0 < fullRankCost n m := by
  rw [fullRankCost_def]; positivity

/-- Theoretical DLRA memory cost functional $r \cdot (n + m)$ at rank $r$. -/
def dlraMemoryCost (n m : ℕ) (r : ℝ) : ℝ := r * ((n : ℝ) + (m : ℝ))

lemma dlraMemoryCost_def (n m : ℕ) (r : ℝ) : dlraMemoryCost n m r = r * ((n : ℝ) + (m : ℝ)) := rfl

@[simp, grind =] theorem dlraMemoryCost_zero_rank (n m : ℕ) : dlraMemoryCost n m 0 = 0 := by
  simp [dlraMemoryCost_def]

/-- Theoretical DLRA runtime complexity functional $r^2 \cdot (n + m)$ at rank $r$. -/
def dlraRuntimeCost (n m : ℕ) (r : ℝ) : ℝ := r ^ 2 * ((n : ℝ) + (m : ℝ))

lemma dlraRuntimeCost_def (n m : ℕ) (r : ℝ) :
    dlraRuntimeCost n m r = r ^ 2 * ((n : ℝ) + (m : ℝ)) := rfl

@[simp, grind =] theorem dlraRuntimeCost_zero_rank (n m : ℕ) : dlraRuntimeCost n m 0 = 0 := by
  simp [dlraRuntimeCost_def]

/-- Multiplicative relation `dlraRuntimeCost n m r = r * dlraMemoryCost n m r`. -/
theorem dlraRuntimeCost_eq_mul_dlraMemoryCost (n m : ℕ) (r : ℝ) :
    dlraRuntimeCost n m r = r * dlraMemoryCost n m r := by
  rw [dlraRuntimeCost_def, dlraMemoryCost_def]; ring

/-- For any rank $r > 1$ and $0 < n + m$, DLRA memory cost is strictly smaller than DLRA runtime
complexity, explaining why theoretical relative savings are larger in memory than in runtime. -/
theorem dlraMemoryCost_lt_dlraRuntimeCost {n m : ℕ} (hnm : 0 < n + m) {r : ℝ} (hr : 1 < r) :
    dlraMemoryCost n m r < dlraRuntimeCost n m r := by
  have hsum_pos : 0 < (n : ℝ) + (m : ℝ) := by exact_mod_cast hnm
  have hmem_pos : 0 < dlraMemoryCost n m r := by
    rw [dlraMemoryCost_def]; exact mul_pos (by linarith) hsum_pos
  rw [dlraRuntimeCost_eq_mul_dlraMemoryCost]; nlinarith

/-- Matrix index cardinality bridge: the reconstructed $n \times m$ matrix `F.eval` of any
`F : LowRankFactorization n m r` has `fullRankCost n m` scalar entries, whereas the basis factors
`F.U` and `F.V` store `dlraMemoryCost n m r` entries (and `dlraMemoryCost n m r + r ^ 2` including
the $r \times r$ core `F.S`). -/
theorem card_lowRankFactorization_entries (n m r : ℕ) :
    (Fintype.card (Fin n × Fin m) : ℝ) = fullRankCost n m ∧
      (Fintype.card (Fin n × Fin r) + Fintype.card (Fin m × Fin r) : ℝ) =
        dlraMemoryCost n m r ∧
      (Fintype.card (Fin n × Fin r) + Fintype.card (Fin r × Fin r) +
          Fintype.card (Fin m × Fin r) : ℝ) = dlraMemoryCost n m r + (r : ℝ) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, fullRankCost_def, dlraMemoryCost_def]
  push_cast
  exact ⟨rfl, by ring, by ring⟩

/-- Arithmetic mean rank $\bar{r} = \frac{1}{K}\sum_{k=0}^{K-1} r_k$ across $K$ steps. -/
def avgRank {K : ℕ} (r : Fin K → ℕ) : ℝ := (∑ k : Fin K, (r k : ℝ)) / (K : ℝ)

lemma avgRank_def {K : ℕ} (r : Fin K → ℕ) : avgRank r = (∑ k : Fin K, (r k : ℝ)) / (K : ℝ) := rfl

/-- Nonnegativity of `avgRank`. -/
theorem avgRank_nonneg {K : ℕ} (r : Fin K → ℕ) : 0 ≤ avgRank r := by rw [avgRank_def]; positivity

/-- Step-averaged DLRA memory cost $\frac{1}{K}\sum_{k=0}^{K-1} r_k(n + m)$ across $K$ steps. -/
def avgDlraMemoryCost (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) : ℝ :=
  (∑ k : Fin K, dlraMemoryCost n m (r k)) / (K : ℝ)

lemma avgDlraMemoryCost_def (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) :
    avgDlraMemoryCost n m r = (∑ k : Fin K, dlraMemoryCost n m (r k)) / (K : ℝ) := rfl

/-- Step-averaged DLRA runtime complexity $\frac{1}{K}\sum_{k=0}^{K-1} r_k^2(n + m)$ across $K$
steps. -/
def avgDlraRuntimeCost (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) : ℝ :=
  (∑ k : Fin K, dlraRuntimeCost n m (r k)) / (K : ℝ)

lemma avgDlraRuntimeCost_def (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) :
    avgDlraRuntimeCost n m r = (∑ k : Fin K, dlraRuntimeCost n m (r k)) / (K : ℝ) := rfl

/-- **Exact linearity of time-averaged DLRA memory cost**: averaging per-step memory costs across
any rank trajectory `r : Fin K → ℕ` coincides identically with `dlraMemoryCost` evaluated at
`avgRank r`. -/
theorem avgDlraMemoryCost_eq_dlraMemoryCost_avgRank (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) :
    (∑ k : Fin K, dlraMemoryCost n m (r k)) / (K : ℝ) = dlraMemoryCost n m (avgRank r) := by
  simp only [dlraMemoryCost_def, avgRank_def, ← Finset.sum_mul, mul_div_right_comm]

/-- Restated form of `avgDlraMemoryCost_eq_dlraMemoryCost_avgRank` in terms of
`avgDlraMemoryCost`. -/
@[simp, grind =] theorem avgDlraMemoryCost_eq (n m : ℕ) {K : ℕ} (r : Fin K → ℕ) :
    avgDlraMemoryCost n m r = dlraMemoryCost n m (avgRank r) :=
  avgDlraMemoryCost_eq_dlraMemoryCost_avgRank n m r

/-- **Time-averaged discrete Jensen / Cauchy–Schwarz lower bound**: for $K > 0$ pseudo-time steps
with varying ranks `r : Fin K → ℕ`, the step-averaged runtime complexity is bounded below by the
theoretical proxy `dlraRuntimeCost n m (avgRank r)` computed from the mean rank. -/
theorem dlraRuntimeCost_avgRank_le_avgDlraRuntimeCost (n m : ℕ) {K : ℕ} (hK : 0 < K)
    (r : Fin K → ℕ) :
    dlraRuntimeCost n m (avgRank r) ≤ (∑ k : Fin K, dlraRuntimeCost n m (r k)) / (K : ℝ) := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcs : (∑ k : Fin K, (r k : ℝ)) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, (r k : ℝ) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin K ↦ (r k : ℝ)))
  have hsq : avgRank r ^ 2 ≤ (∑ k : Fin K, (r k : ℝ) ^ 2) / (K : ℝ) := by
    rw [avgRank_def, div_pow, div_le_div_iff₀ (pow_pos hKR 2) hKR]
    calc (∑ k : Fin K, (r k : ℝ)) ^ 2 * (K : ℝ)
        ≤ ((K : ℝ) * ∑ k : Fin K, (r k : ℝ) ^ 2) * (K : ℝ) := mul_le_mul_of_nonneg_right hcs hKR.le
      _ = (∑ k : Fin K, (r k : ℝ) ^ 2) * (K : ℝ) ^ 2 := by ring
  rw [dlraRuntimeCost_def]
  simp only [dlraRuntimeCost_def, ← Finset.sum_mul, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Restated form of `dlraRuntimeCost_avgRank_le_avgDlraRuntimeCost` in terms of
`avgDlraRuntimeCost`. -/
theorem dlraRuntimeCost_avgRank_le (n m : ℕ) {K : ℕ} (hK : 0 < K) (r : Fin K → ℕ) :
    dlraRuntimeCost n m (avgRank r) ≤ avgDlraRuntimeCost n m r :=
  dlraRuntimeCost_avgRank_le_avgDlraRuntimeCost n m hK r

/-- **Strict Jensen gap for rank-adaptive trajectories**: whenever $0 < n + m$ and the step ranks
are not all equal (`r k₁ ≠ r k₂`), `dlraRuntimeCost n m (avgRank r)` is strictly smaller than
`avgDlraRuntimeCost n m r`. -/
theorem dlraRuntimeCost_avgRank_lt_avgDlraRuntimeCost_of_ne {n m : ℕ} (hnm : 0 < n + m)
    {K : ℕ} {r : Fin K → ℕ} {k₁ k₂ : Fin K} (hne : r k₁ ≠ r k₂) :
    dlraRuntimeCost n m (avgRank r) < avgDlraRuntimeCost n m r := by
  have hK : 0 < K := Fin.pos k₁
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_pos : 0 < (n : ℝ) + (m : ℝ) := by exact_mod_cast hnm
  have hlagrange : (K : ℝ) * (∑ k : Fin K, (r k : ℝ) ^ 2) - (∑ k : Fin K, (r k : ℝ)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K, ((r i : ℝ) - (r j : ℝ)) ^ 2 := by
    have h1 : ∑ i : Fin K, ∑ j : Fin K, ((r i : ℝ) - (r j : ℝ)) ^ 2 =
        ∑ i : Fin K, ((K : ℝ) * (r i : ℝ) ^ 2 - 2 * (r i : ℝ) * (∑ j : Fin K, (r j : ℝ)) +
          ∑ j : Fin K, (r j : ℝ) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
      calc ∑ j : Fin K, ((r i : ℝ) - (r j : ℝ)) ^ 2
          = ∑ j : Fin K, ((r i : ℝ) ^ 2 - 2 * (r i : ℝ) * (r j : ℝ) + (r j : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _ : Fin K, (r i : ℝ) ^ 2) - ∑ j : Fin K, (2 * (r i : ℝ) * (r j : ℝ)) +
              ∑ j : Fin K, (r j : ℝ) ^ 2 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (K : ℝ) * (r i : ℝ) ^ 2 - 2 * (r i : ℝ) * (∑ j : Fin K, (r j : ℝ)) +
              ∑ j : Fin K, (r j : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmid : ∑ x : Fin K, 2 * (r x : ℝ) * ∑ j : Fin K, (r j : ℝ) =
        2 * (∑ x : Fin K, (r x : ℝ)) ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  have hpair_pos : 0 < ((r k₁ : ℝ) - (r k₂ : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hinner_pos : 0 < ∑ j : Fin K, ((r k₁ : ℝ) - (r j : ℝ)) ^ 2 :=
    lt_of_lt_of_le hpair_pos
      (Finset.single_le_sum (f := fun j : Fin K ↦ ((r k₁ : ℝ) - (r j : ℝ)) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k₂))
  have hdouble_pos : 0 < ∑ i : Fin K, ∑ j : Fin K, ((r i : ℝ) - (r j : ℝ)) ^ 2 :=
    lt_of_lt_of_le hinner_pos
      (Finset.single_le_sum (f := fun i : Fin K ↦ ∑ j : Fin K, ((r i : ℝ) - (r j : ℝ)) ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ k₁))
  have hstrict_cs : (∑ k : Fin K, (r k : ℝ)) ^ 2 < (K : ℝ) * ∑ k : Fin K, (r k : ℝ) ^ 2 := by
    linarith [hlagrange, hdouble_pos]
  have hsq_lt : avgRank r ^ 2 < (∑ k : Fin K, (r k : ℝ) ^ 2) / (K : ℝ) := by
    rw [avgRank_def, div_pow, div_lt_div_iff₀ (pow_pos hKR 2) hKR]
    calc (∑ k : Fin K, (r k : ℝ)) ^ 2 * (K : ℝ)
        < ((K : ℝ) * ∑ k : Fin K, (r k : ℝ) ^ 2) * (K : ℝ) := mul_lt_mul_of_pos_right hstrict_cs hKR
      _ = (∑ k : Fin K, (r k : ℝ) ^ 2) * (K : ℝ) ^ 2 := by ring
  rw [avgDlraRuntimeCost_def, dlraRuntimeCost_def]
  simp only [dlraRuntimeCost_def, ← Finset.sum_mul, ← div_mul_eq_mul_div]
  exact mul_lt_mul_of_pos_right hsq_lt hsum_pos

/-- Harmonic-product dimension threshold $\frac{n m}{n + m}$ governing when DLRA beats full-rank
memory ($r < \frac{n m}{n + m}$) and runtime ($r^2 < \frac{n m}{n + m}$). -/
def dlraReductionThreshold (n m : ℕ) : ℝ := ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))

lemma dlraReductionThreshold_def (n m : ℕ) :
    dlraReductionThreshold n m = ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ)) := rfl

/-- Strict positivity of `dlraReductionThreshold n m` for $0 < n$ and $0 < m$. -/
theorem dlraReductionThreshold_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    0 < dlraReductionThreshold n m := by rw [dlraReductionThreshold_def]; positivity

/-- `dlraReductionThreshold n m` is strictly smaller than $\min(n, m)$ whenever $0 < n$ and
$0 < m$. -/
theorem dlraReductionThreshold_lt_min {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    dlraReductionThreshold n m < min (n : ℝ) (m : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [dlraReductionThreshold_def, lt_min_iff]
  exact ⟨(div_lt_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- **Exact DLRA memory reduction characterization**: for $0 < n + m$, `dlraMemoryCost n m r` is
strictly smaller than `fullRankCost n m` if and only if $r < \frac{n m}{n + m}$. -/
theorem dlraMemoryCost_lt_fullRankCost_iff {n m : ℕ} (hnm : 0 < n + m) (r : ℝ) :
    dlraMemoryCost n m r < fullRankCost n m ↔
      r < ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ)) := by
  have hsum_pos : 0 < (n : ℝ) + (m : ℝ) := by exact_mod_cast hnm
  rw [dlraMemoryCost_def, fullRankCost_def, lt_div_iff₀ hsum_pos]

/-- **Exact DLRA runtime reduction characterization**: for $0 < n + m$, `dlraRuntimeCost n m r` is
strictly smaller than `fullRankCost n m` if and only if $r^2 < \frac{n m}{n + m}$. -/
theorem dlraRuntimeCost_lt_fullRankCost_iff {n m : ℕ} (hnm : 0 < n + m) (r : ℝ) :
    dlraRuntimeCost n m r < fullRankCost n m ↔
      r ^ 2 < ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ)) := by
  have hsum_pos : 0 < (n : ℝ) + (m : ℝ) := by exact_mod_cast hnm
  rw [dlraRuntimeCost_def, fullRankCost_def, lt_div_iff₀ hsum_pos]

/-- Square-root form of the DLRA runtime reduction regime for nonnegative rank $r \ge 0$. -/
theorem dlraRuntimeCost_lt_fullRankCost_iff_sqrt {n m : ℕ} (hnm : 0 < n + m) {r : ℝ} (hr : 0 ≤ r) :
    dlraRuntimeCost n m r < fullRankCost n m ↔
      r < Real.sqrt (((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))) := by
  rw [dlraRuntimeCost_lt_fullRankCost_iff hnm r]
  have hnn : 0 ≤ ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ)) := by positivity
  exact ⟨fun h ↦ by rw [← Real.sqrt_sq hr]; exact Real.sqrt_lt_sqrt (sq_nonneg r) h,
    fun h ↦ by rwa [← Real.sq_sqrt hnn, sq_lt_sq₀ hr (Real.sqrt_nonneg _)]⟩

/-- Monotonicity of `dlraReductionThreshold` under spatial and angular mesh refinement: refining
$n_1 \le n_2$ and $m_1 \le m_2$ ($0 < n_1 + m_1$) enlarges the rank regime in which DLRA outperforms
full-rank integration. -/
theorem dlraReductionThreshold_mono {n₁ n₂ m₁ m₂ : ℕ} (hnm₁ : 0 < n₁ + m₁)
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    dlraReductionThreshold n₁ m₁ ≤ dlraReductionThreshold n₂ m₂ := by
  have hsum₁ : 0 < (n₁ : ℝ) + (m₁ : ℝ) := by exact_mod_cast hnm₁
  have hnR : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hsum₂ : 0 < (n₂ : ℝ) + (m₂ : ℝ) := by linarith
  rw [dlraReductionThreshold_def, dlraReductionThreshold_def, div_le_div_iff₀ hsum₁ hsum₂]
  have hdiff : ((n₂ : ℝ) * (m₂ : ℝ)) * ((n₁ : ℝ) + (m₁ : ℝ)) -
      ((n₁ : ℝ) * (m₁ : ℝ)) * ((n₂ : ℝ) + (m₂ : ℝ)) =
      (n₁ : ℝ) * (n₂ : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) +
        (m₁ : ℝ) * (m₂ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) := by ring
  have hnn₁ : 0 ≤ (n₁ : ℝ) * (n₂ : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hmR)
  have hnn₂ : 0 ≤ (m₁ : ℝ) * (m₂ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hnR)
  linarith

/-! ### Section 4: Table 1 Verifications and Intended-Domain Non-Vacuity Witness -/

/-- Binary Gibibyte in bytes: $1\;\mathrm{GiB} = 1024^3$ bytes. -/
def gibibyteInBytes : ℝ := 1024 ^ 3

/-- Binary Tebibyte in bytes: $1\;\mathrm{TiB} = 1024^4$ bytes. -/
def tebibyteInBytes : ℝ := 1024 ^ 4

/-- Exact binary GiB-to-TiB ratio identity: $(g \cdot 1024^3) / (t \cdot 1024^4) = g / (t \cdot
1024)$. -/
theorem gibibyte_div_tebibyte (g t : ℝ) :
    (g * gibibyteInBytes) / (t * tebibyteInBytes) = g / (t * 1024) := by
  rw [gibibyteInBytes, tebibyteInBytes, show (1024 : ℝ) ^ 4 = 1024 * 1024 ^ 3 by norm_num,
    ← mul_assoc]
  exact mul_div_mul_right g (t * 1024) (by positivity)

/-- Average rank $r = 4.7734$ ($23{,}867 / 5{,}000$, displayed rounded to two decimals as $4.77$ in
prose) for the coarse homogeneous Boltzmann DLRA benchmark. -/
def boltzmannCoarseAvgRank : ℝ := 47734 / 10000

/-- Average rank $r = 19.99$ ($1{,}999 / 100$) for the coarse homogeneous Fokker–Planck DLRA
benchmark. -/
def fokkerPlanckCoarseAvgRank : ℝ := 1999 / 100

/-- **Boltzmann Table 1 theoretical cost and system-size verification** ($n = 28{,}000$,
$m = 5{,}776$, $r = 4.7734$): verifies exact full-rank cost $161{,}728{,}000$, exact DLRA system
size $161{,}226.3584$ ($0.0996898\ldots\%$, rounding to $0.0997\%$), and DLRA complexity within
$1.5 \times 10^{-5}$ of $769{,}597.8992$ ($0.475859\ldots\%$, rounding to $0.4759\%$). -/
theorem table1_boltzmann_theoretical_costs :
    let mem := dlraMemoryCost 28000 5776 boltzmannCoarseAvgRank
    let rt := dlraRuntimeCost 28000 5776 boltzmannCoarseAvgRank
    let full := fullRankCost 28000 5776
    full = 161728000 ∧ mem = 1612263584 / 10000 ∧
      9968 / 100000 < mem / full * 100 ∧ mem / full * 100 < 9970 / 100000 ∧
      |rt - 7695978992 / 10000| < 15 / 1000000 ∧
      47585 / 100000 < rt / full * 100 ∧ rt / full * 100 < 47595 / 100000 := by
  dsimp only
  norm_num [fullRankCost_def, dlraMemoryCost_def, dlraRuntimeCost_def, boltzmannCoarseAvgRank,
    abs_of_neg]

/-- **Boltzmann Table 1 measured runtime and binary memory ratio verification**: $20.4\;\mathrm{s}$
vs. $12\;\mathrm{h} = 43{,}200\;\mathrm{s}$ gives $17 / 360\% \approx 0.0472\%$, and
$1.69\;\mathrm{GiB}$ vs. $41.4\;\mathrm{TiB}$ gives $(1.69 \cdot 1024^3) / (41.4 \cdot 1024^4) =
1.69 / (41.4 \cdot 1024) \in (0.003986\%, 0.003987\%)$ (truncated at four decimal places to
$0.0039\%$ in the printed table), with all four Boltzmann ratios strictly below $0.5\%$. -/
theorem table1_boltzmann_measured_ratios :
    let memRatio := ((169 / 100 : ℝ) * gibibyteInBytes) / ((414 / 10 : ℝ) * tebibyteInBytes)
    ((204 / 10 : ℝ) / (12 * 3600)) * 100 = 17 / 360 ∧
      4722 / 100000 < ((204 / 10 : ℝ) / (12 * 3600)) * 100 ∧
      ((204 / 10 : ℝ) / (12 * 3600)) * 100 < 4723 / 100000 ∧
      memRatio = (169 / 100 : ℝ) / ((414 / 10 : ℝ) * 1024) ∧
      3986 / 1000000 < memRatio * 100 ∧ memRatio * 100 < 3987 / 1000000 ∧
      dlraRuntimeCost 28000 5776 boltzmannCoarseAvgRank / fullRankCost 28000 5776 * 100 < 1 / 2 ∧
      dlraMemoryCost 28000 5776 boltzmannCoarseAvgRank / fullRankCost 28000 5776 * 100 < 1 / 2 := by
  dsimp only; rw [gibibyte_div_tebibyte]
  norm_num [fullRankCost_def, dlraMemoryCost_def, dlraRuntimeCost_def, boltzmannCoarseAvgRank]

/-- **Fokker–Planck Table 1 theoretical cost and system-size verification** ($n = 28{,}000$,
$m = 400$, $r = 19.99$): verifies exact full-rank cost $11{,}200{,}000$, exact DLRA system size
$567{,}716$ ($5.06889\ldots\%$, rounding to $5.0689\%$), and exact DLRA complexity
$11{,}348{,}642.84$ ($101.327168\ldots\% > 100\%$, rounding to $101.3272\%$), proving that coarse
Fokker–Planck beats full-rank memory while exceeding full-rank theoretical runtime complexity
because $19.99^2 = 399.6001 > 28000 / 71 = \mathrm{dlraReductionThreshold}\;28000\;400$. -/
theorem table1_fokkerPlanck_theoretical_costs :
    let mem := dlraMemoryCost 28000 400 fokkerPlanckCoarseAvgRank
    let rt := dlraRuntimeCost 28000 400 fokkerPlanckCoarseAvgRank
    let full := fullRankCost 28000 400
    full = 11200000 ∧ mem = 567716 ∧
      506885 / 100000 < mem / full * 100 ∧ mem / full * 100 < 506895 / 100000 ∧
      rt = 1134864284 / 100 ∧
      10132715 / 100000 < rt / full * 100 ∧ rt / full * 100 < 10132725 / 100000 ∧
      dlraReductionThreshold 28000 400 = 28000 / 71 ∧
      dlraReductionThreshold 28000 400 < fokkerPlanckCoarseAvgRank ^ 2 := by
  dsimp only
  norm_num [fullRankCost_def, dlraMemoryCost_def, dlraRuntimeCost_def,
    dlraReductionThreshold_def, fokkerPlanckCoarseAvgRank]

/-- **Fokker–Planck Table 1 measured runtime and binary memory ratio verification**:
$32.9\;\mathrm{s}$ vs. $2{,}684\;\mathrm{s}$ gives $1.22578\ldots\%$ (rounding to $1.2258\%$), and
$2.71\;\mathrm{GiB}$ vs. $2.84\;\mathrm{TiB}$ gives $(2.71 \cdot 1024^3) / (2.84 \cdot 1024^4) =
2.71 / (2.84 \cdot 1024) = 0.093186\ldots\%$ (rounding to $0.0932\%$). -/
theorem table1_fokkerPlanck_measured_ratios :
    let memRatio := ((271 / 100 : ℝ) * gibibyteInBytes) / ((284 / 100 : ℝ) * tebibyteInBytes)
    122575 / 100000 < ((329 / 10 : ℝ) / 2684) * 100 ∧
      ((329 / 10 : ℝ) / 2684) * 100 < 122585 / 100000 ∧
      memRatio = (271 / 100 : ℝ) / ((284 / 100 : ℝ) * 1024) ∧
      9315 / 100000 < memRatio * 100 ∧ memRatio * 100 < 9325 / 100000 := by
  dsimp only; rw [gibibyte_div_tebibyte]; norm_num

/-- **Fine-resolution Fokker–Planck runtime crossover** ($n = 1{,}792{,}000$, $m = 5{,}776$): on
the finer discretization ($\Delta_x = 0.25$ mm, $P_{75}$), the reduction threshold jumps to
$\approx 5{,}757.45$, so at rank $r = 19.99$ (and even $r = 20$) DLRA achieves below $7\%$ of
full-rank theoretical runtime complexity and below $0.4\%$ of full-rank memory. -/
theorem fokkerPlanck_fine_runtime_reduction :
    dlraRuntimeCost 1792000 5776 fokkerPlanckCoarseAvgRank < fullRankCost 1792000 5776 ∧
      dlraRuntimeCost 1792000 5776 20 < fullRankCost 1792000 5776 ∧
      dlraRuntimeCost 1792000 5776 fokkerPlanckCoarseAvgRank / fullRankCost 1792000 5776 * 100 < 7 ∧
      dlraMemoryCost 1792000 5776 fokkerPlanckCoarseAvgRank / fullRankCost 1792000 5776 * 100 <
        4 / 10 := by
  norm_num [fullRankCost_def, dlraMemoryCost_def, dlraRuntimeCost_def, fokkerPlanckCoarseAvgRank]

private lemma castLE_basis_isUnitaryCols {p r : ℕ} (hr : r ≤ p) :
    ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (Fin.castLE hr)).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  have hsum : (∑ i : Fin p, (if i = Fin.castLE hr a then (1 : ℝ) else 0) *
      (if i = Fin.castLE hr b then (1 : ℝ) else 0)) =
      if Fin.castLE hr a = Fin.castLE hr b then 1 else 0 := by
    rw [Finset.sum_eq_single (Fin.castLE hr a)]
    · by_cases hab : Fin.castLE hr a = Fin.castLE hr b <;> simp [hab]
    · intro i _ hi; simp [hi]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hsum]; simp only [(Fin.castLE_injective hr).eq_iff]

/-- Concrete 100-step rank sequence (`19` on step `0` and `20` on steps `1..99`) realizing the
exact Fokker–Planck average rank $19.99$. -/
def fokkerPlanckStepRanks (k : Fin 100) : ℕ := if k.1 = 0 then 19 else 20

lemma fokkerPlanckStepRanks_def (k : Fin 100) :
    fokkerPlanckStepRanks k = if k.1 = 0 then 19 else 20 := rfl

/-- **Intended-domain non-vacuity witness coupling `LowRankFactorization 28000 400 20` and the
100-step rank trajectory `fokkerPlanckStepRanks`**: constructs an orthonormal rank-$20$
factorization with invertible core, verifies `avgRank fokkerPlanckStepRanks = 19.99`, exact average
memory cost $567{,}716 < 568{,}000 < 11{,}200{,}000$, strict Jensen separation
$11{,}348{,}642.84 < 11{,}348{,}924 < 11{,}360{,}000$, and sharp runtime threshold separation
between $r = 19$ (`< fullRankCost`) and $r = 19.99, 20$ (`> fullRankCost`). -/
theorem witness_fokkerPlanck_lowRank_and_stepTrajectory :
    ∃ F : LowRankFactorization 28000 400 20,
      F.IsOrthonormal ∧ IsUnit F.S ∧ F.eval.rank = 20 ∧
        avgRank fokkerPlanckStepRanks = fokkerPlanckCoarseAvgRank ∧
        avgDlraMemoryCost 28000 400 fokkerPlanckStepRanks = 567716 ∧
        avgDlraMemoryCost 28000 400 fokkerPlanckStepRanks < dlraMemoryCost 28000 400 20 ∧
        dlraMemoryCost 28000 400 20 < fullRankCost 28000 400 ∧
        dlraRuntimeCost 28000 400 (avgRank fokkerPlanckStepRanks) <
          avgDlraRuntimeCost 28000 400 fokkerPlanckStepRanks ∧
        avgDlraRuntimeCost 28000 400 fokkerPlanckStepRanks = 11348924 ∧
        avgDlraRuntimeCost 28000 400 fokkerPlanckStepRanks < dlraRuntimeCost 28000 400 20 ∧
        dlraRuntimeCost 28000 400 (fokkerPlanckStepRanks 0) < fullRankCost 28000 400 ∧
        fullRankCost 28000 400 < dlraRuntimeCost 28000 400 (fokkerPlanckStepRanks 1) := by
  have hU_le : 20 ≤ 28000 := by decide
  have hV_le : 20 ≤ 400 := by decide
  let F : LowRankFactorization 28000 400 20 :=
    { U := (1 : Matrix (Fin 28000) (Fin 28000) ℝ).submatrix id (Fin.castLE hU_le)
      S := Matrix.diagonal fun j : Fin 20 ↦ (j.1 : ℝ) + 1
      V := (1 : Matrix (Fin 400) (Fin 400) ℝ).submatrix id (Fin.castLE hV_le) }
  have hF_ortho : F.IsOrthonormal := (LowRankFactorization.isOrthonormal_def F).mpr
    ⟨castLE_basis_isUnitaryCols hU_le, castLE_basis_isUnitaryCols hV_le⟩
  have hS_unit : IsUnit F.S := (Matrix.isUnit_iff_isUnit_det F.S).mpr <| by
    rw [isUnit_iff_ne_zero]
    change (Matrix.diagonal fun j : Fin 20 ↦ (j.1 : ℝ) + 1).det ≠ 0
    rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun j _ ↦ by positivity).ne'
  have hF_rank : F.eval.rank = 20 := F.rank_eval_eq_of_isOrthonormal_of_isUnit hF_ortho hS_unit
  have hsum_r : ∑ k : Fin 100, (fokkerPlanckStepRanks k : ℝ) = 1999 := by
    rw [Fin.sum_univ_succ]
    simp only [fokkerPlanckStepRanks_def, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.succ_ne_zero, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  have havg_r : avgRank fokkerPlanckStepRanks = fokkerPlanckCoarseAvgRank := by
    rw [avgRank_def, hsum_r, fokkerPlanckCoarseAvgRank]; norm_num
  have havg_mem : avgDlraMemoryCost 28000 400 fokkerPlanckStepRanks = 567716 := by
    rw [avgDlraMemoryCost_eq, havg_r]; norm_num [dlraMemoryCost_def, fokkerPlanckCoarseAvgRank]
  have hsum_rt : ∑ k : Fin 100, dlraRuntimeCost 28000 400 (fokkerPlanckStepRanks k) =
      1134892400 := by
    rw [Fin.sum_univ_succ]
    simp only [fokkerPlanckStepRanks_def, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.succ_ne_zero, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, dlraRuntimeCost_def]; norm_num
  have havg_rt : avgDlraRuntimeCost 28000 400 fokkerPlanckStepRanks = 11348924 := by
    rw [avgDlraRuntimeCost_def, hsum_rt]; norm_num
  have hjensen_lt : dlraRuntimeCost 28000 400 (avgRank fokkerPlanckStepRanks) <
      avgDlraRuntimeCost 28000 400 fokkerPlanckStepRanks :=
    dlraRuntimeCost_avgRank_lt_avgDlraRuntimeCost_of_ne (by decide) (k₁ := 0) (k₂ := 1) (by decide)
  refine ⟨F, hF_ortho, hS_unit, hF_rank, havg_r, havg_mem, ?_, ?_, hjensen_lt, havg_rt, ?_, ?_, ?_⟩
  · rw [havg_mem]; norm_num [dlraMemoryCost_def]
  · norm_num [dlraMemoryCost_def, fullRankCost_def]
  · rw [havg_rt]; norm_num [dlraRuntimeCost_def]
  · simp only [fokkerPlanckStepRanks_def, Fin.val_zero, ↓reduceIte]
    norm_num [dlraRuntimeCost_def, fullRankCost_def]
  · simp only [fokkerPlanckStepRanks_def, Fin.val_one, one_ne_zero, ↓reduceIte]
    norm_num [dlraRuntimeCost_def, fullRankCost_def]

end Papers.arxiv_2508_04484
