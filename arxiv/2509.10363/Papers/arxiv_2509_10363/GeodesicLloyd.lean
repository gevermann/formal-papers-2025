module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin David Shaffer, Brooks Kinch,
   Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask, "Physics-informed sensor coverage through
   structure preserving machine learning", arXiv:2509.10363 (v1),
   https://arxiv.org/abs/2509.10363v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.CoverageCost
public import Papers.arxiv_2509_10363.StructurePreservingModel

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Lindelof

/-!
# Intrinsic Geodesic Coverage, Fréchet Means, Cell Projections, and Discrete Lloyd

Section 5.5 intrinsic geodesic formulation and Algorithm 5.1 (`DiscreteLloyd`) from Shaffer,
Kinch, Klobusicky, Hsieh, and Trask (`arXiv:2509.10363v1`) inside
`namespace Papers.arxiv_2509_10363` under standard Lean axioms, together with convex-domain
equivalences connecting the geodesic algorithm to Euclidean Voronoi cells and `euclideanCentroid`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_10363`:
* Geodesic Voronoi cells: `geodesicVoronoiCell`, `lexGeodesicVoronoiCell`,
  `geodesicVoronoiCell_eq_inter_powerCell_of_convex`, `convex_geodesicVoronoiCell_of_convex`,
  `measurableSet_geodesicVoronoiCell_of_convex`, `pairwise_disjoint_lexGeodesicVoronoiCell`,
  `iUnion_lexGeodesicVoronoiCell`, `lexGeodesicVoronoiCell_eq_domainVoronoiCell_of_convex`,
  `measure_dist_eq_dist_eq_zero_of_ne`, `geodesicVoronoiCell_ae_eq_lexGeodesicVoronoiCell`,
  `geodesicVoronoiCell_ae_eq_domainVoronoiCell_of_convex`
* Geodesic coverage cost: `geodesicCoverageCost`, `geodesicCoverageCost_nonneg`,
  `geodesicCoverageCost_eq_sum_geodesicVoronoiCell_of_null_bisectors`,
  `geodesicCoverageCost_eq_coverageCost_of_convex`,
  `geodesicCoverageCost_eq_genericCoverageCost_of_convex`,
  `geodesicCoverageCost_eq_sum_geodesicVoronoiCell_of_injective`
* Intrinsic mean and cell containment: `IsIntrinsicGeodesicMean`, `euclideanCentroid_congr_set`,
  `isIntrinsicGeodesicMean_iff_eq_euclideanCentroid_of_convex`,
  `isIntrinsicGeodesicMean_iff_eq_euclideanCentroid_of_convex_open_or_closed`,
  `euclideanCentroid_mem_domain_of_convex`, `euclideanCentroid_mem_domainVoronoiCell_of_convex`,
  `euclideanCentroid_mem_geodesicVoronoiCell_of_convex`
* Metric projection and shortest paths: `IsMetricCellProjection`,
  `isMetricCellProjection_self_of_mem`, `isMetricCellProjection_unique_of_convex`,
  `isMetricCellProjection_geodesicVoronoiCell_iff_of_convex`, `IsShortestDomainPath`,
  `IsConstantSpeedShortestDomainPath`, `isShortestDomainPath_affineSegment_of_convex`,
  `isConstantSpeedShortestDomainPath_affineSegment_of_convex`,
  `eqOn_affineSegment_of_isConstantSpeedShortestDomainPath_of_convex`,
  `isConstantSpeedShortestDomainPath_iff_eqOn_affineSegment_of_convex`
* Relational discrete Lloyd (`Algorithm 5.1`): `IsDiscreteLloydStep`, `IsDiscreteLloydIter`,
  `isDiscreteLloydStep_iff_of_convex`

## Source correspondence

`methods.tex` (`arXiv:2509.10363v1`, `methods.tex:137-141`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2509_10363
open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace

/-! ### Geodesic Voronoi Cells and Measure-Zero Bisectors -/
section GeodesicVoronoi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geodesic Voronoi cell
$V_i(s) = \{q \in \Omega \mid \forall j,\, d_\Omega(q, s_i) \le d_\Omega(q, s_j)\}$. -/
def geodesicVoronoiCell (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) : Set E :=
  {q ∈ Ω | ∀ j : Fin N, domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j)}
lemma geodesicVoronoiCell_def (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) :
    geodesicVoronoiCell Ω s i = {q ∈ Ω | ∀ j : Fin N,
      domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j)} := by rfl
@[simp, grind =] lemma mem_geodesicVoronoiCell_iff {Ω : Set E} {N : ℕ} {s : Fin N → E}
    {i : Fin N} {q : E} : q ∈ geodesicVoronoiCell Ω s i ↔
      q ∈ Ω ∧ ∀ j : Fin N, domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j) :=
  Iff.rfl
lemma geodesicVoronoiCell_subset_domain (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) :
    geodesicVoronoiCell Ω s i ⊆ Ω := fun _ hq ↦ hq.1

/-- On convex `Ω` with `s j ∈ closure Ω`, `geodesicVoronoiCell Ω s i = Ω ∩ powerCell s 0 i`. -/
theorem geodesicVoronoiCell_eq_inter_powerCell_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {N : ℕ} {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N) :
    geodesicVoronoiCell Ω s i = Ω ∩ Metric.powerCell s 0 i := by
  ext q; simp only [mem_geodesicVoronoiCell_iff, Set.mem_inter_iff, Metric.mem_powerCell_iff,
    Pi.zero_apply, Metric.laguerrePower_zero, sq_le_sq₀ dist_nonneg dist_nonneg]
  refine and_congr_right fun hq ↦ forall_congr' fun j ↦ ?_
  rw [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs i),
    domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs j)]

/-- Lexicographically tie-broken geodesic Voronoi cell partitioning `Ω` for all `s : Fin N → E`. -/
def lexGeodesicVoronoiCell (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) : Set E :=
  {q ∈ Ω | (∀ j : Fin N, domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j)) ∧
    (∀ j : Fin N, j < i → domainGeodesicDist Ω q (s i) < domainGeodesicDist Ω q (s j))}
lemma lexGeodesicVoronoiCell_def (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) :
    lexGeodesicVoronoiCell Ω s i = {q ∈ Ω |
      (∀ j : Fin N, domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j)) ∧
      (∀ j : Fin N, j < i → domainGeodesicDist Ω q (s i) < domainGeodesicDist Ω q (s j))} := by
  rfl
@[simp, grind =] lemma mem_lexGeodesicVoronoiCell_iff {Ω : Set E} {N : ℕ} {s : Fin N → E}
    {i : Fin N} {q : E} : q ∈ lexGeodesicVoronoiCell Ω s i ↔ q ∈ Ω ∧
      (∀ j : Fin N, domainGeodesicDist Ω q (s i) ≤ domainGeodesicDist Ω q (s j)) ∧
      (∀ j : Fin N, j < i → domainGeodesicDist Ω q (s i) < domainGeodesicDist Ω q (s j)) :=
  Iff.rfl
lemma lexGeodesicVoronoiCell_subset_geodesicVoronoiCell (Ω : Set E) {N : ℕ} (s : Fin N → E)
    (i : Fin N) : lexGeodesicVoronoiCell Ω s i ⊆ geodesicVoronoiCell Ω s i :=
  fun _ hq ↦ ⟨hq.1, hq.2.1⟩
lemma lexGeodesicVoronoiCell_subset_domain (Ω : Set E) {N : ℕ} (s : Fin N → E) (i : Fin N) :
    lexGeodesicVoronoiCell Ω s i ⊆ Ω := fun _ hq ↦ hq.1

/-- Distinct lexicographic geodesic Voronoi cells are pairwise disjoint. -/
theorem pairwise_disjoint_lexGeodesicVoronoiCell (Ω : Set E) {N : ℕ} (s : Fin N → E) :
    Pairwise (Disjoint on lexGeodesicVoronoiCell Ω s) := by
  intro i j hij; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro q hqi hqj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (hqj.2.2 i hlt).not_ge (hqi.2.1 j)
  · exact (hqi.2.2 j hlt).not_ge (hqj.2.1 i)

/-- For `N ≥ 1`, lexicographic geodesic Voronoi cells cover `Ω`. -/
theorem iUnion_lexGeodesicVoronoiCell (Ω : Set E) {N : ℕ} [NeZero N] (s : Fin N → E) :
    ⋃ i : Fin N, lexGeodesicVoronoiCell Ω s i = Ω := by
  classical
  ext q; simp only [Set.mem_iUnion, mem_lexGeodesicVoronoiCell_iff]
  refine ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ?_⟩
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < N,
    ∀ j : Fin N, domainGeodesicDist Ω q (s ⟨k, hk⟩) ≤ domainGeodesicDist Ω q (s j)
  have hP : ∃ k, P k := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin N ↦ domainGeodesicDist Ω q (s j)) Finset.univ_nonempty
    exact ⟨i₀.1, i₀.2, fun j ↦ hi₀ j (Finset.mem_univ j)⟩
  obtain ⟨hk, hle⟩ := Nat.find_spec hP
  refine ⟨⟨Nat.find hP, hk⟩, hq, hle, fun j hj ↦ lt_of_le_of_ne (hle j) fun heq ↦ ?_⟩
  exact Nat.find_min hP hj ⟨j.2, fun m ↦ heq.symm ▸ hle m⟩

/-- On convex `Ω` with `s j ∈ closure Ω`, `lexGeodesicVoronoiCell` equals
`Metric.domainVoronoiCell`. -/
theorem lexGeodesicVoronoiCell_eq_domainVoronoiCell_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {N : ℕ} {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N) :
    lexGeodesicVoronoiCell Ω s i = Metric.domainVoronoiCell Ω s i := by
  ext q; simp only [mem_lexGeodesicVoronoiCell_iff, Metric.mem_domainVoronoiCell_dist_iff]
  refine and_congr_right fun hq ↦ and_congr ?_ ?_
  · refine forall_congr' fun j ↦ ?_
    rw [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs i),
      domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs j)]
  · refine forall₂_congr fun j _ ↦ ?_
    rw [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs i),
      domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs j)]
end GeodesicVoronoi

section GeodesicVoronoiInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On convex `Ω` in a real inner product space, `geodesicVoronoiCell Ω s i` is convex. -/
theorem convex_geodesicVoronoiCell_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {N : ℕ}
    {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N) :
    Convex ℝ (geodesicVoronoiCell Ω s i) := by
  rw [geodesicVoronoiCell_eq_inter_powerCell_of_convex hΩ hs i]
  exact hΩ.inter (Metric.convex_powerCell s 0 i)

/-- Borel measurability of `geodesicVoronoiCell Ω s i` on convex measurable domains. -/
theorem measurableSet_geodesicVoronoiCell_of_convex [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_conv : Convex ℝ Ω) {N : ℕ}
    {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N) :
    MeasurableSet (geodesicVoronoiCell Ω s i) := by
  rw [geodesicVoronoiCell_eq_inter_powerCell_of_convex hΩ_conv hs i]
  exact hΩ_meas.inter (Metric.measurableSet_powerCell s 0 i)

/-- In a finite-dimensional real inner product space, the Euclidean bisector between distinct
points `x ≠ y` has zero Haar/Lebesgue measure. -/
theorem measure_dist_eq_dist_eq_zero_of_ne [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {x y : E} (hxy : x ≠ y) :
    μ {q : E | dist q x = dist q y} = 0 := by
  let p₀ : E := (1 / 2 : ℝ) • (x + y)
  let H : AffineSubspace ℝ E :=
    AffineSubspace.mk' p₀ (LinearMap.ker (innerSL ℝ (y - x)).toLinearMap)
  have hmem : ∀ q : E, dist q x = dist q y ↔ q ∈ H := fun q ↦ by
    have hq_sq : dist q x = dist q y ↔ ‖q - x‖ ^ 2 = ‖q - y‖ ^ 2 := by
      simp only [dist_eq_norm, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 : 2 * ⟪y - x, p₀⟫_ℝ = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
      simp only [p₀, real_inner_smul_right, inner_add_right, inner_sub_left,
        real_inner_comm x y, real_inner_self_eq_norm_sq]; ring
    have hdiff : ‖q - x‖ ^ 2 - ‖q - y‖ ^ 2 = 2 * ⟪y - x, q - p₀⟫_ℝ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, mul_sub, h1, inner_sub_left,
        real_inner_comm x q, real_inner_comm y q]; ring
    rw [hq_sq, ← sub_eq_zero, hdiff, AffineSubspace.mem_mk', LinearMap.mem_ker]
    change 2 * ⟪y - x, q -ᵥ p₀⟫_ℝ = 0 ↔ ⟪y - x, q -ᵥ p₀⟫_ℝ = 0
    constructor <;> intro h <;> linarith
  have hne_top : H ≠ ⊤ := fun htop ↦ by
    have hmem_top : p₀ + (y - x) ∈ H := htop ▸ Set.mem_univ _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left] at hmem_top
    have hzero : ‖y - x‖ ^ 2 = 0 := (real_inner_self_eq_norm_sq _).symm.trans hmem_top
    exact hxy (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  rw [show {q : E | dist q x = dist q y} = (H : Set E) from Set.ext hmem]
  exact Measure.addHaar_affineSubspace μ H hne_top

private lemma ae_eq_of_subset_of_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hBA : B ⊆ A) (hnull : μ (A \ B) = 0) : A =ᵐ[μ] B :=
  measure_symmDiff_eq_zero_iff.mp <| by
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hBA, Set.union_empty, hnull]

/-- When pairwise geodesic bisectors have zero `μ`-measure, `geodesicVoronoiCell` and
`lexGeodesicVoronoiCell` agree `μ`-almost everywhere. -/
theorem geodesicVoronoiCell_ae_eq_lexGeodesicVoronoiCell [MeasurableSpace E] (Ω : Set E)
    (μ : Measure E) {N : ℕ} (s : Fin N → E)
    (hnull : ∀ i j : Fin N, i ≠ j →
      μ {q ∈ Ω | domainGeodesicDist Ω q (s i) = domainGeodesicDist Ω q (s j)} = 0)
    (i : Fin N) : geodesicVoronoiCell Ω s i =ᵐ[μ] lexGeodesicVoronoiCell Ω s i := by
  have hdiff_sub : geodesicVoronoiCell Ω s i \ lexGeodesicVoronoiCell Ω s i ⊆
      ⋃ (j : Fin N) (_ : j ≠ i),
        {q ∈ Ω | domainGeodesicDist Ω q (s i) = domainGeodesicDist Ω q (s j)} := by
    intro q ⟨hq_g, hq_not_l⟩
    rw [mem_lexGeodesicVoronoiCell_iff] at hq_not_l
    push Not at hq_not_l
    obtain ⟨j, hj_lt, hj_le⟩ := hq_not_l hq_g.1 hq_g.2
    exact Set.mem_iUnion₂.mpr ⟨j, hj_lt.ne, hq_g.1, le_antisymm (hq_g.2 j) hj_le⟩
  refine ae_eq_of_subset_of_diff_null (lexGeodesicVoronoiCell_subset_geodesicVoronoiCell Ω s i)
    (measure_mono_null hdiff_sub ?_)
  rw [measure_iUnion_null_iff]; intro j
  rw [measure_iUnion_null_iff]; intro hj
  exact hnull i j hj.symm

/-- On convex `Ω` in finite dimension, for injective `s` with `s j ∈ closure Ω`,
`geodesicVoronoiCell Ω s i =ᵐ[μ] Metric.domainVoronoiCell Ω s i` for every Haar measure `μ`. -/
theorem geodesicVoronoiCell_ae_eq_domainVoronoiCell_of_convex [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : Convex ℝ Ω)
    {N : ℕ} {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) (hinj : Function.Injective s)
    (i : Fin N) : geodesicVoronoiCell Ω s i =ᵐ[μ] Metric.domainVoronoiCell Ω s i := by
  rw [← lexGeodesicVoronoiCell_eq_domainVoronoiCell_of_convex hΩ hs i]
  refine geodesicVoronoiCell_ae_eq_lexGeodesicVoronoiCell Ω μ s (fun j k hjk ↦ ?_) i
  refine measure_mono_null (fun q ⟨hq, heq⟩ ↦ ?_)
    (measure_dist_eq_dist_eq_zero_of_ne μ (hinj.ne hjk))
  rwa [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs j),
    domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hq) (hs k)] at heq
end GeodesicVoronoiInnerProduct

/-! ### Section 5.5: Intrinsic Geodesic Coverage Cost -/
section GeodesicCoverageCost
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Intrinsic geodesic coverage cost
$\mathcal{J}(s) = \sum_{i=1}^N \int_{V_i^{\mathrm{lex}}(s)} \rho(q)\,d_\Omega(q, s_i)^2\,d\mu(q)$
over the domain geodesic Voronoi partition. -/
noncomputable def geodesicCoverageCost (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) {N : ℕ}
    (s : Fin N → E) : ℝ :=
  ∑ i : Fin N, ∫ q in lexGeodesicVoronoiCell Ω s i, ρ q * domainGeodesicDist Ω q (s i) ^ 2 ∂μ
lemma geodesicCoverageCost_def (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) {N : ℕ} (s : Fin N → E) :
    geodesicCoverageCost Ω μ ρ s = ∑ i : Fin N,
      ∫ q in lexGeodesicVoronoiCell Ω s i, ρ q * domainGeodesicDist Ω q (s i) ^ 2 ∂μ := by rfl

/-- Nonnegativity of `geodesicCoverageCost` for globally nonnegative densities. -/
theorem geodesicCoverageCost_nonneg (Ω : Set E) (μ : Measure E) {ρ : E → ℝ}
    (hρ : ∀ q, 0 ≤ ρ q) {N : ℕ} (s : Fin N → E) : 0 ≤ geodesicCoverageCost Ω μ ρ s :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hρ q) (sq_nonneg _)

/-- When pairwise geodesic bisectors are `μ`-null, `geodesicCoverageCost` equals the sum of
integrals over `geodesicVoronoiCell Ω s i`. -/
theorem geodesicCoverageCost_eq_sum_geodesicVoronoiCell_of_null_bisectors
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    (Ω : Set E') (μ : Measure E') (ρ : E' → ℝ) {N : ℕ} (s : Fin N → E')
    (hnull : ∀ i j : Fin N, i ≠ j →
      μ {q ∈ Ω | domainGeodesicDist Ω q (s i) = domainGeodesicDist Ω q (s j)} = 0) :
    geodesicCoverageCost Ω μ ρ s = ∑ i : Fin N,
      ∫ q in geodesicVoronoiCell Ω s i, ρ q * domainGeodesicDist Ω q (s i) ^ 2 ∂μ :=
  Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_set (geodesicVoronoiCell_ae_eq_lexGeodesicVoronoiCell Ω μ s hnull i).symm

/-- On convex measurable `Ω` with `s j ∈ closure Ω`, `geodesicCoverageCost` agrees with
`Metric.coverageCost`. -/
theorem geodesicCoverageCost_eq_coverageCost_of_convex [OpensMeasurableSpace E] {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_conv : Convex ℝ Ω) (μ : Measure E) (ρ : E → ℝ) {N : ℕ}
    {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) :
    geodesicCoverageCost Ω μ ρ s = Metric.coverageCost Ω μ ρ s := by
  rw [geodesicCoverageCost_def, Metric.coverageCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lexGeodesicVoronoiCell_eq_domainVoronoiCell_of_convex hΩ_conv hs i]
  refine setIntegral_congr_fun (Metric.measurableSet_domainVoronoiCell hΩ_meas s i) fun q hq ↦ ?_
  rw [domainGeodesicDist_eq_dist_of_convex hΩ_conv
    (subset_closure (Metric.domainVoronoiCell_subset_domain Ω s i hq)) (hs i)]

/-- On convex measurable bounded `Ω` with integrable `ρ`, `geodesicCoverageCost` matches
`genericCoverageCost Ω μ ρ (· ^ 2) s`. -/
theorem geodesicCoverageCost_eq_genericCoverageCost_of_convex [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure E} {ρ : E → ℝ} (hρ_int : IntegrableOn ρ Ω μ)
    {N : ℕ} [NeZero N] {s : Fin N → E} (hs : ∀ j : Fin N, s j ∈ closure Ω) :
    geodesicCoverageCost Ω μ ρ s = genericCoverageCost Ω μ ρ (fun d ↦ d ^ 2) s := by
  rw [geodesicCoverageCost_eq_coverageCost_of_convex hΩ_meas hΩ_conv μ ρ hs,
    Metric.coverageCost_def, genericCoverageCost_sq_eq_sum_domainVoronoiCell hΩ_meas hΩ_bdd hρ_int]

/-- On convex `Ω` in finite dimension with injective `s`, `geodesicCoverageCost` agrees with the
sum over `geodesicVoronoiCell Ω s i` under any Haar measure `μ`. -/
theorem geodesicCoverageCost_eq_sum_geodesicVoronoiCell_of_injective
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] [FiniteDimensional ℝ E'] (μ : Measure E') [μ.IsAddHaarMeasure]
    {Ω : Set E'} (hΩ_conv : Convex ℝ Ω) (ρ : E' → ℝ) {N : ℕ} {s : Fin N → E'}
    (hs : ∀ j : Fin N, s j ∈ closure Ω) (hinj : Function.Injective s) :
    geodesicCoverageCost Ω μ ρ s = ∑ i : Fin N,
      ∫ q in geodesicVoronoiCell Ω s i, ρ q * domainGeodesicDist Ω q (s i) ^ 2 ∂μ := by
  refine geodesicCoverageCost_eq_sum_geodesicVoronoiCell_of_null_bisectors Ω μ ρ s fun i j hij ↦ ?_
  refine measure_mono_null (fun q ⟨hq, heq⟩ ↦ ?_)
    (measure_dist_eq_dist_eq_zero_of_ne μ (hinj.ne hij))
  rwa [domainGeodesicDist_eq_dist_of_convex hΩ_conv (subset_closure hq) (hs i),
    domainGeodesicDist_eq_dist_of_convex hΩ_conv (subset_closure hq) (hs j)] at heq
end GeodesicCoverageCost

/-! ### Intrinsic Geodesic Fréchet Mean and Convex Cell Containment -/
section IntrinsicMeanAndContainment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Predicate for `c ∈ Ω` being an intrinsic geodesic Fréchet mean of `ρ` over `V_cell`. -/
def IsIntrinsicGeodesicMean (Ω V_cell : Set E) (μ : Measure E) (ρ : E → ℝ) (c : E) : Prop :=
  c ∈ Ω ∧ ∀ y ∈ Ω, ∫ q in V_cell, domainGeodesicDist Ω c q ^ 2 * ρ q ∂μ ≤
    ∫ q in V_cell, domainGeodesicDist Ω y q ^ 2 * ρ q ∂μ
@[simp, grind =] lemma isIntrinsicGeodesicMean_iff {Ω V_cell : Set E} {μ : Measure E}
    {ρ : E → ℝ} {c : E} : IsIntrinsicGeodesicMean Ω V_cell μ ρ c ↔ c ∈ Ω ∧ ∀ y ∈ Ω,
      ∫ q in V_cell, domainGeodesicDist Ω c q ^ 2 * ρ q ∂μ ≤
        ∫ q in V_cell, domainGeodesicDist Ω y q ^ 2 * ρ q ∂μ := Iff.rfl

/-- Convex reduction of the intrinsic geodesic Fréchet mean to `euclideanCentroid`. -/
theorem isIntrinsicGeodesicMean_iff_eq_euclideanCentroid_of_convex [CompleteSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω V_cell : Set E}
    (hΩ : Convex ℝ Ω) (hV_meas : MeasurableSet V_cell) (hV_bdd : Bornology.IsBounded V_cell)
    (hV_sub : V_cell ⊆ Ω) {μ : Measure E} {ρ : E → ℝ} (hρ_int : IntegrableOn ρ V_cell μ)
    (hM_pos : 0 < ∫ q in V_cell, ρ q ∂μ) (hc_mem : euclideanCentroid V_cell μ ρ ∈ Ω) (y : E) :
    IsIntrinsicGeodesicMean Ω V_cell μ ρ y ↔ y = euclideanCentroid V_cell μ ρ := by
  have hint_eq : ∀ z ∈ Ω, ∫ q in V_cell, domainGeodesicDist Ω z q ^ 2 * ρ q ∂μ =
      ∫ q in V_cell, dist z q ^ 2 * ρ q ∂μ := fun z hz ↦
    setIntegral_congr_fun hV_meas fun q hq ↦ by
      rw [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hz) (subset_closure (hV_sub hq))]
  constructor
  · rintro ⟨hy_mem, hy_min⟩
    have hle := hy_min (euclideanCentroid V_cell μ ρ) hc_mem
    rw [hint_eq y hy_mem, hint_eq (euclideanCentroid V_cell μ ρ) hc_mem] at hle
    exact (setIntegral_dist_sq_le_iff_eq_euclideanCentroid hV_meas hV_bdd hρ_int hM_pos y).2.mp hle
  · rintro rfl; refine ⟨hc_mem, fun z hz ↦ ?_⟩
    rw [hint_eq (euclideanCentroid V_cell μ ρ) hc_mem, hint_eq z hz]
    exact (setIntegral_dist_sq_le_iff_eq_euclideanCentroid hV_meas hV_bdd hρ_int hM_pos z).1

/-- Any positive-mass measurable subset `A` of convex open/closed bounded `Ω` has centroid in
`Ω`. -/
theorem euclideanCentroid_mem_domain_of_convex [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {Ω A : Set E} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Ω) {μ : Measure E} {ρ : E → ℝ} (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ Ω μ) (hM : 0 < ∫ q in A, ρ q ∂μ) : euclideanCentroid A μ ρ ∈ Ω := by
  let ν := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)
  have hw := hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1 := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (hw.mono_measure
    (Measure.restrict_mono hA_sub le_rfl)) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (fun _ : E ↦ (1 : ℝ)) hA_meas
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  have hreal : ν.real A = ∫ q in A, ρ q ∂μ := h1.trans (setIntegral_congr_fun hA_meas fun q hq ↦ by
    rw [ENNReal.toReal_ofReal (hρ₀ q (hA_sub hq)), smul_eq_mul, mul_one])
  have hA0 : ν A ≠ 0 := fun h0 ↦ hM.ne' (hreal.symm.trans (by simp [Measure.real, h0]))
  have hA_top : ν A ≠ ⊤ := by
    rw [withDensity_apply _ hA_meas]
    exact ((lintegral_mono fun q ↦ (Real.eNorm_eq_ofReal_abs (ρ q)).symm ▸
      ENNReal.ofReal_le_ofReal (le_abs_self (ρ q))).trans_lt
      (hρ.mono_set hA_sub).hasFiniteIntegral).ne
  have : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hA_top.lt_top⟩
  obtain ⟨R, hR⟩ := (hbdd.subset hA_sub).subset_closedBall (0 : E)
  have hid : IntegrableOn (fun q : E ↦ q) A ν := Integrable.of_bound
    continuous_id.aestronglyMeasurable R (ae_restrict_of_forall_mem hA_meas fun q hq ↦ by
      simpa using hR hq)
  have hcent : euclideanCentroid A μ ρ = ⨍ q in A, q ∂ν := by
    rw [setAverage_eq, euclideanCentroid_def, ← hreal]; congr 1
    exact (setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (hw.mono_measure (Measure.restrict_mono hA_sub le_rfl))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun q : E ↦ q) hA_meas |>.trans
      (setIntegral_congr_fun hA_meas fun q hq ↦ by
        rw [ENNReal.toReal_ofReal (hρ₀ q (hA_sub hq))])).symm
  rw [hcent]; rcases htop with hopen | hclosed
  · choose r hr_pos hr_sub using fun x : Ω ↦
      Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds x.2)
    obtain ⟨T, hT_cnt, hT_cov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
      (fun x : Ω ↦ ball (x : E) (r x)) (fun _ ↦ isOpen_ball)
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
    obtain ⟨x, _, hx_ne⟩ : ∃ x ∈ T, (ν.restrict A) (closedBall (x : E) (r x)) ≠ 0 := by
      by_contra! hz; let U : Set E := ⋃ x ∈ T, closedBall (x : E) (r x)
      have hcovA : A ⊆ U := fun y hy ↦ let ⟨x, hxT, hb⟩ := mem_iUnion₂.mp (hT_cov (hA_sub hy))
        mem_iUnion₂.mpr ⟨x, hxT, ball_subset_closedBall hb⟩
      have hres : (ν.restrict A) U = ν (U ∩ A) := Measure.restrict_apply
        (MeasurableSet.biUnion hT_cnt fun _ _ ↦ measurableSet_closedBall)
      rw [inter_eq_right.mpr hcovA, (measure_biUnion_null_iff hT_cnt).mpr hz] at hres
      exact hA0 hres.symm
    simpa [hopen.interior_eq] using hconv.average_mem_interior_of_set hx_ne
      (ae_restrict_of_forall_mem hA_meas hA_sub) hid <| hopen.interior_eq.symm ▸ hr_sub x
        ((convex_closedBall (x : E) (r x)).set_average_mem isClosed_closedBall hx_ne
          (measure_ne_top _ _) (ae_restrict_of_forall_mem measurableSet_closedBall fun _ h ↦ h)
          hid.integrableOn)
  · exact hconv.set_average_mem hclosed hA0 hA_top (ae_restrict_of_forall_mem hA_meas hA_sub) hid

private lemma linear_le_and_lt_euclideanCentroid [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {A : Set E} (hA_meas : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) {μ : Measure E} {ρ : E → ℝ} (hρ₀ : ∀ q ∈ A, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ A μ) (hM : 0 < ∫ q in A, ρ q ∂μ) (L : E →L[ℝ] ℝ) (b : ℝ) :
    ((∀ q ∈ A, L q ≤ b) → L (euclideanCentroid A μ ρ) ≤ b) ∧
      ((∀ q ∈ A, L q < b) → L (euclideanCentroid A μ ρ) < b) := by
  obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall (0 : E)
  have hmom_int : IntegrableOn (fun q : E ↦ ρ q • q) A μ := by
    refine Integrable.mono' (hρ.norm.const_mul (max 0 R))
      (hρ.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      ((ae_restrict_mem hA_meas).mono fun q hq ↦ ?_)
    have hqR : ‖q‖ ≤ R := by simpa using mem_closedBall.mp (hR hq)
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hqR.trans (le_max_right 0 R))
      (norm_nonneg _)
  have hL_cent : L (euclideanCentroid A μ ρ) =
      (∫ q in A, ρ q ∂μ)⁻¹ * ∫ q in A, ρ q * L q ∂μ := by
    rw [euclideanCentroid_def, map_smul, smul_eq_mul, ← L.integral_comp_comm hmom_int]; congr 1
    exact setIntegral_congr_fun hA_meas fun q _ ↦ by simp only [L.map_smul, smul_eq_mul]
  have hL_int : IntegrableOn (fun q : E ↦ ρ q * L q) A μ := by
    have heq : (fun q : E ↦ ρ q * L q) = L ∘ (fun q ↦ ρ q • q) := by
      ext q; simp only [Function.comp_apply, L.map_smul, smul_eq_mul]
    exact heq ▸ L.integrable_comp hmom_int
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hint_le := setIntegral_mono_on hL_int (hρ.mul_const b) hA_meas fun q hq ↦
      mul_le_mul_of_nonneg_left (hle q hq) (hρ₀ q hq)
    rw [integral_mul_const] at hint_le; rw [hL_cent, inv_mul_le_iff₀ hM]; linarith
  · have hpos : 0 < ∫ q in A, ρ q * (b - L q) ∂μ := by
      have hdiff_eq : (fun q : E ↦ ρ q * (b - L q)) = (fun q ↦ ρ q * b) - (fun q ↦ ρ q * L q) := by
        ext q; simp [mul_sub]
      have hdiff_int : IntegrableOn (fun q : E ↦ ρ q * (b - L q)) A μ :=
        hdiff_eq ▸ (hρ.mul_const b).sub hL_int
      have hdiff_nn : 0 ≤ᶠ[ae (μ.restrict A)] fun q : E ↦ ρ q * (b - L q) :=
        (ae_restrict_mem hA_meas).mono fun q hq ↦ mul_nonneg (hρ₀ q hq)
          (sub_nonneg.mpr (hlt q hq).le)
      refine lt_of_le_of_ne (setIntegral_nonneg hA_meas fun q hq ↦
        mul_nonneg (hρ₀ q hq) (sub_nonneg.mpr (hlt q hq).le)) fun hzero ↦ ?_
      have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hzero.symm
      have hρ_ae : ρ =ᵐ[μ.restrict A] 0 := by
        filter_upwards [hae, ae_restrict_mem hA_meas] with q hq_zero hqA
        exact (mul_eq_zero.mp hq_zero).resolve_right (sub_ne_zero.mpr (hlt q hqA).ne')
      exact hM.ne' (integral_eq_zero_of_ae hρ_ae)
    have hsplit : ∫ q in A, ρ q * (b - L q) ∂μ =
        (∫ q in A, ρ q ∂μ) * b - ∫ q in A, ρ q * L q ∂μ := by
      simp_rw [mul_sub]; rw [integral_sub (hρ.mul_const b) hL_int, integral_mul_const]
    rw [hL_cent, inv_mul_lt_iff₀ hM]; linarith

/-- `euclideanCentroid` is invariant under `μ`-a.e. equal integration regions. -/
theorem euclideanCentroid_congr_set {A B : Set E} {μ : Measure E} {ρ : E → ℝ} (hAB : A =ᵐ[μ] B) :
    euclideanCentroid A μ ρ = euclideanCentroid B μ ρ := by
  rw [euclideanCentroid_def, euclideanCentroid_def, setIntegral_congr_set hAB,
    setIntegral_congr_set hAB]

private lemma euclideanCentroid_mem_bisector_aux [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {Ω A : Set E} (hbdd : Bornology.IsBounded Ω)
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Ω) {μ : Measure E} {ρ : E → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) (hM : 0 < ∫ q in A, ρ q ∂μ)
    (x y : E) :
    ((∀ q ∈ A, q ∈ Metric.bisectorHalfSpace x y) →
        euclideanCentroid A μ ρ ∈ Metric.bisectorHalfSpace x y) ∧
      ((∀ q ∈ A, q ∈ Metric.openBisectorHalfSpace x y) →
        euclideanCentroid A μ ρ ∈ Metric.openBisectorHalfSpace x y) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ ((2 : ℝ) • (y - x))
  have hL : ∀ q : E, L q = 2 * ⟪q, y - x⟫_ℝ := fun q ↦ by
    simp only [L]; rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
  have hlin := linear_le_and_lt_euclideanCentroid hA_meas (hbdd.subset hA_sub)
    (fun q hq ↦ hρ₀ q (hA_sub hq)) (hρ.mono_set hA_sub) hM L (‖y‖ ^ 2 - ‖x‖ ^ 2)
  simp only [Metric.mem_bisectorHalfSpace_iff, Metric.mem_openBisectorHalfSpace_iff, ← hL]
  exact hlin

/-- On convex open/closed bounded `Ω` with nonnegative integrable `ρ`, the Euclidean centroid of any
positive-mass `Metric.domainVoronoiCell Ω s i` lies in `domainVoronoiCell Ω s i`. -/
theorem euclideanCentroid_mem_domainVoronoiCell_of_convex [CompleteSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω : Set E} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {μ : Measure E} {ρ : E → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {N : ℕ} (s : Fin N → E) (i : Fin N)
    (hM : 0 < ∫ q in Metric.domainVoronoiCell Ω s i, ρ q ∂μ) :
    euclideanCentroid (Metric.domainVoronoiCell Ω s i) μ ρ ∈ Metric.domainVoronoiCell Ω s i := by
  let A := Metric.domainVoronoiCell Ω s i
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hA_meas := Metric.measurableSet_domainVoronoiCell hΩ_meas s i
  have hA_sub := Metric.domainVoronoiCell_subset_domain Ω s i
  have hcΩ := euclideanCentroid_mem_domain_of_convex hconv htop hbdd hA_meas hA_sub hρ₀ hρ hM
  have hc_mem : euclideanCentroid A μ ρ ∈ Ω ∩ (⋂ j : Fin N, Metric.bisectorHalfSpace (s i) (s j)) ∩
      (⋂ (j : Fin N) (_ : j < i), Metric.openBisectorHalfSpace (s i) (s j)) := by
    refine ⟨⟨hcΩ, Set.mem_iInter.mpr fun j ↦ (euclideanCentroid_mem_bisector_aux hbdd hA_meas
      hA_sub hρ₀ hρ hM (s i) (s j)).1 fun q hq ↦ ?_⟩,
      Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦
        (euclideanCentroid_mem_bisector_aux hbdd hA_meas hA_sub hρ₀ hρ hM (s i) (s j)).2
          fun q hq ↦ ?_⟩
    · rw [Metric.domainVoronoiCell_eq_inter_bisectorHalfSpace] at hq
      exact Set.mem_iInter.mp hq.1.2 j
    · rw [Metric.domainVoronoiCell_eq_inter_bisectorHalfSpace] at hq
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hq.2 j) hj
  rwa [← Metric.domainVoronoiCell_eq_inter_bisectorHalfSpace] at hc_mem

/-- On convex open/closed bounded `Ω` with `s j ∈ closure Ω` and nonnegative integrable `ρ`, the
Euclidean centroid of any positive-mass `geodesicVoronoiCell Ω s i` lies in that cell. -/
theorem euclideanCentroid_mem_geodesicVoronoiCell_of_convex [CompleteSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω : Set E} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {μ : Measure E} {ρ : E → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {N : ℕ} {s : Fin N → E}
    (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N)
    (hM : 0 < ∫ q in geodesicVoronoiCell Ω s i, ρ q ∂μ) :
    euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ ∈ geodesicVoronoiCell Ω s i := by
  let A := geodesicVoronoiCell Ω s i
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hA_meas := measurableSet_geodesicVoronoiCell_of_convex hΩ_meas hconv hs i
  have hA_sub := geodesicVoronoiCell_subset_domain Ω s i
  have hcΩ := euclideanCentroid_mem_domain_of_convex hconv htop hbdd hA_meas hA_sub hρ₀ hρ hM
  have hc_mem : euclideanCentroid A μ ρ ∈ Ω ∩ Metric.powerCell s 0 i := by
    rw [Metric.powerCell_eq_iInter_powerHalfSpace]
    refine ⟨hcΩ, Set.mem_iInter.mpr fun j ↦ ?_⟩
    simp only [Pi.zero_apply, Metric.powerHalfSpace_zero_eq_bisectorHalfSpace]
    refine (euclideanCentroid_mem_bisector_aux hbdd hA_meas hA_sub hρ₀ hρ hM (s i) (s j)).1
      fun q hq ↦ ?_
    have hq' : q ∈ Ω ∩ Metric.powerCell s 0 i := by
      rwa [← geodesicVoronoiCell_eq_inter_powerCell_of_convex hconv hs i]
    rw [Metric.powerCell_eq_iInter_powerHalfSpace] at hq'
    simpa only [Pi.zero_apply, Metric.powerHalfSpace_zero_eq_bisectorHalfSpace] using
      Set.mem_iInter.mp hq'.2 j
  rwa [← geodesicVoronoiCell_eq_inter_powerCell_of_convex hconv hs i] at hc_mem

/-- Automatic convex-domain identification of `IsIntrinsicGeodesicMean` with `euclideanCentroid`
for open or closed bounded `Ω` and nonnegative integrable `ρ`. -/
theorem isIntrinsicGeodesicMean_iff_eq_euclideanCentroid_of_convex_open_or_closed [CompleteSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω V_cell : Set E} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) (hV_meas : MeasurableSet V_cell)
    (hV_sub : V_cell ⊆ Ω) {μ : Measure E} {ρ : E → ℝ} (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ Ω μ) (hM_pos : 0 < ∫ q in V_cell, ρ q ∂μ) (y : E) :
    IsIntrinsicGeodesicMean Ω V_cell μ ρ y ↔ y = euclideanCentroid V_cell μ ρ :=
  isIntrinsicGeodesicMean_iff_eq_euclideanCentroid_of_convex hconv hV_meas (hbdd.subset hV_sub)
    hV_sub (hρ.mono_set hV_sub) hM_pos
    (euclideanCentroid_mem_domain_of_convex hconv htop hbdd hV_meas hV_sub hρ₀ hρ hM_pos) y
end IntrinsicMeanAndContainment

/-! ### Metric Cell Projection and Shortest Admissible Geodesic Paths -/
section CellProjectionAndShortestPaths

/-- Metric projection predicate: `c` minimizes `dist · c_bar` over `V_cell`. -/
def IsMetricCellProjection {X : Type*} [PseudoMetricSpace X] (V_cell : Set X)
    (c_bar c : X) : Prop := c ∈ V_cell ∧ ∀ x ∈ V_cell, dist c c_bar ≤ dist x c_bar
@[simp, grind =] lemma isMetricCellProjection_iff {X : Type*} [PseudoMetricSpace X]
    {V_cell : Set X} {c_bar c : X} : IsMetricCellProjection V_cell c_bar c ↔
      c ∈ V_cell ∧ ∀ x ∈ V_cell, dist c c_bar ≤ dist x c_bar := Iff.rfl

/-- Squared Euclidean norm formulation of `IsMetricCellProjection`. -/
theorem isMetricCellProjection_iff_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    (V_cell : Set E) (c_bar c : E) : IsMetricCellProjection V_cell c_bar c ↔
      c ∈ V_cell ∧ ∀ x ∈ V_cell, ‖c - c_bar‖ ^ 2 ≤ ‖x - c_bar‖ ^ 2 := by
  simp only [isMetricCellProjection_iff, dist_eq_norm, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- When `c_bar ∈ V_cell` in a metric space, `c_bar` is the unique metric projection onto
`V_cell`. -/
theorem isMetricCellProjection_self_of_mem {X : Type*} [MetricSpace X] {V_cell : Set X}
    {c_bar c : X} (hc : c_bar ∈ V_cell) : IsMetricCellProjection V_cell c_bar c ↔ c = c_bar := by
  constructor
  · rintro ⟨_, hmin⟩; have h0 := hmin c_bar hc; rw [dist_self] at h0
    exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
  · rintro rfl; exact ⟨hc, fun _ _ ↦ by rw [dist_self]; exact dist_nonneg⟩

/-- Uniqueness of metric cell projection onto any convex set in a real inner product space. -/
theorem isMetricCellProjection_unique_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V_cell : Set E} (hV : Convex ℝ V_cell) {c_bar c₁ c₂ : E}
    (h₁ : IsMetricCellProjection V_cell c_bar c₁)
    (h₂ : IsMetricCellProjection V_cell c_bar c₂) : c₁ = c₂ := by
  let m : E := (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂
  have hm_mem : m ∈ V_cell := hV h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have h1sq := ((isMetricCellProjection_iff_norm_sq_le V_cell c_bar c₁).mp h₁).2 m hm_mem
  have h2sq := ((isMetricCellProjection_iff_norm_sq_le V_cell c_bar c₂).mp h₂).2 m hm_mem
  have hm_sub : m - c_bar = (1 / 2 : ℝ) • ((c₁ - c_bar) + (c₂ - c_bar)) := by dsimp [m]; module
  have hpar := parallelogram_law_with_norm ℝ (c₁ - c_bar) (c₂ - c_bar)
  have hm_norm : ‖m - c_bar‖ ^ 2 = (1 / 4 : ℝ) * ‖(c₁ - c_bar) + (c₂ - c_bar)‖ ^ 2 := by
    rw [hm_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]; norm_num
  have hdiff : (c₁ - c_bar) - (c₂ - c_bar) = c₁ - c₂ := by abel
  rw [hdiff] at hpar
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- On convex open/closed bounded `Ω`, projection onto positive-mass `geodesicVoronoiCell`
reduces to the identity at `euclideanCentroid`. -/
theorem isMetricCellProjection_geodesicVoronoiCell_iff_of_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω : Set E} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {μ : Measure E} {ρ : E → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {N : ℕ} {s : Fin N → E}
    (hs : ∀ j : Fin N, s j ∈ closure Ω) (i : Fin N)
    (hM : 0 < ∫ q in geodesicVoronoiCell Ω s i, ρ q ∂μ) (c : E) :
    IsMetricCellProjection (geodesicVoronoiCell Ω s i)
        (euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ) c ↔
      c = euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ :=
  isMetricCellProjection_self_of_mem
    (euclideanCentroid_mem_geodesicVoronoiCell_of_convex hconv htop hbdd hρ₀ hρ hs i hM)

section Paths
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate for a length-minimizing admissible $C^1([0, 1], \overline{\Omega})$ path joining
`x` to `y`. -/
def IsShortestDomainPath (Ω : Set E) (x y : E) (γ : ℝ → E) : Prop :=
  IsAdmissibleDomainPath Ω x y γ ∧ domainPathLength γ = domainGeodesicDist Ω x y
@[simp, grind =] lemma isShortestDomainPath_iff {Ω : Set E} {x y : E} {γ : ℝ → E} :
    IsShortestDomainPath Ω x y γ ↔
      IsAdmissibleDomainPath Ω x y γ ∧ domainPathLength γ = domainGeodesicDist Ω x y := Iff.rfl

/-- Constant-speed length-minimizing $C^1([0, 1], \overline{\Omega})$ geodesic path
$\gamma$ satisfying $\|\gamma'(t)\| = d_\Omega(x, y)$ for all $t \in [0, 1]$. -/
def IsConstantSpeedShortestDomainPath (Ω : Set E) (x y : E) (γ : ℝ → E) : Prop :=
  IsAdmissibleDomainPath Ω x y γ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖derivWithin γ (Set.Icc 0 1) t‖ = domainGeodesicDist Ω x y
@[simp, grind =] lemma isConstantSpeedShortestDomainPath_iff {Ω : Set E} {x y : E} {γ : ℝ → E} :
    IsConstantSpeedShortestDomainPath Ω x y γ ↔ IsAdmissibleDomainPath Ω x y γ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖derivWithin γ (Set.Icc 0 1) t‖ = domainGeodesicDist Ω x y :=
  Iff.rfl

/-- Every constant-speed geodesic path minimizes arc length. -/
theorem IsConstantSpeedShortestDomainPath.isShortestDomainPath {Ω : Set E} {x y : E}
    {γ : ℝ → E} (hγ : IsConstantSpeedShortestDomainPath Ω x y γ) :
    IsShortestDomainPath Ω x y γ := by
  refine ⟨hγ.1, ?_⟩
  rw [domainPathLength_def, setIntegral_congr_fun measurableSet_Icc hγ.2, setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num

private lemma isAdmissibleDomainPath_affineSegment_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    IsAdmissibleDomainPath Ω x y (affineSegment x y) := by
  have hcd : ContDiff ℝ 1 (affineSegment x y) := by
    rw [affineSegment_def]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  rw [isAdmissibleDomainPath_iff]
  refine ⟨hcd.contDiffOn, fun t ht ↦ ?_, by simp [affineSegment_apply],
    by simp [affineSegment_apply]⟩
  rw [affineSegment_apply]; exact hΩ.closure hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- On convex `Ω`, `affineSegment x y` is a shortest admissible path between `x, y ∈ closure Ω`. -/
theorem isShortestDomainPath_affineSegment_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    IsShortestDomainPath Ω x y (affineSegment x y) :=
  ⟨isAdmissibleDomainPath_affineSegment_of_convex hΩ hx hy,
    (domainPathLength_affineSegment x y).trans (domainGeodesicDist_eq_dist_of_convex hΩ hx hy).symm⟩

/-- On convex `Ω`, `affineSegment x y` is a constant-speed shortest admissible path between
`x, y ∈ closure Ω`. -/
theorem isConstantSpeedShortestDomainPath_affineSegment_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    IsConstantSpeedShortestDomainPath Ω x y (affineSegment x y) := by
  refine ⟨isAdmissibleDomainPath_affineSegment_of_convex hΩ hx hy, fun t ht ↦ ?_⟩
  rw [derivWithin_affineSegment_of_mem_Icc x y ht, domainGeodesicDist_eq_dist_of_convex hΩ hx hy,
    dist_eq_norm_sub']
end Paths

section PathUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {g : ℝ → E}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = g 0 := by
  intro t ht; let u : E := g t - g 0; let L : E →L[ℝ] ℝ := innerSL ℝ u
  have hL_cont : ContinuousOn (L ∘ g) (Set.Icc 0 t) :=
    L.continuous.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hL_cont
    (fun s hs ↦ (L.hasFDerivAt.comp_hasDerivAt s
      (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)).congr_deriv (map_zero L)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Function.comp_apply] at hftc
  have hsq : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; change L u = 0; rw [map_sub, ← hftc]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- On convex `Ω` in a real inner product space, every constant-speed shortest admissible path
joining `x, y ∈ closure Ω` agrees with `affineSegment x y` on `[0, 1]`. -/
theorem eqOn_affineSegment_of_isConstantSpeedShortestDomainPath_of_convex {Ω : Set E}
    (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) {γ : ℝ → E}
    (hγ : IsConstantSpeedShortestDomainPath Ω x y γ) :
    EqOn γ (affineSegment x y) (Set.Icc 0 1) := by
  obtain ⟨hcd, _, hγ0, hγ1⟩ := isAdmissibleDomainPath_iff.mp hγ.1
  have hdist := domainGeodesicDist_eq_dist_of_convex hΩ hx hy
  have hcont_deriv : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hhasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt γ (derivWithin γ (Set.Icc 0 1) t) t := fun t ht ↦ by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    rw [derivWithin_of_mem_nhds hmem]
    exact ((hcd.contDiffAt hmem).differentiableAt one_ne_zero).hasDerivAt
  have hderiv_seg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (affineSegment x y) (y - x) t :=
    fun t _ ↦ by
      rw [affineSegment_def]
      have h₁ : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
      have hyeq : y - x = (-1 : ℝ) • x + (1 : ℝ) • y := by module
      exact hyeq ▸ h₁.add ((hasDerivAt_id t).smul_const y)
  have hderiv_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, derivWithin γ (Set.Icc 0 1) t = y - x := by
    rcases eq_or_ne y x with rfl | hyx
    · intro t ht; have h0 := hγ.2 t ⟨ht.1.le, ht.2.le⟩
      rw [hdist, dist_self, norm_eq_zero] at h0; rw [h0, sub_self]
    · let v : E := y - x; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      let e : E := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      let L : E →L[ℝ] ℝ := innerSL ℝ e
      have hL_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, L (derivWithin γ (Set.Icc 0 1) t) ≤ ‖v‖ := fun t ht ↦ by
        change ⟪e, derivWithin γ (Set.Icc 0 1) t⟫_ℝ ≤ ‖v‖
        have h1 := real_inner_le_norm e (derivWithin γ (Set.Icc 0 1) t)
        rwa [he_norm, one_mul, hγ.2 t ht, hdist, dist_eq_norm_sub'] at h1
      let φ : ℝ → ℝ := fun t ↦ ‖v‖ - L (derivWithin γ (Set.Icc 0 1) t)
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
        continuousOn_const.sub (L.continuous.comp_continuousOn hcont_deriv)
      have hint_L : IntervalIntegrable (fun t ↦ L (derivWithin γ (Set.Icc 0 1) t)) volume 0 1 :=
        (L.continuous.comp_continuousOn hcont_deriv).intervalIntegrable_of_Icc zero_le_one
      have hftc : ∫ t in (0 : ℝ)..1, L (derivWithin γ (Set.Icc 0 1) t) = ‖v‖ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (L.continuous.comp_continuousOn hcd.continuousOn)
          (fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hhasDeriv t ht)) hint_L]
        simp only [Function.comp_apply, hγ0, hγ1, ← map_sub]
        change ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul]
      have hφ_int_zero : ∫ t in Set.Ioo (0 : ℝ) 1, φ t ∂volume = 0 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_sub intervalIntegrable_const hint_L, hftc]
        simp [intervalIntegral.integral_const]
      have hφ_ae : φ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_
          (hφ_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).mp hφ_int_zero
        exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          sub_nonneg.mpr (hL_le t ⟨ht.1.le, ht.2.le⟩)
      have hφ_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = 0 := by
        intro t ht; by_contra hne
        have hcont_at : ContinuousAt φ t :=
          (hφ_cont.continuousWithinAt ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hmem_nhds : {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ φ s ≠ 0} ∈ nhds t :=
          Filter.inter_mem (isOpen_Ioo.mem_nhds ht) (hcont_at.eventually_ne hne)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem_nhds
        have hball_sub : Metric.ball t r ⊆ Set.Ioo (0 : ℝ) 1 ∩ {s | φ s ≠ 0} := hr_sub
        have hpos_meas : 0 < volume.restrict (Set.Ioo (0 : ℝ) 1) {s | φ s ≠ 0} := by
          rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
          exact (Metric.measure_ball_pos volume t hr_pos).trans_le (measure_mono hball_sub)
        exact hpos_meas.ne' (ae_iff.mp hφ_ae)
      intro t ht
      have hLt : L (derivWithin γ (Set.Icc 0 1) t) = ‖v‖ := by
        have h0 : ‖v‖ - L (derivWithin γ (Set.Icc 0 1) t) = 0 := hφ_zero t ht; linarith
      have hnorm_t : ‖derivWithin γ (Set.Icc 0 1) t‖ = ‖v‖ := by
        rw [hγ.2 t ⟨ht.1.le, ht.2.le⟩, hdist, dist_eq_norm_sub']
      have hinner_v : ⟪v, derivWithin γ (Set.Icc 0 1) t⟫_ℝ = ‖v‖ ^ 2 := by
        have hv_eq : v = ‖v‖ • e := by
          dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        conv_lhs => rw [hv_eq, real_inner_smul_left]
        change ‖v‖ * L (derivWithin γ (Set.Icc 0 1) t) = ‖v‖ ^ 2; rw [hLt, sq]
      have hsq_diff : ‖derivWithin γ (Set.Icc 0 1) t - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm_t, real_inner_comm, hinner_v]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_diff))
  have hdiff_cont : ContinuousOn (fun t ↦ γ t - affineSegment x y t) (Set.Icc 0 1) := by
    rw [affineSegment_def]
    exact hcd.continuousOn.sub
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
  have hdiff_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ γ t - affineSegment x y t) 0 t := fun t ht ↦ by
    have hs := (hhasDeriv t ht).sub (hderiv_seg t ht); rwa [hderiv_eq t ht, sub_self] at hs
  intro t ht
  have heq := eq_of_continuousOn_Icc_hasDerivAt_zero hdiff_cont hdiff_deriv t ht
  simp only [hγ0, affineSegment_apply (t := 0), sub_zero, one_smul, zero_smul, add_zero,
    sub_self] at heq
  exact sub_eq_zero.mp heq

/-- On convex `Ω` in a real inner product space, `IsConstantSpeedShortestDomainPath Ω x y γ`
characterizes paths agreeing with `affineSegment x y` on `[0, 1]` and remaining `C^1` in
`closure Ω` with `γ 0 = x`, `γ 1 = y`. -/
theorem isConstantSpeedShortestDomainPath_iff_eqOn_affineSegment_of_convex {Ω : Set E}
    (hΩ : Convex ℝ Ω) {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) {γ : ℝ → E} :
    IsConstantSpeedShortestDomainPath Ω x y γ ↔
      IsAdmissibleDomainPath Ω x y γ ∧ EqOn γ (affineSegment x y) (Set.Icc 0 1) := by
  refine ⟨fun h ↦
    ⟨h.1, eqOn_affineSegment_of_isConstantSpeedShortestDomainPath_of_convex hΩ hx hy h⟩,
    fun ⟨hadm, heq⟩ ↦ ⟨hadm, fun t ht ↦ ?_⟩⟩
  have hderiv := derivWithin_congr heq (heq ht)
  rw [hderiv, derivWithin_affineSegment_of_mem_Icc x y ht,
    domainGeodesicDist_eq_dist_of_convex hΩ hx hy, dist_eq_norm_sub']
end PathUniqueness
end CellProjectionAndShortestPaths

/-! ### Section 5.5 Algorithm 5.1: Relational Discrete Geodesic Lloyd Update -/
section DiscreteGeodesicLloyd
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Single step of Algorithm 5.1 (`DiscreteLloyd`) on an arbitrary possibly non-convex domain `Ω`:
`c i` is the metric cell projection onto `geodesicVoronoiCell Ω s i` of its Euclidean centroid,
`γ i` is a constant-speed shortest admissible geodesic path from `s i` to `c i`, and
`s' i = γ i α`. -/
def IsDiscreteLloydStep (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ)
    {N : ℕ} (s s' : Fin N → E) : Prop :=
  ∃ (c : Fin N → E) (γ : Fin N → ℝ → E), ∀ i : Fin N,
    let V_i := geodesicVoronoiCell Ω s i
    IsMetricCellProjection V_i (euclideanCentroid V_i μ ρ) (c i) ∧
      IsConstantSpeedShortestDomainPath Ω (s i) (c i) (γ i) ∧ s' i = γ i α
@[simp, grind =] lemma isDiscreteLloydStep_iff (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ)
    {N : ℕ} (s s' : Fin N → E) : IsDiscreteLloydStep Ω μ ρ α s s' ↔
      ∃ (c : Fin N → E) (γ : Fin N → ℝ → E), ∀ i : Fin N,
        IsMetricCellProjection (geodesicVoronoiCell Ω s i)
          (euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ) (c i) ∧
        IsConstantSpeedShortestDomainPath Ω (s i) (c i) (γ i) ∧ s' i = γ i α := Iff.rfl

/-- `m`-iteration relation for Algorithm 5.1 (`DiscreteLloyd`) from `s` to `s'`. -/
def IsDiscreteLloydIter (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ) {N : ℕ} :
    ℕ → (Fin N → E) → (Fin N → E) → Prop
  | 0, s, s' => s' = s
  | m + 1, s, s' => ∃ s_mid : Fin N → E,
      IsDiscreteLloydStep Ω μ ρ α s s_mid ∧ IsDiscreteLloydIter Ω μ ρ α m s_mid s'
@[simp, grind =] lemma isDiscreteLloydIter_zero (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ)
    {N : ℕ} (s s' : Fin N → E) : IsDiscreteLloydIter Ω μ ρ α 0 s s' ↔ s' = s := Iff.rfl
lemma isDiscreteLloydIter_succ (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ)
    {N : ℕ} (m : ℕ) (s s' : Fin N → E) : IsDiscreteLloydIter Ω μ ρ α (m + 1) s s' ↔
      ∃ s_mid : Fin N → E,
        IsDiscreteLloydStep Ω μ ρ α s s_mid ∧ IsDiscreteLloydIter Ω μ ρ α m s_mid s' := Iff.rfl
@[simp] lemma isDiscreteLloydIter_one (Ω : Set E) (μ : Measure E) (ρ : E → ℝ) (α : ℝ)
    {N : ℕ} (s s' : Fin N → E) :
    IsDiscreteLloydIter Ω μ ρ α 1 s s' ↔ IsDiscreteLloydStep Ω μ ρ α s s' := by
  constructor
  · rintro ⟨s_mid, hstep, rfl⟩; exact hstep
  · intro hstep; exact ⟨s', hstep, rfl⟩

/-- On convex open/closed bounded `Ω` with nonnegative integrable `ρ`, `α ∈ [0, 1]`, `s i ∈ Ω`,
and positive geodesic cell masses, `IsDiscreteLloydStep Ω μ ρ α s s'` holds iff
`s' i = (1 - α) • s i + α • euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ` for all `i`. -/
theorem isDiscreteLloydStep_iff_of_convex [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {Ω : Set E} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure E} {ρ : E → ℝ} (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {s s' : Fin N → E}
    (hs : ∀ i : Fin N, s i ∈ Ω)
    (hM : ∀ i : Fin N, 0 < ∫ q in geodesicVoronoiCell Ω s i, ρ q ∂μ) :
    IsDiscreteLloydStep Ω μ ρ α s s' ↔ ∀ i : Fin N, s' i =
      (1 - α) • s i + α • euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ := by
  have hs_cl : ∀ j : Fin N, s j ∈ closure Ω := fun j ↦ subset_closure (hs j)
  constructor
  · rintro ⟨c, γ, hstep⟩ i; obtain ⟨hproj, hpath, heq⟩ := hstep i
    have hci : c i = euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ :=
      (isMetricCellProjection_geodesicVoronoiCell_iff_of_convex hconv htop hbdd hρ₀ hρ hs_cl i
        (hM i) (c i)).mp hproj
    have hc_cl := subset_closure (geodesicVoronoiCell_subset_domain Ω s i hproj.1)
    have hγ_eq := eqOn_affineSegment_of_isConstantSpeedShortestDomainPath_of_convex hconv
      (hs_cl i) hc_cl hpath
    rw [heq, hγ_eq hα, affineSegment_apply, hci]
  · intro hs'
    refine ⟨fun i ↦ euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ,
      fun i ↦ affineSegment (s i) (euclideanCentroid (geodesicVoronoiCell Ω s i) μ ρ), fun i ↦ ?_⟩
    have hc_mem := euclideanCentroid_mem_geodesicVoronoiCell_of_convex
      hconv htop hbdd hρ₀ hρ hs_cl i (hM i)
    refine ⟨(isMetricCellProjection_self_of_mem hc_mem).mpr rfl,
      isConstantSpeedShortestDomainPath_affineSegment_of_convex hconv (hs_cl i)
        (subset_closure (geodesicVoronoiCell_subset_domain Ω s i hc_mem)), ?_⟩
    rw [hs' i]; simp only [affineSegment_apply]
end DiscreteGeodesicLloyd

end Papers.arxiv_2509_10363
end
