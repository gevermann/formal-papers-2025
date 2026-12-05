module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Weak Limits of Sequences of Measures with $L^p$-Densities

This module formalizes the positive Radon measure convention and the $L^p$-density weak-limit
theory from Section 2.1 and Section 3 of Hille, Lyons, and Muntean (`arXiv:2501.18026v1`), proved
under standard Lean axioms.

## Main definitions and results

* `Papers.«arxiv-2501.18026».IsPositiveRadonMeasure`: positive Borel measure that is finite on
  compact sets, outer regular on Borel sets, and inner regular with respect to compact subsets on
  open sets, together with `isPositiveRadonMeasure_of_sigmaFinite_polish`.
* `Papers.«arxiv-2501.18026».MemLpNonneg`, `Papers.«arxiv-2501.18026».MemLpNonnegBall`, and
  `Papers.«arxiv-2501.18026».densityFiniteMeasure`: the cone $L^p_+(\nu) = L^1(\nu) \cap L^p(\nu)$
  of $\nu$-a.e. nonnegative densities, its norm balls $L^p_{+,M}(\nu)$, and the finite measure
  $f\,d\nu \in \mathcal{M}^+(S)$.
* `Papers.«arxiv-2501.18026».IsFinitePosMeasurablePartition`,
  `Papers.«arxiv-2501.18026».memLp_iff_exists_partition_sum_le`, and
  `Papers.«arxiv-2501.18026».isLeast_partition_sum_eLpNorm_rpow`: characterization of $L^p(S,\nu)$
  for $1 < p < \infty$ on finite measure spaces via finite positive-measure partitions (Lemma 3.1).
* `Papers.«arxiv-2501.18026».boundedWeakLimits_exists_sigmaCompact` and
  `Papers.«arxiv-2501.18026».boundedWeakLimits_lp_density`: concentration on a $\sigma$-compact set
  $S_*$ with $\sigma$-finite restricted reference measure $\nu_*$, absolute continuity of the weak
  limit $\mu_*$, and $L^p$-regularity of its Radon-Nikodym density for $1 < p \le \infty$
  (Theorem 3.1).
-/

public section

namespace Papers.arxiv_2501_18026

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Positive Radon measures and nonnegative $L^p$ densities -/

/-- A Borel measure `ν` on a topological space `S` is a positive Radon measure if it is finite on
compact sets, outer regular on Borel sets, and inner regular with respect to compact subsets on
open sets. -/
@[expose] def IsPositiveRadonMeasure {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (ν : Measure S) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧ ν.OuterRegular ∧ ν.InnerRegularWRT IsCompact IsOpen

theorem isPositiveRadonMeasure_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S] :
    IsPositiveRadonMeasure (S := S) =
      fun ν ↦ IsFiniteMeasureOnCompacts ν ∧ ν.OuterRegular ∧ ν.InnerRegularWRT IsCompact IsOpen :=
  rfl

@[simp, grind =]
theorem isPositiveRadonMeasure_iff {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {ν : Measure S} :
    IsPositiveRadonMeasure ν ↔
      IsFiniteMeasureOnCompacts ν ∧ ν.OuterRegular ∧ ν.InnerRegularWRT IsCompact IsOpen :=
  Iff.rfl

/-- Equivalence between `IsPositiveRadonMeasure` and `MeasureTheory.Measure.Regular`. -/
theorem isPositiveRadonMeasure_iff_regular {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {ν : Measure S} :
    IsPositiveRadonMeasure ν ↔ ν.Regular :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ @Measure.Regular.mk _ _ _ _ h1 h2 h3,
   fun h ↦ ⟨h.toIsFiniteMeasureOnCompacts, h.toOuterRegular, h.innerRegular⟩⟩

theorem IsPositiveRadonMeasure.isFiniteMeasureOnCompacts {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {ν : Measure S} (hν : IsPositiveRadonMeasure ν) :
    IsFiniteMeasureOnCompacts ν :=
  hν.1

theorem IsPositiveRadonMeasure.outerRegular {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {ν : Measure S} (hν : IsPositiveRadonMeasure ν) :
    ν.OuterRegular :=
  hν.2.1

theorem IsPositiveRadonMeasure.innerRegularWRT_isCompact_isOpen {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {ν : Measure S} (hν : IsPositiveRadonMeasure ν) :
    ν.InnerRegularWRT IsCompact IsOpen :=
  hν.2.2

theorem IsPositiveRadonMeasure.regular {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {ν : Measure S} (hν : IsPositiveRadonMeasure ν) :
    ν.Regular :=
  isPositiveRadonMeasure_iff_regular.mp hν

/-- If `K n` is a sequence of compact sets in a pseudometrizable space shrinking into shrinking
metric balls around `x`, then `insert x (⋃ n, K n)` is compact. -/
private lemma isCompact_insert_iUnion_of_subset_ball {S : Type*} [PseudoMetricSpace S]
    (x : S) {K : ℕ → Set S} (hK : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ Metric.ball x (1 / ((n : ℝ) + 1))) :
    IsCompact (insert x (⋃ n, K n)) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hcov
  have hx_mem : x ∈ ⋃ i, U i := hcov (mem_insert x _)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx_mem
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hUopen i₀) x hi₀
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
  have hfin_comp : IsCompact (⋃ n ∈ Finset.range N, K n) :=
    Finset.isCompact_biUnion _ (fun n _ ↦ hK n)
  have hfin_cov : (⋃ n ∈ Finset.range N, K n) ⊆ ⋃ i, U i :=
    (iUnion₂_subset fun n _ ↦ subset_iUnion K n).trans
      ((subset_insert x _).trans hcov)
  obtain ⟨t, ht⟩ := isCompact_iff_finite_subcover.mp hfin_comp U hUopen hfin_cov
  classical
  refine ⟨insert i₀ t, ?_⟩
  rintro y (rfl | hy)
  · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    by_cases hnN : n < N
    · have hy_fin : y ∈ ⋃ m ∈ Finset.range N, K m :=
        mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hnN, hn⟩
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy_fin)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hyi⟩
    · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        have hNle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_of_not_gt hnN) 1
        exact one_div_le_one_div_of_le (by positivity) hNle
      have hy_ball : y ∈ Metric.ball x ε :=
        Metric.ball_subset_ball (hle.trans hN.le) (hsub n hn)
      exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hball hy_ball⟩

/-- Every $\sigma$-finite Borel measure on a Polish space that is finite on compact sets is
locally finite and a positive Radon measure. -/
theorem isPositiveRadonMeasure_of_sigmaFinite_polish {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S)
    [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] :
    IsPositiveRadonMeasure ν := by
  let _ : MetricSpace S := TopologicalSpace.completelyMetrizableMetric S
  have hInner : ν.InnerRegular := inferInstance
  have hLoc : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x ↦ ?_⟩
    by_contra hinf
    simp only [Measure.FiniteAtFilter, not_exists, not_and, not_lt, top_le_iff] at hinf
    have hball_inf : ∀ n : ℕ, (n : ℝ≥0∞) < ν (Metric.ball x (1 / ((n : ℝ) + 1))) := by
      intro n
      have htop : ν (Metric.ball x (1 / ((n : ℝ) + 1))) = ∞ :=
        hinf (Metric.ball x (1 / ((n : ℝ) + 1)))
          (Metric.ball_mem_nhds x (by positivity))
      rw [htop]
      exact ENNReal.natCast_lt_top n
    have hex : ∀ n : ℕ, ∃ K, K ⊆ Metric.ball x (1 / ((n : ℝ) + 1)) ∧
        IsCompact K ∧ (n : ℝ≥0∞) < ν K :=
      fun n ↦ Metric.isOpen_ball.measurableSet.exists_lt_isCompact (hball_inf n)
    choose K hK_sub hK_comp hK_gt using hex
    have hK_union_comp : IsCompact (insert x (⋃ n, K n)) :=
      isCompact_insert_iUnion_of_subset_ball x hK_comp hK_sub
    have hfin : ν (insert x (⋃ n, K n)) < ∞ := hK_union_comp.measure_lt_top
    let M : ℕ := Nat.floor (ν (insert x (⋃ n, K n))).toReal + 1
    have hlt : (M : ℝ≥0∞) < ν (insert x (⋃ n, K n)) :=
      (hK_gt M).trans_le (measure_mono ((subset_iUnion K M).trans (subset_insert x _)))
    have hle : (ν (insert x (⋃ n, K n))).toReal < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one (ν (insert x (⋃ n, K n))).toReal
    have hlt_real : (M : ℝ) < (ν (insert x (⋃ n, K n))).toReal := by
      have hpos_r : 0 < (ν (insert x (⋃ n, K n))).toReal :=
        ENNReal.toReal_pos (pos_of_gt hlt).ne' hfin.ne
      have hlt' : ENNReal.ofReal (M : ℝ) < ENNReal.ofReal (ν (insert x (⋃ n, K n))).toReal := by
        simpa [ENNReal.ofReal_toReal hfin.ne] using hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mp hlt'
    linarith
  have hWeak : ν.WeaklyRegular := inferInstance
  exact ⟨inferInstance, hWeak.toOuterRegular,
    fun U hU r hr ↦ hInner.innerRegular hU.measurableSet r hr⟩

/-- Every finite Borel measure on a Polish space is a positive Radon measure. -/
theorem isPositiveRadonMeasure_of_isFiniteMeasure_polish {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsFiniteMeasure ν] :
    IsPositiveRadonMeasure ν :=
  isPositiveRadonMeasure_of_sigmaFinite_polish ν

/-- Lebesgue volume on finite-dimensional Euclidean space is a positive Radon measure. -/
theorem isPositiveRadonMeasure_volume_euclideanSpace (d : ℕ) :
    IsPositiveRadonMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  isPositiveRadonMeasure_of_sigmaFinite_polish volume

/-- Nonnegative integrable $L^p$-densities $L^p_+(\nu) := \{f \in L^1(\nu) \cap L^p(\nu) :
f \ge 0 \text{ $\nu$-a.e.}\}$. -/
@[expose] def MemLpNonneg {S : Type*} [MeasurableSpace S] (ν : Measure S) (p : ℝ≥0∞)
    (f : S → ℝ) : Prop :=
  Integrable f ν ∧ MemLp f p ν ∧ (0 ≤ᵐ[ν] f)

theorem memLpNonneg_def {S : Type*} [MeasurableSpace S] :
    MemLpNonneg (S := S) = fun ν p f ↦ Integrable f ν ∧ MemLp f p ν ∧ (0 ≤ᵐ[ν] f) :=
  rfl

@[simp, grind =]
theorem memLpNonneg_iff {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ≥0∞}
    {f : S → ℝ} :
    MemLpNonneg ν p f ↔ Integrable f ν ∧ MemLp f p ν ∧ (0 ≤ᵐ[ν] f) :=
  Iff.rfl

theorem MemLpNonneg.integrable {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ≥0∞}
    {f : S → ℝ} (hf : MemLpNonneg ν p f) : Integrable f ν :=
  hf.1

theorem MemLpNonneg.memLp {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ≥0∞}
    {f : S → ℝ} (hf : MemLpNonneg ν p f) : MemLp f p ν :=
  hf.2.1

theorem MemLpNonneg.ae_nonneg {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ≥0∞}
    {f : S → ℝ} (hf : MemLpNonneg ν p f) : 0 ≤ᵐ[ν] f :=
  hf.2.2

/-- Norm ball $L^p_{+,M}(\nu) := \{f \in L^p_+(\nu) : \|f\|_{L^p(\nu)} \le M\}$ of nonnegative
integrable $L^p$-densities. -/
@[expose] def MemLpNonnegBall {S : Type*} [MeasurableSpace S] (ν : Measure S) (p : ℝ≥0∞) (M : ℝ)
    (f : S → ℝ) : Prop :=
  MemLpNonneg ν p f ∧ (eLpNorm f p ν).toReal ≤ M

theorem memLpNonnegBall_def {S : Type*} [MeasurableSpace S] :
    MemLpNonnegBall (S := S) =
      fun ν p M f ↦ MemLpNonneg ν p f ∧ (eLpNorm f p ν).toReal ≤ M :=
  rfl

@[simp, grind =]
theorem memLpNonnegBall_iff {S : Type*} [MeasurableSpace S] {ν : Measure S} {p : ℝ≥0∞}
    {M : ℝ} {f : S → ℝ} :
    MemLpNonnegBall ν p M f ↔ MemLpNonneg ν p f ∧ (eLpNorm f p ν).toReal ≤ M :=
  Iff.rfl

theorem memLpNonnegBall_iff_eLpNorm_le {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {p : ℝ≥0∞} {M : ℝ} {f : S → ℝ} :
    MemLpNonnegBall ν p M f ↔
      MemLpNonneg ν p f ∧ 0 ≤ M ∧ eLpNorm f p ν ≤ ENNReal.ofReal M := by
  rw [memLpNonnegBall_iff]
  refine ⟨fun ⟨hf, hle⟩ ↦ ⟨hf, ENNReal.toReal_nonneg.trans hle, ?_⟩,
    fun ⟨hf, hM0, hle⟩ ↦ ⟨hf, ?_⟩⟩
  · rw [← ENNReal.ofReal_toReal hf.memLp.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hle
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM0)

theorem isFiniteMeasure_withDensity_ofReal_of_integrable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {f : S → ℝ} (hf : Integrable f ν) :
    IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono fun x ↦ ?_).trans_lt hf.hasFiniteIntegral
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))

/-- The positive finite measure $f\,d\nu \in \mathcal{M}^+(S)$ associated with an integrable
$\nu$-a.e. nonnegative density `f`. -/
@[expose] noncomputable def densityFiniteMeasure {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : S → ℝ) (hf : Integrable f ν) (_hf0 : 0 ≤ᵐ[ν] f) : FiniteMeasure S :=
  ⟨ν.withDensity (fun x ↦ ENNReal.ofReal (f x)),
    isFiniteMeasure_withDensity_ofReal_of_integrable ν hf⟩

theorem densityFiniteMeasure_def {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : S → ℝ) (hf : Integrable f ν) (hf0 : 0 ≤ᵐ[ν] f) :
    densityFiniteMeasure ν f hf hf0 =
      ⟨ν.withDensity (fun x ↦ ENNReal.ofReal (f x)),
        isFiniteMeasure_withDensity_ofReal_of_integrable ν hf⟩ :=
  rfl

@[simp, grind =]
theorem densityFiniteMeasure_toMeasure {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : S → ℝ) (hf : Integrable f ν) (hf0 : 0 ≤ᵐ[ν] f) :
    ((densityFiniteMeasure ν f hf hf0 : FiniteMeasure S) : Measure S) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  rfl

theorem densityFiniteMeasure_toMeasure_apply {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : S → ℝ) (hf : Integrable f ν) (hf0 : 0 ≤ᵐ[ν] f) {A : Set S} (hA : MeasurableSet A) :
    ((densityFiniteMeasure ν f hf hf0 : FiniteMeasure S) : Measure S) A =
      ∫⁻ x in A, ENNReal.ofReal (f x) ∂ν :=
  withDensity_apply _ hA

theorem densityFiniteMeasure_measureReal_apply {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (f : S → ℝ) (hf : Integrable f ν) (hf0 : 0 ≤ᵐ[ν] f) {A : Set S} (hA : MeasurableSet A) :
    ((densityFiniteMeasure ν f hf hf0 : FiniteMeasure S) : Measure S).real A =
      ∫ x in A, f x ∂ν := by
  have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) (ν.restrict A) :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
  have hlt : ∀ᵐ x ∂ν, x ∈ A → ENNReal.ofReal (f x) < ∞ :=
    Filter.Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top
  rw [densityFiniteMeasure_toMeasure,
    withDensity_real_apply_eq_integral hae hlt hA.nullMeasurableSet]
  refine setIntegral_congr_ae hA ?_
  filter_upwards [hf0] with x hx _
  exact ENNReal.toReal_ofReal hx

theorem integral_densityFiniteMeasure {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure S) (f : S → ℝ)
    (hf : Integrable f ν) (hf0 : 0 ≤ᵐ[ν] f) (g : S → E) :
    ∫ x, g x ∂(densityFiniteMeasure ν f hf hf0 : Measure S) = ∫ x, f x • g x ∂ν := by
  have heq : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ((Real.toNNReal (f x)) : ℝ≥0∞) :=
    rfl
  rw [densityFiniteMeasure_toMeasure, heq,
    integral_withDensity_eq_integral_smul₀ hf.aestronglyMeasurable.aemeasurable.real_toNNReal g]
  refine integral_congr_ae ?_
  filter_upwards [hf0] with x hx
  rw [NNReal.smul_def, Real.coe_toNNReal (f x) hx]

/-! ### Partition characterization of $L^p(S, \nu)$ -/

/-- A finite indexed family `A : Fin m → Set S` is a measurable partition of `S` into sets of
strictly positive `ν`-measure. -/
@[expose] def IsFinitePosMeasurablePartition {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {m : ℕ} (A : Fin m → Set S) : Prop :=
  (∀ j k, j ≠ k → Disjoint (A j) (A k)) ∧
    (∀ k, MeasurableSet (A k)) ∧
    (⋃ k, A k) = Set.univ ∧
    (∀ k, 0 < ν (A k))

theorem isFinitePosMeasurablePartition_def {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (m : ℕ) :
    IsFinitePosMeasurablePartition ν (m := m) =
      fun A ↦ (∀ j k, j ≠ k → Disjoint (A j) (A k)) ∧
        (∀ k, MeasurableSet (A k)) ∧ (⋃ k, A k) = Set.univ ∧ (∀ k, 0 < ν (A k)) :=
  rfl

@[simp, grind =]
theorem isFinitePosMeasurablePartition_iff {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {m : ℕ} {A : Fin m → Set S} :
    IsFinitePosMeasurablePartition ν A ↔
      (∀ j k, j ≠ k → Disjoint (A j) (A k)) ∧
        (∀ k, MeasurableSet (A k)) ∧ (⋃ k, A k) = Set.univ ∧ (∀ k, 0 < ν (A k)) :=
  Iff.rfl

/-- Single-cell Hölder bound: on a finite-measure measurable set `B` with `0 < ν B`,
`(ν.real B) ^ (1 - p) * |∫ x in B, f x ∂ν| ^ p ≤ (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal`. -/
private lemma single_cell_holder_rpow_le {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {p : ℝ} (hp : 1 < p) {f : S → ℝ} (hm : MemLp f (ENNReal.ofReal p) ν)
    {B : Set S} (hB_pos : 0 < ν B) (hB_fin : ν B ≠ ∞) :
    (ν.real B) ^ (1 - p) * |∫ x in B, f x ∂ν| ^ p ≤ (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hB_real_pos : 0 < ν.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hae : AEStronglyMeasurable f (ν.restrict B) := hm.aestronglyMeasurable.restrict
  have hint_le : ENNReal.ofReal |∫ x in B, f x ∂ν| ≤ eLpNorm f 1 (ν.restrict B) := by
    calc ENNReal.ofReal |∫ x in B, f x ∂ν|
      _ = ‖∫ x in B, f x ∂ν‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
      _ ≤ ∫⁻ x in B, ‖f x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm f
      _ = eLpNorm f 1 (ν.restrict B) := (eLpNorm_one_eq_lintegral_eNorm hae).symm
  have hcomp : eLpNorm f 1 (ν.restrict B) ≤
      eLpNorm f (ENNReal.ofReal p) (ν.restrict B) *
        (ν B) ^ (1 - 1 / p) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := ν.restrict B) (f := f) h1p zero_lt_one
    simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le] using h
  have hrpow : (ENNReal.ofReal |∫ x in B, f x ∂ν|) ^ p ≤
      (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν) * (ν B) ^ (p - 1) := by
    calc (ENNReal.ofReal |∫ x in B, f x ∂ν|) ^ p
      _ ≤ (eLpNorm f (ENNReal.ofReal p) (ν.restrict B) * (ν B) ^ (1 - 1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (hint_le.trans hcomp) hp0.le
      _ = (eLpNorm f (ENNReal.ofReal p) (ν.restrict B)) ^ p * ((ν B) ^ (1 - 1 / p)) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν) * (ν B) ^ (p - 1) := by
        congr 1
        · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hae,
            ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one]
        · rw [← ENNReal.rpow_mul]
          congr 1
          field_simp [hp0.ne']
  have hfin_int : (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν) ≠ ∞ := by
    have htot : (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) < ∞ := by
      have hlt := hm.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hlt
    rw [← setLIntegral_univ] at htot
    exact ((lintegral_mono_set (subset_univ B)).trans_lt htot).ne
  have hfin_B_rpow : (ν B) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le) hB_fin
  have htoReal : |∫ x in B, f x ∂ν| ^ p ≤
      (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal * (ν.real B) ^ (p - 1) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_int hfin_B_rpow) hrpow
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h1
  calc (ν.real B) ^ (1 - p) * |∫ x in B, f x ∂ν| ^ p
    _ ≤ (ν.real B) ^ (1 - p) * ((∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal * (ν.real B) ^ (p - 1)) := by
      gcongr
    _ = (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal * ((ν.real B) ^ (1 - p) * (ν.real B) ^ (p - 1)) := by
      ring
    _ = (∫⁻ x in B, ‖f x‖ₑ ^ p ∂ν).toReal := by
      rw [← Real.rpow_add hB_real_pos, show (1 - p) + (p - 1) = 0 by ring,
        Real.rpow_zero, mul_one]

/-- Forward bound in the partition characterization of $L^p(S, \nu)$: for any finite
positive-measure measurable partition `A` of `S`, the weighted partition sum is at most
`‖f‖_{L^p(ν)} ^ p`. -/
theorem partition_sum_le_eLpNorm_rpow {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p) {f : S → ℝ}
    (hm : MemLp f (ENNReal.ofReal p) ν) {m : ℕ} {A : Fin m → Set S}
    (hA : IsFinitePosMeasurablePartition ν A) :
    ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p ≤
      (eLpNorm f (ENNReal.ofReal p) ν).toReal ^ p := by
  obtain ⟨hdisj, hmeas, hcov, hpos⟩ := hA
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htot_lt : (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) < ∞ := by
    have hlt := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hlt
  have hfin_k : ∀ k : Fin m, (∫⁻ x in A k, ‖f x‖ₑ ^ p ∂ν) ≠ ∞ := fun k ↦ by
    have htot' : ∫⁻ x in univ, ‖f x‖ₑ ^ p ∂ν < ∞ := by simpa using htot_lt
    exact ((lintegral_mono_set (subset_univ (A k))).trans_lt htot').ne
  calc ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p
    _ ≤ ∑ k : Fin m, (∫⁻ x in A k, ‖f x‖ₑ ^ p ∂ν).toReal :=
      Finset.sum_le_sum fun k _ ↦
        single_cell_holder_rpow_le ν hp hm (hpos k) (measure_ne_top ν (A k))
    _ = (∑ k : Fin m, ∫⁻ x in A k, ‖f x‖ₑ ^ p ∂ν).toReal :=
      (ENNReal.toReal_sum fun k _ ↦ hfin_k k).symm
    _ = (∫⁻ x in ⋃ k : Fin m, A k, ‖f x‖ₑ ^ p ∂ν).toReal := by
      congr 1
      rw [← Finset.tsum_subtype' Finset.univ (fun k ↦ ∫⁻ x in A k, ‖f x‖ₑ ^ p ∂ν)]
      simpa using (lintegral_iUnion hmeas hdisj (fun x ↦ ‖f x‖ₑ ^ p)).symm
    _ = (∫⁻ x, ‖f x‖ₑ ^ p ∂ν).toReal := by rw [hcov, Measure.restrict_univ]
    _ = (eLpNorm f (ENNReal.ofReal p) ν).toReal ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- Extending a pairwise-disjoint positive-measure family to a full partition shows that the same
upper bound `C` applies to any finite pairwise-disjoint measurable family of positive-measure
subsets (not necessarily covering `Set.univ`). -/
private lemma disjoint_sum_le_of_partition_sum_le {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {p C : ℝ} (hC0 : 0 ≤ C) {g : S → ℝ}
    (hpart : ∀ (m : ℕ) (A : Fin m → Set S), IsFinitePosMeasurablePartition ν A →
      ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, g x ∂ν| ^ p ≤ C)
    {r : ℕ} (D : Fin r → Set S)
    (hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hD_meas : ∀ i, MeasurableSet (D i))
    (hD_pos : ∀ i, 0 < ν (D i)) :
    ∑ i : Fin r, (ν.real (D i)) ^ (1 - p) * |∫ x in D i, g x ∂ν| ^ p ≤ C := by
  rcases r with _ | r
  · simpa using hC0
  let R : Set S := (⋃ i : Fin (r + 1), D i)ᶜ
  have hR_meas : MeasurableSet R := (MeasurableSet.iUnion hD_meas).compl
  have hDR_disj : ∀ i : Fin (r + 1), Disjoint (D i) R :=
    fun i ↦ disjoint_compl_right.mono_left (subset_iUnion D i)
  by_cases hR0 : ν R = 0
  · let A : Fin (r + 1) → Set S := fun i ↦ if i = 0 then D 0 ∪ R else D i
    have hA : IsFinitePosMeasurablePartition ν A := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [A]
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
        · exact (hij (hi.trans hj.symm)).elim
        · subst hi
          exact (hD_disj 0 j hij).union_left (hDR_disj j).symm
        · subst hj
          exact (hD_disj i 0 hij).union_right (hDR_disj i)
        · exact hD_disj i j hij
      · intro i
        dsimp only [A]
        split_ifs
        · exact (hD_meas 0).union hR_meas
        · exact hD_meas i
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ ⋃ i : Fin (r + 1), D i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          refine ⟨i, ?_⟩
          dsimp only [A]
          split_ifs with hi0
          · subst hi0; exact Or.inl hi
          · exact hi
        · exact ⟨0, by dsimp only [A]; simp only [ite_true]; exact Or.inr hx⟩
      · intro i
        dsimp only [A]
        split_ifs
        · exact (hD_pos 0).trans_le (measure_mono subset_union_left)
        · exact hD_pos i
    have hsum_eq :
        ∑ i : Fin (r + 1), (ν.real (D i)) ^ (1 - p) * |∫ x in D i, g x ∂ν| ^ p =
          ∑ i : Fin (r + 1), (ν.real (A i)) ^ (1 - p) * |∫ x in A i, g x ∂ν| ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [A]
      split_ifs with hi
      · subst hi
        have hmeas_eq : ν (D 0 ∪ R) = ν (D 0) := by
          rw [measure_union (hDR_disj 0) hR_meas, hR0, add_zero]
        have hreal_eq : ν.real (D 0 ∪ R) = ν.real (D 0) := by simp [Measure.real, hmeas_eq]
        have hrestr_eq : ν.restrict (D 0 ∪ R) = ν.restrict (D 0) := by
          rw [Measure.restrict_union (hDR_disj 0) hR_meas, Measure.restrict_eq_zero.mpr hR0,
            add_zero]
        rw [hreal_eq, hrestr_eq]
      · rfl
    rw [hsum_eq]
    exact hpart (r + 1) A hA
  · have hR_pos : 0 < ν R := pos_iff_ne_zero.mpr hR0
    let A : Fin (r + 2) → Set S := Fin.snoc D R
    have hA : IsFinitePosMeasurablePartition ν A := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          intro hij
        · exact (hij rfl).elim
        · simpa [A, Fin.snoc_last, Fin.snoc_castSucc] using (hDR_disj j').symm
        · simpa [A, Fin.snoc_last, Fin.snoc_castSucc] using hDR_disj i'
        · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
          simpa [A, Fin.snoc_castSucc] using hD_disj i' j' hij'
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [A] using hR_meas
        · simpa [A] using hD_meas i'
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ ⋃ i : Fin (r + 1), D i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ⟨Fin.castSucc i, by simpa [A] using hi⟩
        · exact ⟨Fin.last (r + 1), by simpa [A, R] using hx⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [A] using hR_pos
        · simpa [A] using hD_pos i'
    have hnonneg : 0 ≤ (ν.real R) ^ (1 - p) * |∫ x in R, g x ∂ν| ^ p :=
      mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hle_A := hpart (r + 2) A hA
    rw [Fin.sum_univ_castSucc] at hle_A
    simp only [A, Fin.snoc_castSucc, Fin.snoc_last] at hle_A
    linarith

/-- Converse bound in the partition characterization of $L^p(S, \nu)$: if `f` is integrable and
every positive-measure partition sum is at most `C ≥ 0`, then `MemLp f (ENNReal.ofReal p) ν` and
`‖f‖_{L^p(ν)} ^ p ≤ C`. -/
theorem eLpNorm_rpow_le_of_partition_sum_le {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsFiniteMeasure ν] {p C : ℝ} (hp : 1 < p) (hC0 : 0 ≤ C) {f : S → ℝ}
    (hf : Integrable f ν)
    (hpart : ∀ (m : ℕ) (A : Fin m → Set S), IsFinitePosMeasurablePartition ν A →
      ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p ≤ C) :
    MemLp f (ENNReal.ofReal p) ν ∧ (eLpNorm f (ENNReal.ofReal p) ν).toReal ^ p ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let g : S → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hfg : f =ᵐ[ν] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ν := hf.congr hfg
  have hpart_g : ∀ (m : ℕ) (A : Fin m → Set S), IsFinitePosMeasurablePartition ν A →
      ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, g x ∂ν| ^ p ≤ C := by
    intro m A hA
    have heq : ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, g x ∂ν| ^ p =
        ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [setIntegral_congr_ae (hA.2.1 k) (hfg.symm.mono fun _ hx _ ↦ hx)]
    rw [heq]
    exact hpart m A hA
  let gpos : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (g x) 0)
  let gneg : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (-g x) 0)
  have hgpos_meas : Measurable gpos := (hg_meas.max measurable_const).ennreal_ofReal
  have hgneg_meas : Measurable gneg := (hg_meas.neg.max measurable_const).ennreal_ofReal
  let φpos : ℕ → SimpleFunc S ℝ≥0∞ := SimpleFunc.eapprox gpos
  let φneg : ℕ → SimpleFunc S ℝ≥0∞ := SimpleFunc.eapprox gneg
  have hpos_le : ∀ n x, φpos n x ≤ gpos x := fun n x ↦
    (le_iSup (fun k ↦ SimpleFunc.eapprox gpos k x) n).trans_eq
      (SimpleFunc.iSup_eapprox_apply hgpos_meas x)
  have hneg_le : ∀ n x, φneg n x ≤ gneg x := fun n x ↦
    (le_iSup (fun k ↦ SimpleFunc.eapprox gneg k x) n).trans_eq
      (SimpleFunc.iSup_eapprox_apply hgneg_meas x)
  have hstep : ∀ n : ℕ,
      (∫⁻ x, (φpos n x) ^ p ∂ν) + (∫⁻ x, (φneg n x) ^ p ∂ν) ≤ ENNReal.ofReal C := by
    intro n
    classical
    let spos : Finset ℝ≥0∞ :=
      (φpos n).range.filter fun v ↦ v ≠ 0 ∧ 0 < ν (φpos n ⁻¹' {v})
    let sneg : Finset ℝ≥0∞ :=
      (φneg n).range.filter fun w ↦ w ≠ 0 ∧ 0 < ν (φneg n ⁻¹' {w})
    let idxEquiv := Fintype.equivFin (↥spos ⊕ ↥sneg)
    let D : Fin (Fintype.card (↥spos ⊕ ↥sneg)) → Set S := fun i ↦
      match idxEquiv.symm i with
      | Sum.inl v => φpos n ⁻¹' {v.1}
      | Sum.inr w => φneg n ⁻¹' {w.1}
    have hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
      intro i j hij
      have hne : idxEquiv.symm i ≠ idxEquiv.symm j :=
        fun h ↦ hij (idxEquiv.symm.injective h)
      dsimp only [D]
      rcases hi : idxEquiv.symm i with ⟨v, hv⟩ | ⟨w, hw⟩ <;>
        rcases hj : idxEquiv.symm j with ⟨v', hv'⟩ | ⟨w', hw'⟩
      · rw [hi, hj] at hne
        have hvv' : v ≠ v' := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        exact disjoint_left.mpr fun x hxv hxv' ↦ hvv' (hxv.symm.trans hxv')
      · refine disjoint_left.mpr fun x hxv hxw' ↦ ?_
        have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
        have hw0 : w' ≠ 0 := (Finset.mem_filter.mp hw').2.1
        have hxv_eq : φpos n x = v := hxv
        have hxw'_eq : φneg n x = w' := hxw'
        rcases le_or_gt 0 (g x) with hgx | hgx
        · have hle : w' ≤ 0 := by
            calc w' = φneg n x := hxw'_eq.symm
              _ ≤ gneg x := hneg_le n x
              _ = 0 := by simp [gneg, neg_nonpos.mpr hgx]
          exact hw0 (nonpos_iff_eq_zero.mp hle)
        · have hle : v ≤ 0 := by
            calc v = φpos n x := hxv_eq.symm
              _ ≤ gpos x := hpos_le n x
              _ = 0 := by simp [gpos, hgx.le]
          exact hv0 (nonpos_iff_eq_zero.mp hle)
      · refine disjoint_left.mpr fun x hxw hxv' ↦ ?_
        have hw0 : w ≠ 0 := (Finset.mem_filter.mp hw).2.1
        have hv0 : v' ≠ 0 := (Finset.mem_filter.mp hv').2.1
        have hxw_eq : φneg n x = w := hxw
        have hxv'_eq : φpos n x = v' := hxv'
        rcases le_or_gt 0 (g x) with hgx | hgx
        · have hle : w ≤ 0 := by
            calc w = φneg n x := hxw_eq.symm
              _ ≤ gneg x := hneg_le n x
              _ = 0 := by simp [gneg, neg_nonpos.mpr hgx]
          exact hw0 (nonpos_iff_eq_zero.mp hle)
        · have hle : v' ≤ 0 := by
            calc v' = φpos n x := hxv'_eq.symm
              _ ≤ gpos x := hpos_le n x
              _ = 0 := by simp [gpos, hgx.le]
          exact hv0 (nonpos_iff_eq_zero.mp hle)
      · rw [hi, hj] at hne
        have hww' : w ≠ w' := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
        exact disjoint_left.mpr fun x hxw hxw' ↦ hww' (hxw.symm.trans hxw')
    have hD_meas : ∀ i, MeasurableSet (D i) := by
      intro i
      dsimp only [D]
      rcases idxEquiv.symm i with v | w
      · exact (φpos n).measurableSet_fiber v.1
      · exact (φneg n).measurableSet_fiber w.1
    have hD_pos : ∀ i, 0 < ν (D i) := by
      intro i
      dsimp only [D]
      rcases idxEquiv.symm i with ⟨v, hv⟩ | ⟨w, hw⟩
      · exact (Finset.mem_filter.mp hv).2.2
      · exact (Finset.mem_filter.mp hw).2.2
    have hsum_D := disjoint_sum_le_of_partition_sum_le ν hC0 hpart_g D hD_disj hD_meas hD_pos
    have hcell_pos : ∀ v ∈ spos,
        (v.toReal) ^ p * ν.real (φpos n ⁻¹' {v}) ≤
          (ν.real (φpos n ⁻¹' {v})) ^ (1 - p) * |∫ x in φpos n ⁻¹' {v}, g x ∂ν| ^ p := by
      intro v hv
      obtain ⟨hv_mem, hv0, hv_pos⟩ := Finset.mem_filter.mp hv
      have _hv_top : v < ∞ := by
        obtain ⟨x₀, rfl⟩ := (φpos n).mem_range.mp hv_mem
        exact SimpleFunc.eapprox_lt_top gpos n x₀
      let E := φpos n ⁻¹' {v}
      have hE_meas : MeasurableSet E := (φpos n).measurableSet_fiber v
      have hE_real_pos : 0 < ν.real E := ENNReal.toReal_pos hv_pos.ne' (measure_ne_top ν E)
      have hv_le_g : ∀ x ∈ E, v.toReal ≤ g x := by
        intro x hx
        have hxv : φpos n x = v := hx
        have hle : v ≤ ENNReal.ofReal (max (g x) 0) := hxv ▸ hpos_le n x
        have hgx_pos : 0 < g x := by
          by_contra hng
          push Not at hng
          rw [max_eq_right hng, ENNReal.ofReal_zero] at hle
          exact hv0 (nonpos_iff_eq_zero.mp hle)
        rw [max_eq_left hgx_pos.le] at hle
        exact ENNReal.toReal_le_of_le_ofReal hgx_pos.le hle
      have hint_ge : v.toReal * ν.real E ≤ |∫ x in E, g x ∂ν| := by
        calc v.toReal * ν.real E
          _ = ∫ _ in E, v.toReal ∂ν := by simp [mul_comm]
          _ ≤ ∫ x in E, g x ∂ν :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top ν E)) hg_int.integrableOn
              hE_meas hv_le_g
          _ ≤ |∫ x in E, g x ∂ν| := le_abs_self _
      calc (v.toReal) ^ p * ν.real E
        _ = (ν.real E) ^ (1 - p) * (v.toReal * ν.real E) ^ p := by
          rw [Real.mul_rpow ENNReal.toReal_nonneg hE_real_pos.le,
            ← mul_assoc, mul_comm ((ν.real E) ^ (1 - p)) ((v.toReal) ^ p), mul_assoc,
            ← Real.rpow_add hE_real_pos, show (1 - p) + p = 1 by ring, Real.rpow_one]
        _ ≤ (ν.real E) ^ (1 - p) * |∫ x in E, g x ∂ν| ^ p := by
          gcongr
    have hcell_neg : ∀ w ∈ sneg,
        (w.toReal) ^ p * ν.real (φneg n ⁻¹' {w}) ≤
          (ν.real (φneg n ⁻¹' {w})) ^ (1 - p) * |∫ x in φneg n ⁻¹' {w}, g x ∂ν| ^ p := by
      intro w hw
      obtain ⟨hw_mem, hw0, hw_pos⟩ := Finset.mem_filter.mp hw
      have _hw_top : w < ∞ := by
        obtain ⟨x₀, rfl⟩ := (φneg n).mem_range.mp hw_mem
        exact SimpleFunc.eapprox_lt_top gneg n x₀
      let F := φneg n ⁻¹' {w}
      have hF_meas : MeasurableSet F := (φneg n).measurableSet_fiber w
      have hF_real_pos : 0 < ν.real F := ENNReal.toReal_pos hw_pos.ne' (measure_ne_top ν F)
      have hw_le_ng : ∀ x ∈ F, w.toReal ≤ -g x := by
        intro x hx
        have hxw : φneg n x = w := hx
        have hle : w ≤ ENNReal.ofReal (max (-g x) 0) := hxw ▸ hneg_le n x
        have hngx_pos : 0 < -g x := by
          by_contra hng
          push Not at hng
          rw [max_eq_right hng, ENNReal.ofReal_zero] at hle
          exact hw0 (nonpos_iff_eq_zero.mp hle)
        rw [max_eq_left hngx_pos.le] at hle
        exact ENNReal.toReal_le_of_le_ofReal hngx_pos.le hle
      have hint_ge : w.toReal * ν.real F ≤ |∫ x in F, g x ∂ν| := by
        calc w.toReal * ν.real F
          _ = ∫ _ in F, w.toReal ∂ν := by simp [mul_comm]
          _ ≤ ∫ x in F, -g x ∂ν :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top ν F)) hg_int.neg.integrableOn
              hF_meas hw_le_ng
          _ = -∫ x in F, g x ∂ν := integral_neg _
          _ ≤ |∫ x in F, g x ∂ν| := neg_le_abs _
      calc (w.toReal) ^ p * ν.real F
        _ = (ν.real F) ^ (1 - p) * (w.toReal * ν.real F) ^ p := by
          rw [Real.mul_rpow ENNReal.toReal_nonneg hF_real_pos.le,
            ← mul_assoc, mul_comm ((ν.real F) ^ (1 - p)) ((w.toReal) ^ p), mul_assoc,
            ← Real.rpow_add hF_real_pos, show (1 - p) + p = 1 by ring, Real.rpow_one]
        _ ≤ (ν.real F) ^ (1 - p) * |∫ x in F, g x ∂ν| ^ p := by
          gcongr
    have hlint_eq : ∀ φ : SimpleFunc S ℝ≥0∞, (∀ x, φ x < ∞) →
        ∫⁻ x, (φ x) ^ p ∂ν =
          ENNReal.ofReal
            (∑ v ∈ φ.range.filter (fun v ↦ v ≠ 0 ∧ 0 < ν (φ ⁻¹' {v})),
              (v.toReal) ^ p * ν.real (φ ⁻¹' {v})) := by
      intro φ hφ_lt
      have hfib : ∫⁻ x, (φ x) ^ p ∂ν = ∑ v ∈ φ.range, v ^ p * ν (φ ⁻¹' {v}) := by
        have hsum_ind : (fun x ↦ (φ x) ^ p) =
            fun x ↦ ∑ v ∈ φ.range, (φ ⁻¹' {v}).indicator (fun _ ↦ v ^ p) x := by
          ext x
          rw [Finset.sum_eq_single (φ x)]
          · simp
          · intro v _ hvx
            exact indicator_of_notMem (by simpa using Ne.symm hvx) _
          · intro hx_not
            exact (hx_not (φ.mem_range_self x)).elim
        have hlint_sum : ∀ s : Finset ℝ≥0∞,
            ∫⁻ x, ∑ v ∈ s, (φ ⁻¹' {v}).indicator (fun _ ↦ v ^ p) x ∂ν =
              ∑ v ∈ s, ∫⁻ x, (φ ⁻¹' {v}).indicator (fun _ ↦ v ^ p) x ∂ν := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            simp_rw [Finset.sum_cons]
            rw [lintegral_add_left (measurable_const.indicator (φ.measurableSet_fiber a)), ih]
        rw [lintegral_congr (congrFun hsum_ind), hlint_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [lintegral_indicator_const (φ.measurableSet_fiber v)]
      rw [hfib]
      have hfilt : ∑ v ∈ φ.range, v ^ p * ν (φ ⁻¹' {v}) =
          ∑ v ∈ φ.range.filter (fun v ↦ v ≠ 0 ∧ 0 < ν (φ ⁻¹' {v})),
            v ^ p * ν (φ ⁻¹' {v}) := by
        refine (Finset.sum_filter_of_ne fun v _ hnz ↦ ?_).symm
        refine ⟨?_, ?_⟩
        · rintro rfl; simp [ENNReal.zero_rpow_of_pos hp0] at hnz
        · exact pos_iff_ne_zero.mpr fun h0 ↦ hnz (by simp [h0])
      rw [hfilt, ENNReal.ofReal_sum_of_nonneg
        (fun v _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) measureReal_nonneg)]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨x₀, rfl⟩ := φ.mem_range.mp (Finset.mem_filter.mp hv).1
      have hv_ne : φ x₀ ≠ ∞ := (hφ_lt x₀).ne
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hv_ne, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [hlint_eq (φpos n) (SimpleFunc.eapprox_lt_top gpos n),
      hlint_eq (φneg n) (SimpleFunc.eapprox_lt_top gneg n),
      ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) measureReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) measureReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit :
        (∑ v ∈ spos, (ν.real (φpos n ⁻¹' {v})) ^ (1 - p) *
            |∫ x in φpos n ⁻¹' {v}, g x ∂ν| ^ p) +
          (∑ w ∈ sneg, (ν.real (φneg n ⁻¹' {w})) ^ (1 - p) *
            |∫ x in φneg n ⁻¹' {w}, g x ∂ν| ^ p) =
          ∑ i : Fin (Fintype.card (↥spos ⊕ ↥sneg)),
            (ν.real (D i)) ^ (1 - p) * |∫ x in D i, g x ∂ν| ^ p := by
      symm
      calc ∑ i, (ν.real (D i)) ^ (1 - p) * |∫ x in D i, g x ∂ν| ^ p
        _ = ∑ y : ↥spos ⊕ ↥sneg,
              (ν.real (D (idxEquiv y))) ^ (1 - p) * |∫ x in D (idxEquiv y), g x ∂ν| ^ p :=
          (Fintype.sum_equiv idxEquiv _ _ fun _ ↦ rfl).symm
        _ = (∑ x : ↥spos,
              (ν.real (φpos n ⁻¹' {x.1})) ^ (1 - p) * |∫ t in φpos n ⁻¹' {x.1}, g t ∂ν| ^ p) +
            (∑ x : ↥sneg,
              (ν.real (φneg n ⁻¹' {x.1})) ^ (1 - p) * |∫ t in φneg n ⁻¹' {x.1}, g t ∂ν| ^ p) := by
          simp only [D, Equiv.symm_apply_apply, Fintype.sum_sum_type]
        _ = _ := by
          rw [Finset.sum_coe_sort spos (fun v ↦
              (ν.real (φpos n ⁻¹' {v})) ^ (1 - p) * |∫ t in φpos n ⁻¹' {v}, g t ∂ν| ^ p),
            Finset.sum_coe_sort sneg (fun w ↦
              (ν.real (φneg n ⁻¹' {w})) ^ (1 - p) * |∫ t in φneg n ⁻¹' {w}, g t ∂ν| ^ p)]
    calc (∑ v ∈ spos, (v.toReal) ^ p * ν.real (φpos n ⁻¹' {v})) +
          (∑ w ∈ sneg, (w.toReal) ^ p * ν.real (φneg n ⁻¹' {w}))
      _ ≤ (∑ v ∈ spos, (ν.real (φpos n ⁻¹' {v})) ^ (1 - p) *
            |∫ x in φpos n ⁻¹' {v}, g x ∂ν| ^ p) +
          (∑ w ∈ sneg, (ν.real (φneg n ⁻¹' {w})) ^ (1 - p) *
            |∫ x in φneg n ⁻¹' {w}, g x ∂ν| ^ p) :=
        add_le_add (Finset.sum_le_sum hcell_pos) (Finset.sum_le_sum hcell_neg)
      _ = ∑ i, (ν.real (D i)) ^ (1 - p) * |∫ x in D i, g x ∂ν| ^ p := hsplit
      _ ≤ C := hsum_D
  have hlint_g : ∫⁻ x, ‖g x‖ₑ ^ p ∂ν ≤ ENNReal.ofReal C := by
    have hsup_eq : ∀ x : S, (⨆ n : ℕ, ((φpos n x) ^ p + (φneg n x) ^ p)) = ‖g x‖ₑ ^ p := by
      intro x
      rcases le_or_gt 0 (g x) with hgx | hgx
      · have h0 : ∀ n, φneg n x = 0 := fun n ↦ nonpos_iff_eq_zero.mp <|
          ((le_iSup (fun k ↦ SimpleFunc.eapprox gneg k x) n).trans_eq
            (SimpleFunc.iSup_eapprox_apply hgneg_meas x)).trans_eq
            (by simp [gneg, neg_nonpos.mpr hgx])
        simp_rw [h0, ENNReal.zero_rpow_of_pos hp0, add_zero]
        have hcont : Continuous (fun y : ℝ≥0∞ ↦ y ^ p) := ENNReal.continuous_rpow_const
        have htend := (hcont.tendsto (gpos x)).comp (SimpleFunc.tendsto_eapprox hgpos_meas x)
        have hmono : Monotone (fun n ↦ (φpos n x) ^ p) :=
          fun a b hab ↦ ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox gpos hab x) hp0.le
        rw [tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend]
        simp [gpos, ← ofReal_norm, abs_of_nonneg hgx]
      · have h0 : ∀ n, φpos n x = 0 := fun n ↦ nonpos_iff_eq_zero.mp <|
          ((le_iSup (fun k ↦ SimpleFunc.eapprox gpos k x) n).trans_eq
            (SimpleFunc.iSup_eapprox_apply hgpos_meas x)).trans_eq
            (by simp [gpos, hgx.le])
        simp_rw [h0, ENNReal.zero_rpow_of_pos hp0, zero_add]
        have hcont : Continuous (fun y : ℝ≥0∞ ↦ y ^ p) := ENNReal.continuous_rpow_const
        have htend := (hcont.tendsto (gneg x)).comp (SimpleFunc.tendsto_eapprox hgneg_meas x)
        have hmono : Monotone (fun n ↦ (φneg n x) ^ p) :=
          fun a b hab ↦ ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox gneg hab x) hp0.le
        rw [tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend]
        simp [gneg, ← ofReal_norm, abs_of_neg hgx]
    have hmeas_step : ∀ n : ℕ, Measurable (fun x ↦ (φpos n x) ^ p + (φneg n x) ^ p) :=
      fun n ↦ ((φpos n).measurable.pow_const p).add ((φneg n).measurable.pow_const p)
    have hmono_step : Monotone (fun n x ↦ (φpos n x) ^ p + (φneg n x) ^ p) := by
      intro a b hab x
      exact add_le_add
        (ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox gpos hab x) hp0.le)
        (ENNReal.rpow_le_rpow (SimpleFunc.monotone_eapprox gneg hab x) hp0.le)
    calc ∫⁻ x, ‖g x‖ₑ ^ p ∂ν
      _ = ∫⁻ x, ⨆ n : ℕ, ((φpos n x) ^ p + (φneg n x) ^ p) ∂ν := by
        simp_rw [hsup_eq]
      _ = ⨆ n : ℕ, ∫⁻ x, ((φpos n x) ^ p + (φneg n x) ^ p) ∂ν :=
        lintegral_iSup hmeas_step hmono_step
      _ ≤ ENNReal.ofReal C := iSup_le fun n ↦ by
        rw [lintegral_add_left ((φpos n).measurable.pow_const p)]
        exact hstep n
  have hlint_f : ∫⁻ x, ‖f x‖ₑ ^ p ∂ν ≤ ENNReal.ofReal C := by
    have heq : ∫⁻ x, ‖f x‖ₑ ^ p ∂ν = ∫⁻ x, ‖g x‖ₑ ^ p ∂ν :=
      lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
    exact heq.trans_le hlint_g
  have hel_rpow : (eLpNorm f (ENNReal.ofReal p) ν) ^ p ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    exact hlint_f
  have hel_lt : eLpNorm f (ENNReal.ofReal p) ν < ∞ := by
    have hlt : (eLpNorm f (ENNReal.ofReal p) ν) ^ p < ∞ :=
      hel_rpow.trans_lt ENNReal.ofReal_lt_top
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hlt
  refine ⟨hel_lt, ?_⟩
  rw [ENNReal.toReal_rpow]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel_rpow).trans_eq (ENNReal.toReal_ofReal hC0)

/-- Characterization of $L^p(S, \nu)$ for $1 < p < \infty$ on a finite measure space via finite
measurable partitions into positive-measure sets. -/
theorem memLp_iff_exists_partition_sum_le {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p) {f : S → ℝ} (hf : Integrable f ν) :
    MemLp f (ENNReal.ofReal p) ν ↔
      ∃ C > 0, ∀ (m : ℕ) (A : Fin m → Set S), IsFinitePosMeasurablePartition ν A →
        ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p ≤ C := by
  refine ⟨fun hm ↦ ?_, fun ⟨C, hC_pos, hpart⟩ ↦
    (eLpNorm_rpow_le_of_partition_sum_le ν hp hC_pos.le hf hpart).1⟩
  refine ⟨(eLpNorm f (ENNReal.ofReal p) ν).toReal ^ p + 1,
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg ENNReal.toReal_nonneg _) zero_lt_one,
    fun m A hA ↦ (partition_sum_le_eLpNorm_rpow ν hp hm hA).trans (lt_add_one _).le⟩

/-- The smallest nonnegative constant bounding all finite positive-measure partition sums of
`f ∈ L^p(S, ν)` ($1 < p < \infty$) is `‖f‖_{L^p(ν)} ^ p`. -/
theorem isLeast_partition_sum_eLpNorm_rpow {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p) {f : S → ℝ}
    (hm : MemLp f (ENNReal.ofReal p) ν) :
    IsLeast
      {C : ℝ | 0 ≤ C ∧ ∀ (m : ℕ) (A : Fin m → Set S), IsFinitePosMeasurablePartition ν A →
        ∑ k : Fin m, (ν.real (A k)) ^ (1 - p) * |∫ x in A k, f x ∂ν| ^ p ≤ C}
      ((eLpNorm f (ENNReal.ofReal p) ν).toReal ^ p) := by
  have hf : Integrable f ν := hm.integrable (ENNReal.one_le_ofReal.mpr hp.le)
  refine ⟨⟨Real.rpow_nonneg ENNReal.toReal_nonneg _,
    fun m A hA ↦ partition_sum_le_eLpNorm_rpow ν hp hm hA⟩, ?_⟩
  rintro C ⟨hC0, hpart⟩
  exact (eLpNorm_rpow_le_of_partition_sum_le ν hp hC0 hf hpart).2

end Papers.arxiv_2501_18026
