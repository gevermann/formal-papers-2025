module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.JoiningMetric
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Cesàro and Weyl Empirical Limit Sets and Unique Ergodicity

This module formalizes the classical Cesàro and Weyl empirical-measure and unique-ergodicity theory
for topological dynamical systems from Section 2 (first half) of Kwietniak, Li, and Pourmand,
*A note on logarithmic mean equicontinuity* (`arXiv:2502.04610v2`), under standard Lean axioms:

1. **Invariant and ergodic Borel probability measure sets**: `invariantProbMeasures`
   ($M_T(X)$) and `ergodicProbMeasures` ($M_T^{\mathrm{erg}}(X)$), weak$^*$ closedness,
   Krylov–Bogoliubov nonemptiness, and singleton characterizations of
   `MeasureTheory.IsUniquelyErgodic` across both $M_T(X)$ and $M_T^{\mathrm{erg}}(X)$.
2. **Compatible affine-Lipschitz weak$^*$ metric on probability measures**: existence of a countable
   family in the unit ball of $1$-Lipschitz observables with dense linear span in $C(X, \mathbb{R})$
   (`exists_dense_span_lipschitz_unitBall`), the series distance
   `weakStarSeqDist`, its finite-combination convexity bounds, equivalence with weak$^*$
   convergence on `MeasureTheory.ProbabilityMeasure X`, and the induced topology-compatible metric
   space `weakStarSeqMetricSpace`.
3. **Weyl filter, Weyl Birkhoff averages, and empirical limit sets**: `weylFilter`
   ($n - m \to \infty$), `weylBirkhoffAverage`, `weylEmpiricalProbMeasure`,
   the Cesàro and Weyl empirical limit sets `empiricalLimitSet` ($V_T(x)$) and
   `weylEmpiricalLimitSet` ($\widetilde{V}_T(x)$), `IsQuasiGenericPoint`, and
   bridges to `MapClusterPt` and `Dynamics.IsGenericPoint`.
4. **Invariance chain, ergodic generic points, and Oxtoby–Weyl unique ergodicity**: the closed
   invariance chain $\emptyset \neq V_T(x) = \overline{V_T(x)} \subseteq \widetilde{V}_T(x) =
   \overline{\widetilde{V}_T(x)} \subseteq M_T(X)$, almost-everywhere genericity for ergodic
   measures, the three-way empirical-limit-set characterization of unique ergodicity, and the
   seven-way Oxtoby–Weyl characterization of unique ergodicity with integral limit identification.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

* `invariantProbMeasures`, `ergodicProbMeasures`, `isClosed_invariantProbMeasures`,
  `isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton`,
  `isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton`: invariant and ergodic
  probability measure sets and singleton characterizations of unique ergodicity.
* `exists_dense_span_lipschitz_unitBall`, `weakStarSeqDist`,
  `weakStarSeqDist_finsetSum_smul_le`, `tendsto_iff_tendsto_weakStarSeqDist_zero`,
  `weakStarSeqMetricSpace`: dense $1$-Lipschitz unit-ball spanning sequences and the compatible
  weak$^*$ series metric.
* `weylFilter`, `weylBirkhoffAverage`, `weylEmpiricalProbMeasure`,
  `empiricalLimitSet`, `weylEmpiricalLimitSet`, `IsQuasiGenericPoint`,
  `empiricalLimitSet_eq_singleton_iff_isGenericPoint`: Weyl filter, shifted empirical
  averages and probability measures, and Cesàro/Weyl orbit accumulation sets.
* `empiricalLimitSet_chain`, `ae_empiricalLimitSet_eq_singleton_of_ergodic`,
  `isUniquelyErgodic_empiricalLimitSet_tfae`, `isUniquelyErgodic_cesaro_weyl_tfae`,
  `tendstoUniformly_weylBirkhoffAverage_integral`: Cesàro/Weyl empirical-limit-set chain,
  ergodic generic points, and Oxtoby–Weyl characterizations of unique ergodicity.

## Source correspondence

* `Log-mean-equi20250825.tex`, Section 2 (lines 142–269):
  * Lines 159–166 (compatible weak$^*$ metric $\rho$ on $M(X)$):
    `exists_dense_span_lipschitz_unitBall`, `weakStarSeqDist`,
    `weakStarSeqMetricSpace`, `tendsto_iff_tendsto_weakStarSeqDist_zero`.
  * Lines 169–172, 207–210 ($M_T(X)$, $M_T^{\mathrm{erg}}(X)$, and singleton unique ergodicity):
    `invariantProbMeasures`, `ergodicProbMeasures`,
    `isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton`,
    `isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton`.
  * Lines 173–187, 199–201 (empirical measures, $V_T(x)$, $\widetilde{V}_T(x)$, generic and
    quasi-generic points): `weylFilter`, `weylBirkhoffAverage`,
    `weylEmpiricalProbMeasure`, `empiricalLimitSet`, `weylEmpiricalLimitSet`,
    `IsQuasiGenericPoint`, `empiricalLimitSet_eq_singleton_iff_isGenericPoint`.
  * `\label{lem:vtx}` (Lemma 2.1): `empiricalLimitSet_nonempty`,
    `isClosed_empiricalLimitSet`, `closure_empiricalLimitSet`,
    `empiricalLimitSet_subset_weylEmpiricalLimitSet`,
    `isClosed_weylEmpiricalLimitSet`, `closure_weylEmpiricalLimitSet`,
    `weylEmpiricalLimitSet_subset_invariantProbMeasures`, `empiricalLimitSet_chain`.
  * `\label{lem:ergodic-generic-points}` (Lemma 2.2):
    `ae_isGenericPoint_of_mem_ergodicProbMeasures`,
    `ae_empiricalLimitSet_eq_singleton_of_ergodic`,
    `ae_empiricalLimitSet_eq_singleton_of_mem_ergodicProbMeasures`.
  * `\label{prop:unique-erg-vtx}` (Proposition 2.3):
    `isUniquelyErgodic_empiricalLimitSet_tfae`.
  * `\label{thm:unique-erg}` (Theorem 2.4): `isUniquelyErgodic_cesaro_weyl_tfae`,
    `tendstoUniformly_weylBirkhoffAverage_integral`,
    `eq_integral_uniqueErgodicMeasure_of_tendsto_birkhoffAverage`,
    `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_birkhoffAverage`,
    `eq_integral_uniqueErgodicMeasure_of_tendsto_weylBirkhoffAverage`,
    `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_weylBirkhoffAverage`.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Invariant and ergodic Borel probability measure sets -/

section InvariantMeasures

/-- The set $M_T(X)$ of `T`-invariant probability measures on a measurable space `X`. -/
def invariantProbMeasures {X : Type*} [MeasurableSpace X] (T : X → X) :
    Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | MeasureTheory.MeasurePreserving T (μ : MeasureTheory.Measure X)
    (μ : MeasureTheory.Measure X) }

/-- Definitional equality unfolding `invariantProbMeasures`. -/
lemma invariantProbMeasures_def {X : Type*} [MeasurableSpace X] (T : X → X) :
    invariantProbMeasures T =
      { μ : MeasureTheory.ProbabilityMeasure X |
        MeasureTheory.MeasurePreserving T (μ : MeasureTheory.Measure X)
          (μ : MeasureTheory.Measure X) } :=
  rfl

@[simp, grind =]
lemma mem_invariantProbMeasures_iff {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ invariantProbMeasures T ↔
      MeasureTheory.MeasurePreserving T (μ : MeasureTheory.Measure X)
        (μ : MeasureTheory.Measure X) :=
  Iff.rfl

/-- The set $M_T^{\mathrm{erg}}(X)$ of ergodic `T`-invariant probability measures on a measurable
space `X`. -/
def ergodicProbMeasures {X : Type*} [MeasurableSpace X] (T : X → X) :
    Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | Ergodic T (μ : MeasureTheory.Measure X) }

/-- Definitional equality unfolding `ergodicProbMeasures`. -/
lemma ergodicProbMeasures_def {X : Type*} [MeasurableSpace X] (T : X → X) :
    ergodicProbMeasures T =
      { μ : MeasureTheory.ProbabilityMeasure X | Ergodic T (μ : MeasureTheory.Measure X) } :=
  rfl

@[simp, grind =]
lemma mem_ergodicProbMeasures_iff {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ ergodicProbMeasures T ↔ Ergodic T (μ : MeasureTheory.Measure X) :=
  Iff.rfl

/-- Every ergodic probability measure for `T` is `T`-invariant. -/
theorem ergodicProbMeasures_subset_invariantProbMeasures {X : Type*} [MeasurableSpace X]
    (T : X → X) :
    ergodicProbMeasures T ⊆ invariantProbMeasures T :=
  fun _ h ↦ h.toMeasurePreserving

/-- For a continuous map `T : X → X` on a Borel topological space satisfying
`HasOuterApproxClosed`, the set `invariantProbMeasures T` is closed in the weak$^*$ topology on
`MeasureTheory.ProbabilityMeasure X`. -/
theorem isClosed_invariantProbMeasures {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsClosed (invariantProbMeasures T) := by
  have heq : invariantProbMeasures T =
      { μ : MeasureTheory.ProbabilityMeasure X | μ.map T = μ } := by
    ext μ
    simp only [mem_invariantProbMeasures_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ MeasureTheory.ProbabilityMeasure.toMeasure_injective h.map_eq, fun h ↦ ?_⟩
    exact ⟨hT.measurable, congr_arg Subtype.val h⟩
  rw [heq]
  exact isClosed_eq (MeasureTheory.ProbabilityMeasure.continuous_map hT) continuous_id

/-- Krylov–Bogoliubov nonemptiness of `invariantProbMeasures T` for a continuous self-map on a
nonempty compact Hausdorff Borel space. -/
theorem invariantProbMeasures_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] {T : X → X} (hT : Continuous T) :
    (invariantProbMeasures T).Nonempty := by
  obtain ⟨μ, hmp, _, hprob⟩ := MeasureTheory.exists_measurePreserving_probabilityMeasure hT
  exact ⟨⟨μ, hprob⟩, hmp⟩

/-- Nonemptiness of `ergodicProbMeasures T` for a continuous self-map on a nonempty compact
Hausdorff Borel space. -/
theorem ergodicProbMeasures_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] {T : X → X} (hT : Continuous T) :
    (ergodicProbMeasures T).Nonempty := by
  obtain ⟨μ, herg, _, hprob⟩ := MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨T, hT⟩
  exact ⟨⟨μ, hprob⟩, herg⟩

/-- Unique ergodicity of `T` is equivalent to `invariantProbMeasures T` being a singleton. -/
theorem isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton {X : Type*}
    [MeasurableSpace X] {T : X → X} :
    MeasureTheory.IsUniquelyErgodic T ↔
      ∃ μ : MeasureTheory.ProbabilityMeasure X, invariantProbMeasures T = {μ} := by
  rw [MeasureTheory.isUniquelyErgodic_iff]
  constructor
  · intro h
    let μ : MeasureTheory.ProbabilityMeasure X := ⟨h.choose, h.choose_spec.1.2⟩
    refine ⟨μ, Set.ext fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩⟩
    · exact MeasureTheory.ProbabilityMeasure.toMeasure_injective (h.choose_spec.2 ν ⟨hν, ν.prop⟩)
    · rw [Set.mem_singleton_iff.mp hν]
      exact h.choose_spec.1.1
  · rintro ⟨μ, hμ⟩
    have hmem : μ ∈ invariantProbMeasures T := hμ.symm ▸ Set.mem_singleton μ
    refine ⟨(μ : MeasureTheory.Measure X), ⟨hmem, μ.prop⟩, ?_⟩
    rintro ν ⟨hν_mp, hν_prob⟩
    have hν_in : (⟨ν, hν_prob⟩ : MeasureTheory.ProbabilityMeasure X) ∈ ({μ} : Set _) :=
      hμ ▸ hν_mp
    exact congr_arg Subtype.val (Set.mem_singleton_iff.mp hν_in)

/-- On a compact metrizable Borel space, a continuous map `T : X → X` is uniquely ergodic if and
only if the ergodic probability measure set `ergodicProbMeasures T` is a singleton. -/
theorem isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) :
    MeasureTheory.IsUniquelyErgodic T ↔
      ∃ μ : MeasureTheory.ProbabilityMeasure X, ergodicProbMeasures T = {μ} := by
  constructor
  · intro hue
    let μ : MeasureTheory.ProbabilityMeasure X :=
      ⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩
    refine ⟨μ, Set.ext fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩⟩
    · exact MeasureTheory.ProbabilityMeasure.toMeasure_injective
        (hue.eq_uniqueErgodicMeasure hν.toMeasurePreserving ν.prop)
    · rw [Set.mem_singleton_iff.mp hν]
      exact hue.ergodic_uniqueErgodicMeasure
  · rintro ⟨μ, hμ⟩
    have : Nonempty X := μ.nonempty
    have hμ_erg : μ ∈ ergodicProbMeasures T := hμ.symm ▸ Set.mem_singleton μ
    rw [isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton]
    refine ⟨μ, Set.ext fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩⟩
    · have hall_erg : ∀ (f : C(X, ℝ)) (ρ : MeasureTheory.Measure X),
          Ergodic (⟨T, hT⟩ : C(X, X)) ρ → MeasureTheory.IsProbabilityMeasure ρ →
          ∫ x, f x ∂ρ = ∫ x, f x ∂(μ : MeasureTheory.Measure X) := by
        intro f ρ hρ_erg hρ_prob
        have hρ_in : (⟨ρ, hρ_prob⟩ : MeasureTheory.ProbabilityMeasure X) ∈ ({μ} : Set _) :=
          hμ ▸ hρ_erg
        have hρ_eq : ρ = (μ : MeasureTheory.Measure X) :=
          congr_arg Subtype.val (Set.mem_singleton_iff.mp hρ_in)
        rw [hρ_eq]
      have hall_inv : ∀ f : C(X, ℝ),
          ∫ x, f x ∂(ν : MeasureTheory.Measure X) = ∫ x, f x ∂(μ : MeasureTheory.Measure X) := by
        intro f
        have henv := (MeasureTheory.forall_ergodic_integral_eq_iff_ergodicEnvelopes_eq
          ⟨T, hT⟩ f (∫ x, f x ∂(μ : MeasureTheory.Measure X))).mp (hall_erg f)
        exact (MeasureTheory.forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq
          ⟨T, hT⟩ f (∫ x, f x ∂(μ : MeasureTheory.Measure X))).mpr henv ν hν ν.prop
      apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
      exact MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦
        hall_inv g.toContinuousMap
    · rw [Set.mem_singleton_iff.mp hν]
      exact hμ_erg.toMeasurePreserving

end InvariantMeasures

/-! ### Compatible affine-Lipschitz weak$^*$ metric on probability measures -/

section WeakStarSeqDist

private noncomputable def lipschitzSubalgebra (X : Type*) [MetricSpace X] [CompactSpace X] :
    Subalgebra ℝ C(X, ℝ) where
  carrier := { g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g }
  mul_mem' := by
    rintro a b ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    refine ⟨_, LipschitzWith.of_dist_le' (K := (K₁ : ℝ) * ‖b‖ + ‖a‖ * (K₂ : ℝ)) fun x y ↦ ?_⟩
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, Real.dist_eq]
    calc |a x * b x - a y * b y|
        = |(a x - a y) * b x + a y * (b x - b y)| := by ring_nf
      _ ≤ |(a x - a y) * b x| + |a y * (b x - b y)| := abs_add_le _ _
      _ = |a x - a y| * |b x| + |a y| * |b x - b y| := by rw [abs_mul, abs_mul]
      _ ≤ ((K₁ : ℝ) * dist x y) * ‖b‖ + ‖a‖ * ((K₂ : ℝ) * dist x y) := by
          gcongr
          · simpa [Real.dist_eq] using h₁.dist_le_mul x y
          · simpa [Real.norm_eq_abs] using b.norm_coe_le_norm x
          · simpa [Real.norm_eq_abs] using a.norm_coe_le_norm y
          · simpa [Real.dist_eq] using h₂.dist_le_mul x y
      _ = ((K₁ : ℝ) * ‖b‖ + ‖a‖ * (K₂ : ℝ)) * dist x y := by ring
  add_mem' := by
    rintro a b ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    refine ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, NNReal.coe_add, add_mul]
    exact (dist_add_add_le (a x) (b x) (a y) (b y)).trans
      (add_le_add (h₁.dist_le_mul x y) (h₂.dist_le_mul x y))
  algebraMap_mem' _ := ⟨0, by simp⟩

/-- On any compact metric space `X`, there exists a sequence `f : ℕ → C(X, ℝ)` whose real linear
span is supremum-norm dense in `C(X, ℝ)` such that every `f j` satisfies `‖f j‖ ≤ 1` and
`LipschitzWith 1 (f j)`. -/
theorem exists_dense_span_lipschitz_unitBall (X : Type*) [MetricSpace X] [CompactSpace X] :
    ∃ f : ℕ → C(X, ℝ),
      Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ)) ∧
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j, LipschitzWith 1 (f j)) := by
  let A := lipschitzSubalgebra X
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨fun z ↦ dist z y,
      ⟨⟨fun z ↦ dist z y, continuous_id.dist continuous_const⟩, ⟨1, LipschitzWith.dist_left y⟩,
        rfl⟩,
      by simp [hxy]⟩
  have : Nonempty A := ⟨0⟩
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq A
  have hmem : ∀ j, ∃ K : ℝ≥0, LipschitzWith K (u j : C(X, ℝ)) := fun j ↦ (u j).2
  choose K hK using hmem
  let M : ℕ → ℝ := fun j ↦ max 1 (max ‖(u j : C(X, ℝ))‖ (K j : ℝ))
  have hM_one : ∀ j, 1 ≤ M j := fun j ↦ le_max_left _ _
  have hM_pos : ∀ j, 0 < M j := fun j ↦ zero_lt_one.trans_le (hM_one j)
  let f : ℕ → C(X, ℝ) := fun j ↦ (M j)⁻¹ • (u j : C(X, ℝ))
  refine ⟨f, ?_, ?_, ?_⟩
  · have hrange_sub : Set.range (fun j ↦ (u j : C(X, ℝ))) ⊆
        (Submodule.span ℝ (Set.range f) : Set C(X, ℝ)) := by
      rintro _ ⟨j, rfl⟩
      have hfj : f j ∈ Submodule.span ℝ (Set.range f) := Submodule.subset_span ⟨j, rfl⟩
      have hsmul := Submodule.smul_mem (Submodule.span ℝ (Set.range f)) (M j) hfj
      simpa [f, smul_smul, mul_inv_cancel₀ (hM_pos j).ne'] using hsmul
    refine Metric.dense_iff.mpr fun g ε hε ↦ ?_
    obtain ⟨a, ha_norm⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        A hsep g (ε / 2) (half_pos hε)
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hu_dense a (ε / 2) (half_pos hε)
    refine ⟨(u j : C(X, ℝ)), ?_, hrange_sub ⟨j, rfl⟩⟩
    rw [Metric.mem_ball]
    have hja : dist (u j : C(X, ℝ)) (a : C(X, ℝ)) < ε / 2 := by
      simpa [Subtype.dist_eq, dist_comm] using hj
    have hag : dist (a : C(X, ℝ)) g < ε / 2 := by rwa [dist_eq_norm]
    linarith [dist_triangle (u j : C(X, ℝ)) (a : C(X, ℝ)) g]
  · intro j
    have hnorm_le : ‖(u j : C(X, ℝ))‖ ≤ M j :=
      (le_max_left _ _).trans (le_max_right 1 _)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hM_pos j)]
    exact (inv_mul_le_iff₀ (hM_pos j)).mpr (by linarith)
  · intro j
    have hK_le : (K j : ℝ) ≤ M j := (le_max_right _ _).trans (le_max_right 1 _)
    refine LipschitzWith.mk_one fun x y ↦ ?_
    rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, Real.dist_eq,
      ← mul_sub, abs_mul, abs_inv, abs_of_pos (hM_pos j)]
    calc (M j)⁻¹ * |(u j : C(X, ℝ)) x - (u j : C(X, ℝ)) y|
        ≤ (M j)⁻¹ * ((K j : ℝ) * dist x y) := by
          gcongr
          simpa [Real.dist_eq] using (hK j).dist_le_mul x y
      _ ≤ (M j)⁻¹ * (M j * dist x y) := by gcongr
      _ = dist x y := inv_mul_cancel_left₀ (hM_pos j).ne' (dist x y)

private lemma hasSum_half_pow_succ :
    HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  have h0 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) := h0.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hval] at h1
  simp_rw [← pow_succ'] at h1
  exact h1

private lemma summable_half_pow_succ :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
  hasSum_half_pow_succ.summable

private lemma tsum_half_pow_succ :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 :=
  hasSum_half_pow_succ.tsum_eq

section WeakStarBasic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The series weak$^*$ distance
$\rho(\mu, \nu) = \sum_{j=0}^\infty 2^{-(j+1)} \left|\int f_j\,\mathrm{d}\mu -
\int f_j\,\mathrm{d}\nu\right|$ on finite measures associated to a sequence of continuous
observables `f : ℕ → C(X, ℝ)`. -/
noncomputable def weakStarSeqDist (f : ℕ → C(X, ℝ))
    (μ ν : MeasureTheory.FiniteMeasure X) : ℝ :=
  ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) *
    |∫ x, f j x ∂(μ : MeasureTheory.Measure X) - ∫ x, f j x ∂(ν : MeasureTheory.Measure X)|

/-- Definitional equality unfolding `weakStarSeqDist`. -/
lemma weakStarSeqDist_def (f : ℕ → C(X, ℝ)) (μ ν : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f μ ν =
      ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) *
        |∫ x, f j x ∂(μ : MeasureTheory.Measure X) - ∫ x, f j x ∂(ν : MeasureTheory.Measure X)| :=
  rfl

/-- `weakStarSeqDist f μ ν` is always nonnegative. -/
theorem weakStarSeqDist_nonneg (f : ℕ → C(X, ℝ)) (μ ν : MeasureTheory.FiniteMeasure X) :
    0 ≤ weakStarSeqDist f μ ν :=
  tsum_nonneg fun _ ↦ by positivity

@[simp, grind =]
theorem weakStarSeqDist_self (f : ℕ → C(X, ℝ)) (μ : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f μ μ = 0 := by
  simp [weakStarSeqDist]

/-- Symmetry of `weakStarSeqDist`. -/
theorem weakStarSeqDist_comm (f : ℕ → C(X, ℝ)) (μ ν : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f μ ν = weakStarSeqDist f ν μ := by
  simp only [weakStarSeqDist, abs_sub_comm]

/-- Uniform integral-difference upper bound for `weakStarSeqDist`: if every coordinate integral
difference is at most `C`, then `weakStarSeqDist f μ ν ≤ C`. -/
theorem weakStarSeqDist_le_of_forall_le {f : ℕ → C(X, ℝ)} {μ ν : MeasureTheory.FiniteMeasure X}
    {C : ℝ}
    (h : ∀ j : ℕ,
      |∫ x, f j x ∂(μ : MeasureTheory.Measure X) -
        ∫ x, f j x ∂(ν : MeasureTheory.Measure X)| ≤ C) :
    weakStarSeqDist f μ ν ≤ C := by
  have hsum : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1)) *
      |∫ x, f j x ∂(μ : MeasureTheory.Measure X) -
        ∫ x, f j x ∂(ν : MeasureTheory.Measure X)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ mul_le_mul_of_nonneg_left (h j) (by positivity))
      (summable_half_pow_succ.mul_right C)
  calc weakStarSeqDist f μ ν
      ≤ ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) * C :=
        hsum.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (h j) (by positivity))
          (summable_half_pow_succ.mul_right C)
    _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) * C := tsum_mul_right
    _ = C := by rw [tsum_half_pow_succ, one_mul]

/-- Nonnegative scalar homogeneity of `weakStarSeqDist`. -/
theorem weakStarSeqDist_smul (f : ℕ → C(X, ℝ)) (c : ℝ≥0)
    (μ ν : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f (c • μ) (c • ν) = (c : ℝ) * weakStarSeqDist f μ ν := by
  rw [weakStarSeqDist, weakStarSeqDist, ← tsum_mul_left]
  congr 1
  ext j
  simp only [MeasureTheory.FiniteMeasure.toMeasure_smul,
    MeasureTheory.integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg c.coe_nonneg]
  ring

end WeakStarBasic

private lemma finiteMeasure_measureReal_univ {X : Type*} [MeasurableSpace X]
    (κ : MeasureTheory.FiniteMeasure X) :
    (κ : MeasureTheory.Measure X).real Set.univ = (κ.mass : ℝ) := by
  rw [MeasureTheory.measureReal_def, ← κ.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  rfl

section CompactMeasurable

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]

private lemma abs_integral_sub_le_of_norm_le_one {g : C(X, ℝ)} (hg : ‖g‖ ≤ 1)
    (μ ν : MeasureTheory.FiniteMeasure X) :
    |∫ x, g x ∂(μ : MeasureTheory.Measure X) - ∫ x, g x ∂(ν : MeasureTheory.Measure X)| ≤
      (μ.mass : ℝ) + (ν.mass : ℝ) := by
  have hbound : ∀ κ : MeasureTheory.FiniteMeasure X,
      |∫ x, g x ∂(κ : MeasureTheory.Measure X)| ≤ (κ.mass : ℝ) := fun κ ↦ by
    have h1 : ‖∫ x, g x ∂(κ : MeasureTheory.Measure X)‖ ≤
        ‖g‖ * (κ : MeasureTheory.Measure X).real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
    rw [Real.norm_eq_abs, finiteMeasure_measureReal_univ] at h1
    exact h1.trans (mul_le_of_le_one_left κ.mass.coe_nonneg hg)
  exact (abs_sub _ _).trans (add_le_add (hbound μ) (hbound ν))

/-- When `∀ j, ‖f j‖ ≤ 1`, the series defining `weakStarSeqDist f μ ν` is summable for any finite
measures `μ` and `ν`. -/
theorem summable_weakStarSeqDist_term {f : ℕ → C(X, ℝ)} (hf : ∀ j, ‖f j‖ ≤ 1)
    (μ ν : MeasureTheory.FiniteMeasure X) :
    Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1)) *
      |∫ x, f j x ∂(μ : MeasureTheory.Measure X) -
        ∫ x, f j x ∂(ν : MeasureTheory.Measure X)|) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (summable_half_pow_succ.mul_right ((μ.mass : ℝ) + (ν.mass : ℝ)))
  exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_of_norm_le_one (hf j) μ ν) (by positivity)

/-- Triangle inequality for `weakStarSeqDist` when `∀ j, ‖f j‖ ≤ 1`. -/
theorem weakStarSeqDist_triangle {f : ℕ → C(X, ℝ)} (hf : ∀ j, ‖f j‖ ≤ 1)
    (μ ν κ : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f μ κ ≤ weakStarSeqDist f μ ν + weakStarSeqDist f ν κ := by
  have h₁ := summable_weakStarSeqDist_term hf μ κ
  have h₂ := summable_weakStarSeqDist_term hf μ ν
  have h₃ := summable_weakStarSeqDist_term hf ν κ
  rw [weakStarSeqDist, weakStarSeqDist, weakStarSeqDist, ← h₂.tsum_add h₃]
  refine h₁.tsum_le_tsum (fun j ↦ ?_) (h₂.add h₃)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

end CompactMeasurable

section CompactBorel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Subadditivity of `weakStarSeqDist` under addition of finite measures when `∀ j, ‖f j‖ ≤ 1`. -/
theorem weakStarSeqDist_add_le {f : ℕ → C(X, ℝ)} (hf : ∀ j, ‖f j‖ ≤ 1)
    (μ₁ μ₂ ν₁ ν₂ : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f (μ₁ + μ₂) (ν₁ + ν₂) ≤
      weakStarSeqDist f μ₁ ν₁ + weakStarSeqDist f μ₂ ν₂ := by
  have h₀ := summable_weakStarSeqDist_term hf (μ₁ + μ₂) (ν₁ + ν₂)
  have h₁ := summable_weakStarSeqDist_term hf μ₁ ν₁
  have h₂ := summable_weakStarSeqDist_term hf μ₂ ν₂
  rw [weakStarSeqDist, weakStarSeqDist, weakStarSeqDist, ← h₁.tsum_add h₂]
  refine h₀.tsum_le_tsum (fun j ↦ ?_) (h₁.add h₂)
  simp only [MeasureTheory.FiniteMeasure.toMeasure_add]
  rw [MeasureTheory.integral_add_measure (MeasureTheory.integrable_continuousMap (f j))
      (MeasureTheory.integrable_continuousMap (f j)),
    MeasureTheory.integral_add_measure (MeasureTheory.integrable_continuousMap (f j))
      (MeasureTheory.integrable_continuousMap (f j)),
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |(∫ x, f j x ∂(μ₁ : MeasureTheory.Measure X) +
          ∫ x, f j x ∂(μ₂ : MeasureTheory.Measure X)) -
        (∫ x, f j x ∂(ν₁ : MeasureTheory.Measure X) +
          ∫ x, f j x ∂(ν₂ : MeasureTheory.Measure X))|
      = |(∫ x, f j x ∂(μ₁ : MeasureTheory.Measure X) -
            ∫ x, f j x ∂(ν₁ : MeasureTheory.Measure X)) +
          (∫ x, f j x ∂(μ₂ : MeasureTheory.Measure X) -
            ∫ x, f j x ∂(ν₂ : MeasureTheory.Measure X))| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- Finite-combination convexity bound for `weakStarSeqDist` when `∀ j, ‖f j‖ ≤ 1`. -/
theorem weakStarSeqDist_finsetSum_smul_le {ι : Type*} {f : ℕ → C(X, ℝ)} (hf : ∀ j, ‖f j‖ ≤ 1)
    (s : Finset ι) (w : ι → ℝ≥0) (μ ν : ι → MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, (w i : ℝ) * weakStarSeqDist f (μ i) (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    refine (weakStarSeqDist_add_le hf _ _ _ _).trans ?_
    rw [weakStarSeqDist_smul]
    linarith

/-- Convex-combination bound for `weakStarSeqDist` against a single target measure `ν` when
`∑ i ∈ s, w i = 1` and `∀ j, ‖f j‖ ≤ 1`. -/
theorem weakStarSeqDist_finsetSum_smul_right_le {ι : Type*} {f : ℕ → C(X, ℝ)}
    (hf : ∀ j, ‖f j‖ ≤ 1) {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    (μ : ι → MeasureTheory.FiniteMeasure X) (ν : MeasureTheory.FiniteMeasure X) :
    weakStarSeqDist f (∑ i ∈ s, w i • μ i) ν ≤
      ∑ i ∈ s, (w i : ℝ) * weakStarSeqDist f (μ i) ν := by
  have hν : ∑ i ∈ s, w i • ν = ν := by
    rw [← Finset.sum_smul, hw, one_smul]
  conv_lhs => rw [← hν]
  exact weakStarSeqDist_finsetSum_smul_le hf s w μ (fun _ ↦ ν)

/-- On `ProbabilityMeasure X × ProbabilityMeasure X`, the series distance
`(μ, ν) ↦ weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure` is continuous in the weak$^*$
topology whenever `∀ j, ‖f j‖ ≤ 1`. -/
theorem continuous_weakStarSeqDist_toFiniteMeasure {f : ℕ → C(X, ℝ)} (hf : ∀ j, ‖f j‖ ≤ 1) :
    Continuous (fun p : MeasureTheory.ProbabilityMeasure X × MeasureTheory.ProbabilityMeasure X ↦
      weakStarSeqDist f p.1.toFiniteMeasure p.2.toFiniteMeasure) := by
  refine continuous_tsum (fun j ↦ ?_) (summable_half_pow_succ.mul_right 2) (fun j p ↦ ?_)
  · have hc1 : Continuous (fun p :
        MeasureTheory.ProbabilityMeasure X × MeasureTheory.ProbabilityMeasure X ↦
        ∫ x, f j x ∂(p.1 : MeasureTheory.Measure X)) :=
      (MeasureTheory.ProbabilityMeasure.continuous_integral_continuousMap (f j)).comp continuous_fst
    have hc2 : Continuous (fun p :
        MeasureTheory.ProbabilityMeasure X × MeasureTheory.ProbabilityMeasure X ↦
        ∫ x, f j x ∂(p.2 : MeasureTheory.Measure X)) :=
      (MeasureTheory.ProbabilityMeasure.continuous_integral_continuousMap (f j)).comp continuous_snd
    exact continuous_const.mul (hc1.sub hc2).abs
  · rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle := abs_integral_sub_le_of_norm_le_one (hf j) p.1.toFiniteMeasure p.2.toFiniteMeasure
    simp only [MeasureTheory.ProbabilityMeasure.mass_toFiniteMeasure, NNReal.coe_one] at hle
    linarith

/-- Weak$^*$ convergence of probability measures implies convergence of `weakStarSeqDist` values. -/
theorem tendsto_weakStarSeqDist_toFiniteMeasure {ι : Type*} {F : Filter ι} {f : ℕ → C(X, ℝ)}
    (hf : ∀ j, ‖f j‖ ≤ 1) {μs νs : ι → MeasureTheory.ProbabilityMeasure X}
    {μ ν : MeasureTheory.ProbabilityMeasure X} (hμ : Tendsto μs F (𝓝 μ))
    (hν : Tendsto νs F (𝓝 ν)) :
    Tendsto (fun i ↦ weakStarSeqDist f (μs i).toFiniteMeasure (νs i).toFiniteMeasure) F
      (𝓝 (weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure)) :=
  ((continuous_weakStarSeqDist_toFiniteMeasure hf).tendsto (μ, ν)).comp (hμ.prodMk_nhds hν)

end CompactBorel

section CompactMetricWeakStar

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- When `Submodule.span ℝ (Set.range f)` is dense in `C(X, ℝ)` and `∀ j, ‖f j‖ ≤ 1`,
`weakStarSeqDist f` separates finite Borel measures on `X`. -/
theorem weakStarSeqDist_eq_zero_iff {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    {μ ν : MeasureTheory.FiniteMeasure X} :
    weakStarSeqDist f μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ weakStarSeqDist_self f μ⟩
  have hsum := summable_weakStarSeqDist_term hf μ ν
  have hterms : ∀ j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) *
      |∫ x, f j x ∂(μ : MeasureTheory.Measure X) -
        ∫ x, f j x ∂(ν : MeasureTheory.Measure X)| = 0 := fun j ↦
    le_antisymm (h0 ▸ hsum.le_tsum j fun _ _ ↦ by positivity) (by positivity)
  have hint_f : ∀ j : ℕ,
      ∫ x, f j x ∂(μ : MeasureTheory.Measure X) =
        ∫ x, f j x ∂(ν : MeasureTheory.Measure X) := by
    intro j
    have hj := mul_eq_zero.mp (hterms j)
    have hpow : ((1 / 2 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
    exact sub_eq_zero.mp (abs_eq_zero.mp (hj.resolve_left hpow))
  let L : C(X, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂(μ : MeasureTheory.Measure X) -
        ∫ x, g x ∂(ν : MeasureTheory.Measure X)
      map_add' := fun g₁ g₂ ↦ by
        simp only [ContinuousMap.add_apply]
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_continuousMap g₁)
            (MeasureTheory.integrable_continuousMap g₂),
          MeasureTheory.integral_add (MeasureTheory.integrable_continuousMap g₁)
            (MeasureTheory.integrable_continuousMap g₂)]
        ring
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.integral_const_mul, RingHom.id_apply]
        ring }
    ((μ.mass : ℝ) + (ν.mass : ℝ)) fun g ↦ by
      rw [Real.norm_eq_abs]
      have hbound : ∀ κ : MeasureTheory.FiniteMeasure X,
          |∫ x, g x ∂(κ : MeasureTheory.Measure X)| ≤ ‖g‖ * (κ.mass : ℝ) := fun κ ↦ by
        have h1 : ‖∫ x, g x ∂(κ : MeasureTheory.Measure X)‖ ≤
            ‖g‖ * (κ : MeasureTheory.Measure X).real Set.univ :=
          MeasureTheory.norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
        rwa [Real.norm_eq_abs, finiteMeasure_measureReal_univ] at h1
      calc |∫ x, g x ∂(μ : MeasureTheory.Measure X) -
            ∫ x, g x ∂(ν : MeasureTheory.Measure X)|
          ≤ ‖g‖ * (μ.mass : ℝ) + ‖g‖ * (ν.mass : ℝ) :=
            (abs_sub _ _).trans (add_le_add (hbound μ) (hbound ν))
        _ = ((μ.mass : ℝ) + (ν.mass : ℝ)) * ‖g‖ := by ring
  have hker_range : Set.range f ⊆ (LinearMap.ker L.toLinearMap : Set C(X, ℝ)) := by
    rintro _ ⟨j, rfl⟩
    exact sub_eq_zero.mpr (hint_f j)
  have hker_span : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr hker_range
  have hclosed : IsClosed { g : C(X, ℝ) | L g = 0 } :=
    isClosed_eq L.continuous continuous_const
  have hall_zero : ∀ g : C(X, ℝ), L g = 0 := fun g ↦
    hclosed.closure_subset_iff.mpr (fun h hh ↦ hker_span hh) (hdense g)
  exact MeasureTheory.FiniteMeasure.ext_of_forall_integral_eq fun g ↦
    sub_eq_zero.mp (hall_zero g.toContinuousMap)

/-- Separation of probability measures by `weakStarSeqDist` when `Submodule.span ℝ (Set.range f)`
is dense in `C(X, ℝ)` and `∀ j, ‖f j‖ ≤ 1`. -/
theorem weakStarSeqDist_toFiniteMeasure_eq_zero_iff {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    {μ ν : MeasureTheory.ProbabilityMeasure X} :
    weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure = 0 ↔ μ = ν :=
  (weakStarSeqDist_eq_zero_iff hdense hf).trans
    (MeasureTheory.ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective.eq_iff

/-- Open-ball characterization of the weak$^*$ topology on `MeasureTheory.ProbabilityMeasure X` in
terms of `weakStarSeqDist f` when `Submodule.span ℝ (Set.range f)` is dense in `C(X, ℝ)` and
`∀ j, ‖f j‖ ≤ 1`. -/
theorem isOpen_probabilityMeasure_iff_weakStarSeqDist {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    (s : Set (MeasureTheory.ProbabilityMeasure X)) :
    IsOpen s ↔ ∀ μ ∈ s, ∃ ε > 0, ∀ ν : MeasureTheory.ProbabilityMeasure X,
      weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure < ε → ν ∈ s := by
  have hcont_right : ∀ μ : MeasureTheory.ProbabilityMeasure X,
      Continuous (fun ν : MeasureTheory.ProbabilityMeasure X ↦
        weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure) := fun μ ↦
    (continuous_weakStarSeqDist_toFiniteMeasure hf).comp (continuous_const.prodMk continuous_id)
  constructor
  · intro hs μ hμ
    rcases sᶜ.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun ν _ ↦ notMem_compl_iff.mp (hemp ▸ notMem_empty ν)⟩
    · obtain ⟨ν₀, hν₀, hmin⟩ :=
        hs.isClosed_compl.isCompact.exists_isMinOn hne (hcont_right μ).continuousOn
      have hne_μ : μ ≠ ν₀ := fun heq ↦ hν₀ (heq ▸ hμ)
      have hpos : 0 < weakStarSeqDist f μ.toFiniteMeasure ν₀.toFiniteMeasure :=
        lt_of_le_of_ne (weakStarSeqDist_nonneg f _ _)
          (Ne.symm (mt (weakStarSeqDist_toFiniteMeasure_eq_zero_iff hdense hf).mp hne_μ))
      exact ⟨weakStarSeqDist f μ.toFiniteMeasure ν₀.toFiniteMeasure, hpos,
        fun ν hlt ↦ by_contra fun hνs ↦ not_le_of_gt hlt (hmin hνs)⟩
  · intro h
    refine isOpen_iff_forall_mem_open.mpr fun μ hμ ↦ ?_
    obtain ⟨ε, hε, hsub⟩ := h μ hμ
    exact ⟨{ ν | weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure < ε }, hsub,
      isOpen_lt (hcont_right μ) continuous_const, by simpa [weakStarSeqDist_self] using hε⟩

/-- The `MetricSpace` structure on `MeasureTheory.ProbabilityMeasure X` induced by
`weakStarSeqDist f`, whose underlying topological space structure coincides definitionally with the
weak$^*$ topology on `MeasureTheory.ProbabilityMeasure X`. -/
@[instance_reducible]
noncomputable def weakStarSeqMetricSpace {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1) :
    MetricSpace (MeasureTheory.ProbabilityMeasure X) :=
  MetricSpace.ofDistTopology
    (fun μ ν ↦ weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure)
    (fun μ ↦ weakStarSeqDist_self f μ.toFiniteMeasure)
    (fun μ ν ↦ weakStarSeqDist_comm f μ.toFiniteMeasure ν.toFiniteMeasure)
    (fun μ ν κ ↦ weakStarSeqDist_triangle hf μ.toFiniteMeasure ν.toFiniteMeasure κ.toFiniteMeasure)
    (isOpen_probabilityMeasure_iff_weakStarSeqDist hdense hf)
    (fun _ _ h ↦ (weakStarSeqDist_toFiniteMeasure_eq_zero_iff hdense hf).mp h)

/-- The topology induced by `weakStarSeqMetricSpace hdense hf` coincides definitionally with the
weak$^*$ topology on `MeasureTheory.ProbabilityMeasure X`. -/
theorem weakStarSeqMetricSpace_toTopologicalSpace {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1) :
    (weakStarSeqMetricSpace hdense hf).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (MeasureTheory.ProbabilityMeasure X)) :=
  rfl

/-- The distance function of `weakStarSeqMetricSpace hdense hf` evaluates to `weakStarSeqDist f`. -/
theorem weakStarSeqMetricSpace_dist {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    (μ ν : MeasureTheory.ProbabilityMeasure X) :
    @dist _ (weakStarSeqMetricSpace hdense hf).toDist μ ν =
      weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure :=
  rfl

/-- Equivalence between weak$^*$ convergence in `MeasureTheory.ProbabilityMeasure X` and
convergence to `0` in `weakStarSeqDist f` when `Submodule.span ℝ (Set.range f)` is dense in
`C(X, ℝ)` and `∀ j, ‖f j‖ ≤ 1`. -/
theorem tendsto_iff_tendsto_weakStarSeqDist_zero {ι : Type*} {F : Filter ι} {f : ℕ → C(X, ℝ)}
    (hdense : Dense (Submodule.span ℝ (Set.range f) : Set C(X, ℝ))) (hf : ∀ j, ‖f j‖ ≤ 1)
    {μs : ι → MeasureTheory.ProbabilityMeasure X} {μ : MeasureTheory.ProbabilityMeasure X} :
    Tendsto μs F (𝓝 μ) ↔
      Tendsto (fun i ↦ weakStarSeqDist f (μs i).toFiniteMeasure μ.toFiniteMeasure) F (𝓝 0) := by
  let _ : MetricSpace (MeasureTheory.ProbabilityMeasure X) := weakStarSeqMetricSpace hdense hf
  exact tendsto_iff_dist_tendsto_zero

end CompactMetricWeakStar

end WeakStarSeqDist

/-! ### Weyl filter, Weyl Birkhoff averages, and empirical limit sets -/

section WeylFilter

/-- The Weyl filter on `ℕ × ℕ` sending the window length `p.2 - p.1` to `+∞`. -/
def weylFilter : Filter (ℕ × ℕ) :=
  Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop

/-- Definitional equality unfolding `weylFilter`. -/
lemma weylFilter_def :
    weylFilter = Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop :=
  rfl

/-- `weylFilter` is nontrivial (`Filter.NeBot`). -/
instance instNeBotWeylFilter : Filter.NeBot weylFilter := by
  rw [weylFilter_def, Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht
  exact ⟨(0, N), hN N (by simp)⟩

/-- `weylFilter` is countably generated. -/
instance instIsCountablyGeneratedWeylFilter : Filter.IsCountablyGenerated weylFilter :=
  inferInstanceAs (Filter.IsCountablyGenerated (Filter.comap _ Filter.atTop))

/-- Explicit characterization of eventual truth along `weylFilter`. -/
theorem eventually_weylFilter {P : ℕ × ℕ → Prop} :
    (∀ᶠ p in weylFilter, P p) ↔ ∃ N : ℕ, ∀ m n : ℕ, N ≤ n - m → P (m, n) := by
  rw [weylFilter_def, Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun m n hmn ↦ hN (n - m) hmn (m, n) rfl⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun k hk ⟨m, n⟩ hsub ↦ hN m n (hsub ▸ hk)⟩

/-- Along `weylFilter`, strictly positive window length `p.1 < p.2` holds eventually. -/
theorem eventually_lt_weylFilter : ∀ᶠ p : ℕ × ℕ in weylFilter, p.1 < p.2 :=
  eventually_weylFilter.mpr ⟨1, fun _ _ h ↦ by omega⟩

/-- The window length `p.2 - p.1` tends to `atTop` along `weylFilter`. -/
theorem tendsto_sub_weylFilter : Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) weylFilter atTop :=
  tendsto_comap

/-- Embedding `n ↦ (0, n)` tends to `weylFilter` as `n → ∞`. -/
theorem tendsto_zero_left_weylFilter : Tendsto (fun n : ℕ ↦ ((0 : ℕ), n)) atTop weylFilter := by
  rw [weylFilter_def, tendsto_comap_iff]
  exact tendsto_id.congr fun n ↦ (Nat.sub_zero n).symm

/-- Any sequence of pairs `(m i, n i)` with `StrictMono (fun i ↦ n i - m i)` tends to
`weylFilter`. -/
theorem tendsto_weylFilter_of_strictMono_sub {m n : ℕ → ℕ}
    (hmono : StrictMono (fun i ↦ n i - m i)) :
    Tendsto (fun i ↦ (m i, n i)) atTop weylFilter := by
  rw [weylFilter_def, tendsto_comap_iff]
  exact hmono.tendsto_atTop

/-- Sequential extraction from `∃ᶠ p in weylFilter, P p`, producing sequences `m, n : ℕ → ℕ` with
`∀ i, m i < n i` and `StrictMono (fun i ↦ n i - m i)`. -/
theorem exists_strictMono_sub_of_frequently_weylFilter {P : ℕ × ℕ → Prop}
    (h : ∃ᶠ p in weylFilter, P p) :
    ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧ ∀ i, P (m i, n i) := by
  have hfreq : ∀ N : ℕ, ∃ p : ℕ × ℕ, N ≤ p.2 - p.1 ∧ P p := by
    intro N
    by_contra! hall
    exact h (eventually_weylFilter.mpr ⟨N, fun m n hmn ↦ hall (m, n) hmn⟩)
  choose step hstep_le hstep_P using hfreq
  let pseq : ℕ → ℕ × ℕ := fun i ↦
    Nat.rec (step 1) (fun _ prev ↦ step ((prev.2 - prev.1) + 1)) i
  have hpos0 : 1 ≤ (pseq 0).2 - (pseq 0).1 := hstep_le 1
  have hlt_succ : ∀ i, (pseq i).2 - (pseq i).1 < (pseq (i + 1)).2 - (pseq (i + 1)).1 := fun i ↦
    Nat.lt_of_succ_le (hstep_le (((pseq i).2 - (pseq i).1) + 1))
  have hmono : StrictMono (fun i ↦ (pseq i).2 - (pseq i).1) :=
    strictMono_nat_of_lt_succ hlt_succ
  refine ⟨fun i ↦ (pseq i).1, fun i ↦ (pseq i).2, fun i ↦ ?_, hmono, fun i ↦ ?_⟩
  · have hi : 1 ≤ (pseq i).2 - (pseq i).1 := hpos0.trans (hmono.monotone (Nat.zero_le i))
    exact Nat.lt_of_sub_pos hi
  · cases i with
    | zero => exact hstep_P 1
    | succ j => exact hstep_P (((pseq j).2 - (pseq j).1) + 1)

/-- Sequential cluster-point extraction along `weylFilter` in a first-countable space: every
`MapClusterPt x weylFilter u` is the limit of `u (m i, n i)` along sequences with `m i < n i` and
`StrictMono (fun i ↦ n i - m i)`. -/
theorem exists_strictMono_sub_tendsto_of_mapClusterPt_weylFilter {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] {u : ℕ × ℕ → α} {x : α}
    (hx : MapClusterPt x weylFilter u) :
    ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
      Tendsto (fun i ↦ u (m i, n i)) atTop (𝓝 x) := by
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hfreq : ∀ (i N : ℕ), ∃ p : ℕ × ℕ, N ≤ p.2 - p.1 ∧ u p ∈ B i := by
    intro i N
    have hfB : ∃ᶠ p in weylFilter, u p ∈ B i :=
      mapClusterPt_iff_frequently.mp hx (B i) (hB.toHasBasis.mem_of_mem trivial)
    have hev : ∀ᶠ p : ℕ × ℕ in weylFilter, N ≤ p.2 - p.1 :=
      eventually_weylFilter.mpr ⟨N, fun _ _ h ↦ h⟩
    obtain ⟨p, hpB, hpN⟩ := (hfB.and_eventually hev).exists
    exact ⟨p, hpN, hpB⟩
  choose step hstep_le hstep_mem using hfreq
  let pseq : ℕ → ℕ × ℕ := fun i ↦
    Nat.rec (step 0 1) (fun j prev ↦ step (j + 1) ((prev.2 - prev.1) + 1)) i
  have hpos0 : 1 ≤ (pseq 0).2 - (pseq 0).1 := hstep_le 0 1
  have hmono : StrictMono (fun i ↦ (pseq i).2 - (pseq i).1) :=
    strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hstep_le (j + 1) (((pseq j).2 - (pseq j).1) + 1))
  have hmemB : ∀ i, u (pseq i) ∈ B i := fun i ↦ by
    cases i with
    | zero => exact hstep_mem 0 1
    | succ j => exact hstep_mem (j + 1) (((pseq j).2 - (pseq j).1) + 1)
  refine ⟨fun i ↦ (pseq i).1, fun i ↦ (pseq i).2, fun i ↦ ?_, hmono, ?_⟩
  · have hi : 1 ≤ (pseq i).2 - (pseq i).1 := hpos0.trans (hmono.monotone (Nat.zero_le i))
    exact Nat.lt_of_sub_pos hi
  · refine hB.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hB.antitone hj (hmemB j)

end WeylFilter

section WeylAveragesAndMeasures

/-- The Weyl (shifted-window) Birkhoff average $\frac{1}{n - m} \sum_{k=m}^{n-1} f(T^k x)$ of an
observable `f : X → ℝ` along the orbit of `x` over `[m, n)`. -/
noncomputable def weylBirkhoffAverage {X : Type*} (T : X → X) (f : X → ℝ) (m n : ℕ) (x : X) :
    ℝ :=
  ((n - m : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, f (T^[k] x)

/-- Definitional equality unfolding `weylBirkhoffAverage`. -/
lemma weylBirkhoffAverage_def {X : Type*} (T : X → X) (f : X → ℝ) (m n : ℕ) (x : X) :
    weylBirkhoffAverage T f m n x = ((n - m : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, f (T^[k] x) :=
  rfl

@[simp, grind =]
lemma weylBirkhoffAverage_zero_left {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    weylBirkhoffAverage T f 0 n x = birkhoffAverage ℝ T f n x := by
  simp [weylBirkhoffAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]

/-- Shift identity identifying `weylBirkhoffAverage T f m n x` with the standard Birkhoff average
of length `n - m` starting from `T^[m] x`. -/
theorem weylBirkhoffAverage_eq_birkhoffAverage {X : Type*} (T : X → X) (f : X → ℝ)
    (m n : ℕ) (x : X) :
    weylBirkhoffAverage T f m n x = birkhoffAverage ℝ T f (n - m) (T^[m] x) := by
  rw [weylBirkhoffAverage, birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm m k, Function.iterate_add_apply]

/-- Uniform convergence of standard Birkhoff averages to a constant `c` upgrades to uniform
convergence of Weyl Birkhoff averages to `c` along `weylFilter`. -/
theorem tendstoUniformly_weylBirkhoffAverage_of_birkhoffAverage {X : Type*} (T : X → X)
    (f : X → ℝ) {c : ℝ}
    (h : TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) (fun _ ↦ c) atTop) :
    TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylBirkhoffAverage T f p.1 p.2 x) (fun _ ↦ c)
      weylFilter := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  refine eventually_weylFilter.mpr ⟨N, fun m n hmn x ↦ ?_⟩
  rw [weylBirkhoffAverage_eq_birkhoffAverage T f m n x]
  exact hN (n - m) hmn (T^[m] x)

/-- The Weyl empirical probability measure $\frac{1}{n - m} \sum_{k=m}^{n-1} \delta_{T^k x}$ for
`m < n` along the orbit of `x`, defined via `MeasureTheory.occupationProbMeasure` starting from
`T^[m] x` over horizon `(n - m - 1) + 1 = n - m`. -/
noncomputable def weylEmpiricalProbMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (m n : ℕ) : MeasureTheory.ProbabilityMeasure X :=
  MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] (T^[m] x)) (n - m - 1)

/-- Definitional equality unfolding `weylEmpiricalProbMeasure`. -/
lemma weylEmpiricalProbMeasure_def {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (m n : ℕ) :
    weylEmpiricalProbMeasure T x m n =
      MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] (T^[m] x)) (n - m - 1) :=
  rfl

@[simp, grind =]
lemma weylEmpiricalProbMeasure_zero_succ {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (n : ℕ) :
    weylEmpiricalProbMeasure T x 0 (n + 1) =
      MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x) n :=
  rfl

/-- Shift identity relating `weylEmpiricalProbMeasure T x m n` to the unshifted measure starting
at `T^[m] x` over `[0, n - m)`. -/
theorem weylEmpiricalProbMeasure_shift {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) (m n : ℕ) :
    weylEmpiricalProbMeasure T x m n = weylEmpiricalProbMeasure T (T^[m] x) 0 (n - m) :=
  rfl

/-- For `m < n`, the underlying `Measure X` of `weylEmpiricalProbMeasure T x m n` equals
`MeasureTheory.occupationMeasure (fun k ↦ T^[k] (T^[m] x)) (n - m)`. -/
theorem coe_weylEmpiricalProbMeasure_eq_occupationMeasure {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) :
    (weylEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      MeasureTheory.occupationMeasure (fun k ↦ T^[k] (T^[m] x)) (n - m) := by
  rw [weylEmpiricalProbMeasure_def, MeasureTheory.coe_occupationProbMeasure,
    Nat.sub_add_cancel (Nat.sub_pos_of_lt hmn)]

/-- Explicit Dirac-average formula for `(weylEmpiricalProbMeasure T x m n : Measure X)` when
`m < n`. -/
theorem coe_weylEmpiricalProbMeasure_of_lt {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) :
    (weylEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      ((n - m : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.Ico m n, MeasureTheory.Measure.dirac (T^[k] x) := by
  rw [coe_weylEmpiricalProbMeasure_eq_occupationMeasure T x hmn,
    MeasureTheory.occupationMeasure_def, Finset.sum_Ico_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm m k, Function.iterate_add_apply]

/-- Integral of a strongly measurable real-valued function against
`weylEmpiricalProbMeasure T x m n` for `m < n` equals `weylBirkhoffAverage T f m n x`. -/
theorem integral_weylEmpiricalProbMeasure_of_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) {f : X → ℝ}
    (hf : MeasureTheory.StronglyMeasurable f) :
    ∫ y, f y ∂(weylEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      weylBirkhoffAverage T f m n x := by
  rw [coe_weylEmpiricalProbMeasure_eq_occupationMeasure T x hmn,
    MeasureTheory.integral_occupationMeasure_real_of_stronglyMeasurable _ _ hf,
    weylBirkhoffAverage_eq_birkhoffAverage T f m n x, birkhoffAverage, birkhoffSum,
    smul_eq_mul]

/-- Integral of any real-valued function against `weylEmpiricalProbMeasure T x m n` (`m < n`) on a
space with measurable singletons equals `weylBirkhoffAverage T f m n x`. -/
theorem integral_weylEmpiricalProbMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : X → X) (x : X) {m n : ℕ} (hmn : m < n) (f : X → ℝ) :
    ∫ y, f y ∂(weylEmpiricalProbMeasure T x m n : MeasureTheory.Measure X) =
      weylBirkhoffAverage T f m n x := by
  rw [coe_weylEmpiricalProbMeasure_eq_occupationMeasure T x hmn,
    MeasureTheory.integral_occupationMeasure, weylBirkhoffAverage_eq_birkhoffAverage T f m n x,
    birkhoffAverage, birkhoffSum, smul_eq_mul]

end WeylAveragesAndMeasures

section LimitSets

/-- The Cesàro empirical limit set $V_T(x)$ consisting of all weak$^*$ limits of subsequences of
empirical probability measures along the forward orbit of `x`. -/
def empiricalLimitSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | ∃ n : ℕ → ℕ, StrictMono n ∧
    Filter.Tendsto (fun i ↦ MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x) (n i))
      Filter.atTop (𝓝 μ) }

/-- Definitional equality unfolding `empiricalLimitSet`. -/
lemma empiricalLimitSet_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    empiricalLimitSet T x =
      { μ | ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun i ↦ MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x) (n i))
          Filter.atTop (𝓝 μ) } :=
  rfl

@[simp, grind =]
lemma mem_empiricalLimitSet_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ empiricalLimitSet T x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun i ↦ MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x) (n i))
          Filter.atTop (𝓝 μ) :=
  Iff.rfl

/-- The Weyl empirical limit set $\widetilde{V}_T(x)$ consisting of all weak$^*$ limits of shifted
empirical probability measures along sequences `(m_i, n_i)` with `m_i < n_i` and
`n_i - m_i` strictly increasing. -/
def weylEmpiricalLimitSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    Set (MeasureTheory.ProbabilityMeasure X) :=
  { μ | ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
    Filter.Tendsto (fun i ↦ weylEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) }

/-- Definitional equality unfolding `weylEmpiricalLimitSet`. -/
lemma weylEmpiricalLimitSet_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    weylEmpiricalLimitSet T x =
      { μ | ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
        Filter.Tendsto (fun i ↦ weylEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) } :=
  rfl

@[simp, grind =]
lemma mem_weylEmpiricalLimitSet_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ weylEmpiricalLimitSet T x ↔
      ∃ m n : ℕ → ℕ, (∀ i, m i < n i) ∧ StrictMono (fun i ↦ n i - m i) ∧
        Filter.Tendsto (fun i ↦ weylEmpiricalProbMeasure T x (m i) (n i)) Filter.atTop (𝓝 μ) :=
  Iff.rfl

/-- Every Cesàro empirical limit measure in $V_T(x)$ belongs to the Weyl empirical limit set
$\widetilde{V}_T(x)$. -/
theorem empiricalLimitSet_subset_weylEmpiricalLimitSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) (x : X) :
    empiricalLimitSet T x ⊆ weylEmpiricalLimitSet T x := by
  rintro μ ⟨n, hn_mono, hn_lim⟩
  refine ⟨fun _ ↦ 0, fun i ↦ n i + 1, fun i ↦ Nat.succ_pos (n i), ?_, ?_⟩
  · intro i j hij
    simpa using Nat.add_lt_add_right (hn_mono hij) 1
  · simpa only [weylEmpiricalProbMeasure_zero_succ] using hn_lim

/-- A point `x : X` is *quasi-generic* for a probability measure `μ` under `T` if
`μ ∈ empiricalLimitSet T x`. -/
def IsQuasiGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    Prop :=
  μ ∈ empiricalLimitSet T x

/-- Definitional equality unfolding `IsQuasiGenericPoint`. -/
lemma isQuasiGenericPoint_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) (μ : MeasureTheory.ProbabilityMeasure X) :
    IsQuasiGenericPoint T x μ = (μ ∈ empiricalLimitSet T x) :=
  rfl

@[simp, grind =]
lemma isQuasiGenericPoint_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X} :
    IsQuasiGenericPoint T x μ ↔ μ ∈ empiricalLimitSet T x :=
  Iff.rfl

/-- Every generic point for `μ` under `T` is quasi-generic for `μ`. -/
theorem IsGenericPoint.isQuasiGenericPoint {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : MeasureTheory.ProbabilityMeasure X}
    (h : IsGenericPoint T x μ) :
    IsQuasiGenericPoint T x μ :=
  ⟨id, strictMono_id, isGenericPoint_iff.mp h⟩

end LimitSets

/-! ### Empirical limit set chain, ergodic generic points, and Oxtoby–Weyl unique ergodicity -/

section CompactMetricLimitSets

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel space, `μ ∈ empiricalLimitSet T x` is equivalent to `μ` being a
filter cluster point of `occupationProbMeasure (fun k ↦ T^[k] x)` along `atTop`. -/
theorem mem_empiricalLimitSet_iff_mapClusterPt {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ empiricalLimitSet T x ↔
      MapClusterPt μ atTop (MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x)) := by
  constructor
  · rintro ⟨n, hn_mono, hn_lim⟩
    exact mapClusterPt_comp.mp (hn_lim.mapClusterPt)
      |>.mono (Filter.map_mono hn_mono.tendsto_atTop)
  · intro hcl
    exact hcl.tendsto_subseq

/-- On a compact metric Borel space, `μ ∈ weylEmpiricalLimitSet T x` is equivalent to `μ` being a
filter cluster point of `weylEmpiricalProbMeasure T x` along `weylFilter`. -/
theorem mem_weylEmpiricalLimitSet_iff_mapClusterPt {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ weylEmpiricalLimitSet T x ↔
      MapClusterPt μ weylFilter (fun p : ℕ × ℕ ↦ weylEmpiricalProbMeasure T x p.1 p.2) := by
  constructor
  · rintro ⟨m, n, -, hmono, hlim⟩
    have hmap : Tendsto (fun i ↦ (m i, n i)) atTop weylFilter :=
      tendsto_weylFilter_of_strictMono_sub hmono
    exact (mapClusterPt_comp (φ := fun i ↦ (m i, n i))
      (u := fun p : ℕ × ℕ ↦ weylEmpiricalProbMeasure T x p.1 p.2)).mp hlim.mapClusterPt
      |>.mono (Filter.map_mono hmap)
  · intro hcl
    exact exists_strictMono_sub_tendsto_of_mapClusterPt_weylFilter hcl

/-- On a compact metric Borel space, `empiricalLimitSet T x` is nonempty for every `x : X`. -/
theorem empiricalLimitSet_nonempty (T : X → X) (x : X) :
    (empiricalLimitSet T x).Nonempty := by
  obtain ⟨μ, n, hn_mono, hn_lim⟩ :=
    CompactSpace.tendsto_subseq (MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x))
  exact ⟨μ, n, hn_mono, hn_lim⟩

/-- On a compact metric Borel space, `weylEmpiricalLimitSet T x` is nonempty for every `x : X`. -/
theorem weylEmpiricalLimitSet_nonempty (T : X → X) (x : X) :
    (weylEmpiricalLimitSet T x).Nonempty :=
  (empiricalLimitSet_nonempty T x).mono (empiricalLimitSet_subset_weylEmpiricalLimitSet T x)

/-- On a compact metric Borel space, `empiricalLimitSet T x` is weak$^*$-closed. -/
theorem isClosed_empiricalLimitSet (T : X → X) (x : X) :
    IsClosed (empiricalLimitSet T x) := by
  have heq : empiricalLimitSet T x =
      { μ | ClusterPt μ
        (Filter.map (MeasureTheory.occupationProbMeasure (fun k ↦ T^[k] x)) atTop) } := by
    ext μ
    exact mem_empiricalLimitSet_iff_mapClusterPt
  rw [heq]
  exact isClosed_setOfPred_clusterPt

@[simp]
theorem closure_empiricalLimitSet (T : X → X) (x : X) :
    closure (empiricalLimitSet T x) = empiricalLimitSet T x :=
  (isClosed_empiricalLimitSet T x).closure_eq

/-- On a compact metric Borel space, `weylEmpiricalLimitSet T x` is weak$^*$-closed. -/
theorem isClosed_weylEmpiricalLimitSet (T : X → X) (x : X) :
    IsClosed (weylEmpiricalLimitSet T x) := by
  have heq : weylEmpiricalLimitSet T x =
      { μ | ClusterPt μ
        (Filter.map (fun p : ℕ × ℕ ↦ weylEmpiricalProbMeasure T x p.1 p.2) weylFilter) } := by
    ext μ
    exact mem_weylEmpiricalLimitSet_iff_mapClusterPt
  rw [heq]
  exact isClosed_setOfPred_clusterPt

@[simp]
theorem closure_weylEmpiricalLimitSet (T : X → X) (x : X) :
    closure (weylEmpiricalLimitSet T x) = weylEmpiricalLimitSet T x :=
  (isClosed_weylEmpiricalLimitSet T x).closure_eq

/-- For a continuous map `T : X → X` on a compact metric Borel space, every Weyl empirical limit
measure in `weylEmpiricalLimitSet T x` is `T`-invariant. -/
theorem weylEmpiricalLimitSet_subset_invariantProbMeasures {T : X → X} (hT : Continuous T)
    (x : X) :
    weylEmpiricalLimitSet T x ⊆ invariantProbMeasures T := by
  intro μ hμ
  have hcl : MapClusterPt μ weylFilter
      (fun p : ℕ × ℕ ↦ weylEmpiricalProbMeasure T x p.1 p.2) :=
    mem_weylEmpiricalLimitSet_iff_mapClusterPt.mp hμ
  have hint_eq : ∀ g : X →ᵇ ℝ,
      ∫ y, (g ∘ T) y ∂(μ : MeasureTheory.Measure X) =
        ∫ y, g y ∂(μ : MeasureTheory.Measure X) := by
    intro g
    refine MeasureTheory.ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt
      hT hcl (g := g) ?_
    have hbound_ev : ∀ᶠ p : ℕ × ℕ in weylFilter,
        ‖(∫ y, (g ∘ T) y ∂(weylEmpiricalProbMeasure T x p.1 p.2 : MeasureTheory.Measure X)) -
          ∫ y, g y ∂(weylEmpiricalProbMeasure T x p.1 p.2 : MeasureTheory.Measure X)‖ ≤
          (2 * ‖g‖) / ((p.2 - p.1 : ℕ) : ℝ) := by
      filter_upwards [eventually_lt_weylFilter] with ⟨m, n⟩ hmn
      have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmn)
      rw [integral_weylEmpiricalProbMeasure T x hmn (g ∘ T),
        integral_weylEmpiricalProbMeasure T x hmn g,
        weylBirkhoffAverage, weylBirkhoffAverage, ← mul_sub, ← Finset.sum_sub_distrib]
      have htel : ∑ k ∈ Finset.Ico m n, ((g ∘ T) (T^[k] x) - g (T^[k] x)) =
          g (T^[n] x) - g (T^[m] x) := by
        have hcongr : ∑ k ∈ Finset.Ico m n, ((g ∘ T) (T^[k] x) - g (T^[k] x)) =
            ∑ k ∈ Finset.Ico m n, (g (T^[k + 1] x) - g (T^[k] x)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Function.comp_apply, Function.iterate_succ_apply']
        rw [hcongr]
        exact Finset.sum_Ico_sub (fun k ↦ g (T^[k] x)) hmn.le
      rw [htel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have h1 : |g (T^[n] x)| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _
      have h2 : |g (T^[m] x)| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _
      linarith [abs_sub (g (T^[n] x)) (g (T^[m] x))]
    have hzero : Tendsto (fun p : ℕ × ℕ ↦ (2 * ‖g‖) / ((p.2 - p.1 : ℕ) : ℝ))
        weylFilter (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_sub_weylFilter)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev hzero)
  refine ⟨hT.measurable, ?_⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [MeasureTheory.integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact hint_eq g

/-- Every Cesàro empirical limit measure in `empiricalLimitSet T x` is `T`-invariant when `T` is
continuous on a compact metric Borel space. -/
theorem empiricalLimitSet_subset_invariantProbMeasures {T : X → X} (hT : Continuous T) (x : X) :
    empiricalLimitSet T x ⊆ invariantProbMeasures T :=
  (empiricalLimitSet_subset_weylEmpiricalLimitSet T x).trans
    (weylEmpiricalLimitSet_subset_invariantProbMeasures hT x)

/-- Combined invariance and closure chain $\emptyset \neq V_T(x) = \overline{V_T(x)} \subseteq
\widetilde{V}_T(x) = \overline{\widetilde{V}_T(x)} \subseteq M_T(X)$ for a continuous map `T` on a
compact metric Borel space. -/
theorem empiricalLimitSet_chain {T : X → X} (hT : Continuous T) (x : X) :
    (empiricalLimitSet T x).Nonempty ∧
    closure (empiricalLimitSet T x) = empiricalLimitSet T x ∧
    empiricalLimitSet T x ⊆ weylEmpiricalLimitSet T x ∧
    closure (weylEmpiricalLimitSet T x) = weylEmpiricalLimitSet T x ∧
    weylEmpiricalLimitSet T x ⊆ invariantProbMeasures T :=
  ⟨empiricalLimitSet_nonempty T x,
    closure_empiricalLimitSet T x,
    empiricalLimitSet_subset_weylEmpiricalLimitSet T x,
    closure_weylEmpiricalLimitSet T x,
    weylEmpiricalLimitSet_subset_invariantProbMeasures hT x⟩

/-- On a compact metric Borel space, `empiricalLimitSet T x = {μ}` holds if and only if `x` is a
generic point for `μ` under `T`. -/
@[simp]
theorem empiricalLimitSet_eq_singleton_iff_isGenericPoint {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    empiricalLimitSet T x = {μ} ↔ IsGenericPoint T x μ := by
  rw [isGenericPoint_iff]
  constructor
  · intro h
    refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_
    have hmem : ν ∈ empiricalLimitSet T x := mem_empiricalLimitSet_iff_mapClusterPt.mpr hν
    exact Set.mem_singleton_iff.mp (h ▸ hmem)
  · intro h
    refine Set.ext fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩
    · rcases hν with ⟨n, hn_mono, hn_lim⟩
      exact Set.mem_singleton_iff.mpr
        (tendsto_nhds_unique hn_lim (h.comp hn_mono.tendsto_atTop))
    · rw [Set.mem_singleton_iff.mp hν]
      exact ⟨id, strictMono_id, h⟩

/-- On a compact metric Borel space, `weylEmpiricalLimitSet T x = {μ}` holds if and only if
`weylEmpiricalProbMeasure T x p.1 p.2` converges weak$^*$ to `μ` along `weylFilter`. -/
theorem weylEmpiricalLimitSet_eq_singleton_iff_tendsto {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    weylEmpiricalLimitSet T x = {μ} ↔
      Tendsto (fun p : ℕ × ℕ ↦ weylEmpiricalProbMeasure T x p.1 p.2) weylFilter (𝓝 μ) := by
  constructor
  · intro h
    refine tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ ?_
    have hmem : ν ∈ weylEmpiricalLimitSet T x :=
      mem_weylEmpiricalLimitSet_iff_mapClusterPt.mpr hν
    exact Set.mem_singleton_iff.mp (h ▸ hmem)
  · intro h
    refine Set.ext fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩
    · rcases hν with ⟨m, n, -, hmono, hlim⟩
      have hlim' : Tendsto (fun i ↦ weylEmpiricalProbMeasure T x (m i) (n i)) atTop (𝓝 μ) :=
        (h.comp (tendsto_weylFilter_of_strictMono_sub hmono)).congr fun _ ↦ rfl
      exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hlim hlim')
    · rw [Set.mem_singleton_iff.mp hν]
      have hmono0 : StrictMono (fun i : ℕ ↦ (i + 1) - 0) :=
        fun i j hij ↦ Nat.add_lt_add_right hij 1
      have hlim0 : Tendsto (fun i ↦ weylEmpiricalProbMeasure T x 0 (i + 1)) atTop (𝓝 μ) :=
        (h.comp (tendsto_weylFilter_of_strictMono_sub hmono0)).congr fun _ ↦ rfl
      exact ⟨fun _ ↦ 0, fun i ↦ i + 1, fun i ↦ Nat.succ_pos i, hmono0, hlim0⟩

/-- For any `μ ∈ ergodicProbMeasures T` on a compact metric Borel space, `μ`-almost every point is
generic for `μ`. -/
theorem ae_isGenericPoint_of_mem_ergodicProbMeasures {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    ∀ᵐ x ∂(μ : MeasureTheory.Measure X), IsGenericPoint T x μ :=
  ae_isGenericPoint_of_ergodic hμ

/-- For an ergodic Borel probability measure `μ` on a compact metric space,
`empiricalLimitSet T x = {μ}` holds for `μ`-almost every `x : X`. -/
theorem ae_empiricalLimitSet_eq_singleton_of_ergodic {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : Ergodic T (μ : MeasureTheory.Measure X)) :
    ∀ᵐ x ∂(μ : MeasureTheory.Measure X), empiricalLimitSet T x = {μ} := by
  filter_upwards [ae_isGenericPoint_of_ergodic hμ] with x hx
  exact empiricalLimitSet_eq_singleton_iff_isGenericPoint.mpr hx

/-- For any `μ ∈ ergodicProbMeasures T` on a compact metric Borel space,
`empiricalLimitSet T x = {μ}` holds for `μ`-almost every `x : X`. -/
theorem ae_empiricalLimitSet_eq_singleton_of_mem_ergodicProbMeasures {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    ∀ᵐ x ∂(μ : MeasureTheory.Measure X), empiricalLimitSet T x = {μ} :=
  ae_empiricalLimitSet_eq_singleton_of_ergodic hμ

/-- Three-way characterization of unique ergodicity via singleton empirical limit sets $V_T(x)$
and $\widetilde{V}_T(x)$ for a continuous map `T` on a compact metric Borel space:
1. `T` is uniquely ergodic;
2. there exists `μ ∈ invariantProbMeasures T` such that `empiricalLimitSet T x = {μ}` for all `x`;
3. there exists `μ ∈ invariantProbMeasures T` such that `weylEmpiricalLimitSet T x = {μ}` for all
   `x`. -/
theorem isUniquelyErgodic_empiricalLimitSet_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [MeasureTheory.IsUniquelyErgodic T,
        ∃ μ ∈ invariantProbMeasures T, ∀ x : X, empiricalLimitSet T x = {μ},
        ∃ μ ∈ invariantProbMeasures T, ∀ x : X, weylEmpiricalLimitSet T x = {μ}] := by
  tfae_have 1 → 3 := by
    intro hue
    obtain ⟨μ, hμ⟩ := isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton.mp hue
    have hμ_inv : μ ∈ invariantProbMeasures T := hμ.symm ▸ Set.mem_singleton μ
    refine ⟨μ, hμ_inv, fun x ↦ ?_⟩
    have hsub : weylEmpiricalLimitSet T x ⊆ {μ} :=
      hμ ▸ weylEmpiricalLimitSet_subset_invariantProbMeasures hT x
    obtain ⟨ν, hν⟩ := weylEmpiricalLimitSet_nonempty T x
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hν) ▸ hν))
  tfae_have 3 → 2 := by
    rintro ⟨μ, hμ, hweyl⟩
    refine ⟨μ, hμ, fun x ↦ ?_⟩
    have hsub : empiricalLimitSet T x ⊆ {μ} :=
      hweyl x ▸ empiricalLimitSet_subset_weylEmpiricalLimitSet T x
    obtain ⟨ν, hν⟩ := empiricalLimitSet_nonempty T x
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hν) ▸ hν))
  tfae_have 2 → 1 := by
    rintro ⟨μ, -, hemp⟩
    have : Nonempty X := μ.nonempty
    obtain ⟨ν₀, hν₀⟩ := ergodicProbMeasures_nonempty hT
    rw [isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton hT]
    refine ⟨μ, ?_⟩
    have hall : ∀ ν ∈ ergodicProbMeasures T, ν = μ := by
      intro ν hν
      obtain ⟨x, hx⟩ := (ae_empiricalLimitSet_eq_singleton_of_mem_ergodicProbMeasures hν).exists
      have hsingle : ({ν} : Set (MeasureTheory.ProbabilityMeasure X)) = {μ} :=
        hx.symm.trans (hemp x)
      exact Set.singleton_eq_singleton_iff.mp hsingle
    have hμ_eq : ν₀ = μ := hall ν₀ hν₀
    exact Set.ext fun ν ↦ ⟨fun hν ↦ Set.mem_singleton_iff.mpr (hall ν hν),
      fun hν ↦ Set.mem_singleton_iff.mp hν ▸ hμ_eq ▸ hν₀⟩
  tfae_finish

end CompactMetricLimitSets

section OxtobyWeylTheorem

/-- Uniform Weyl Birkhoff convergence for uniquely ergodic continuous maps on compact Hausdorff
Borel spaces: for every `f : C(X, ℝ)`, `weylBirkhoffAverage T f p.1 p.2` converges uniformly on `X`
along `weylFilter` to `∫ y, f y ∂hue.uniqueErgodicMeasure`. -/
theorem tendstoUniformly_weylBirkhoffAverage_integral {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) (f : C(X, ℝ)) :
    TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylBirkhoffAverage T f p.1 p.2 x)
      (fun _ ↦ ∫ y, f y ∂hue.uniqueErgodicMeasure) weylFilter :=
  tendstoUniformly_weylBirkhoffAverage_of_birkhoffAverage T f
    (@MeasureTheory.IsUniquelyErgodic.tendstoUniformly_birkhoffAverage_integral
      X _ _ _ _ _ hue.nonempty T hT hue f)

/-- Limit identification for pointwise Cesàro Birkhoff convergence under unique ergodicity: if
`birkhoffAverage ℝ T f n x → c` for all `x : X`, then `c = ∫ y, f y ∂hue.uniqueErgodicMeasure`. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendsto_birkhoffAverage {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)}
    {c : ℝ} (hc : ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure := by
  obtain ⟨x₀⟩ := hue.nonempty
  exact tendsto_nhds_unique (hc x₀)
    ((@MeasureTheory.IsUniquelyErgodic.tendstoUniformly_birkhoffAverage_integral
      X _ _ _ _ _ ⟨x₀⟩ T hT hue f).tendsto_at x₀)

/-- Limit identification for uniform Cesàro Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_birkhoffAverage {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)}
    {c : ℝ}
    (hc : TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) (fun _ ↦ c) atTop) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  eq_integral_uniqueErgodicMeasure_of_tendsto_birkhoffAverage hT hue fun x ↦ hc.tendsto_at x

/-- Limit identification for pointwise Weyl Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendsto_weylBirkhoffAverage {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)}
    {c : ℝ}
    (hc : ∀ x : X, Tendsto (fun p : ℕ × ℕ ↦ weylBirkhoffAverage T f p.1 p.2 x) weylFilter (𝓝 c)) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure := by
  refine eq_integral_uniqueErgodicMeasure_of_tendsto_birkhoffAverage hT hue fun x ↦ ?_
  simpa only [Function.comp_def, weylBirkhoffAverage_zero_left] using
    (hc x).comp tendsto_zero_left_weylFilter

/-- Limit identification for uniform Weyl Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_weylBirkhoffAverage {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)}
    {c : ℝ}
    (hc : TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylBirkhoffAverage T f p.1 p.2 x)
      (fun _ ↦ c) weylFilter) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  eq_integral_uniqueErgodicMeasure_of_tendsto_weylBirkhoffAverage hT hue fun x ↦ hc.tendsto_at x

/-- **Oxtoby–Weyl seven-way characterization of unique ergodicity**: for a continuous self-map
`T : X → X` on a nonempty compact metric Borel space `X`, the following seven assertions are
equivalent:
1. `T` is uniquely ergodic;
2. there exists `μ ∈ invariantProbMeasures T` such that `birkhoffAverage ℝ T f n x` converges to
   `∫ y, f y ∂μ` as `n → ∞` for every `f : C(X, ℝ)` and `x : X`;
3. for every `f : C(X, ℝ)`, `birkhoffAverage ℝ T f n` converges pointwise on `X` to a constant;
4. for every `f : C(X, ℝ)`, `birkhoffAverage ℝ T f n` converges uniformly on `X` to a constant;
5. there exists `μ ∈ invariantProbMeasures T` such that `weylBirkhoffAverage T f p.1 p.2 x`
   converges along `weylFilter` to `∫ y, f y ∂μ` for every `f : C(X, ℝ)` and `x : X`;
6. for every `f : C(X, ℝ)`, `weylBirkhoffAverage T f p.1 p.2` converges pointwise on `X` along
   `weylFilter` to a constant;
7. for every `f : C(X, ℝ)`, `weylBirkhoffAverage T f p.1 p.2` converges uniformly on `X` along
   `weylFilter` to a constant. -/
theorem isUniquelyErgodic_cesaro_weyl_tfae {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] {T : X → X} (hT : Continuous T) :
    List.TFAE
      [MeasureTheory.IsUniquelyErgodic T,
        ∃ μ ∈ invariantProbMeasures T, ∀ (f : C(X, ℝ)) (x : X),
          Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
            (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) (fun _ ↦ c) atTop,
        ∃ μ ∈ invariantProbMeasures T, ∀ (f : C(X, ℝ)) (x : X),
          Tendsto (fun p : ℕ × ℕ ↦ weylBirkhoffAverage T f p.1 p.2 x) weylFilter
            (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          ∀ x : X, Tendsto (fun p : ℕ × ℕ ↦ weylBirkhoffAverage T f p.1 p.2 x) weylFilter (𝓝 c),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylBirkhoffAverage T f p.1 p.2 x)
            (fun _ ↦ c) weylFilter] := by
  tfae_have 1 → 4 := fun hue f ↦
    ⟨∫ y, f y ∂hue.uniqueErgodicMeasure, hue.tendstoUniformly_birkhoffAverage_integral hT f⟩
  tfae_have 4 → 7 := fun h f ↦
    let ⟨c, hc⟩ := h f
    ⟨c, tendstoUniformly_weylBirkhoffAverage_of_birkhoffAverage T f hc⟩
  tfae_have 7 → 6 := fun h f ↦
    let ⟨c, hc⟩ := h f
    ⟨c, fun x ↦ hc.tendsto_at x⟩
  tfae_have 6 → 3 := fun h f ↦
    let ⟨c, hc⟩ := h f
    ⟨c, fun x ↦ by
      simpa only [Function.comp_def, weylBirkhoffAverage_zero_left] using
        (hc x).comp tendsto_zero_left_weylFilter⟩
  tfae_have 3 → 1 := (MeasureTheory.isUniquelyErgodic_iff_forall_tendsto_birkhoffAverage hT).mpr
  tfae_have 1 → 5 := fun hue ↦
    ⟨⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩,
      hue.measurePreserving_uniqueErgodicMeasure,
      fun f x ↦ (tendstoUniformly_weylBirkhoffAverage_integral hT hue f).tendsto_at x⟩
  tfae_have 5 → 2 := fun ⟨μ, hμ, hconv⟩ ↦
    ⟨μ, hμ, fun f x ↦ by
      simpa only [Function.comp_def, weylBirkhoffAverage_zero_left] using
        (hconv f x).comp tendsto_zero_left_weylFilter⟩
  tfae_have 2 → 3 := fun ⟨μ, _, hconv⟩ f ↦
    ⟨∫ y, f y ∂(μ : MeasureTheory.Measure X), hconv f⟩
  tfae_finish

end OxtobyWeylTheorem

end Papers.arxiv_2502_04610

end
