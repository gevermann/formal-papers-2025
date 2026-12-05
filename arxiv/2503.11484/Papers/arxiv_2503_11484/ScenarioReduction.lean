module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2503_11484.Defs

import Mathlib.Topology.Order.Compact

/-!
# Scenario Reduction Bounds and Approximation Guarantees

This module formalizes Section 2 of Kevin-Martin Aigner, Sebastian Denzler, Frauke Liers,
Sebastian Pokutta, and Kartikey Sharma, *Scenario Reduction for Distributionally Robust
Optimization* (`arXiv:2503.11484`), under standard Lean axioms:

1. **Positive cluster scaling factors on compact scenario sets**: for any compact strictly positive
   scenario set $\mathcal{S} \subseteq \mathbb{R}^m_{>0}$, finite partition
   $(\mathcal{S}_j)_{j \in J}$, and strictly positive representatives $(\tilde{s}_j)_{j \in J}$,
   there exist $\alpha, \beta > 0$ satisfying $s \le \alpha \tilde{s}_j$ and
   $\tilde{s}_j \le \beta s$ for every $j \in J$ and $s \in \mathcal{S}_j$, with
   $\alpha \beta \ge 1$ whenever $\mathcal{S}$ and $m$ are nonempty.
2. **Continuous measure-theoretic DRO $(\alpha \beta)$-approximation**: partitioning the Bochner
   integral over $(\mathcal{S}_j)_{j \in J}$, bounding cluster integrals via `aggProbVec` and
   `reducedMeasureAmbiguitySet`, and proving that every reduced DRO solution yields an
   $(\alpha \beta)$-approximation of the continuous DRO problem.
3. **Discrete DRO counterpart and degree-$\gamma$ positive subhomogeneity**: reusable cluster-cost
   scaling across `reducedDiscreteAmbiguitySet` without boundedness side conditions, discrete
   $(\alpha \beta)$-approximation, and $(\alpha \beta)^\gamma$ bounds for objectives satisfying
   `IsDegreePosSubhomogeneous` of degree $\gamma$.
4. **Intended-domain non-vacuity witness**: an explicit two-dimensional, four-scenario, two-cluster
   instance with a non-singleton box ambiguity set and nonnegative linear objective jointly
   inhabiting all hypotheses of the discrete approximation theorems with $1 < \alpha \beta$.

## Main declarations

- `Papers.arxiv_2503_11484.exists_upper_scaling_of_isCompact`,
  `Papers.arxiv_2503_11484.exists_lower_scaling_of_isCompact`,
  `Papers.arxiv_2503_11484.exists_scenario_bounds_of_isCompact`,
  `Papers.arxiv_2503_11484.one_le_mul_of_scenario_bounds`.
- `Papers.arxiv_2503_11484.integral_eq_sum_setIntegral_of_partition`,
  `Papers.arxiv_2503_11484.expectedCost_le_mul_aggProbVec`,
  `Papers.arxiv_2503_11484.mul_aggProbVec_le_expectedCost`,
  `Papers.arxiv_2503_11484.droWorstCase_le_mul_of_reduced_solution`,
  `Papers.arxiv_2503_11484.isDROApproximation_of_isMinOn_reducedDROObj`.
- `Papers.arxiv_2503_11484.discreteDROWorstCase_le_mul_of_cluster_bounds`,
  `Papers.arxiv_2503_11484.discreteDROWorstCase_le_mul_of_reduced_solution`,
  `Papers.arxiv_2503_11484.isDiscreteDROApproximation_of_isMinOn_reducedDROObj`,
  `Papers.arxiv_2503_11484.droWorstCase_le_rpow_mul_of_degree`,
  `Papers.arxiv_2503_11484.discreteDROWorstCase_le_rpow_mul_of_degree`.
- `Papers.arxiv_2503_11484.exists_discrete_scenario_reduction_witness`.

## Source correspondence

- `2_Scenario_reduction.tex`:
  - Lemma 2.3 (`\label{assump:scenario_bounds}`, lines 91–126):
    `exists_upper_scaling_of_isCompact`, `exists_lower_scaling_of_isCompact`,
    `exists_scenario_bounds_of_isCompact`, `one_le_mul_of_scenario_bounds`.
  - Theorem 2.4 (`\label{thm:abapprox}`, lines 169–221):
    `integral_eq_sum_setIntegral_of_partition`, `expectedCost_le_mul_aggProbVec`,
    `mul_aggProbVec_le_expectedCost`, `droWorstCase_le_mul_of_reduced_solution`,
    `isDROApproximation_of_isMinOn_reducedDROObj`.
  - Remark 1(1) (lines 225–226):
    `discreteDROWorstCase_le_mul_of_cluster_bounds`,
    `discreteDROWorstCase_le_mul_of_reduced_solution`,
    `isDiscreteDROApproximation_of_isMinOn_reducedDROObj`.
  - Remark 1(2) (lines 227–228):
    `droWorstCase_le_rpow_mul_of_degree`, `isDROApproximation_rpow_of_isMinOn_reducedDROObj`,
    `discreteDROWorstCase_le_rpow_mul_of_degree`,
    `isDiscreteDROApproximation_rpow_of_isMinOn_reducedDROObj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_11484

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Positive Scaling Factors on Compact Scenario Sets -/

section ScenarioBounds

/-- On a compact strictly positive scenario set `S ⊆ ℝ^m` partitioned by `part : J → Set (m → ℝ)`
with strictly positive cluster representatives `sTilde : J → m → ℝ`, there exists `α > 0` such that
`s ≤ α • sTilde j` for every cluster `j` and every `s ∈ part j`. -/
theorem exists_upper_scaling_of_isCompact {m J : Type*} [Finite m] [Finite J]
    {S : Set (m → ℝ)} (hS_comp : IsCompact S) (hS_pos : IsStrictlyPosScenarioSet S)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    {sTilde : J → m → ℝ} (hsTilde : ∀ j, IsStrictlyPosVec (sTilde j)) :
    ∃ α : ℝ, 0 < α ∧ ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype J := Fintype.ofFinite J
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, zero_lt_one, fun j s hs ↦ False.elim (hpart.subset j hs)⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨1, zero_lt_one, fun _ _ _ i ↦ hm.elim i⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨1, zero_lt_one, fun j ↦ hJ.elim j⟩
  have ⟨i₀⟩ := hm
  have ⟨j₀⟩ := hJ
  have hmax : ∀ i : m, ∃ u : ℝ, 0 < u ∧ ∀ s ∈ S, s i ≤ u := fun i ↦ by
    obtain ⟨u, ⟨s₀, hs₀, rfl⟩, hu⟩ :=
      (hS_comp.image (continuous_apply i)).exists_isGreatest (hS_ne.image _)
    exact ⟨s₀ i, isStrictlyPosVec_iff.mp (isStrictlyPosScenarioSet_iff.mp hS_pos s₀ hs₀) i,
      fun s hs ↦ hu ⟨s, hs, rfl⟩⟩
  choose sBar hsBar_pos hsBar_ge using hmax
  let αCluster : J → ℝ := fun j ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ sBar i / sTilde j i)
  let α : ℝ := Finset.univ.sup' Finset.univ_nonempty αCluster
  have hpos₀ : 0 < sBar i₀ / sTilde j₀ i₀ :=
    div_pos (hsBar_pos i₀) (isStrictlyPosVec_iff.mp (hsTilde j₀) i₀)
  have hα_pos : 0 < α := hpos₀.trans_le
    ((Finset.le_sup' (fun i : m ↦ sBar i / sTilde j₀ i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' αCluster (Finset.mem_univ j₀)))
  refine ⟨α, hα_pos, fun j s hs i ↦ (hsBar_ge i s (hpart.subset j hs)).trans ?_⟩
  exact (div_le_iff₀ (isStrictlyPosVec_iff.mp (hsTilde j) i)).mp
    ((Finset.le_sup' (fun i' : m ↦ sBar i' / sTilde j i') (Finset.mem_univ i)).trans
      (Finset.le_sup' αCluster (Finset.mem_univ j)))

/-- On a compact strictly positive scenario set `S ⊆ ℝ^m` partitioned by `part : J → Set (m → ℝ)`
with strictly positive cluster representatives `sTilde : J → m → ℝ`, there exists `β > 0` such that
`sTilde j ≤ β • s` for every cluster `j` and every `s ∈ part j`. -/
theorem exists_lower_scaling_of_isCompact {m J : Type*} [Finite m] [Finite J]
    {S : Set (m → ℝ)} (hS_comp : IsCompact S) (hS_pos : IsStrictlyPosScenarioSet S)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    {sTilde : J → m → ℝ} (hsTilde : ∀ j, IsStrictlyPosVec (sTilde j)) :
    ∃ β : ℝ, 0 < β ∧ ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype J := Fintype.ofFinite J
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, zero_lt_one, fun j s hs ↦ False.elim (hpart.subset j hs)⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨1, zero_lt_one, fun _ _ _ i ↦ hm.elim i⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨1, zero_lt_one, fun j ↦ hJ.elim j⟩
  have ⟨i₀⟩ := hm
  have ⟨j₀⟩ := hJ
  have hmin : ∀ i : m, ∃ l : ℝ, 0 < l ∧ ∀ s ∈ S, l ≤ s i := fun i ↦ by
    obtain ⟨l, ⟨s₀, hs₀, rfl⟩, hl⟩ :=
      (hS_comp.image (continuous_apply i)).exists_isLeast (hS_ne.image _)
    exact ⟨s₀ i, isStrictlyPosVec_iff.mp (isStrictlyPosScenarioSet_iff.mp hS_pos s₀ hs₀) i,
      fun s hs ↦ hl ⟨s, hs, rfl⟩⟩
  choose sUnder hsUnder_pos hsUnder_le using hmin
  let βCluster : J → ℝ := fun j ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ sTilde j i / sUnder i)
  let β : ℝ := Finset.univ.sup' Finset.univ_nonempty βCluster
  have hpos₀ : 0 < sTilde j₀ i₀ / sUnder i₀ :=
    div_pos (isStrictlyPosVec_iff.mp (hsTilde j₀) i₀) (hsUnder_pos i₀)
  have hβ_pos : 0 < β := hpos₀.trans_le
    ((Finset.le_sup' (fun i : m ↦ sTilde j₀ i / sUnder i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' βCluster (Finset.mem_univ j₀)))
  refine ⟨β, hβ_pos, fun j s hs i ↦ ?_⟩
  have htilde_le : sTilde j i ≤ β * sUnder i := (div_le_iff₀ (hsUnder_pos i)).mp
    ((Finset.le_sup' (fun i' : m ↦ sTilde j i' / sUnder i') (Finset.mem_univ i)).trans
      (Finset.le_sup' βCluster (Finset.mem_univ j)))
  exact htilde_le.trans (mul_le_mul_of_nonneg_left (hsUnder_le i s (hpart.subset j hs)) hβ_pos.le)

/-- Combined existence of upper and lower scaling factors `α, β > 0` on a compact strictly positive
scenario set `S` partitioned into finitely many clusters with strictly positive representatives. -/
theorem exists_scenario_bounds_of_isCompact {m J : Type*} [Finite m] [Finite J]
    {S : Set (m → ℝ)} (hS_comp : IsCompact S) (hS_pos : IsStrictlyPosScenarioSet S)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    {sTilde : J → m → ℝ} (hsTilde : ∀ j, IsStrictlyPosVec (sTilde j)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j) ∧
      (∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s) := by
  obtain ⟨α, hα, hupper⟩ := exists_upper_scaling_of_isCompact hS_comp hS_pos hpart hsTilde
  obtain ⟨β, hβ, hlower⟩ := exists_lower_scaling_of_isCompact hS_comp hS_pos hpart hsTilde
  exact ⟨α, β, hα, hβ, hupper, hlower⟩

/-- Whenever `S` and `m` are nonempty and `S` is strictly positive, any cluster scaling factors
`α ≥ 0` and `β` satisfying `s ≤ α • sTilde j` and `sTilde j ≤ β • s` across a partition of `S`
satisfy `1 ≤ α * β`. -/
theorem one_le_mul_of_scenario_bounds {m J : Type*} [Nonempty m]
    {S : Set (m → ℝ)} (hS_ne : S.Nonempty) (hS_pos : IsStrictlyPosScenarioSet S)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    {sTilde : J → m → ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s) :
    1 ≤ α * β := by
  rcases hS_ne with ⟨s₀, hs₀⟩
  rcases ‹Nonempty m› with ⟨i₀⟩
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ((isIndexedPartition_iff.mp hpart).1.symm ▸ hs₀)
  have h3 : 1 * s₀ i₀ ≤ (α * β) * s₀ i₀ := calc
    1 * s₀ i₀ = s₀ i₀ := one_mul _
    _ ≤ α * sTilde j₀ i₀ := hupper j₀ s₀ hj₀ i₀
    _ ≤ α * (β * s₀ i₀) := mul_le_mul_of_nonneg_left (hlower j₀ s₀ hj₀ i₀) hα
    _ = (α * β) * s₀ i₀ := (mul_assoc α β (s₀ i₀)).symm
  exact le_of_mul_le_mul_right h3
    (isStrictlyPosVec_iff.mp (isStrictlyPosScenarioSet_iff.mp hS_pos s₀ hs₀) i₀)

end ScenarioBounds

/-! ### 2. Continuous Measure-Theoretic DRO Approximation -/

section ContinuousApproximation

private lemma bddAbove_discreteExpectedCost_of_isProbDist {D J : Type*} [Fintype J]
    {Ptilde : Set (J → ℝ)} (hprob : ∀ p ∈ Ptilde, IsProbDist p) (g : D → J → ℝ) (x : D) :
    BddAbove ((discreteExpectedCost g x) '' Ptilde) := by
  refine ⟨∑ j : J, |g x j|, ?_⟩
  rintro _ ⟨p, hpP, rfl⟩
  have hp := hprob p hpP
  rw [discreteExpectedCost_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc p j * g x j ≤ p j * |g x j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg j)
    _ ≤ 1 * |g x j| := mul_le_mul_of_nonneg_right (hp.le_one j) (abs_nonneg _)
    _ = |g x j| := one_mul _

private lemma nonempty_support_of_probMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Set (Measure Ω)} (hP_ne : P.Nonempty) {S : Set Ω}
    (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0) : S.Nonempty := by
  rcases hP_ne with ⟨μ₀, hμ₀⟩
  have hprob₀ : IsProbabilityMeasure μ₀ := (hP_prob μ₀ hμ₀).1
  by_contra hS_emp
  rw [Set.not_nonempty_iff_eq_empty] at hS_emp
  have h1 : μ₀ Set.univ = 1 := measure_univ
  have h0 : μ₀ Set.univ = 0 := by simpa [hS_emp] using (hP_prob μ₀ hμ₀).2
  exact one_ne_zero (h1.symm.trans h0)

/-- For an integrable objective `f x` under a measure `μ` supported on `S` (`μ Sᶜ = 0`) and a
finite measurable partition `part : J → Set Ω` of `S`, the expected cost decomposes as the finite
sum of cluster integrals `∑ j, ∫ s in part j, f x s ∂μ`. -/
theorem integral_eq_sum_setIntegral_of_partition {D Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {S : Set Ω} {part : J → Set Ω} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {μ : Measure Ω} (hsupp : μ Sᶜ = 0)
    {f : D → Ω → ℝ} {x : D} (hint : Integrable (f x) μ) :
    expectedCost f x μ = ∑ j : J, ∫ s in part j, f x s ∂μ := by
  have hrest : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have hunion : S = ⋃ j ∈ (Finset.univ : Finset J), part j := by
    simpa using (isIndexedPartition_iff.mp hpart).1.symm
  calc expectedCost f x μ
    _ = ∫ s, f x s ∂μ := expectedCost_def f x μ
    _ = ∫ s in S, f x s ∂μ := (congrArg (fun ν ↦ ∫ s, f x s ∂ν) hrest).symm
    _ = ∫ s in ⋃ j ∈ (Finset.univ : Finset J), part j, f x s ∂μ := by rw [← hunion]
    _ = ∑ j : J, ∫ s in part j, f x s ∂μ :=
        integral_biUnion_finset Finset.univ (fun j _ ↦ hmeas j)
          (fun i _ j _ hij ↦ (isIndexedPartition_iff.mp hpart).2 hij)
          (fun j _ ↦ hint.integrableOn)

private lemma expectedCost_le_mul_aggProbVec_of_bound {D Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] {S : Set Ω} {part : J → Set Ω} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {μ : Measure Ω} [IsFiniteMeasure μ] (hsupp : μ Sᶜ = 0)
    {f : D → Ω → ℝ} {cTilde : D → J → ℝ} {x : D} (hint : Integrable (f x) μ)
    {C : ℝ} (hbound : ∀ j : J, ∀ s ∈ part j, f x s ≤ C * cTilde x j) :
    expectedCost f x μ ≤ C * discreteExpectedCost cTilde x (aggProbVec part μ) := by
  rw [integral_eq_sum_setIntegral_of_partition hpart hmeas hsupp hint, discreteExpectedCost_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc ∫ s in part j, f x s ∂μ
    _ ≤ ∫ _ in part j, (C * cTilde x j) ∂μ :=
        setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
          (hmeas j) (hbound j)
    _ = (μ (part j)).toReal * (C * cTilde x j) := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    _ = C * (aggProbVec part μ j * cTilde x j) := by rw [aggProbVec_apply]; ring

private lemma mul_aggProbVec_le_expectedCost_of_bound {D Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] {S : Set Ω} {part : J → Set Ω} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {μ : Measure Ω} [IsFiniteMeasure μ] (hsupp : μ Sᶜ = 0)
    {f : D → Ω → ℝ} {cTilde : D → J → ℝ} {x : D} (hint : Integrable (f x) μ)
    {C : ℝ} (hbound : ∀ j : J, ∀ s ∈ part j, cTilde x j ≤ C * f x s) :
    discreteExpectedCost cTilde x (aggProbVec part μ) ≤ C * expectedCost f x μ := by
  rw [integral_eq_sum_setIntegral_of_partition hpart hmeas hsupp hint, discreteExpectedCost_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc aggProbVec part μ j * cTilde x j
    _ = ∫ _ in part j, cTilde x j ∂μ := by
        rw [setIntegral_const, Measure.real_def, aggProbVec_apply, smul_eq_mul]
    _ ≤ ∫ s in part j, C * f x s ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
          (hint.integrableOn.const_mul C) (hmeas j) (hbound j)
    _ = C * ∫ s in part j, f x s ∂μ := integral_const_mul C _

/-- Under `IsMonotonePosHomogeneous X f` and upper cluster bounds `s ≤ α • sTilde j` (`α > 0`),
the continuous expected cost `expectedCost f x μ` is bounded above by `α` times the discrete
expected cost at `sTilde` under `aggProbVec part μ`. -/
theorem expectedCost_le_mul_aggProbVec {D m J : Type*} [Fintype J]
    {X : Set D} {S : Set (m → ℝ)} {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {μ : Measure (m → ℝ)} [IsFiniteMeasure μ]
    (hsupp : μ Sᶜ = 0) {sTilde : J → m → ℝ} {f : D → (m → ℝ) → ℝ}
    (hf : IsMonotonePosHomogeneous X f) {x : D} (hx : x ∈ X) (hint : Integrable (f x) μ)
    {α : ℝ} (hα : 0 < α) (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j) :
    expectedCost f x μ ≤
      α * discreteExpectedCost (fun x' j ↦ f x' (sTilde j)) x (aggProbVec part μ) :=
  expectedCost_le_mul_aggProbVec_of_bound hpart hmeas hsupp hint fun j s hs ↦
    hf.apply_le_mul_of_le_smul hx hα (hupper j s hs)

/-- Under `IsMonotonePosHomogeneous X f` and lower cluster bounds `sTilde j ≤ β • s` (`β > 0`),
the discrete expected cost at `sTilde` under `aggProbVec part μ` is bounded above by `β` times
`expectedCost f x μ`. -/
theorem mul_aggProbVec_le_expectedCost {D m J : Type*} [Fintype J]
    {X : Set D} {S : Set (m → ℝ)} {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {μ : Measure (m → ℝ)} [IsFiniteMeasure μ]
    (hsupp : μ Sᶜ = 0) {sTilde : J → m → ℝ} {f : D → (m → ℝ) → ℝ}
    (hf : IsMonotonePosHomogeneous X f) {x : D} (hx : x ∈ X) (hint : Integrable (f x) μ)
    {β : ℝ} (hβ : 0 < β) (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s) :
    discreteExpectedCost (fun x' j ↦ f x' (sTilde j)) x (aggProbVec part μ) ≤
      β * expectedCost f x μ :=
  mul_aggProbVec_le_expectedCost_of_bound hpart hmeas hsupp hint fun j s hs ↦
    hf.apply_le_mul_of_le_smul hx hβ (hlower j s hs)

private lemma droWorstCase_le_mul_of_cluster_bounds {D Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {P : Set (Measure Ω)} (hP_ne : P.Nonempty)
    {S : Set Ω} (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    {part : J → Set Ω} (hpart : IsIndexedPartition S part) (hmeas : ∀ j, MeasurableSet (part j))
    {f : D → Ω → ℝ} {cTilde : D → J → ℝ} {xTilde xStar : D} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hupper : ∀ j : J, ∀ s ∈ part j, f xTilde s ≤ C₁ * cTilde xTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, cTilde xStar j ≤ C₂ * f xStar s)
    (hint_tilde : ∀ μ ∈ P, Integrable (f xTilde) μ)
    (hint_star : ∀ μ ∈ P, Integrable (f xStar) μ)
    (hbdd_star : BddAbove ((expectedCost f xStar) '' P))
    (hopt : discreteDROWorstCase (reducedMeasureAmbiguitySet P part) cTilde xTilde ≤
      discreteDROWorstCase (reducedMeasureAmbiguitySet P part) cTilde xStar) :
    droWorstCase P f xTilde ≤ (C₁ * C₂) * droWorstCase P f xStar := by
  let Ptilde := reducedMeasureAmbiguitySet P part
  have hPtilde_prob : ∀ p ∈ Ptilde, IsProbDist p := by
    rintro p ⟨μ, hμ, rfl⟩
    have hprob : IsProbabilityMeasure μ := (hP_prob μ hμ).1
    exact isProbDist_aggProbVec hpart hmeas μ (hP_prob μ hμ).2
  have hbdd_tilde := bddAbove_discreteExpectedCost_of_isProbDist hPtilde_prob cTilde xTilde
  have ⟨μ₀, hμ₀⟩ := hP_ne
  have hPtilde_ne : Ptilde.Nonempty :=
    ⟨aggProbVec part μ₀, mem_reducedMeasureAmbiguitySet_iff.mpr ⟨μ₀, hμ₀, rfl⟩⟩
  have hstep1 : droWorstCase P f xTilde ≤ C₁ * discreteDROWorstCase Ptilde cTilde xTilde := by
    rw [droWorstCase_def]
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hprob : IsProbabilityMeasure μ := (hP_prob μ hμ).1
    have hexp := expectedCost_le_mul_aggProbVec_of_bound hpart hmeas
      (hP_prob μ hμ).2 (hint_tilde μ hμ) hupper
    have hsup : discreteExpectedCost cTilde xTilde (aggProbVec part μ) ≤
        discreteDROWorstCase Ptilde cTilde xTilde := by
      rw [discreteDROWorstCase_def]
      exact le_csSup hbdd_tilde ⟨_, mem_reducedMeasureAmbiguitySet_iff.mpr ⟨μ, hμ, rfl⟩, rfl⟩
    exact hexp.trans (mul_le_mul_of_nonneg_left hsup hC₁)
  have hstep2 : discreteDROWorstCase Ptilde cTilde xStar ≤ C₂ * droWorstCase P f xStar := by
    rw [discreteDROWorstCase_def]
    refine csSup_le (hPtilde_ne.image _) ?_
    rintro _ ⟨p, hpP, rfl⟩
    obtain ⟨μ, hμ, rfl⟩ := mem_reducedMeasureAmbiguitySet_iff.mp hpP
    have hprob : IsProbabilityMeasure μ := (hP_prob μ hμ).1
    have hdis := mul_aggProbVec_le_expectedCost_of_bound hpart hmeas
      (hP_prob μ hμ).2 (hint_star μ hμ) hlower
    have hsup : expectedCost f xStar μ ≤ droWorstCase P f xStar := by
      rw [droWorstCase_def]
      exact le_csSup hbdd_star ⟨μ, hμ, rfl⟩
    exact hdis.trans (mul_le_mul_of_nonneg_left hsup hC₂)
  calc droWorstCase P f xTilde
    _ ≤ C₁ * discreteDROWorstCase Ptilde cTilde xTilde := hstep1
    _ ≤ C₁ * discreteDROWorstCase Ptilde cTilde xStar := mul_le_mul_of_nonneg_left hopt hC₁
    _ ≤ C₁ * (C₂ * droWorstCase P f xStar) := mul_le_mul_of_nonneg_left hstep2 hC₁
    _ = (C₁ * C₂) * droWorstCase P f xStar := (mul_assoc C₁ C₂ _).symm

/-- Continuous DRO scenario-reduction bound: if `f` is monotone and positively subhomogeneous on
`X`, `part` is a finite measurable partition of `S` with scaling bounds `s ≤ α • sTilde j` and
`sTilde j ≤ β • s` (`α, β > 0`), and `xTilde ∈ X` has no larger reduced DRO objective than
`xStar ∈ X`, then `droWorstCase P f xTilde ≤ (α * β) * droWorstCase P f xStar`. -/
theorem droWorstCase_le_mul_of_reduced_solution {D m J : Type*} [Fintype J]
    {X : Set D} {P : Set (Measure (m → ℝ))} (hP_ne : P.Nonempty)
    {S : Set (m → ℝ)} (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {sTilde : J → m → ℝ}
    {f : D → (m → ℝ) → ℝ} (hf : IsMonotonePosHomogeneous X f)
    {xTilde xStar : D} (hxTilde : xTilde ∈ X) (hxStar : xStar ∈ X)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s)
    (hint_tilde : ∀ μ ∈ P, Integrable (f xTilde) μ)
    (hint_star : ∀ μ ∈ P, Integrable (f xStar) μ)
    (hbdd_star : BddAbove ((expectedCost f xStar) '' P))
    (hopt : reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xStar) :
    droWorstCase P f xTilde ≤ (α * β) * droWorstCase P f xStar := by
  rw [reducedDROObj_def, reducedDROObj_def] at hopt
  exact droWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart hmeas hα.le hβ.le
    (fun j s hs ↦ hf.apply_le_mul_of_le_smul hxTilde hα (hupper j s hs))
    (fun j s hs ↦ hf.apply_le_mul_of_le_smul hxStar hβ (hlower j s hs))
    hint_tilde hint_star hbdd_star hopt

/-- Every minimizer `xTilde ∈ X` of `reducedDROObj` over `reducedMeasureAmbiguitySet P part` is an
`(α * β)`-approximation (`IsDROApproximation`) of the continuous DRO problem. -/
theorem isDROApproximation_of_isMinOn_reducedDROObj {D m J : Type*} [Nonempty m] [Fintype J]
    {X : Set D} {P : Set (Measure (m → ℝ))} (hP_ne : P.Nonempty)
    {S : Set (m → ℝ)} (hS_pos : IsStrictlyPosScenarioSet S)
    (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {sTilde : J → m → ℝ}
    {f : D → (m → ℝ) → ℝ} (hf : IsMonotonePosHomogeneous X f)
    {xTilde : D} (hxTilde : xTilde ∈ X) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s)
    (hint : ∀ x ∈ X, ∀ μ ∈ P, Integrable (f x) μ)
    (hbdd : ∀ x ∈ X, BddAbove ((expectedCost f x) '' P))
    (hmin : ∀ x ∈ X, reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f x) :
    IsDROApproximation X P f (α * β) xTilde := by
  have h1 := one_le_mul_of_scenario_bounds
    (nonempty_support_of_probMeasure hP_ne hP_prob) hS_pos hpart hα.le hupper hlower
  rw [isDROApproximation_iff, droOptVal_def, ← div_le_iff₀' (mul_pos hα hβ)]
  refine ⟨hxTilde, h1, le_csInf ⟨_, xTilde, hxTilde, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀' (mul_pos hα hβ)]
  exact droWorstCase_le_mul_of_reduced_solution hP_ne hP_prob hpart hmeas hf hxTilde hx hα hβ
    hupper hlower (hint xTilde hxTilde) (hint x hx) (hbdd x hx) (hmin x hx)

end ContinuousApproximation

/-! ### 3. Discrete DRO Approximation and Degree-`γ` Homogeneity -/

section DiscreteAndDegreeHomogeneous

private lemma discreteExpectedCost_eq_sum_indicator {D κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (c : D → κ → ℝ) (x : D) (p : κ → ℝ) :
    discreteExpectedCost c x p =
      ∑ j : J, ∑ i : κ, (part j).indicator (fun k ↦ p k * c x k) i := by
  classical
  rw [discreteExpectedCost_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp
    ((isIndexedPartition_iff.mp hpart).1.symm ▸ Set.mem_univ i)
  rw [Finset.sum_eq_single j₀]
  · simp [Set.indicator_of_mem hj₀]
  · intro j _ hjne
    have hnot : i ∉ part j := fun hij ↦
      Set.disjoint_left.mp ((isIndexedPartition_iff.mp hpart).2 hjne.symm) hj₀ hij
    simp [Set.indicator_of_notMem hnot]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

private lemma discreteExpectedCost_le_mul_aggDiscreteProb {D κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {p : κ → ℝ} (hp : IsProbDist p) {c : D → κ → ℝ} {cTilde : D → J → ℝ} {x : D}
    {C : ℝ} (hbound : ∀ j : J, ∀ i ∈ part j, c x i ≤ C * cTilde x j) :
    discreteExpectedCost c x p ≤ C * discreteExpectedCost cTilde x (aggDiscreteProb part p) := by
  classical
  rw [discreteExpectedCost_eq_sum_indicator hpart, discreteExpectedCost_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsum : ∑ i : κ, (part j).indicator (fun k ↦ p k * c x k) i ≤
      ∑ i : κ, (part j).indicator p i * (C * cTilde x j) := Finset.sum_le_sum fun i _ ↦ by
    by_cases hi : i ∈ part j
    · simp only [Set.indicator_of_mem hi]
      exact mul_le_mul_of_nonneg_left (hbound j i hi) (hp.nonneg i)
    · simp [Set.indicator_of_notMem hi]
  calc ∑ i : κ, (part j).indicator (fun k ↦ p k * c x k) i
    _ ≤ ∑ i : κ, (part j).indicator p i * (C * cTilde x j) := hsum
    _ = (∑ i : κ, (part j).indicator p i) * (C * cTilde x j) := (Finset.sum_mul _ _ _).symm
    _ = C * (aggDiscreteProb part p j * cTilde x j) := by rw [aggDiscreteProb_apply]; ring

private lemma mul_aggDiscreteProb_le_discreteExpectedCost {D κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {p : κ → ℝ} (hp : IsProbDist p) {c : D → κ → ℝ} {cTilde : D → J → ℝ} {x : D}
    {C : ℝ} (hbound : ∀ j : J, ∀ i ∈ part j, cTilde x j ≤ C * c x i) :
    discreteExpectedCost cTilde x (aggDiscreteProb part p) ≤ C * discreteExpectedCost c x p := by
  classical
  rw [discreteExpectedCost_eq_sum_indicator hpart, discreteExpectedCost_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsum : ∑ i : κ, (part j).indicator p i * cTilde x j ≤
      ∑ i : κ, (part j).indicator (fun k ↦ p k * (C * c x k)) i := Finset.sum_le_sum fun i _ ↦ by
    by_cases hi : i ∈ part j
    · simp only [Set.indicator_of_mem hi]
      exact mul_le_mul_of_nonneg_left (hbound j i hi) (hp.nonneg i)
    · simp [Set.indicator_of_notMem hi]
  have hpull : ∑ i : κ, (part j).indicator (fun k ↦ p k * (C * c x k)) i =
      C * ∑ i : κ, (part j).indicator (fun k ↦ p k * c x k) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ part j
    · simp only [Set.indicator_of_mem hi]; ring
    · simp [Set.indicator_of_notMem hi]
  calc aggDiscreteProb part p j * cTilde x j
    _ = ∑ i : κ, (part j).indicator p i * cTilde x j := by
        rw [aggDiscreteProb_apply, Finset.sum_mul]
    _ ≤ ∑ i : κ, (part j).indicator (fun k ↦ p k * (C * c x k)) i := hsum
    _ = C * ∑ i : κ, (part j).indicator (fun k ↦ p k * c x k) i := hpull

/-- General discrete DRO cluster-scaling bound across `reducedDiscreteAmbiguitySet`: for any
nonempty discrete ambiguity set `P` of probability distributions on `κ`, partition `part` of
`Set.univ`, original cost `c : D → κ → ℝ`, and reduced cluster cost `cTilde : D → J → ℝ` satisfying
`c xTilde i ≤ C₁ * cTilde xTilde j` and `cTilde xStar j ≤ C₂ * c xStar i` for `i ∈ part j`
(`C₁, C₂ ≥ 0`), reduced-objective dominance implies
`discreteDROWorstCase P c xTilde ≤ (C₁ * C₂) * discreteDROWorstCase P c xStar`. -/
theorem discreteDROWorstCase_le_mul_of_cluster_bounds {D κ J : Type*} [Fintype κ] [Fintype J]
    {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {c : D → κ → ℝ} {cTilde : D → J → ℝ} {xTilde xStar : D}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hupper : ∀ j : J, ∀ i ∈ part j, c xTilde i ≤ C₁ * cTilde xTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, cTilde xStar j ≤ C₂ * c xStar i)
    (hopt : discreteDROWorstCase (reducedDiscreteAmbiguitySet P part) cTilde xTilde ≤
      discreteDROWorstCase (reducedDiscreteAmbiguitySet P part) cTilde xStar) :
    discreteDROWorstCase P c xTilde ≤ (C₁ * C₂) * discreteDROWorstCase P c xStar := by
  let Ptilde := reducedDiscreteAmbiguitySet P part
  have hPtilde_prob : ∀ pTilde ∈ Ptilde, IsProbDist pTilde := by
    rintro pTilde ⟨p, hpP, rfl⟩
    exact isProbDist_aggDiscreteProb hpart (hP_prob p hpP)
  have hbdd_tilde := bddAbove_discreteExpectedCost_of_isProbDist hPtilde_prob cTilde xTilde
  have hbdd_star := bddAbove_discreteExpectedCost_of_isProbDist hP_prob c xStar
  have ⟨p₀, hp₀⟩ := hP_ne
  have hPtilde_ne : Ptilde.Nonempty :=
    ⟨aggDiscreteProb part p₀, mem_reducedDiscreteAmbiguitySet_iff.mpr ⟨p₀, hp₀, rfl⟩⟩
  have hstep1 : discreteDROWorstCase P c xTilde ≤
      C₁ * discreteDROWorstCase Ptilde cTilde xTilde := by
    rw [discreteDROWorstCase_def]
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨p, hpP, rfl⟩
    have hexp := discreteExpectedCost_le_mul_aggDiscreteProb hpart (hP_prob p hpP) hupper
    have hsup : discreteExpectedCost cTilde xTilde (aggDiscreteProb part p) ≤
        discreteDROWorstCase Ptilde cTilde xTilde := by
      rw [discreteDROWorstCase_def]
      exact le_csSup hbdd_tilde ⟨_, mem_reducedDiscreteAmbiguitySet_iff.mpr ⟨p, hpP, rfl⟩, rfl⟩
    exact hexp.trans (mul_le_mul_of_nonneg_left hsup hC₁)
  have hstep2 : discreteDROWorstCase Ptilde cTilde xStar ≤
      C₂ * discreteDROWorstCase P c xStar := by
    rw [discreteDROWorstCase_def]
    refine csSup_le (hPtilde_ne.image _) ?_
    rintro _ ⟨pTilde, hpTilde, rfl⟩
    obtain ⟨p, hpP, rfl⟩ := mem_reducedDiscreteAmbiguitySet_iff.mp hpTilde
    have hdis := mul_aggDiscreteProb_le_discreteExpectedCost hpart (hP_prob p hpP) hlower
    have hsup : discreteExpectedCost c xStar p ≤ discreteDROWorstCase P c xStar := by
      rw [discreteDROWorstCase_def]
      exact le_csSup hbdd_star ⟨p, hpP, rfl⟩
    exact hdis.trans (mul_le_mul_of_nonneg_left hsup hC₂)
  calc discreteDROWorstCase P c xTilde
    _ ≤ C₁ * discreteDROWorstCase Ptilde cTilde xTilde := hstep1
    _ ≤ C₁ * discreteDROWorstCase Ptilde cTilde xStar := mul_le_mul_of_nonneg_left hopt hC₁
    _ ≤ C₁ * (C₂ * discreteDROWorstCase P c xStar) := mul_le_mul_of_nonneg_left hstep2 hC₁
    _ = (C₁ * C₂) * discreteDROWorstCase P c xStar := (mul_assoc C₁ C₂ _).symm

/-- Discrete DRO scenario-reduction bound: for finite scenarios `s : κ → m → ℝ` partitioned by
`part : J → Set κ` with representatives `sTilde : J → m → ℝ` satisfying `s i ≤ α • sTilde j` and
`sTilde j ≤ β • s i` (`α, β > 0`) on each cluster `part j`, if `f` satisfies
`IsMonotonePosHomogeneous X f` and `xTilde ∈ X` has no larger reduced DRO objective than
`xStar ∈ X`, then the discrete worst-case objective at `xTilde` is at most `α * β` times that at
`xStar` (with no integrability or boundedness assumptions). -/
theorem discreteDROWorstCase_le_mul_of_reduced_solution {D κ m J : Type*} [Fintype κ] [Fintype J]
    {X : Set D} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {s : κ → m → ℝ} {sTilde : J → m → ℝ}
    {f : D → (m → ℝ) → ℝ} (hf : IsMonotonePosHomogeneous X f)
    {xTilde xStar : D} (hxTilde : xTilde ∈ X) (hxStar : xStar ∈ X)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, sTilde j ≤ β • s i)
    (hopt : reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xStar) :
    discreteDROWorstCase P (fun x i ↦ f x (s i)) xTilde ≤
      (α * β) * discreteDROWorstCase P (fun x i ↦ f x (s i)) xStar := by
  rw [reducedDROObj_def, reducedDROObj_def] at hopt
  exact discreteDROWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart hα.le hβ.le
    (fun j i hi ↦ hf.apply_le_mul_of_le_smul hxTilde hα (hupper j i hi))
    (fun j i hi ↦ hf.apply_le_mul_of_le_smul hxStar hβ (hlower j i hi)) hopt

/-- Lower bound `1 ≤ α * β` for discrete strictly positive scenario families `s : κ → m → ℝ` on
nonempty `κ` and `m`. -/
theorem one_le_mul_of_discrete_scenario_bounds {κ m J : Type*} [Nonempty κ] [Nonempty m]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {s : κ → m → ℝ} (hs_pos : ∀ i, IsStrictlyPosVec (s i))
    {sTilde : J → m → ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (hupper : ∀ j : J, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, sTilde j ≤ β • s i) :
    1 ≤ α * β := by
  rcases ‹Nonempty κ› with ⟨k₀⟩
  rcases ‹Nonempty m› with ⟨m₀⟩
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp
    ((isIndexedPartition_iff.mp hpart).1.symm ▸ Set.mem_univ k₀)
  have h3 : 1 * s k₀ m₀ ≤ (α * β) * s k₀ m₀ := calc
    1 * s k₀ m₀ = s k₀ m₀ := one_mul _
    _ ≤ α * sTilde j₀ m₀ := hupper j₀ k₀ hj₀ m₀
    _ ≤ α * (β * s k₀ m₀) := mul_le_mul_of_nonneg_left (hlower j₀ k₀ hj₀ m₀) hα
    _ = (α * β) * s k₀ m₀ := (mul_assoc α β (s k₀ m₀)).symm
  exact le_of_mul_le_mul_right h3 (isStrictlyPosVec_iff.mp (hs_pos k₀) m₀)

/-- Every minimizer `xTilde ∈ X` of `reducedDROObj` over `reducedDiscreteAmbiguitySet P part` is an
`(α * β)`-approximation (`IsDiscreteDROApproximation`) of the discrete DRO problem. -/
theorem isDiscreteDROApproximation_of_isMinOn_reducedDROObj {D κ m J : Type*} [Fintype κ]
    [Nonempty m] [Fintype J] {X : Set D} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty)
    (hP_prob : ∀ p ∈ P, IsProbDist p) {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {s : κ → m → ℝ} (hs_pos : ∀ i, IsStrictlyPosVec (s i)) {sTilde : J → m → ℝ}
    {f : D → (m → ℝ) → ℝ} (hf : IsMonotonePosHomogeneous X f)
    {xTilde : D} (hxTilde : xTilde ∈ X) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, sTilde j ≤ β • s i)
    (hmin : ∀ x ∈ X, reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f x) :
    IsDiscreteDROApproximation X P (fun x i ↦ f x (s i)) (α * β) xTilde := by
  have hκ : Nonempty κ := let ⟨p₀, hp₀⟩ := hP_ne; (hP_prob p₀ hp₀).nonempty
  have h1 := one_le_mul_of_discrete_scenario_bounds hpart hs_pos hα.le hupper hlower
  rw [isDiscreteDROApproximation_iff, discreteDROOptVal_def, ← div_le_iff₀' (mul_pos hα hβ)]
  refine ⟨hxTilde, h1, le_csInf ⟨_, xTilde, hxTilde, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀' (mul_pos hα hβ)]
  exact discreteDROWorstCase_le_mul_of_reduced_solution hP_ne hP_prob hpart hf hxTilde hx hα hβ
    hupper hlower (hmin x hx)

private lemma apply_le_rpow_mul_of_le_smul {D m : Type*} {X : Set D} {γ : ℝ}
    {f : D → (m → ℝ) → ℝ} (hmono : IsMonotoneInScenario X f)
    (hhom : IsDegreePosSubhomogeneous X γ f) {x : D} (hx : x ∈ X)
    {s₁ s₂ : m → ℝ} {c : ℝ} (hc : 0 < c) (hle : s₁ ≤ c • s₂) :
    f x s₁ ≤ (c ^ γ) * f x s₂ :=
  (isMonotoneInScenario_iff.mp hmono x hx s₁ (c • s₂) hle).trans
    (isDegreePosSubhomogeneous_iff.mp hhom x hx s₂ c hc)

/-- Continuous DRO approximation bound for monotone objectives satisfying degree-`γ` positive
subhomogeneity (`IsDegreePosSubhomogeneous X γ f`), replacing `α * β` by `(α * β) ^ γ`. -/
theorem droWorstCase_le_rpow_mul_of_degree {D m J : Type*} [Fintype J]
    {X : Set D} {P : Set (Measure (m → ℝ))} (hP_ne : P.Nonempty)
    {S : Set (m → ℝ)} (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {sTilde : J → m → ℝ}
    {γ : ℝ} {f : D → (m → ℝ) → ℝ} (hmono : IsMonotoneInScenario X f)
    (hhom : IsDegreePosSubhomogeneous X γ f)
    {xTilde xStar : D} (hxTilde : xTilde ∈ X) (hxStar : xStar ∈ X)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s)
    (hint_tilde : ∀ μ ∈ P, Integrable (f xTilde) μ)
    (hint_star : ∀ μ ∈ P, Integrable (f xStar) μ)
    (hbdd_star : BddAbove ((expectedCost f xStar) '' P))
    (hopt : reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xStar) :
    droWorstCase P f xTilde ≤ ((α * β) ^ γ) * droWorstCase P f xStar := by
  rw [reducedDROObj_def, reducedDROObj_def] at hopt
  rw [Real.mul_rpow hα.le hβ.le]
  exact droWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart hmeas
    (Real.rpow_nonneg hα.le γ) (Real.rpow_nonneg hβ.le γ)
    (fun j s hs ↦ apply_le_rpow_mul_of_le_smul hmono hhom hxTilde hα (hupper j s hs))
    (fun j s hs ↦ apply_le_rpow_mul_of_le_smul hmono hhom hxStar hβ (hlower j s hs))
    hint_tilde hint_star hbdd_star hopt

/-- Optimal-value `((α * β) ^ γ)`-approximation corollary for continuous DRO under degree-`γ`
positive subhomogeneity (`γ ≥ 0`). -/
theorem isDROApproximation_rpow_of_isMinOn_reducedDROObj {D m J : Type*} [Nonempty m] [Fintype J]
    {X : Set D} {P : Set (Measure (m → ℝ))} (hP_ne : P.Nonempty)
    {S : Set (m → ℝ)} (hS_pos : IsStrictlyPosScenarioSet S)
    (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    {part : J → Set (m → ℝ)} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j)) {sTilde : J → m → ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) {f : D → (m → ℝ) → ℝ} (hmono : IsMonotoneInScenario X f)
    (hhom : IsDegreePosSubhomogeneous X γ f)
    {xTilde : D} (hxTilde : xTilde ∈ X) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ s ∈ part j, s ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ s ∈ part j, sTilde j ≤ β • s)
    (hint : ∀ x ∈ X, ∀ μ ∈ P, Integrable (f x) μ)
    (hbdd : ∀ x ∈ X, BddAbove ((expectedCost f x) '' P))
    (hmin : ∀ x ∈ X, reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedMeasureAmbiguitySet P part) sTilde f x) :
    IsDROApproximation X P f ((α * β) ^ γ) xTilde := by
  have h1 := Real.one_le_rpow (one_le_mul_of_scenario_bounds
    (nonempty_support_of_probMeasure hP_ne hP_prob) hS_pos hpart hα.le hupper hlower) hγ
  have hrpos := Real.rpow_pos_of_pos (mul_pos hα hβ) γ
  rw [isDROApproximation_iff, droOptVal_def, ← div_le_iff₀' hrpos]
  refine ⟨hxTilde, h1, le_csInf ⟨_, xTilde, hxTilde, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀' hrpos]
  exact droWorstCase_le_rpow_mul_of_degree hP_ne hP_prob hpart hmeas hmono hhom hxTilde hx hα hβ
    hupper hlower (hint xTilde hxTilde) (hint x hx) (hbdd x hx) (hmin x hx)

/-- Discrete DRO approximation bound for monotone objectives satisfying degree-`γ` positive
subhomogeneity (`IsDegreePosSubhomogeneous X γ f`), replacing `α * β` by `(α * β) ^ γ`. -/
theorem discreteDROWorstCase_le_rpow_mul_of_degree {D κ m J : Type*} [Fintype κ] [Fintype J]
    {X : Set D} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty) (hP_prob : ∀ p ∈ P, IsProbDist p)
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {s : κ → m → ℝ} {sTilde : J → m → ℝ}
    {γ : ℝ} {f : D → (m → ℝ) → ℝ} (hmono : IsMonotoneInScenario X f)
    (hhom : IsDegreePosSubhomogeneous X γ f)
    {xTilde xStar : D} (hxTilde : xTilde ∈ X) (hxStar : xStar ∈ X)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, sTilde j ≤ β • s i)
    (hopt : reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xStar) :
    discreteDROWorstCase P (fun x i ↦ f x (s i)) xTilde ≤
      ((α * β) ^ γ) * discreteDROWorstCase P (fun x i ↦ f x (s i)) xStar := by
  rw [reducedDROObj_def, reducedDROObj_def] at hopt
  rw [Real.mul_rpow hα.le hβ.le]
  exact discreteDROWorstCase_le_mul_of_cluster_bounds hP_ne hP_prob hpart
    (Real.rpow_nonneg hα.le γ) (Real.rpow_nonneg hβ.le γ)
    (fun j i hi ↦ apply_le_rpow_mul_of_le_smul hmono hhom hxTilde hα (hupper j i hi))
    (fun j i hi ↦ apply_le_rpow_mul_of_le_smul hmono hhom hxStar hβ (hlower j i hi)) hopt

/-- Optimal-value `((α * β) ^ γ)`-approximation corollary for discrete DRO under degree-`γ`
positive subhomogeneity (`γ ≥ 0`). -/
theorem isDiscreteDROApproximation_rpow_of_isMinOn_reducedDROObj {D κ m J : Type*} [Fintype κ]
    [Nonempty m] [Fintype J] {X : Set D} {P : Set (κ → ℝ)} (hP_ne : P.Nonempty)
    (hP_prob : ∀ p ∈ P, IsProbDist p) {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {s : κ → m → ℝ} (hs_pos : ∀ i, IsStrictlyPosVec (s i)) {sTilde : J → m → ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ) {f : D → (m → ℝ) → ℝ} (hmono : IsMonotoneInScenario X f)
    (hhom : IsDegreePosSubhomogeneous X γ f)
    {xTilde : D} (hxTilde : xTilde ∈ X) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hupper : ∀ j : J, ∀ i ∈ part j, s i ≤ α • sTilde j)
    (hlower : ∀ j : J, ∀ i ∈ part j, sTilde j ≤ β • s i)
    (hmin : ∀ x ∈ X, reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f xTilde ≤
      reducedDROObj (reducedDiscreteAmbiguitySet P part) sTilde f x) :
    IsDiscreteDROApproximation X P (fun x i ↦ f x (s i)) ((α * β) ^ γ) xTilde := by
  have hκ : Nonempty κ := let ⟨p₀, hp₀⟩ := hP_ne; (hP_prob p₀ hp₀).nonempty
  have h1 := Real.one_le_rpow
    (one_le_mul_of_discrete_scenario_bounds hpart hs_pos hα.le hupper hlower) hγ
  have hrpos := Real.rpow_pos_of_pos (mul_pos hα hβ) γ
  rw [isDiscreteDROApproximation_iff, discreteDROOptVal_def, ← div_le_iff₀' hrpos]
  refine ⟨hxTilde, h1, le_csInf ⟨_, xTilde, hxTilde, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀' hrpos]
  exact discreteDROWorstCase_le_rpow_mul_of_degree hP_ne hP_prob hpart hmono hhom hxTilde hx hα hβ
    hupper hlower (hmin x hx)

end DiscreteAndDegreeHomogeneous

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessScenarios : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 2]
  | 1 => ![2, 3]
  | 2 => ![4, 6]
  | 3 => ![6, 8]

private noncomputable def witnessReps : Fin 2 → Fin 2 → ℝ
  | 0 => ![3 / 2, 5 / 2]
  | 1 => ![5, 7]

private def witnessPart : Fin 2 → Set (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private noncomputable def witnessLower : Fin 4 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 1 / 10]

private noncomputable def witnessUpper : Fin 4 → ℝ := ![2 / 5, 2 / 5, 2 / 5, 2 / 5]

/-- Concrete two-dimensional, four-scenario, two-cluster DRO instance with a non-singleton box
ambiguity set (`l ≠ u`) and nonnegative linear objective `x ⬝ᵥ s`, proving joint satisfiability of
all hypotheses of `discreteDROWorstCase_le_mul_of_reduced_solution` and
`isDiscreteDROApproximation_of_isMinOn_reducedDROObj` with strict ratio `1 < α * β`. -/
theorem exists_discrete_scenario_reduction_witness :
    ∃ (X : Set (Fin 2 → ℝ)) (l u : Fin 4 → ℝ) (part : Fin 2 → Set (Fin 4))
      (s : Fin 4 → Fin 2 → ℝ) (sTilde : Fin 2 → Fin 2 → ℝ)
      (xTilde xStar : Fin 2 → ℝ) (α β : ℝ),
      l ≠ u ∧ (boxAmbiguitySet l u).Nonempty ∧ IsIndexedPartition Set.univ part ∧
      (∀ i, IsStrictlyPosVec (s i)) ∧ (∀ j, IsStrictlyPosVec (sTilde j)) ∧
      IsMonotonePosHomogeneous X (fun x sc ↦ x ⬝ᵥ sc) ∧
      xTilde ∈ X ∧ xStar ∈ X ∧ xTilde ≠ xStar ∧ 0 < α ∧ 0 < β ∧ 1 < α * β ∧
      (∀ j, ∀ i ∈ part j, s i ≤ α • sTilde j) ∧ (∀ j, ∀ i ∈ part j, sTilde j ≤ β • s i) ∧
      (∀ x ∈ X, reducedDROObj (reducedDiscreteAmbiguitySet (boxAmbiguitySet l u) part)
        sTilde (fun x' sc ↦ x' ⬝ᵥ sc) xTilde ≤
        reducedDROObj (reducedDiscreteAmbiguitySet (boxAmbiguitySet l u) part)
          sTilde (fun x' sc ↦ x' ⬝ᵥ sc) x) ∧
      discreteDROWorstCase (boxAmbiguitySet l u) (fun x i ↦ x ⬝ᵥ s i) xTilde ≤
        (α * β) * discreteDROWorstCase (boxAmbiguitySet l u) (fun x i ↦ x ⬝ᵥ s i) xStar ∧
      IsDiscreteDROApproximation X (boxAmbiguitySet l u) (fun x i ↦ x ⬝ᵥ s i) (α * β) xTilde := by
  let X : Set (Fin 2 → ℝ) := {x | 0 ≤ x ∧ x 0 + x 1 = 1}
  let xTilde : Fin 2 → ℝ := ![1, 0]
  let xStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hl_ne_u : witnessLower ≠ witnessUpper := fun h ↦ by
    have h0 := congrFun h 0; norm_num [witnessLower, witnessUpper] at h0
  have hp₀ : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈
      boxAmbiguitySet witnessLower witnessUpper := by
    rw [mem_boxAmbiguitySet_iff, isProbDist_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩,
      fun i ↦ by fin_cases i <;> norm_num [witnessLower],
      fun i ↦ by fin_cases i <;> norm_num [witnessUpper]⟩
  have hP_ne : (boxAmbiguitySet witnessLower witnessUpper).Nonempty := ⟨_, hp₀⟩
  have hP_prob : ∀ p ∈ boxAmbiguitySet witnessLower witnessUpper, IsProbDist p :=
    fun _ hp ↦ (mem_boxAmbiguitySet_iff.mp hp).1
  have hpart : IsIndexedPartition Set.univ witnessPart := by
    rw [isIndexedPartition_iff]
    refine ⟨Set.ext fun i ↦ ⟨fun _ ↦ Set.mem_univ i, fun _ ↦ ?_⟩, fun j₁ j₂ hne ↦ ?_⟩
    · rw [Set.mem_iUnion]
      fin_cases i
      · exact ⟨0, by simp [witnessPart]⟩
      · exact ⟨0, by simp [witnessPart]⟩
      · exact ⟨1, by simp [witnessPart]⟩
      · exact ⟨1, by simp [witnessPart]⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro i hi₁ hi₂
      fin_cases j₁ <;> fin_cases j₂
      · exact hne rfl
      · simp only [witnessPart, Set.mem_insert_iff, Set.mem_singleton_iff] at hi₁ hi₂
        rcases hi₁ with rfl | rfl <;> simp at hi₂
      · simp only [witnessPart, Set.mem_insert_iff, Set.mem_singleton_iff] at hi₁ hi₂
        rcases hi₁ with rfl | rfl <;> simp at hi₂
      · exact hne rfl
  have hs_pos : ∀ i, IsStrictlyPosVec (witnessScenarios i) := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> norm_num [witnessScenarios]
  have hsTilde_pos : ∀ j, IsStrictlyPosVec (witnessReps j) := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> norm_num [witnessReps]
  have hf : IsMonotonePosHomogeneous X (fun x sc ↦ x ⬝ᵥ sc) :=
    isMonotonePosHomogeneous_dotProduct fun _ hx ↦ hx.1
  have hxTilde : xTilde ∈ X := ⟨fun k ↦ by fin_cases k <;> norm_num [xTilde], by norm_num [xTilde]⟩
  have hxStar : xStar ∈ X := ⟨fun k ↦ by fin_cases k <;> norm_num [xStar], by norm_num [xStar]⟩
  have hx_ne : xTilde ≠ xStar := fun h ↦ by
    have h0 := congrFun h 0; norm_num [xTilde, xStar] at h0
  have hupper : ∀ j, ∀ i ∈ witnessPart j, witnessScenarios i ≤ (4 / 3 : ℝ) • witnessReps j := by
    intro j i hi k
    fin_cases j <;> simp only [witnessPart, Set.mem_insert_iff, Set.mem_singleton_iff] at hi <;>
      rcases hi with rfl | rfl <;> fin_cases k <;> norm_num [witnessScenarios, witnessReps]
  have hlower : ∀ j, ∀ i ∈ witnessPart j, witnessReps j ≤ (3 / 2 : ℝ) • witnessScenarios i := by
    intro j i hi k
    fin_cases j <;> simp only [witnessPart, Set.mem_insert_iff, Set.mem_singleton_iff] at hi <;>
      rcases hi with rfl | rfl <;> fin_cases k <;> norm_num [witnessScenarios, witnessReps]
  have hmin : ∀ x ∈ X,
      reducedDROObj (reducedDiscreteAmbiguitySet (boxAmbiguitySet witnessLower witnessUpper)
        witnessPart) witnessReps (fun x' sc ↦ x' ⬝ᵥ sc) xTilde ≤
      reducedDROObj (reducedDiscreteAmbiguitySet (boxAmbiguitySet witnessLower witnessUpper)
        witnessPart) witnessReps (fun x' sc ↦ x' ⬝ᵥ sc) x := by
    intro x hx
    let Ptilde :=
      reducedDiscreteAmbiguitySet (boxAmbiguitySet witnessLower witnessUpper) witnessPart
    have hPtilde_prob : ∀ pTilde ∈ Ptilde, IsProbDist pTilde := by
      rintro pTilde ⟨p, hpP, rfl⟩
      exact isProbDist_aggDiscreteProb hpart (hP_prob p hpP)
    have hPtilde_ne : Ptilde.Nonempty :=
      ⟨_, mem_reducedDiscreteAmbiguitySet_iff.mpr ⟨_, hp₀, rfl⟩⟩
    have hbdd_x := bddAbove_discreteExpectedCost_of_isProbDist hPtilde_prob
      (fun x' j ↦ x' ⬝ᵥ witnessReps j) x
    rw [reducedDROObj_def, reducedDROObj_def, discreteDROWorstCase_def, discreteDROWorstCase_def]
    refine csSup_le (hPtilde_ne.image _) ?_
    rintro _ ⟨pTilde, hpTilde, rfl⟩
    refine le_trans ?_ (le_csSup hbdd_x ⟨pTilde, hpTilde, rfl⟩)
    rw [discreteExpectedCost_def, discreteExpectedCost_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      ((hPtilde_prob pTilde hpTilde).nonneg j)
    have hx1 : 0 ≤ x 1 := hx.1 1
    have hsum1 : x 0 + x 1 = 1 := hx.2
    fin_cases j <;> simp only [Fin.sum_univ_two, dotProduct, xTilde, witnessReps,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  have hbound := discreteDROWorstCase_le_mul_of_reduced_solution hP_ne hP_prob hpart hf
    hxTilde hxStar (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 3 / 2)
    hupper hlower (hmin xStar hxStar)
  have happrox := isDiscreteDROApproximation_of_isMinOn_reducedDROObj hP_ne hP_prob hpart hs_pos
    hf hxTilde (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 3 / 2)
    hupper hlower hmin
  exact ⟨X, witnessLower, witnessUpper, witnessPart, witnessScenarios, witnessReps, xTilde, xStar,
    4 / 3, 3 / 2, hl_ne_u, hP_ne, hpart, hs_pos, hsTilde_pos, hf, hxTilde, hxStar, hx_ne,
    by norm_num, by norm_num, by norm_num, hupper, hlower, hmin, hbound, happrox⟩

end NonVacuityWitness

end Papers.arxiv_2503_11484
