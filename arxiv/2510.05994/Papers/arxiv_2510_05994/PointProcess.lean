module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Zhiyuan Wang, Xiaomei Yang,
   Xiaofei Guan, "A novel viewpoint for Bayesian inversion based on the Poisson point process",
   arXiv:2510.05994, https://arxiv.org/abs/2510.05994. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_05994/README.md.
-/

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Finite
public import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
public import TauCeti.Probability.PointProcess.Poisson.Acceptance
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import TauCeti.Probability.RandomMeasure.Superposition
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import PaperLib.Probability.StochasticGeometry.MarkedThinning

/-!
# Section 2: Point Process and Poisson Point Process Foundations

Foundational definitions and properties of point processes and Poisson point processes (PPPs)
from Section 2 of Deng, Wang, Yang, and Guan (`arXiv:2510.05994v1`).

## Main declarations

* `Papers.arxiv_2510_05994.IsFiniteCountingMeasure`,
  `Papers.arxiv_2510_05994.IsCountingMeasure`, and
  `Papers.arxiv_2510_05994.IsPointProcess`: counting-measure spaces `𝐍_{<∞}(X)`, `𝐍(X)`, and
  point processes (Definition 2.1).
* `Papers.arxiv_2510_05994.IsPaperPoissonPointProcess` and
  `Papers.arxiv_2510_05994.isPaperPoissonPointProcess_iff_isPoissonRandomMeasure`: count-law
  PPP definition (Definition 2.2) and equivalence with
  `TauCeti.Probability.IsPoissonRandomMeasure`.
* `Papers.arxiv_2510_05994.IsMixedBinomialProcess`,
  `Papers.arxiv_2510_05994.isPoissonRandomMeasure_of_mixedBinomial`, and
  `Papers.arxiv_2510_05994.isPaperPoissonPointProcess_of_mixedBinomial`: mixed binomial
  processes (Definition 2.3) and Poisson mixing characterization (Proposition 1).
* `Papers.arxiv_2510_05994.isPoissonRandomMeasure_sum_nat`,
  `Papers.arxiv_2510_05994.isPaperPoissonPointProcess_sum_nat`, and
  `Papers.arxiv_2510_05994.isPoissonRandomMeasure_map_of_noAtoms`: countable superposition
  (Theorem 2.1) and measurable mapping (Theorem 2.2).
* `Papers.arxiv_2510_05994.markedPointProcess`,
  `Papers.arxiv_2510_05994.bernoulliThinningKernel`,
  `Papers.arxiv_2510_05994.isPoissonRandomMeasure_thinned`,
  `Papers.arxiv_2510_05994.isPoissonRandomMeasure_thinningAlgorithm_candidates`, and
  `Papers.arxiv_2510_05994.isPoissonRandomMeasure_thinningAlgorithm`: marked point processes,
  uniform-`[0, 1]` Bernoulli thinning, and inhomogeneous PPP rejection thinning (Algorithm 1).

## Source correspondence

* `Poisson_v1.tex` (`arXiv:2510.05994v1`), Section 2 (lines 110–300):
  Definitions 2.1–2.3 (`\ref{def2.3}`), Proposition 1 (`\ref{proposition}`), Theorem 2.1
  (`\ref{superposition}`), Theorem 2.2, marked point process (`\eqref{mark}`), and Algorithm 1
  (`\ref{alg1}`).

## Formalization Notes

None for Section 2.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2510_05994

/-! ### Counting Measures and Point Processes -/

/-- A measure `μ` on `X` belongs to `𝐍_{<∞}(X)` if every measurable set has natural-number mass. -/
def IsFiniteCountingMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → ∃ n : ℕ, μ B = n

theorem isFiniteCountingMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteCountingMeasure μ ↔ ∀ B : Set X, MeasurableSet B → ∃ n : ℕ, μ B = n :=
  Iff.rfl

@[simp, grind =]
theorem isFiniteCountingMeasure_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteCountingMeasure μ ↔ ∀ B : Set X, MeasurableSet B → ∃ n : ℕ, μ B = n :=
  Iff.rfl

/-- The zero measure is a finite counting measure. -/
theorem isFiniteCountingMeasure_zero {X : Type*} [MeasurableSpace X] :
    IsFiniteCountingMeasure (0 : Measure X) :=
  fun _ _ ↦ ⟨0, by simp⟩

/-- A Dirac mass is a finite counting measure. -/
theorem isFiniteCountingMeasure_dirac {X : Type*} [MeasurableSpace X] (x : X) :
    IsFiniteCountingMeasure (Measure.dirac x) := by
  classical
  intro B hB
  by_cases hx : x ∈ B
  · exact ⟨1, by simp [Measure.dirac_apply' _ hB, hx]⟩
  · exact ⟨0, by simp [Measure.dirac_apply' _ hB, hx]⟩

/-- Every finite counting measure is a finite measure. -/
theorem IsFiniteCountingMeasure.isFiniteMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsFiniteCountingMeasure μ) : IsFiniteMeasure μ := by
  obtain ⟨n, hn⟩ := hμ Set.univ MeasurableSet.univ
  exact ⟨by simp [hn]⟩

/-- Every finite counting measure is integer-valued. -/
theorem IsFiniteCountingMeasure.isIntegerValued {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsFiniteCountingMeasure μ) : μ.IsIntegerValued :=
  Measure.isIntegerValued_def.mpr fun _ hB _ ↦ hμ _ hB

/-- A measure is a finite counting measure iff it is both finite and integer-valued. -/
theorem isFiniteCountingMeasure_iff_isFiniteMeasure_and_isIntegerValued
    {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteCountingMeasure μ ↔ IsFiniteMeasure μ ∧ μ.IsIntegerValued := by
  refine ⟨fun h ↦ ⟨h.isFiniteMeasure, h.isIntegerValued⟩, ?_⟩
  rintro ⟨hfin, hint⟩ B hB
  exact hint.exists_eq_natCast hB (measure_lt_top μ B)

/-- The sum of two finite counting measures is a finite counting measure. -/
theorem IsFiniteCountingMeasure.add {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hμ : IsFiniteCountingMeasure μ) (hν : IsFiniteCountingMeasure ν) :
    IsFiniteCountingMeasure (μ + ν) := by
  have hfin : IsFiniteMeasure (μ + ν) := by
    let := hμ.isFiniteMeasure
    let := hν.isFiniteMeasure
    infer_instance
  exact (isFiniteCountingMeasure_iff_isFiniteMeasure_and_isIntegerValued _).mpr
    ⟨hfin, hμ.isIntegerValued.add hν.isIntegerValued⟩

/-- A finite sum of finite counting measures is a finite counting measure. -/
theorem isFiniteCountingMeasure_finsetSum {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) {μ : ι → Measure X} (hμ : ∀ i ∈ s, IsFiniteCountingMeasure (μ i)) :
    IsFiniteCountingMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteCountingMeasure_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))

/-- A measure `μ` on `X` belongs to `𝐍(X)` if it is a countable sum of finite counting
measures. -/
def IsCountingMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ μs : ℕ → Measure X, (∀ n : ℕ, IsFiniteCountingMeasure (μs n)) ∧ μ = Measure.sum μs

theorem isCountingMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsCountingMeasure μ ↔
      ∃ μs : ℕ → Measure X, (∀ n : ℕ, IsFiniteCountingMeasure (μs n)) ∧ μ = Measure.sum μs :=
  Iff.rfl

@[simp, grind =]
theorem isCountingMeasure_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsCountingMeasure μ ↔
      ∃ μs : ℕ → Measure X, (∀ n : ℕ, IsFiniteCountingMeasure (μs n)) ∧ μ = Measure.sum μs :=
  Iff.rfl

/-- Every finite counting measure is a counting measure. -/
theorem IsFiniteCountingMeasure.isCountingMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsFiniteCountingMeasure μ) : IsCountingMeasure μ := by
  refine ⟨fun n ↦ Nat.casesOn n μ (fun _ ↦ 0), ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hμ
    | succ _ => exact isFiniteCountingMeasure_zero
  · ext B hB
    rw [Measure.sum_apply _ hB, tsum_eq_single 0]
    · simp
    · intro n hn
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ _ => simp

/-- The zero measure is a counting measure. -/
theorem isCountingMeasure_zero {X : Type*} [MeasurableSpace X] :
    IsCountingMeasure (0 : Measure X) :=
  isFiniteCountingMeasure_zero.isCountingMeasure

/-- A Dirac mass is a counting measure. -/
theorem isCountingMeasure_dirac {X : Type*} [MeasurableSpace X] (x : X) :
    IsCountingMeasure (Measure.dirac x) :=
  (isFiniteCountingMeasure_dirac x).isCountingMeasure

/-- Every counting measure is integer-valued. -/
theorem IsCountingMeasure.isIntegerValued {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCountingMeasure μ) : μ.IsIntegerValued := by
  obtain ⟨μs, hfin, rfl⟩ := hμ
  exact Measure.IsIntegerValued.sum fun n ↦ (hfin n).isIntegerValued

/-- Every counting measure is `s`-finite. -/
theorem IsCountingMeasure.sFinite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCountingMeasure μ) : SFinite μ := by
  obtain ⟨μs, hfin, rfl⟩ := hμ
  exact ⟨⟨μs, fun n ↦ (hfin n).isFiniteMeasure, rfl⟩⟩

/-- A `ℕ`-indexed sum of counting measures is a counting measure. -/
theorem isCountingMeasure_sum {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} (hμ : ∀ i : ℕ, IsCountingMeasure (μ i)) :
    IsCountingMeasure (Measure.sum μ) := by
  choose ν hν_fin hν_eq using hμ
  refine ⟨fun k ↦ ν (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hν_fin _ _, ?_⟩
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  simp_rw [hν_eq, Measure.sum_apply _ hB]
  rw [← (tsum_prod (f := fun i j ↦ ν i j B)), ← Equiv.tsum_eq Nat.pairEquiv]
  refine tsum_congr fun c ↦ ?_
  rw [show Nat.unpair (Nat.pairEquiv c) = c from Nat.pairEquiv.symm_apply_apply c]

/-- Every `σ`-finite integer-valued measure is a counting measure. -/
theorem isCountingMeasure_of_isIntegerValued_of_sigmaFinite
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hint : μ.IsIntegerValued) [SigmaFinite μ] : IsCountingMeasure μ := by
  let S (n : ℕ) : Set X := disjointed (spanningSets μ) n
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ) n
  refine ⟨fun n ↦ μ.restrict (S n), fun n ↦ ?_, ?_⟩
  · refine (isFiniteCountingMeasure_iff_isFiniteMeasure_and_isIntegerValued _).mpr ⟨?_, ?_⟩
    · exact isFiniteMeasure_restrict.mpr
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne
          (measure_mono (disjointed_subset _ _)))
    · exact hint.restrict
  · rw [← Measure.restrict_iUnion (disjoint_disjointed (spanningSets μ)) hS_meas,
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

/-- Definition 2.1: A point process on `X` over `(Ω, P)` is a measurable random measure `η`
whose realizations almost surely belong to `𝐍(X)`. -/
def IsPointProcess {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (η : Ω → Measure X) : Prop :=
  Measurable η ∧ ∀ᵐ ω ∂P, IsCountingMeasure (η ω)

theorem isPointProcess_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (η : Ω → Measure X) :
    IsPointProcess P η ↔ Measurable η ∧ ∀ᵐ ω ∂P, IsCountingMeasure (η ω) :=
  Iff.rfl

@[simp, grind =]
theorem isPointProcess_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (η : Ω → Measure X) :
    IsPointProcess P η ↔ Measurable η ∧ ∀ᵐ ω ∂P, IsCountingMeasure (η ω) :=
  Iff.rfl

/-! ### Poisson Point Process Definition and Equivalence -/

/-- Definition 2.2: A point process `η` on `X` over `(Ω, P)` is a Poisson point process with
`s`-finite intensity measure `Λ` if finite-intensity sets have Poisson counts,
infinite-intensity sets have a.s. infinite counts, and counts on pairwise disjoint measurable
sets are independent. -/
def IsPaperPoissonPointProcess {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (η : Ω → Measure X) (Λ : Measure X) : Prop :=
  Measurable η ∧
    (∀ᵐ ω ∂P, IsCountingMeasure (η ω)) ∧
    SFinite Λ ∧
    (∀ B : Set X, MeasurableSet B → Λ B < ∞ → ∀ k : ℕ,
      P.real {ω | η ω B = k} =
        Real.exp (-(Λ B).toReal) * (Λ B).toReal ^ k / k !) ∧
    (∀ B : Set X, MeasurableSet B → Λ B = ∞ → ∀ᵐ ω ∂P, η ω B = ∞) ∧
    (∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
      Pairwise (Disjoint on B) → iIndepFun (fun i ω ↦ η ω (B i)) P)

theorem isPaperPoissonPointProcess_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (η : Ω → Measure X) (Λ : Measure X) :
    IsPaperPoissonPointProcess P η Λ ↔
      Measurable η ∧
        (∀ᵐ ω ∂P, IsCountingMeasure (η ω)) ∧
        SFinite Λ ∧
        (∀ B : Set X, MeasurableSet B → Λ B < ∞ → ∀ k : ℕ,
          P.real {ω | η ω B = k} =
            Real.exp (-(Λ B).toReal) * (Λ B).toReal ^ k / k !) ∧
        (∀ B : Set X, MeasurableSet B → Λ B = ∞ → ∀ᵐ ω ∂P, η ω B = ∞) ∧
        (∀ (m : ℕ) (B : Fin m → Set X), (∀ i, MeasurableSet (B i)) →
          Pairwise (Disjoint on B) → iIndepFun (fun i ω ↦ η ω (B i)) P) :=
  Iff.rfl

/-- Every paper Poisson point process is a point process. -/
theorem IsPaperPoissonPointProcess.isPointProcess
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (h : IsPaperPoissonPointProcess P η Λ) : IsPointProcess P η :=
  ⟨h.1, h.2.1⟩

/-- The underlying sample measure of a paper Poisson point process is a probability measure. -/
theorem IsPaperPoissonPointProcess.isProbabilityMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (h : IsPaperPoissonPointProcess P η Λ) : IsProbabilityMeasure P :=
  (h.2.2.2.2.2 0 (fun _ ↦ ∅) (fun _ ↦ .empty) (by simp)).isProbabilityMeasure

private theorem measure_ennreal_eq_of_singleton_natCast
    {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν_range : ν (Set.range (Nat.cast : ℕ → ℝ≥0∞)) = 1)
    (hsing : ∀ k : ℕ, μ {(k : ℝ≥0∞)} = ν {(k : ℝ≥0∞)}) : μ = ν := by
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ ({(k : ℝ≥0∞)} : Set ℝ≥0∞)) :=
    fun _ _ hij ↦ Set.disjoint_singleton.mpr (Nat.cast_injective.ne hij)
  have hmeas : ∀ k : ℕ, MeasurableSet ({(k : ℝ≥0∞)} : Set ℝ≥0∞) :=
    fun _ ↦ measurableSet_singleton _
  have hunion : (⋃ k : ℕ, ({(k : ℝ≥0∞)} : Set ℝ≥0∞)) = Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
    ext x; simp [eq_comm]
  have hμ_range : μ (Set.range (Nat.cast : ℕ → ℝ≥0∞)) = 1 := by
    rw [← hunion, measure_iUnion hdisj hmeas]
    simp_rw [hsing]
    rw [← measure_iUnion hdisj hmeas, hunion, hν_range]
  have hμ_compl : μ (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = 0 := by
    rw [measure_compl (Set.countable_range _).measurableSet (measure_ne_top μ _), hμ_range,
      measure_univ, tsub_self]
  have hν_compl : ν (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = 0 := by
    rw [measure_compl (Set.countable_range _).measurableSet (measure_ne_top ν _), hν_range,
      measure_univ, tsub_self]
  ext S hS
  have hS_split (ρ : Measure ℝ≥0∞) (hρ : ρ (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = 0) :
      ρ S = ∑' k : ℕ, S.indicator (fun _ ↦ ρ {(k : ℝ≥0∞)}) (k : ℝ≥0∞) := by
    have h1 : ρ S = ρ (S ∩ Set.range (Nat.cast : ℕ → ℝ≥0∞)) := by
      have hdiff : ρ (S \ Set.range (Nat.cast : ℕ → ℝ≥0∞)) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hρ
      rw [← measure_inter_add_sdiff S (Set.countable_range (Nat.cast : ℕ → ℝ≥0∞)).measurableSet,
        hdiff, add_zero]
    have hS_iUnion :
        ρ (⋃ k : ℕ, S ∩ {(k : ℝ≥0∞)}) = ∑' k : ℕ, ρ (S ∩ {(k : ℝ≥0∞)}) := by
      apply measure_iUnion
      · intro i j hij
        exact (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
      · intro k
        exact hS.inter (hmeas k)
    rw [h1, ← hunion, Set.inter_iUnion, hS_iUnion]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : (k : ℝ≥0∞) ∈ S <;> simp [hk]
  rw [hS_split μ hμ_compl, hS_split ν hν_compl]
  exact tsum_congr fun k ↦ by by_cases hk : (k : ℝ≥0∞) ∈ S <;> simp [hk, hsing k]

/-- Forward implication: every paper Poisson point process is a `TauCeti` Poisson random
measure. -/
theorem IsPaperPoissonPointProcess.isPoissonRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (h : IsPaperPoissonPointProcess P η Λ) :
    TauCeti.Probability.IsPoissonRandomMeasure P η Λ := by
  let := h.isProbabilityMeasure
  refine TauCeti.Probability.isPoissonRandomMeasure_iff.mpr ⟨h.1, ?_, h.2.2.2.2.1⟩
  intro n A hA hd
  refine ⟨h.2.2.2.2.2 n A (fun i ↦ (hA i).1) hd, fun i ↦ ?_⟩
  have hmeas_i : Measurable (fun ω ↦ η ω (A i)) :=
    (Measure.measurable_coe (hA i).1).comp h.1
  refine ⟨hmeas_i.aemeasurable, ?_⟩
  have hprob_map : IsProbabilityMeasure (P.map fun ω ↦ η ω (A i)) :=
    ⟨by rw [Measure.map_apply hmeas_i MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let := hprob_map
  have hν_range :
      ((poissonMeasure (Λ (A i)).toNNReal).map
        (Nat.cast : ℕ → ℝ≥0∞)) (Set.range (Nat.cast : ℕ → ℝ≥0∞)) = 1 := by
    rw [Measure.map_apply Measurable.of_discrete (Set.countable_range _).measurableSet,
      Set.preimage_range, measure_univ]
  refine measure_ennreal_eq_of_singleton_natCast hν_range fun k ↦ ?_
  rw [Measure.map_apply hmeas_i (measurableSet_singleton _),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(k : ℝ≥0∞)} = {k} := by ext m; simp
  rw [hpre, poissonMeasure_singleton, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  change ENNReal.ofReal (P.real {ω | η ω (A i) = k}) = _
  rw [h.2.2.2.1 (A i) (hA i).1 (hA i).2 k]
  rfl

private theorem isPaperPoissonPointProcess_of_isPoissonRandomMeasure_of_ae_counting
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    (hcnt : ∀ᵐ ω ∂P, IsCountingMeasure (η ω))
    (hsf : SFinite Λ) :
    IsPaperPoissonPointProcess P η Λ := by
  let := h.isProbabilityMeasure
  refine ⟨h.measurable, hcnt, hsf, ?_, fun B hB hinf ↦ h.ae_eq_top hB hinf, ?_⟩
  · intro B hB hfin k
    have hlaw := h.hasLaw hB hfin
    have hmeas_B : Measurable (fun ω ↦ η ω B) := (Measure.measurable_coe hB).comp h.measurable
    have hmass : P {ω | η ω B = k} =
        ENNReal.ofReal (Real.exp (-(Λ B).toReal) * (Λ B).toReal ^ k / k !) := by
      have heq : P {ω | η ω B = k} = (P.map fun ω ↦ η ω B) {(k : ℝ≥0∞)} :=
        (Measure.map_apply hmeas_B (measurableSet_singleton _)).symm
      rw [heq, hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(k : ℝ≥0∞)} = {k} := by ext m; simp
      rw [hpre, poissonMeasure_singleton]
      rfl
    change (P {ω | η ω B = k}).toReal = _
    rw [hmass, ENNReal.toReal_ofReal (by positivity)]
  · intro m B hB hd
    exact h.iIndepFun_eval hB hd

/-- Reverse implication: on a countably generated measurable space with `σ`-finite intensity,
every `TauCeti` Poisson random measure is a paper Poisson point process. -/
theorem isPaperPoissonPointProcess_of_isPoissonRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P η Λ) :
    IsPaperPoissonPointProcess P η Λ := by
  refine isPaperPoissonPointProcess_of_isPoissonRandomMeasure_of_ae_counting h ?_ inferInstance
  filter_upwards [h.ae_isIntegerValued, h.ae_sigmaFinite] with ω hint hsf
  let := hsf
  exact isCountingMeasure_of_isIntegerValued_of_sigmaFinite hint

/-- Equivalence between Definition 2.2 (`IsPaperPoissonPointProcess`) and
`TauCeti.Probability.IsPoissonRandomMeasure` on countably generated measurable spaces with
`σ`-finite intensity. -/
theorem isPaperPoissonPointProcess_iff_isPoissonRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (P : Measure Ω) (η : Ω → Measure X) (Λ : Measure X) [SigmaFinite Λ] :
    IsPaperPoissonPointProcess P η Λ ↔
      TauCeti.Probability.IsPoissonRandomMeasure P η Λ :=
  ⟨IsPaperPoissonPointProcess.isPoissonRandomMeasure,
    isPaperPoissonPointProcess_of_isPoissonRandomMeasure⟩

/-! ### Mixed Binomial Processes -/

/-- Definition 2.3: A random measure `η` is a mixed binomial process with mixing distribution `ν`
on `ℕ` and sampling distribution `μ` on `X` if `η ω = ∑ k ∈ Finset.range (κ ω), dirac (θ k ω)`,
where `κ` has law `ν`, `(θ k)` is an i.i.d. sequence with law `μ`, and `κ` is independent of
`(θ k)`. -/
def IsMixedBinomialProcess {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (ν : Measure ℕ) (μ : Measure X)
    (κ : Ω → ℕ) (θ : ℕ → Ω → X) (η : Ω → Measure X) : Prop :=
  IsProbabilityMeasure ν ∧
    IsProbabilityMeasure μ ∧
    HasLaw κ ν P ∧
    (∀ k : ℕ, HasLaw (θ k) μ P) ∧
    IndepFun κ (fun ω k ↦ θ k ω) P ∧
    iIndepFun θ P ∧
    ∀ ω : Ω, η ω = ∑ k ∈ Finset.range (κ ω), Measure.dirac (θ k ω)

theorem isMixedBinomialProcess_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (ν : Measure ℕ) (μ : Measure X)
    (κ : Ω → ℕ) (θ : ℕ → Ω → X) (η : Ω → Measure X) :
    IsMixedBinomialProcess P ν μ κ θ η ↔
      IsProbabilityMeasure ν ∧
        IsProbabilityMeasure μ ∧
        HasLaw κ ν P ∧
        (∀ k : ℕ, HasLaw (θ k) μ P) ∧
        IndepFun κ (fun ω k ↦ θ k ω) P ∧
        iIndepFun θ P ∧
        ∀ ω : Ω, η ω = ∑ k ∈ Finset.range (κ ω), Measure.dirac (θ k ω) :=
  Iff.rfl

/-- A mixed binomial process formed from measurable `κ` and `θ` is measurable. -/
theorem IsMixedBinomialProcess.measurable_of_measurable
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ν : Measure ℕ} {μ : Measure X}
    {κ : Ω → ℕ} {θ : ℕ → Ω → X} {η : Ω → Measure X}
    (hmb : IsMixedBinomialProcess P ν μ κ θ η)
    (hκ : Measurable κ) (hθ : ∀ k : ℕ, Measurable (θ k)) : Measurable η := by
  have hsum_meas : Measurable fun p : ℕ × (ℕ → X) ↦
      ∑ k ∈ Finset.range p.1, Measure.dirac (p.2 k) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply k)
  have heq : η = (fun p : ℕ × (ℕ → X) ↦ ∑ k ∈ Finset.range p.1, Measure.dirac (p.2 k)) ∘
      fun ω ↦ (κ ω, fun k ↦ θ k ω) := funext fun ω ↦ hmb.2.2.2.2.2.2 ω
  rw [heq]
  exact hsum_meas.comp (hκ.prodMk (measurable_pi_iff.mpr hθ))

/-- Proposition 1: A measurable mixed binomial process with Poisson mixing distribution
`Poisson(γ)` (`γ ≥ 0`) and sampling distribution `μ` is a Poisson point process with intensity
`γ • μ`. -/
theorem isPoissonRandomMeasure_of_mixedBinomial
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} {γ : ℝ} (hγ : 0 ≤ γ)
    {κ : Ω → ℕ} {θ : ℕ → Ω → X} {η : Ω → Measure X}
    (hmb : IsMixedBinomialProcess P (poissonMeasure γ.toNNReal) μ κ θ η)
    (hη : Measurable η) :
    TauCeti.Probability.IsPoissonRandomMeasure P η (ENNReal.ofReal γ • μ) := by
  let := hmb.2.1
  have hκ := hmb.2.2.1
  let := hκ.isProbabilityMeasure
  have hθ_pi : HasLaw (fun ω k ↦ θ k ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hmb.2.2.2.2.2.1.hasLaw_infinitePi hmb.2.2.2.1
      (aemeasurable_pi_iff.mpr fun k ↦ (hmb.2.2.2.1 k).aemeasurable)
  have hpair : HasLaw (fun ω ↦ (κ ω, fun k ↦ θ k ω))
      ((poissonMeasure γ.toNNReal).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) P := by
    refine ⟨hκ.aemeasurable.prodMk hθ_pi.aemeasurable, ?_⟩
    rw [← hκ.map_eq, ← hθ_pi.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hκ.aemeasurable hθ_pi.aemeasurable).mp
      hmb.2.2.2.2.1
  have hsum_meas : Measurable fun p : ℕ × (ℕ → X) ↦
      ∑ k ∈ Finset.range p.1, Measure.dirac (p.2 k) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply k)
  have hlaw_η : HasLaw η (TauCeti.Probability.finitePoissonLaw γ.toNNReal μ) P := by
    have hcomp := (hasLaw_map hsum_meas.aemeasurable
      (P := (poissonMeasure γ.toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ μ))).comp hpair
    rw [← TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi] at hcomp
    exact hcomp.congr (Filter.Eventually.of_forall fun ω ↦ hmb.2.2.2.2.2.2 ω)
  rw [ENNReal.ofReal_eq_coe_nnreal hγ, ← Real.toNNReal_of_nonneg hγ]
  exact (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw γ.toNNReal μ).of_identDistrib
    hη (hlaw_η.identDistrib ⟨aemeasurable_id, Measure.map_id⟩).symm

/-- Proposition 1 (Definition 2.2 form): A measurable mixed binomial process with Poisson mixing
distribution `Poisson(γ)` (`γ ≥ 0`) and sampling distribution `μ` is a paper Poisson point process
with intensity `γ • μ`, without countably generated or `σ`-finite side assumptions. -/
theorem isPaperPoissonPointProcess_of_mixedBinomial
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} {γ : ℝ} (hγ : 0 ≤ γ)
    {κ : Ω → ℕ} {θ : ℕ → Ω → X} {η : Ω → Measure X}
    (hmb : IsMixedBinomialProcess P (poissonMeasure γ.toNNReal) μ κ θ η)
    (hη : Measurable η) :
    IsPaperPoissonPointProcess P η (ENNReal.ofReal γ • μ) := by
  have hprm := isPoissonRandomMeasure_of_mixedBinomial hγ hmb hη
  have hcnt : ∀ᵐ ω ∂P, IsCountingMeasure (η ω) := Filter.Eventually.of_forall fun ω ↦ by
    rw [hmb.2.2.2.2.2.2 ω]
    exact (isFiniteCountingMeasure_finsetSum (Finset.range (κ ω))
      fun k _ ↦ isFiniteCountingMeasure_dirac (θ k ω)).isCountingMeasure
  have hfin : IsFiniteMeasure (ENNReal.ofReal γ • μ) := by
    let := hmb.2.1
    exact ⟨by simp [measure_univ]⟩
  let := hfin
  exact isPaperPoissonPointProcess_of_isPoissonRandomMeasure_of_ae_counting hprm hcnt inferInstance

/-! ### Superposition and Mapping Theorems -/

/-- Countable independent superposition of Poisson random measures sums their intensities. -/
theorem isPoissonRandomMeasure_sum
    {ι Ω X : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : ι → Ω → Measure X} {Λ : ι → Measure X}
    (hind : iIndepFun η P)
    (hη : ∀ i : ι, TauCeti.Probability.IsPoissonRandomMeasure P (η i) (Λ i)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum (fun i ↦ η i ω)) (Measure.sum Λ) := by
  have hmeas : Measurable fun ω ↦ Measure.sum (fun i ↦ η i ω) :=
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun i ↦ (hη i).measurable)
  exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hmeas fun f hf ↦
    hind.laplaceFunctional_sum_eq_expNeg (fun i ↦ (hη i).measurable) hf
      fun i ↦ (hη i).laplaceFunctional_eq_expNeg hf

/-- Theorem 2.1 (Superposition theorem): A sequence of independent Poisson point processes `η_i`
with intensities `Λ_i` has superposition `∑' i, η_i` equal to a Poisson point process with
intensity `∑' i, Λ_i`. -/
theorem isPoissonRandomMeasure_sum_nat
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : ℕ → Ω → Measure X} {Λ : ℕ → Measure X}
    (hind : iIndepFun η P)
    (hη : ∀ i : ℕ, TauCeti.Probability.IsPoissonRandomMeasure P (η i) (Λ i)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum (fun i ↦ η i ω)) (Measure.sum Λ) :=
  isPoissonRandomMeasure_sum hind hη

/-- Theorem 2.1 (Superposition theorem, Definition 2.2 form): A sequence of independent paper
Poisson point processes `η_i` with `s`-finite intensities `Λ_i` has superposition `∑' i, η_i`
equal to a paper Poisson point process with `s`-finite intensity `∑' i, Λ_i`. -/
theorem isPaperPoissonPointProcess_sum_nat
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {η : ℕ → Ω → Measure X} {Λ : ℕ → Measure X}
    (hind : iIndepFun η P)
    (hη : ∀ i : ℕ, IsPaperPoissonPointProcess P (η i) (Λ i)) :
    IsPaperPoissonPointProcess P
      (fun ω ↦ Measure.sum (fun i ↦ η i ω)) (Measure.sum Λ) := by
  have hprm := isPoissonRandomMeasure_sum_nat hind fun i ↦ (hη i).isPoissonRandomMeasure
  have hcnt : ∀ᵐ ω ∂P, IsCountingMeasure (Measure.sum (fun i ↦ η i ω)) :=
    (ae_all_iff.mpr fun i ↦ (hη i).2.1).mono fun _ hω ↦ isCountingMeasure_sum hω
  have hsf : SFinite (Measure.sum Λ) := by
    have hsf_i : ∀ i : ℕ, SFinite (Λ i) := fun i ↦ (hη i).2.2.1
    let m : ℕ × ℕ → Measure X := fun p ↦ @sfiniteSeq X _ (Λ p.1) (hsf_i p.1) p.2
    have hm_fin : ∀ p : ℕ × ℕ, IsFiniteMeasure (m p) := fun p ↦ by
      let := hsf_i p.1
      exact inferInstance
    have hsum_eq : Measure.sum m = Measure.sum Λ := by
      ext B hB
      rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB,
        tsum_prod (f := fun i j ↦ @sfiniteSeq X _ (Λ i) (hsf_i i) j B)]
      refine tsum_congr fun i ↦ ?_
      let := hsf_i i
      rw [← Measure.sum_apply _ hB, sum_sfiniteSeq (Λ i)]
    rw [← hsum_eq]
    exact sfinite_sum_of_countable m
  exact isPaperPoissonPointProcess_of_isPoissonRandomMeasure_of_ae_counting hprm hcnt hsf

/-- Measurable mapping preserves Poisson random measures with pushed-forward intensity. -/
theorem isPoissonRandomMeasure_map
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    {f : X → Y} (hf : Measurable f) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (η ω).map f) (Λ.map f) :=
  hη.map hf

/-- Theorem 2.2 (Mapping theorem): If `η` is a Poisson point process on `X` with intensity `Λ`
and `f : X → Y` is measurable such that `Λ.map f` has no atoms, then `f ∘ η` is a Poisson point
process on `Y` with atomless intensity `Λ.map f`. -/
theorem isPoissonRandomMeasure_map_of_noAtoms
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {η : Ω → Measure X} {Λ : Measure X}
    (hη : TauCeti.Probability.IsPoissonRandomMeasure P η Λ)
    {f : X → Y} (hf : Measurable f) [NullSingletonClass (Λ.map f)] :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (η ω).map f) (Λ.map f) ∧
      ∀ y : Y, (Λ.map f) {y} = 0 :=
  ⟨hη.map hf, fun y ↦ measure_singleton y⟩

/-! ### Marked Point Processes, Bernoulli Thinning, and Thinning Algorithm -/

/-- Equation (1): Marked point process `ς ω = ∑ k ∈ Finset.range (κ ω), dirac (θ k ω, ϖ k ω)`
attaching marks `ϖ k ω` in `M` to points `θ k ω` in `X`. -/
def markedPointProcess {Ω X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    (κ : Ω → ℕ) (θ : ℕ → Ω → X) (ϖ : ℕ → Ω → M) (ω : Ω) : Measure (X × M) :=
  ∑ k ∈ Finset.range (κ ω), Measure.dirac (θ k ω, ϖ k ω)

theorem markedPointProcess_def
    {Ω X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    (κ : Ω → ℕ) (θ : ℕ → Ω → X) (ϖ : ℕ → Ω → M) :
    markedPointProcess κ θ ϖ =
      fun ω ↦ ∑ k ∈ Finset.range (κ ω), Measure.dirac (θ k ω, ϖ k ω) :=
  rfl

@[simp, grind =]
theorem markedPointProcess_apply
    {Ω X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    (κ : Ω → ℕ) (θ : ℕ → Ω → X) (ϖ : ℕ → Ω → M) (ω : Ω) :
    markedPointProcess κ θ ϖ ω =
      ∑ k ∈ Finset.range (κ ω), Measure.dirac (θ k ω, ϖ k ω) :=
  rfl

/-- Equation (2): Bernoulli thinning probability kernel
`ℓ_π(x, ·) = (1 - π(x)) δ_{false} + π(x) δ_{true}` on `Bool`. -/
def bernoulliThinningKernel {X : Type*} [MeasurableSpace X]
    (π : X → ℝ) (hπ : Measurable π) : Kernel X Bool where
  toFun x :=
    ENNReal.ofReal (1 - π x) • Measure.dirac false +
      ENNReal.ofReal (π x) • Measure.dirac true
  measurable' := by
    refine Measure.measurable_measure.mpr fun s _ ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hπ)).mul_const _).add
      ((ENNReal.measurable_ofReal.comp hπ).mul_const _)

@[simp, grind =]
theorem bernoulliThinningKernel_apply {X : Type*} [MeasurableSpace X]
    (π : X → ℝ) (hπ : Measurable π) (x : X) :
    bernoulliThinningKernel π hπ x =
      ENNReal.ofReal (1 - π x) • Measure.dirac false +
        ENNReal.ofReal (π x) • Measure.dirac true :=
  rfl

theorem bernoulliThinningKernel_apply_true {X : Type*} [MeasurableSpace X]
    (π : X → ℝ) (hπ : Measurable π) (x : X) :
    bernoulliThinningKernel π hπ x {true} = ENNReal.ofReal (π x) := by
  simp [bernoulliThinningKernel_apply]

theorem bernoulliThinningKernel_apply_false {X : Type*} [MeasurableSpace X]
    (π : X → ℝ) (hπ : Measurable π) (x : X) :
    bernoulliThinningKernel π hπ x {false} = ENNReal.ofReal (1 - π x) := by
  simp [bernoulliThinningKernel_apply]

/-- Whenever `0 ≤ π x ≤ 1` for all `x`, `bernoulliThinningKernel` is a Markov kernel. -/
theorem isMarkovKernel_bernoulliThinningKernel {X : Type*} [MeasurableSpace X]
    {π : X → ℝ} (hπ : Measurable π) (hπ_bounds : ∀ x : X, 0 ≤ π x ∧ π x ≤ 1) :
    IsMarkovKernel (bernoulliThinningKernel π hπ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  obtain ⟨h0, h1⟩ := hπ_bounds x
  simp only [bernoulliThinningKernel_apply, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Projecting retained points `{p : X × Bool | p.2 = true}` of a marked Poisson point process
with intensity `Λ ⊗ₘ bernoulliThinningKernel π hπ` yields a Poisson point process with thinned
intensity `Λ.withDensity (fun x ↦ ENNReal.ofReal (π x))`. -/
theorem isPoissonRandomMeasure_thinned_of_marked
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Λ : Measure X} [SFinite Λ]
    {π : X → ℝ} (hπ : Measurable π) (hπ_bounds : ∀ x : X, 0 ≤ π x ∧ π x ≤ 1)
    {ς : Ω → Measure (X × Bool)}
    (hς : TauCeti.Probability.IsPoissonRandomMeasure P ς
      (Λ.compProd (bernoulliThinningKernel π hπ))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((ς ω).restrict {p : X × Bool | p.2 = true}).map Prod.fst)
      (Λ.withDensity (fun x ↦ ENNReal.ofReal (π x))) := by
  let := isMarkovKernel_bernoulliThinningKernel hπ hπ_bounds
  have hA : MeasurableSet {p : X × Bool | p.2 = true} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hproj := (hς.restrict hA).map measurable_fst
  have hint :
      ((Λ.compProd (bernoulliThinningKernel π hπ)).restrict
        {p : X × Bool | p.2 = true}).map Prod.fst =
        Λ.withDensity (fun x ↦ ENNReal.ofReal (π x)) := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      Measure.compProd_apply ((measurable_fst hB).inter hA), withDensity_apply _ hB,
      ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hpre : Prod.mk x ⁻¹' (Prod.fst ⁻¹' B ∩ {p : X × Bool | p.2 = true}) = {true} := by
        ext b; simp [hx]
      simp [hx, hpre]
    · have hpre : Prod.mk x ⁻¹' (Prod.fst ⁻¹' B ∩ {p : X × Bool | p.2 = true}) = ∅ := by
        ext b; simp [hx]
      simp [hx, hpre]
  rwa [hint] at hproj

/-- Section 2 Thinning (eq. (2)): Independent Bernoulli thinning of a Poisson point process with
retention probability `π : X → [0, 1]` via uniform `[0, 1]` marks yields a Poisson point process
with intensity `Λ.withDensity (fun x ↦ ENNReal.ofReal (π x))`. -/
theorem isPoissonRandomMeasure_thinned
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Λ : Measure X}
    {π : X → ℝ} (hπ : Measurable π) (hπ_bounds : ∀ x : X, 0 ≤ π x ∧ π x ≤ 1)
    {M : Ω → Measure (X × ℝ)}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (Λ.prod ((volume : Measure ℝ).restrict (Set.Icc 0 1)))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {p : X × ℝ | p.2 ≤ π p.1}).map Prod.fst)
      (Λ.withDensity (fun x ↦ ENNReal.ofReal (π x))) :=
  (hM.thinning_of_prod_restrict_Icc hπ (fun x ↦ (hπ_bounds x).1) (fun x ↦ (hπ_bounds x).2)).2.1

/-- Algorithm 1 (Step 1, candidate process): The ground projection of the uniformly marked
candidate Poisson point process on `B × [0, 1]` is a Poisson point process on `X` with intensity
`ENNReal.ofReal lamMax • μ.restrict B`. -/
theorem isPoissonRandomMeasure_thinningAlgorithm_candidates
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} {B : Set X} {lamMax : ℝ}
    {M : Ω → Measure (X × ℝ)}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lamMax • μ.restrict B).prod
        ((volume : Measure ℝ).restrict (Set.Icc 0 1)))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (M ω).map Prod.fst) (ENNReal.ofReal lamMax • μ.restrict B) := by
  have hacc := hM.acceptance MeasurableSet.univ
  have hvol : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
  have h1 : (ENNReal.ofReal lamMax • μ.restrict B).withDensity (fun _ ↦ 1) =
      ENNReal.ofReal lamMax • μ.restrict B :=
    withDensity_one
  simpa only [Measure.restrict_univ, Set.preimage_univ, hvol, h1] using hacc

/-- Algorithm 1 (Thinning algorithm): Thinning a candidate homogeneous Poisson point process on
`B × [0, 1]` with upper-bound intensity
`(ENNReal.ofReal lamMax • μ.restrict B).prod ((volume : Measure ℝ).restrict (Set.Icc 0 1))`
via acceptance probability `t(x) = lam x / lamMax` yields a Poisson point process on `X` with
intensity `(μ.restrict B).withDensity (fun x ↦ ENNReal.ofReal (lam x))`. -/
theorem isPoissonRandomMeasure_thinningAlgorithm
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B)
    {lamMax : ℝ} (hlamMax : 0 < lamMax)
    {lam : X → ℝ} (hlam_meas : Measurable lam)
    (hlam_bounds : ∀ x ∈ B, 0 ≤ lam x ∧ lam x ≤ lamMax)
    {M : Ω → Measure (X × ℝ)}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lamMax • μ.restrict B).prod
        ((volume : Measure ℝ).restrict (Set.Icc 0 1)))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {p : X × ℝ | p.2 ≤ lam p.1 / lamMax}).map Prod.fst)
      ((μ.restrict B).withDensity (fun x ↦ ENNReal.ofReal (lam x))) := by
  let p : X → ℝ := B.indicator (fun x ↦ lam x / lamMax)
  have hp : Measurable p := (hlam_meas.div_const lamMax).indicator hB
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [p, Set.indicator_of_mem hx]
      exact div_nonneg (hlam_bounds x hx).1 hlamMax.le
    · simp [p, Set.indicator_of_notMem hx]
  have hp1 : ∀ x, p x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [p, Set.indicator_of_mem hx]
      exact (div_le_one hlamMax).mpr (hlam_bounds x hx).2
    · simp [p, Set.indicator_of_notMem hx]
  have hthin := (hM.thinning_of_prod_restrict_Icc hp hp0 hp1).2.1
  have hcand := isPoissonRandomMeasure_thinningAlgorithm_candidates hM
  have hΛ_compl : (ENNReal.ofReal lamMax • μ.restrict B) Bᶜ = 0 := by
    simp [Measure.restrict_apply hB.compl]
  have hmeas_c : Measurable fun ω ↦ ((M ω).map Prod.fst) Bᶜ :=
    (Measure.measurable_coe hB.compl).comp hcand.measurable
  have hP0 : P {ω | ((M ω).map Prod.fst) Bᶜ = 0} = 1 := by
    have heq : P {ω | ((M ω).map Prod.fst) Bᶜ = 0} =
        (P.map fun ω ↦ ((M ω).map Prod.fst) Bᶜ) {(0 : ℝ≥0∞)} :=
      (Measure.map_apply hmeas_c (measurableSet_singleton _)).symm
    rw [heq, (hcand.hasLaw hB.compl (by rw [hΛ_compl]; exact ENNReal.zero_lt_top)).map_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} := by ext m; simp
    rw [hpre, hΛ_compl, ENNReal.toNNReal_zero, poissonMeasure_singleton]
    simp
  have hae_zero : ∀ᵐ ω ∂P, M ω {q : X × ℝ | q.1 ∉ B} = 0 := by
    have hcompl : P {ω | ((M ω).map Prod.fst) Bᶜ = 0}ᶜ = 0 := by
      let := hcand.isProbabilityMeasure
      rw [measure_compl (measurableSet_eq_fun hmeas_c measurable_const) (measure_ne_top P _),
        hP0, measure_univ, tsub_self]
    filter_upwards [ae_iff.mpr hcompl] with ω hω
    rw [Measure.map_apply measurable_fst hB.compl] at hω
    exact hω
  have hae_eq :
      (fun ω ↦ ((M ω).restrict {q : X × ℝ | q.2 ≤ p q.1}).map Prod.fst) =ᵐ[P]
        fun ω ↦ ((M ω).restrict {q : X × ℝ | q.2 ≤ lam q.1 / lamMax}).map Prod.fst := by
    filter_upwards [hae_zero] with ω hω
    have hqB : ∀ᵐ q ∂(M ω), q.1 ∈ B := ae_iff.mpr (by simpa using hω)
    have hset : ({q : X × ℝ | q.2 ≤ p q.1} : Set (X × ℝ)) =ᵐ[M ω]
        {q : X × ℝ | q.2 ≤ lam q.1 / lamMax} := by
      filter_upwards [hqB] with q hq
      simp only [p, Set.indicator_of_mem hq]
    rw [Measure.restrict_congr_set hset]
  have hA_target : MeasurableSet {q : X × ℝ | q.2 ≤ lam q.1 / lamMax} :=
    measurableSet_le measurable_snd ((hlam_meas.div_const lamMax).comp measurable_fst)
  have hmeas_target :
      Measurable fun ω ↦ ((M ω).restrict {q : X × ℝ | q.2 ≤ lam q.1 / lamMax}).map Prod.fst :=
    ((hM.restrict hA_target).map measurable_fst).measurable
  have hcongr := hthin.congr hmeas_target hae_eq
  have hint :
      (ENNReal.ofReal lamMax • μ.restrict B).withDensity (fun x ↦ ENNReal.ofReal (p x)) =
        (μ.restrict B).withDensity (fun x ↦ ENNReal.ofReal (lam x)) := by
    ext S hS
    rw [withDensity_apply _ hS, withDensity_apply _ hS,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _
        (show Measurable fun x ↦ ENNReal.ofReal (p x) from ENNReal.measurable_ofReal.comp hp),
      Measure.restrict_restrict hS, setLIntegral_congr_fun (hS.inter hB) ?_]
    intro x hx
    dsimp only [p]
    rw [Set.indicator_of_mem hx.2, ← ENNReal.ofReal_mul hlamMax.le, mul_div_cancel₀ _ hlamMax.ne']
  rwa [hint] at hcongr

end Papers.arxiv_2510_05994
