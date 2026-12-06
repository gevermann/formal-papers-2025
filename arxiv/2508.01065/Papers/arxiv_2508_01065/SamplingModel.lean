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

public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.PrevalenceVariance
public import Papers.arxiv_2508_01065.SpectralAndErrorBounds

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Literal I.I.D. Sample Space and Empirical Estimator Bridge

This module formalizes the literal i.i.d. sample space `Ω = Fin s → ι × Γ` corresponding to the
collection of measurements `𝒮 = {r₁, …, r_s}` from Sections 2 and 3 (Eqs. 1, 10, 11, lines 122–140
and 247–258) of Patrone and Kearsley (`arXiv:2508.01065v1`), and proves that pushing forward the
i.i.d. law `iidSampleMeasure` along the cell/class count map `iidSampleCounts` recovers the
two-stage discrete multinomial law `sampleMeasure` of `PrevalenceVariance.lean`.

## Main declarations

- `Papers.«arxiv-2508.01065».singleSampleMeasure`: Joint single-sample law on `ι × Γ`.
- `Papers.«arxiv-2508.01065».isProbabilityMeasure_singleSampleMeasure`,
  `Papers.«arxiv-2508.01065».snd_map_singleSampleMeasure`: Normalization and second-marginal
  mixture density `𝒬(r) = ∑ k, q_k p_k(r)` (Eq. 1).
- `Papers.«arxiv-2508.01065».iidSampleMeasure`,
  `Papers.«arxiv-2508.01065».isProbabilityMeasure_iidSampleMeasure`: Product probability measure
  on `Fin s → ι × Γ`.
- `Papers.«arxiv-2508.01065».iidEmpiricalBinFreq`,
  `Papers.«arxiv-2508.01065».iidPrevalenceEstimator`,
  `Papers.«arxiv-2508.01065».iidSampleCounts`: Literal Eq. (10) empirical domain frequencies,
  Eq. (11) plug-in estimator, and sufficient class/bin count statistics.
- `Papers.«arxiv-2508.01065».map_iidSampleCounts_iidSampleMeasure`: Exact distributional
  pushforward from `iidSampleMeasure` to `sampleMeasure`.
- `Papers.«arxiv-2508.01065».iidPrevalenceEstimator_unbiased`,
  `Papers.«arxiv-2508.01065».iidPrevalenceEstimator_variance_bound`,
  `Papers.«arxiv-2508.01065».iidPrevalenceEstimator_weighted_variance_bound`: Unbiasedness,
  Lemma 1, and repaired Corollary 1 directly on the literal i.i.d. sample space.

## Source correspondence

- `sec:background`, lines 122–152, Eq. (1): `singleSampleMeasure`,
  `snd_map_singleSampleMeasure`, `iidSampleMeasure`.
- `sec:bounds`, lines 247–258, Eqs. (10)–(11): `iidEmpiricalBinFreq`, `iidPrevalenceEstimator`,
  `iidPrevalenceEstimator_unbiased`.
- Lemma 1 (`lem:var`, Eq. 13) and Corollary 1 (repaired Eq. 24) on `iidSampleMeasure`:
  `iidPrevalenceEstimator_variance_bound`, `iidPrevalenceEstimator_weighted_variance_bound`.
-/

public section

open Function Matrix MeasureTheory Set

namespace Papers.arxiv_2508_01065

/-! ### Single-Sample and I.I.D. Product Probability Measures -/

/-- Joint single-sample probability measure on `ι × Γ` for discrete prevalence `q` and
class-conditional PDFs `p`. -/
@[nolint defsWithUnderscore]
noncomputable def singleSampleMeasure {ι Γ : Type*} [MeasurableSpace ι] [MeasurableSpace Γ]
    (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) : Measure (ι × Γ) :=
  Measure.sum fun k ↦ ENNReal.ofReal (q k) •
    ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r)))

/-- Unfolding lemma for `singleSampleMeasure`. -/
lemma singleSampleMeasure_def {ι Γ : Type*} [MeasurableSpace ι] [MeasurableSpace Γ]
    (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) :
    singleSampleMeasure μ q p =
      Measure.sum fun k ↦ ENNReal.ofReal (q k) •
        ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r))) := by
  rfl

/-- `singleSampleMeasure μ q p` is a probability measure whenever `q` is a prevalence vector and
each `p k` is a conditional PDF with respect to `μ`. -/
theorem isProbabilityMeasure_singleSampleMeasure {ι Γ : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace Γ] (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k)) :
    IsProbabilityMeasure (singleSampleMeasure μ q p) := by
  rw [isProbabilityMeasure_iff, singleSampleMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ι,
      (ENNReal.ofReal (q k) •
        ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r)))) Set.univ =
      ENNReal.ofReal (q k) := by
    intro k
    have hpk : IsProbabilityMeasure (μ.withDensity fun r ↦ ENNReal.ofReal (p k r)) :=
      (hp k).isProbabilityMeasure_withDensity
    have hprod : IsProbabilityMeasure
        ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r))) :=
      inferInstance
    simp [smul_eq_mul, measure_univ]
  simp_rw [hterm, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hq.nonneg k,
    hq.sum_eq_one, ENNReal.ofReal_one]

/-- The second marginal of `singleSampleMeasure μ q p` has density `mixturePDF q p` with respect
to `μ` (Section 2, Eq. 1). -/
theorem snd_map_singleSampleMeasure {ι Γ : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace Γ] (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k)) :
    (singleSampleMeasure μ q p).map Prod.snd =
      μ.withDensity fun r ↦ ENNReal.ofReal (mixturePDF q p r) := by
  rw [singleSampleMeasure_def, Measure.map_sum measurable_snd.aemeasurable]
  have hcomp : ∀ k : ι,
      (ENNReal.ofReal (q k) •
        ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r)))).map Prod.snd =
      μ.withDensity fun r ↦ ENNReal.ofReal (q k * p k r) := by
    intro k
    have hpk : IsProbabilityMeasure (μ.withDensity fun r ↦ ENNReal.ofReal (p k r)) :=
      (hp k).isProbabilityMeasure_withDensity
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    change ENNReal.ofReal (q k) •
        ((Measure.dirac k).prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k r))).snd =
      μ.withDensity fun r ↦ ENNReal.ofReal (q k * p k r)
    rw [Measure.snd_prod, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    ext r
    simp [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (hq.nonneg k)]
  simp_rw [hcomp]
  rw [← withDensity_tsum fun k ↦ ((hp k).measurable.const_mul (q k)).ennreal_ofReal]
  congr 1
  ext r
  rw [tsum_fintype, Finset.sum_apply, mixturePDF_apply,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hq.nonneg k) ((hp k).nonneg r)]

/-- The i.i.d. product probability measure on `Fin s → ι × Γ` for `s` independent samples. -/
@[nolint defsWithUnderscore]
noncomputable def iidSampleMeasure {ι Γ : Type*} [MeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) : Measure (Fin s → ι × Γ) :=
  Measure.pi fun _ ↦ singleSampleMeasure μ q p

/-- Unfolding lemma for `iidSampleMeasure`. -/
lemma iidSampleMeasure_def {ι Γ : Type*} [MeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) (q : ι → ℝ) (p : ι → Γ → ℝ) :
    iidSampleMeasure s μ q p = Measure.pi fun _ ↦ singleSampleMeasure μ q p := by
  rfl

/-- `iidSampleMeasure s μ q p` is a probability measure whenever `q` is a prevalence vector and
each `p k` is a conditional PDF. -/
theorem isProbabilityMeasure_iidSampleMeasure {ι Γ : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace Γ] (s : ℕ) (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k)) :
    IsProbabilityMeasure (iidSampleMeasure s μ q p) := by
  have : IsProbabilityMeasure (singleSampleMeasure μ q p) :=
    isProbabilityMeasure_singleSampleMeasure μ hq hp
  rw [iidSampleMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-! ### Literal Empirical Bin Frequencies, Estimator, and Count Statistics -/

/-- Empirical decision-domain frequency `q̂_bin,j = (1 / s) ∑_{i=1}^s 𝟙(r_i ∈ D_j)` on the i.i.d.
sample space `Fin s → ι × Γ` (Section 3, Eq. 13). -/
@[nolint defsWithUnderscore]
noncomputable def iidEmpiricalBinFreq {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) (j : ι) : ℝ :=
  (∑ i : Fin s, Set.indicator (U j) (fun _ ↦ (1 : ℝ)) (ω i).2) / (s : ℝ)

/-- Unfolding lemma for `iidEmpiricalBinFreq`. -/
lemma iidEmpiricalBinFreq_def {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ) (ω : Fin s → ι × Γ) :
    iidEmpiricalBinFreq U s ω =
      fun j ↦ (∑ i : Fin s, Set.indicator (U j) (fun _ ↦ (1 : ℝ)) (ω i).2) / (s : ℝ) := by
  rfl

/-- Pointwise evaluation of `iidEmpiricalBinFreq`. -/
@[simp]
lemma iidEmpiricalBinFreq_apply {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) (j : ι) :
    iidEmpiricalBinFreq U s ω j =
      (∑ i : Fin s, Set.indicator (U j) (fun _ ↦ (1 : ℝ)) (ω i).2) / (s : ℝ) := by
  rfl

/-- Plug-in prevalence estimator `q̂ = P⁻¹ q̂_bin` on the literal i.i.d. sample space
(Section 3, Eq. 11). -/
@[nolint defsWithUnderscore]
noncomputable def iidPrevalenceEstimator {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Γ] (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) : ι → ℝ :=
  (confusionMatrix μ p U)⁻¹ *ᵥ iidEmpiricalBinFreq U s ω

/-- Unfolding lemma for `iidPrevalenceEstimator`. -/
lemma iidPrevalenceEstimator_def {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Γ] (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) :
    iidPrevalenceEstimator μ p U s ω =
      (confusionMatrix μ p U)⁻¹ *ᵥ iidEmpiricalBinFreq U s ω := by
  rfl

/-- Entrywise evaluation of `iidPrevalenceEstimator`. -/
@[simp]
lemma iidPrevalenceEstimator_apply {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Γ] (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) (i : ι) :
    iidPrevalenceEstimator μ p U s ω i =
      ((confusionMatrix μ p U)⁻¹ *ᵥ iidEmpiricalBinFreq U s ω) i := by
  rfl

/-- Class and decision-bin count vector induced by an i.i.d. sample `ω : Fin s → ι × Γ`. -/
@[nolint defsWithUnderscore]
noncomputable def iidSampleCounts {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ)
    (ω : Fin s → ι × Γ) : SampleCounts ι := by
  classical
  exact (fun k ↦ (Finset.univ.filter fun i : Fin s ↦ (ω i).1 = k).card,
    fun k j ↦ (Finset.univ.filter fun i : Fin s ↦ (ω i).1 = k ∧ (ω i).2 ∈ U j).card)

/-- First component of `iidSampleCounts` as a fiber cardinality. -/
lemma iidSampleCounts_fst {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ) (ω : Fin s → ι × Γ) (k : ι) :
    (iidSampleCounts U s ω).1 k = Nat.card {i : Fin s // (ω i).1 = k} := by
  classical
  rw [iidSampleCounts, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Second component of `iidSampleCounts` as a joint class/bin fiber cardinality. -/
lemma iidSampleCounts_snd {ι Γ : Type*} (U : ι → Set Γ) (s : ℕ) (ω : Fin s → ι × Γ)
    (k j : ι) :
    (iidSampleCounts U s ω).2 k j = Nat.card {i : Fin s // (ω i).1 = k ∧ (ω i).2 ∈ U j} := by
  classical
  rw [iidSampleCounts, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On any finite class type `ι`, the empirical bin frequency from the i.i.d. sample coincides
with `empiricalBinFreq` applied to `iidSampleCounts`. -/
theorem iidEmpiricalBinFreq_eq_empiricalBinFreq_iidSampleCounts {ι Γ : Type*} [Fintype ι]
    (U : ι → Set Γ) (s : ℕ) (ω : Fin s → ι × Γ) :
    iidEmpiricalBinFreq U s ω = empiricalBinFreq s (iidSampleCounts U s ω) := by
  classical
  ext j
  rw [iidEmpiricalBinFreq_apply, empiricalBinFreq_apply]
  congr 1
  have hsum :
      (∑ k : ι, ((iidSampleCounts U s ω).2 k j : ℝ)) =
        ((∑ k : ι,
          (Finset.univ.filter fun i : Fin s ↦ (ω i).1 = k ∧ (ω i).2 ∈ U j).card : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iidSampleCounts_snd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum]
  have hpart :
      (∑ k : ι, (Finset.univ.filter fun i : Fin s ↦ (ω i).1 = k ∧ (ω i).2 ∈ U j).card) =
        (Finset.univ.filter fun i : Fin s ↦ (ω i).2 ∈ U j).card := by
    have hfilt : ∀ k : ι,
        (Finset.univ.filter fun i : Fin s ↦ (ω i).1 = k ∧ (ω i).2 ∈ U j) =
          (Finset.univ.filter fun i : Fin s ↦ (ω i).2 ∈ U j).filter fun i ↦ (ω i).1 = k := by
      intro k
      ext i
      simp [and_comm]
    simp_rw [hfilt]
    rw [Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun i : Fin s ↦ (ω i).2 ∈ U j) Finset.univ (fun i ↦ (ω i).1)]
    simp
  rw [hpart, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (ω i).2 ∈ U j <;> simp [hi]

/-- Compatibility of `iidPrevalenceEstimator` with `prevalenceEstimator ∘ iidSampleCounts`. -/
theorem iidPrevalenceEstimator_eq_prevalenceEstimator_iidSampleCounts {ι Γ : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Γ] (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ)
    (s : ℕ) (ω : Fin s → ι × Γ) :
    iidPrevalenceEstimator μ p U s ω =
      prevalenceEstimator (confusionMatrix μ p U) s (iidSampleCounts U s ω) := by
  rw [iidPrevalenceEstimator_def, prevalenceEstimator_def,
    iidEmpiricalBinFreq_eq_empiricalBinFreq_iidSampleCounts]

/-! ### Distributional Pushforward from I.I.D. Samples to `sampleMeasure` -/

private lemma measurable_of_countable {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ x ∈ f ⁻¹' s, ({x} : Set α) := by
    ext x
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ MeasurableSet.singleton x

private noncomputable def cellIndex {ι Γ : Type*} [MeasurableSpace Γ]
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) (r : Γ) : ι :=
  Classical.choose (Set.mem_iUnion.mp (hU.iUnion_eq_univ ▸ Set.mem_univ r))

private lemma mem_cellIndex {ι Γ : Type*} [MeasurableSpace Γ]
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) (r : Γ) :
    r ∈ U (cellIndex hU r) :=
  Classical.choose_spec (Set.mem_iUnion.mp (hU.iUnion_eq_univ ▸ Set.mem_univ r))

private lemma cellIndex_eq_iff {ι Γ : Type*} [MeasurableSpace Γ]
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) (r : Γ) (j : ι) :
    cellIndex hU r = j ↔ r ∈ U j := by
  constructor
  · intro hj
    rw [← hj]
    exact mem_cellIndex hU r
  · intro hrj
    by_contra hne
    exact (hU.pairwise_disjoint hne).notMem_of_mem_left (mem_cellIndex hU r) hrj

private lemma measurable_cellIndex {ι Γ : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSpace Γ] {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    Measurable (cellIndex hU) := by
  classical
  have := Fintype.ofFinite ι
  intro S _
  have hpre : (cellIndex hU) ⁻¹' S =
      ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ S), U j := by
    ext r
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      exact ⟨cellIndex hU r, hr, mem_cellIndex hU r⟩
    · rintro ⟨j, hj, hrj⟩
      rwa [(cellIndex_eq_iff hU r j).mpr hrj]
  rw [hpre]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ hU.measurableSet j

private noncomputable def histCounts {ι : Type*} (s : ℕ) (f : Fin s → ι × ι) :
    SampleCounts ι := by
  classical
  exact (fun k ↦ (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k).card,
    fun k j ↦ (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k ∧ (f i).2 = j).card)

private lemma histCounts_fst {ι : Type*} (s : ℕ) (f : Fin s → ι × ι) (k : ι) :
    (histCounts s f).1 k = Nat.card {i : Fin s // (f i).1 = k} := by
  classical
  rw [histCounts, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma histCounts_snd {ι : Type*} (s : ℕ) (f : Fin s → ι × ι) (k j : ι) :
    (histCounts s f).2 k j = Nat.card {i : Fin s // (f i).1 = k ∧ (f i).2 = j} := by
  classical
  rw [histCounts, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_fiber_map_eq_multinomial {α ι : Type*} [Fintype α] [Fintype ι]
    (c : ι → ℕ) (hc : ∑ i, c i = Fintype.card α) :
    Nat.card {f : α → ι // ∀ i, Nat.card {x : α // f x = i} = c i} =
      Nat.multinomial Finset.univ c := by
  classical
  let P : (α → ι) → Prop := fun f ↦ ∀ i, Nat.card {x : α // f x = i} = c i
  let E :
      (α ≃ Σ i : ι, Fin (c i)) ≃
        Σ f : Subtype P, Π i : ι, ({x : α // f.1 x = i} ≃ Fin (c i)) :=
    { toFun := fun e ↦
        let f : α → ι := fun x ↦ (e x).1
        let g : ∀ i : ι, {x : α // f x = i} ≃ Fin (c i) := fun i ↦
          { toFun := fun x ↦ Fin.cast (congrArg c x.2) (e x.1).2
            invFun := fun k ↦ ⟨e.symm ⟨i, k⟩, by simp [f]⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| e.symm_apply_eq.mpr <| by
              have hcast : ∀ p : Σ j : ι, Fin (c j), ∀ hp : p.1 = i,
                  (⟨i, Fin.cast (congrArg c hp) p.2⟩ : Σ j : ι, Fin (c j)) = p := by
                rintro ⟨j, m⟩ rfl
                rfl
              exact hcast (e x) hx
            right_inv := fun k ↦ Fin.ext <| by
              have hval : ∀ p : Σ j : ι, Fin (c j), p = ⟨i, k⟩ → (p.2 : ℕ) = (k : ℕ) := by
                rintro p rfl
                rfl
              rw [Fin.val_cast]
              exact hval _ (e.apply_symm_apply ⟨i, k⟩) }
        ⟨⟨f, fun i ↦ by
          rw [Nat.card_eq_fintype_card]
          simpa using Fintype.card_congr (g i)⟩, g⟩
      invFun := fun ⟨⟨f, _⟩, g⟩ ↦
        { toFun := fun x ↦ ⟨f x, g (f x) ⟨x, rfl⟩⟩
          invFun := fun ⟨i, k⟩ ↦ ((g i).symm k).1
          left_inv := fun x ↦ congrArg Subtype.val ((g (f x)).symm_apply_apply ⟨x, rfl⟩)
          right_inv := fun ⟨i, k⟩ ↦ by
            have hcast : ∀ y : {x : α // f x = i},
                (⟨f y.1, g (f y.1) ⟨y.1, rfl⟩⟩ : Σ j : ι, Fin (c j)) = ⟨i, g i y⟩ := by
              rintro ⟨yval, hy⟩
              dsimp at hy ⊢
              subst hy
              rfl
            dsimp only
            rw [hcast ((g i).symm k), (g i).apply_symm_apply k] }
      left_inv := fun e ↦ Equiv.ext fun x ↦ Sigma.ext rfl (by simp)
      right_inv := fun ⟨⟨f, hf⟩, g⟩ ↦ by
        refine Sigma.ext (Subtype.ext rfl)
          (heq_of_eq (funext fun i ↦ Equiv.ext fun ⟨x, hx⟩ ↦ ?_))
        dsimp at hx ⊢
        subst hx
        rfl }
  have hcardE := Fintype.card_congr E
  have hS : Fintype.card (Σ i : ι, Fin (c i)) = Fintype.card α := by
    simp [Fintype.card_sigma, hc]
  have hLHS : Fintype.card (α ≃ Σ i : ι, Fin (c i)) = Nat.factorial (Fintype.card α) := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hS.symm)]
  have hRHS :
      Fintype.card (Σ f : Subtype P, Π i : ι, ({x : α // f.1 x = i} ≃ Fin (c i))) =
        Fintype.card (Subtype P) * ∏ i, Nat.factorial (c i) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ f : Subtype P,
        Fintype.card (Π i : ι, ({x : α // f.1 x = i} ≃ Fin (c i))) =
          ∏ i, Nat.factorial (c i) := by
      intro f
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : Fintype.card {x : α // f.1 x = i} = c i := by
        rw [← Nat.card_eq_fintype_card]
        exact f.2 i
      have hi' : Fintype.card {x : α // f.1 x = i} = Fintype.card (Fin (c i)) := by
        simpa using hi
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hi'), hi]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hspec := Nat.multinomial_spec Finset.univ c
  rw [hc] at hspec
  have hmul : Fintype.card (Subtype P) * ∏ i, Nat.factorial (c i) =
      Nat.multinomial Finset.univ c * ∏ i, Nat.factorial (c i) := by
    calc
      Fintype.card (Subtype P) * ∏ i, Nat.factorial (c i)
        = Nat.factorial (Fintype.card α) := by rw [← hRHS, ← hcardE, hLHS]
      _ = (∏ i, Nat.factorial (c i)) * Nat.multinomial Finset.univ c := hspec.symm
      _ = Nat.multinomial Finset.univ c * ∏ i, Nat.factorial (c i) := mul_comm _ _
  have hpos : 0 < ∏ i : ι, Nat.factorial (c i) := Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_right_cancel hpos hmul

private lemma card_histCounts_eq {ι : Type*} [Fintype ι] (s : ℕ)
    {m : ι → ℕ} (hm : ∑ k, m k = s) {Z : ι → ι → ℕ} (hZ : ∀ k, ∑ j, Z k j = m k) :
    Nat.card {f : Fin s → ι × ι // histCounts s f = (m, Z)} =
      Nat.multinomial Finset.univ m * ∏ k, Nat.multinomial Finset.univ (Z k) := by
  classical
  let E₂ :
      {f : Fin s → ι × ι // histCounts s f = (m, Z)} ≃
        Σ c : {c : Fin s → ι // ∀ k, Nat.card {i : Fin s // c i = k} = m k},
          Π k : ι, {b : {i : Fin s // c.1 i = k} → ι //
            ∀ j, Nat.card {i : {i : Fin s // c.1 i = k} // b i = j} = Z k j} :=
    { toFun := fun ⟨f, hf⟩ ↦
        let hc : ∀ k, Nat.card {i : Fin s // (f i).1 = k} = m k := fun k ↦ by
          rw [← histCounts_fst s f k]
          exact congrFun (congrArg Prod.fst hf) k
        ⟨⟨fun i ↦ (f i).1, hc⟩, fun k ↦
          ⟨fun i ↦ (f i.1).2, fun j ↦ by
            have hZkj : Nat.card {i : Fin s // (f i).1 = k ∧ (f i).2 = j} = Z k j := by
              rw [← histCounts_snd s f k j]
              exact congrFun (congrFun (congrArg Prod.snd hf) k) j
            rw [← hZkj, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            refine Fintype.card_congr
              { toFun := fun i ↦ ⟨i.1.1, i.1.2, i.2⟩
                invFun := fun i ↦ ⟨⟨i.1, i.2.1⟩, i.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }⟩⟩
      invFun := fun ⟨c, b⟩ ↦
        ⟨fun i ↦ (c.1 i, (b (c.1 i)).1 ⟨i, rfl⟩), Prod.ext
          (funext fun k ↦ by
            rw [histCounts_fst]
            exact c.2 k)
          (funext fun k ↦ funext fun j ↦ by
            dsimp only
            rw [histCounts_snd, ← (b k).2 j, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have hcong : ∀ {k₁ k₂ : ι}, k₁ = k₂ → ∀ (x : Fin s) (hx₁ : c.1 x = k₁)
                (hx₂ : c.1 x = k₂), (b k₁).1 ⟨x, hx₁⟩ = (b k₂).1 ⟨x, hx₂⟩ := by
              rintro k₁ _ rfl x _ _
              rfl
            refine Fintype.card_congr
              { toFun := fun i ↦ ⟨⟨i.1, i.2.1⟩, by
                  rw [← hcong i.2.1 i.1 rfl i.2.1]
                  exact i.2.2⟩
                invFun := fun i ↦ ⟨i.1.1, i.1.2, by
                  rw [hcong i.1.2 i.1.1 rfl i.1.2]
                  exact i.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl })⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ Prod.ext rfl rfl)
      right_inv := fun ⟨_, _⟩ ↦
        Sigma.ext (Subtype.ext rfl) (heq_of_eq (funext fun _ ↦ Subtype.ext (funext fun ⟨_, hi⟩ ↦ by
          dsimp at hi ⊢
          subst hi
          rfl))) }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr E₂, Fintype.card_sigma]
  have hfib :
      ∀ c : {c : Fin s → ι // ∀ k, Nat.card {i : Fin s // c i = k} = m k},
        Fintype.card
            (Π k : ι, {b : {i : Fin s // c.1 i = k} → ι //
              ∀ j, Nat.card {i : {i : Fin s // c.1 i = k} // b i = j} = Z k j}) =
          ∏ k, Nat.multinomial Finset.univ (Z k) := by
    intro c
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hck : ∑ j, Z k j = Fintype.card {i : Fin s // c.1 i = k} := by
      rw [← Nat.card_eq_fintype_card, c.2 k, hZ k]
    rw [← Nat.card_eq_fintype_card]
    exact card_fiber_map_eq_multinomial (Z k) hck
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  congr 1
  exact card_fiber_map_eq_multinomial m (by simpa using hm)

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pushing forward the literal i.i.d. probability measure `iidSampleMeasure` along the
sufficient count statistic `iidSampleCounts` produces the exact two-stage multinomial measure
`sampleMeasure` of `PrevalenceVariance.lean`. -/
theorem map_iidSampleCounts_iidSampleMeasure {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    Measure.map (iidSampleCounts U s) (iidSampleMeasure s μ q p) =
      sampleMeasure s hq (confusionMatrix_isLeftStochastic hp hU) := by
  classical
  let P := confusionMatrix μ p U
  let φ : ι × Γ → ι × ι := fun x ↦ (x.1, cellIndex hU x.2)
  have hφ : Measurable φ := measurable_fst.prodMk ((measurable_cellIndex hU).comp measurable_snd)
  let finSample : (Fin s → ι × Γ) → (Fin s → ι × ι) := fun ω i ↦ φ (ω i)
  have hcomp : iidSampleCounts U s = histCounts s ∘ finSample := by
    funext ω
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ funext fun j ↦ ?_)
    · simp only [Function.comp_apply, iidSampleCounts, histCounts, finSample, φ]
      congr 2
    · simp only [Function.comp_apply, iidSampleCounts, histCounts, finSample, φ]
      congr 2
      ext i
      simp [cellIndex_eq_iff hU]
  have hfin_meas : Measurable finSample := by
    rw [measurable_pi_iff]
    intro i
    exact hφ.comp (measurable_pi_apply i)
  have hhist_meas : Measurable (histCounts s : (Fin s → ι × ι) → SampleCounts ι) :=
    measurable_of_countable _
  have hsing_prob : IsProbabilityMeasure (singleSampleMeasure μ q p) :=
    isProbabilityMeasure_singleSampleMeasure μ hq hp
  let ν : Measure (ι × ι) := (singleSampleMeasure μ q p).map φ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hsing_prob
  rw [hcomp, ← Measure.map_map hhist_meas hfin_meas, iidSampleMeasure_def,
    Measure.pi_map_pi fun _ ↦ hφ.aemeasurable]
  have hν_singleton : ∀ k j : ι, ν {(k, j)} = ENNReal.ofReal (q k * P j k) := by
    intro k j
    have hpre : φ ⁻¹' {(k, j)} = ({k} : Set ι) ×ˢ U j := by
      ext ⟨a, r⟩
      simp [φ, cellIndex_eq_iff hU]
    rw [show ν = (singleSampleMeasure μ q p).map φ from rfl,
      Measure.map_apply hφ (MeasurableSet.singleton _), hpre, singleSampleMeasure_def,
      Measure.sum_apply _ ((MeasurableSet.singleton k).prod (hU.measurableSet j)), tsum_fintype]
    have hterm : ∀ k' : ι,
        (ENNReal.ofReal (q k') •
          ((Measure.dirac k').prod (μ.withDensity fun r ↦ ENNReal.ofReal (p k' r))))
          (({k} : Set ι) ×ˢ U j) =
        if k' = k then ENNReal.ofReal (q k * P j k) else 0 := by
      intro k'
      have hpk' : IsProbabilityMeasure (μ.withDensity fun r ↦ ENNReal.ofReal (p k' r)) :=
        (hp k').isProbabilityMeasure_withDensity
      rw [smul_apply, smul_eq_mul, Measure.prod_prod]
      by_cases hk' : k' = k
      · subst hk'
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          Measure.dirac_apply_of_mem (Set.mem_singleton k'), one_mul,
          withDensity_apply _ (hU.measurableSet j),
          ← ofReal_integral_eq_lintegral_ofReal ((hp k').integrableOn (U j))
            (ae_of_all _ (hp k').nonneg),
          ENNReal.ofReal_mul (hq.nonneg k')]
        dsimp [P]
        rw [confusionMatrix_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hk' h).elim),
          Measure.dirac_apply' k' (MeasurableSet.singleton k)]
        simp [Ne.symm hk']
    simp [hterm]
  refine Measure.ext_of_singleton fun ⟨m, Z⟩ ↦ ?_
  rw [Measure.map_apply hhist_meas (MeasurableSet.singleton (m, Z))]
  have hpre_eq : (histCounts s ⁻¹' {(m, Z)}) =
      ⋃ f ∈ Finset.univ.filter (fun f : Fin s → ι × ι ↦ histCounts s f = (m, Z)),
        ({f} : Set (Fin s → ι × ι)) := by
    ext f
    simp
  rw [hpre_eq, measure_biUnion_finset]
  · have hpi_weight :
        ∀ f ∈ Finset.univ.filter (fun f : Fin s → ι × ι ↦ histCounts s f = (m, Z)),
          (Measure.pi fun _ : Fin s ↦ ν) {f} =
            (∏ k, ENNReal.ofReal (q k) ^ m k) * ∏ k, ∏ j, ENNReal.ofReal (P j k) ^ Z k j := by
      intro f hf
      have hf' : histCounts s f = (m, Z) := (Finset.mem_filter.mp hf).2
      have hm_f : ∀ k, (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k).card = m k := fun k ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← histCounts_fst s f k]
        exact congrFun (congrArg Prod.fst hf') k
      have hZ_f : ∀ k j, (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k ∧ (f i).2 = j).card =
          Z k j := fun k j ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← histCounts_snd s f k j]
        exact congrFun (congrFun (congrArg Prod.snd hf') k) j
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
      have hfac : ∀ i : Fin s,
          ν {f i} = ENNReal.ofReal (q (f i).1) * ENNReal.ofReal (P (f i).2 (f i).1) := by
        intro i
        have hfi : ν {f i} = ν {((f i).1, (f i).2)} := rfl
        rw [hfi, hν_singleton, ENNReal.ofReal_mul (hq.nonneg _)]
      simp_rw [hfac, Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_fiberwise' Finset.univ (fun i : Fin s ↦ (f i).1)
          (fun k ↦ ENNReal.ofReal (q k))]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Finset.prod_const, hm_f k]
      · rw [← Finset.prod_fiberwise' Finset.univ f
          (fun x : ι × ι ↦ ENNReal.ofReal (P x.2 x.1)),
          Fintype.prod_prod_type (fun x : ι × ι ↦
            ∏ _i ∈ Finset.univ.filter (fun i : Fin s ↦ f i = x), ENNReal.ofReal (P x.2 x.1))]
        refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        have hfilt : (Finset.univ.filter fun i : Fin s ↦ f i = (k, j)) =
            Finset.univ.filter fun i : Fin s ↦ (f i).1 = k ∧ (f i).2 = j := by
          ext i
          simp [Prod.ext_iff]
        rw [Finset.prod_const, hfilt, hZ_f k j]
    rw [Finset.sum_congr rfl hpi_weight, Finset.sum_const, nsmul_eq_mul]
    by_cases hvalid : (∑ k, m k = s) ∧ ∀ k, ∑ j, Z k j = m k
    · rcases hvalid with ⟨hm_sum, hZ_sum⟩
      have hm_mem : m ∈ sampleAntidiag ι s := by
        convert Finset.mem_piAntidiag.mpr ⟨hm_sum, by simp⟩
      have hZ_mem : Z ∈ Fintype.piFinset (fun k ↦ sampleAntidiag ι (m k)) := by
        rw [Fintype.mem_piFinset]
        intro k
        convert Finset.mem_piAntidiag.mpr ⟨hZ_sum k, by simp⟩
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_histCounts_eq s hm_sum hZ_sum, sampleMeasure_def]
      simp_rw [measure_finset_sum_apply _ _ _]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      have hsing :
          (∑ m' ∈ sampleAntidiag ι s, ∑ Z' ∈ Fintype.piFinset (fun k ↦ sampleAntidiag ι (m' k)),
            (TauCeti.Probability.multinomialWeight hq.toNNRealSimplex.weights m' *
              ∏ k, TauCeti.Probability.multinomialWeight
                (colSimplex (confusionMatrix_isLeftStochastic hp hU) k).weights (Z' k)) *
              Set.indicator {(m, Z)} 1 (m', Z')) =
            TauCeti.Probability.multinomialWeight hq.toNNRealSimplex.weights m *
              ∏ k, TauCeti.Probability.multinomialWeight
                (colSimplex (confusionMatrix_isLeftStochastic hp hU) k).weights (Z k) := by
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single Z]
          · simp
          · intro Z' _ hZ'
            simp [Prod.ext_iff, hZ'.symm]
          · intro hnot
            exact False.elim (hnot hZ_mem)
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun Z' _ ↦ ?_
          simp [Prod.ext_iff, hm'.symm]
        · intro hnot
          exact False.elim (hnot hm_mem)
      rw [hsing, TauCeti.Probability.multinomialWeight_def]
      simp_rw [TauCeti.Probability.multinomialWeight_def, Finset.prod_mul_distrib]
      have hq_eq : ∀ k : ι,
          ((hq.toNNRealSimplex.weights k : NNReal) : ENNReal) = ENNReal.ofReal (q k) := by
        intro k
        have hval : (hq.toNNRealSimplex.weights k : ℝ) = q k :=
          IsPrevalence.coe_toNNRealSimplex_weights hq k
        rw [← ENNReal.ofReal_coe_nnreal, hval]
      have hP_eq : ∀ k j : ι,
          (((colSimplex (confusionMatrix_isLeftStochastic hp hU) k).weights j : NNReal) :
            ENNReal) = ENNReal.ofReal (P j k) := by
        intro k j
        have hval :
            ((colSimplex (confusionMatrix_isLeftStochastic hp hU) k).weights j : ℝ) = P j k :=
          coe_colSimplex_weights (confusionMatrix_isLeftStochastic hp hU) k j
        rw [← ENNReal.ofReal_coe_nnreal, hval]
      simp_rw [hq_eq, hP_eq]
      rw [Nat.cast_mul, Nat.cast_prod]
      set cm : ENNReal := (Nat.multinomial Finset.univ m : ENNReal)
      set cz : ENNReal := ∏ k, (Nat.multinomial Finset.univ (Z k) : ENNReal)
      set pq : ENNReal := ∏ k, ENNReal.ofReal (q k) ^ m k
      set pp : ENNReal := ∏ k, ∏ j, ENNReal.ofReal (P j k) ^ Z k j
      ring
    · have hempty :
          Finset.univ.filter (fun f : Fin s → ι × ι ↦ histCounts s f = (m, Z)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f _ hf
        apply hvalid
        refine ⟨?_, fun k ↦ ?_⟩
        · have hm_f : ∀ k, (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k).card = m k :=
            fun k ↦ by
              rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← histCounts_fst s f k]
              exact congrFun (congrArg Prod.fst hf) k
          simp_rw [← hm_f]
          rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (fun i ↦ (f i).1)]
          simp
        · have hm_f : (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k).card = m k := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← histCounts_fst s f k]
            exact congrFun (congrArg Prod.fst hf) k
          have hZ_f : ∀ j, (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k ∧ (f i).2 = j).card =
              Z k j := fun j ↦ by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← histCounts_snd s f k j]
            exact congrFun (congrFun (congrArg Prod.snd hf) k) j
          simp_rw [← hZ_f]
          rw [← hm_f]
          have hfilt : ∀ j : ι,
              (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k ∧ (f i).2 = j) =
                (Finset.univ.filter fun i : Fin s ↦ (f i).1 = k).filter fun i ↦ (f i).2 = j := by
            intro j
            ext i
            simp
          simp_rw [hfilt]
          rw [Finset.sum_card_fiberwise_eq_card_filter _ Finset.univ (fun i ↦ (f i).2)]
          simp
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, sampleMeasure_def]
      simp_rw [measure_finset_sum_apply _ _ _]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      symm
      refine Finset.sum_eq_zero fun m' hm' ↦ Finset.sum_eq_zero fun Z' hZ' ↦ ?_
      have hm'_sum : ∑ k, m' k = s := by
        refine (Finset.mem_piAntidiag.mp ?_).1
        convert hm'
      have hZ'_sum : ∀ k, ∑ j, Z' k j = m' k := by
        intro k
        refine (Finset.mem_piAntidiag.mp ?_).1
        convert Fintype.mem_piFinset.mp hZ' k
      have hne : (m', Z') ≠ (m, Z) := by
        intro heq
        apply hvalid
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨hm'_sum, hZ'_sum⟩
      have hnot : (m', Z') ∉ ({(m, Z)} : Set (SampleCounts ι)) := by
        simpa [Set.mem_singleton_iff] using hne
      rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro f _ g _ hfg
    exact Set.disjoint_singleton.mpr hfg
  · intro f _
    exact MeasurableSet.singleton f

/-! ### Unbiasedness and Variance Bounds on the Literal I.I.D. Sample Space -/

private lemma integral_comp_iidSampleCounts {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) (g : SampleCounts ι → ℝ) :
    ∫ ω, g (iidSampleCounts U s ω) ∂iidSampleMeasure s μ q p =
      ∫ c, g c ∂sampleMeasure s hq (confusionMatrix_isLeftStochastic hp hU) := by
  have hmeas_c : Measurable (iidSampleCounts U s) := by
    let φ : ι × Γ → ι × ι := fun x ↦ (x.1, cellIndex hU x.2)
    have hφ : Measurable φ := measurable_fst.prodMk ((measurable_cellIndex hU).comp measurable_snd)
    have hfin : Measurable (fun (ω : Fin s → ι × Γ) i ↦ φ (ω i)) := by
      rw [measurable_pi_iff]
      exact fun i ↦ hφ.comp (measurable_pi_apply i)
    have hhist : Measurable (histCounts s : (Fin s → ι × ι) → SampleCounts ι) :=
      measurable_of_countable _
    have hcomp : iidSampleCounts U s = histCounts s ∘ fun ω i ↦ φ (ω i) := by
      funext ω
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ funext fun j ↦ ?_)
      · simp only [Function.comp_apply, iidSampleCounts, histCounts, φ]
        congr 2
      · simp only [Function.comp_apply, iidSampleCounts, histCounts, φ]
        congr 2
        ext i
        simp [cellIndex_eq_iff hU]
    rw [hcomp]
    exact hhist.comp hfin
  have hg : Measurable g := measurable_of_countable g
  rw [← map_iidSampleCounts_iidSampleMeasure s μ hq hp hU,
    integral_map hmeas_c.aemeasurable hg.aestronglyMeasurable]

/-- Unbiasedness of the literal plug-in prevalence estimator on the i.i.d. sample space
(Section 3, line 255). -/
theorem iidPrevalenceEstimator_unbiased {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    {s : ℕ} (hs : 0 < s) (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U)
    (hrho : maxGershgorinRadius (confusionMatrix μ p U) < 1 / 2) (i : ι) :
    ∫ ω, iidPrevalenceEstimator μ p U s ω i ∂iidSampleMeasure s μ q p = q i := by
  simp_rw [iidPrevalenceEstimator_eq_prevalenceEstimator_iidSampleCounts]
  rw [integral_comp_iidSampleCounts s μ hq hp hU
    (fun c ↦ prevalenceEstimator (confusionMatrix μ p U) s c i)]
  exact prevalenceEstimator_unbiased hs hq (confusionMatrix_isLeftStochastic hp hU) hrho i

/-- Equality of unweighted estimator variance on the literal i.i.d. space and on `sampleMeasure`.
-/
theorem iidPrevalenceEstimator_sq_integral_eq_estimatorVariance {ι Γ : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    (∫ ω, ∑ i, (iidPrevalenceEstimator μ p U s ω i - q i) ^ 2 ∂iidSampleMeasure s μ q p) =
      estimatorVariance (confusionMatrix μ p U) q s hq
        (confusionMatrix_isLeftStochastic hp hU) := by
  simp_rw [iidPrevalenceEstimator_eq_prevalenceEstimator_iidSampleCounts]
  rw [integral_comp_iidSampleCounts s μ hq hp hU
    (fun c ↦ ∑ i, (prevalenceEstimator (confusionMatrix μ p U) s c i - q i) ^ 2),
    ← estimatorVariance_eq_integral_sum_sq]

/-- Equality of weighted estimator variance on the literal i.i.d. space and on `sampleMeasure`. -/
theorem iidPrevalenceEstimator_weighted_integral_eq_weightedEstimatorVariance {ι Γ : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Γ] (s : ℕ) (μ : Measure Γ) (A : Matrix ι ι ℝ)
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    (∫ ω, dotProduct (iidPrevalenceEstimator μ p U s ω - q)
        (A *ᵥ (iidPrevalenceEstimator μ p U s ω - q)) ∂iidSampleMeasure s μ q p) =
      weightedEstimatorVariance (confusionMatrix μ p U) A q s hq
        (confusionMatrix_isLeftStochastic hp hU) := by
  simp_rw [iidPrevalenceEstimator_eq_prevalenceEstimator_iidSampleCounts]
  rw [integral_comp_iidSampleCounts s μ hq hp hU
    (fun c ↦ dotProduct (prevalenceEstimator (confusionMatrix μ p U) s c - q)
      (A *ᵥ (prevalenceEstimator (confusionMatrix μ p U) s c - q))),
    ← weightedEstimatorVariance_def]

/-- **Lemma 1** (`lem:var`, Section 3, Eq. 13) on the literal i.i.d. sample space
`Fin s → ι × Γ`. -/
theorem iidPrevalenceEstimator_variance_bound {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    (hc : 2 ≤ Fintype.card ι) {s : ℕ} (hs : 0 < s) (μ : Measure Γ)
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U)
    (hrho : maxGershgorinRadius (confusionMatrix μ p U) < 1 / 2) :
    (∫ ω, ∑ i, (iidPrevalenceEstimator μ p U s ω i - q i) ^ 2 ∂iidSampleMeasure s μ q p) ≤
      (2 * (Fintype.card ι : ℝ) * maxGershgorinRadius (confusionMatrix μ p U) -
        ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) - 1)) *
          maxGershgorinRadius (confusionMatrix μ p U) ^ 2) /
        ((s : ℝ) * (1 - 2 * maxGershgorinRadius (confusionMatrix μ p U)) ^ 2) +
      ∑ j, q j * (1 - q j) / (s : ℝ) := by
  rw [iidPrevalenceEstimator_sq_integral_eq_estimatorVariance s μ hq hp hU]
  exact variance_bound hc hs hq (confusionMatrix_isLeftStochastic hp hU) hrho

/-- **Corollary 1** (repaired Section 3, Eq. 24) on the literal i.i.d. sample space
`Fin s → ι × Γ`. -/
theorem iidPrevalenceEstimator_weighted_variance_bound {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Γ]
    (s : ℕ) (μ : Measure Γ) (A : Matrix ι ι ℝ)
    {q : ι → ℝ} (hq : IsPrevalence q) {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    (∫ ω, dotProduct (iidPrevalenceEstimator μ p U s ω - q)
        (A *ᵥ (iidPrevalenceEstimator μ p U s ω - q)) ∂iidSampleMeasure s μ q p) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ *
        ∫ ω, ∑ i, (iidPrevalenceEstimator μ p U s ω i - q i) ^ 2
          ∂iidSampleMeasure s μ q p := by
  rw [iidPrevalenceEstimator_weighted_integral_eq_weightedEstimatorVariance s μ A hq hp hU,
    iidPrevalenceEstimator_sq_integral_eq_estimatorVariance s μ hq hp hU]
  exact weighted_variance_bound (confusionMatrix μ p U) A q s hq
    (confusionMatrix_isLeftStochastic hp hU)

end Papers.arxiv_2508_01065
