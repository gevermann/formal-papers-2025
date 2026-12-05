/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import Papers.arxiv_2508_08157.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Bounded-Support Measures, Support Diameters, and Empirical Bridges

Support infrastructure, Wasserstein continuity comparisons, support diameters, and empirical-measure
bridges for the time-delayed Hegselmann--Krause leader-follower models on
`EuclideanSpace ℝ (Fin d)` (arXiv:2508.08157):

1. **Bounded-support probability measures**: `IsBoundedSupport`, compactness of
   support, `TauCeti.HasFiniteMoment p`, integrability of continuous functions, pushforward
   preservation, uniform compact support (`IsUniformCompactSupport`),
   narrow-bounded continuity (`IsNarrowBoundedContOn`), and `W_∞` continuity
   (`IsWInftyContinuousOn`), together with the strict chain of implications
   `IsWInftyContinuousOn ⇒ IsNarrowBoundedContOn ⇒ W_p`-continuous (`0 < p < ∞`) on compact
   intervals.
2. **Support diameters and initial discrepancies**: `supportPairDiam`,
   `agentSupportDiam`, `supportWindowPairDiam`,
   `agentWindowSupportDiam`, `supportWindowRadius`,
   `caseOneDiam`, `caseTwoDiam`, `caseOneInitDiam`,
   `caseOneNativeInitDiam`, `caseTwoInitDiam`, and
   `caseTwoNativeInitDiam`, along with exact clamping identities to `[-τ, 0]`.
3. **Empirical measure bridges (`TauCeti.Probability.empiricalMeasureOfFintype`)**: exact
   identifications for supports, `W_∞` continuity, velocity fields (`\eqref{flux1}`,
   `\eqref{flux2}`, `\eqref{flux3}`), instantaneous diameters, and initial window discrepancies.

## Main declarations

* `IsBoundedSupport`, `IsUniformCompactSupport`,
  `IsNarrowBoundedContOn`, `IsWInftyContinuousOn`.
* `compl_closedBall_eq_zero_of_wassersteinEDist_top_le`,
  `IsWInftyContinuousOn.isNarrowBoundedContOn_of_isCompact`,
  `IsNarrowBoundedContOn.tendsto_wassersteinEDist`.
* `supportPairDiam`, `agentSupportDiam`,
  `supportWindowPairDiam`, `agentWindowSupportDiam`,
  `supportWindowRadius`, `caseOneDiam`,
  `caseTwoDiam`, `caseOneInitDiam`,
  `caseOneNativeInitDiam`, `caseTwoInitDiam`,
  `caseTwoNativeInitDiam`.
* `support_empiricalMeasureOfFintype_eq_range`,
  `isWInftyContinuousOn_empiricalMeasureOfFintype`,
  `caseOneVel_empiricalMeasureOfFintype_eq_particleFollowerRHS`,
  `caseTwoLeaderVel_empiricalMeasureOfFintype_eq_particleLeaderRHS`,
  `caseTwoFollowerVel_empiricalMeasureOfFintype_eq_particleFollowerRHS`,
  `caseOneDiam_empiricalMeasureOfFintype_eq_particleDiam`,
  `caseTwoDiam_empiricalMeasureOfFintype_eq_particleDiam`.

## Source correspondence

* Section 1 (`\label{sec1}`): `\mathcal{P}_\infty(\mathbb{R}^d)`, support diameters (`d^ν`,
  `d^{μ,ν}`, `D_0^ν`, `D_0^{μ,ν}`), Theorem `\ref{1.7}`.
* Section 3 (`\label{sec3}`): `\eqref{R}`, uniform compact support radius.
* Section 4 (`\label{sec4}`): empirical measures `g_s^N`, `\bar \mu_t^m`, `\nu_t^N`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Bounded-Support Measures, Uniform Compact Support, and Continuity -/

section BoundedSupport

/-- A Borel measure has bounded support if it vanishes outside some closed ball `closedBall 0 R`
with `0 ≤ R`. -/
def IsBoundedSupport {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ μ (closedBall (0 : E) R)ᶜ = 0

/-- Definitional unfolding of `IsBoundedSupport`. -/
theorem isBoundedSupport_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) :
    IsBoundedSupport μ = ∃ R : ℝ, 0 ≤ R ∧ μ (closedBall (0 : E) R)ᶜ = 0 :=
  rfl

@[simp, grind =]
theorem isBoundedSupport_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) :
    IsBoundedSupport μ ↔ ∃ R : ℝ, 0 ≤ R ∧ μ (closedBall (0 : E) R)ᶜ = 0 :=
  Iff.rfl

/-- Constructor for `IsBoundedSupport` from an unguarded radius `R`. -/
theorem isBoundedSupport_of_compl_closedBall_eq_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {R : ℝ} (hR : μ (closedBall (0 : E) R)ᶜ = 0) :
    IsBoundedSupport μ := by
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  exact measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))) hR

private lemma support_subset_closedBall_of_compl_closedBall_eq_zero {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E} {R : ℝ}
    (hR : μ (closedBall (0 : E) R)ᶜ = 0) : μ.support ⊆ closedBall (0 : E) R :=
  Measure.support_subset_of_isClosed isClosed_closedBall hR

/-- If `μ (closedBall 0 R)ᶜ = 0`, then `‖x‖ ≤ R` holds `μ`-almost everywhere. -/
theorem ae_norm_le_of_compl_closedBall_eq_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {R : ℝ} (hR : μ (closedBall (0 : E) R)ᶜ = 0) :
    ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
  filter_upwards [hR] with x hx
  rwa [mem_closedBall_zero_iff] at hx

/-- On a second-countable normed group, `IsBoundedSupport μ` holds iff
`μ.support` is bounded. -/
theorem isBoundedSupport_iff_isBounded_support {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] {μ : Measure E} :
    IsBoundedSupport μ ↔ Bornology.IsBounded μ.support := by
  constructor
  · rintro ⟨R, _, hR⟩
    exact isBounded_closedBall.subset (support_subset_closedBall_of_compl_closedBall_eq_zero hR)
  · intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    refine isBoundedSupport_of_compl_closedBall_eq_zero (R := R) ?_
    exact measure_mono_null (compl_subset_compl.2 hR) Measure.measure_compl_support

/-- Under `IsBoundedSupport`, `μ.support` is compact in any proper normed
group. -/
theorem IsBoundedSupport.isCompact_support {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] {μ : Measure E} (hμ : IsBoundedSupport μ) :
    IsCompact μ.support := by
  obtain ⟨R, _, hR⟩ := hμ
  exact (isCompact_closedBall 0 R).of_isClosed_subset Measure.isClosed_support
    (support_subset_closedBall_of_compl_closedBall_eq_zero hR)

/-- Pushforward preserves `μ (closedBall 0 R)ᶜ = 0` along a bounded map on `closedBall 0 R`. -/
theorem map_compl_closedBall_eq_zero_of_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {R M : ℝ} (hR : μ (closedBall (0 : E) R)ᶜ = 0) {f : E → F}
    (hf : Measurable f) (hfM : ∀ x ∈ closedBall (0 : E) R, ‖f x‖ ≤ M) :
    (μ.map f) (closedBall (0 : F) M)ᶜ = 0 := by
  rw [Measure.map_apply hf isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx ⊢
  intro hxR
  exact hx (hfM x (mem_closedBall_zero_iff.2 hxR))

/-- In a proper normed group, pushing forward a measure with `IsBoundedSupport`
along a continuous map preserves `IsBoundedSupport`. -/
theorem IsBoundedSupport.map_of_continuous {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure E} (hμ : IsBoundedSupport μ) {f : E → F}
    (hf : Continuous f) : IsBoundedSupport (μ.map f) := by
  obtain ⟨R, _, hR⟩ := hμ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  exact isBoundedSupport_of_compl_closedBall_eq_zero
    (map_compl_closedBall_eq_zero_of_bound hR hf.measurable fun x hx ↦ hM x hx)

/-- Every finite measure with `IsBoundedSupport` has finite `p`-moment for all
`p : ℝ≥0∞`. -/
theorem IsBoundedSupport.hasFiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsBoundedSupport μ)
    (p : ℝ≥0∞) : TauCeti.HasFiniteMoment p μ := by
  obtain ⟨R, _, hR⟩ := hμ
  refine TauCeti.hasFiniteMoment_def.2 ⟨(0 : E),
    MemLp.of_eNorm_bound measurable_edist_right.aestronglyMeasurable
      (ENNReal.ofReal_ne_top (r := R)) ?_⟩
  filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero hR] with x hx
  simp only [eNorm_eq_self, edist_dist, dist_zero_left]
  exact ENNReal.ofReal_le_ofReal hx

/-- In a proper normed group, every continuous function `f : E → F` is integrable against any finite
measure with `IsBoundedSupport`. -/
theorem IsBoundedSupport.integrable_of_continuous {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsBoundedSupport μ) {f : E → F}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨R, _, hR⟩ := hμ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero hR] with x hx
  exact hC x (mem_closedBall_zero_iff.2 hx)

/-- Two probability measures supported in `closedBall 0 R₁` and `closedBall 0 R₂` respectively
satisfy `TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal (R₁ + R₂)`. -/
theorem wassersteinEDist_top_le_of_compl_closedBall_eq_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R₁ R₂ : ℝ}
    (hμ : μ (closedBall (0 : E) R₁)ᶜ = 0) (hν : ν (closedBall (0 : E) R₂)ᶜ = 0) :
    TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal (R₁ + R₂) := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) ∞).trans ?_
  rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable, eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  have h1 : ∀ᵐ z : E × E ∂(μ.prod ν), ‖z.1‖ ≤ R₁ := by
    rw [ae_iff]
    have hsub : {z : E × E | ¬‖z.1‖ ≤ R₁} ⊆ (closedBall (0 : E) R₁)ᶜ ×ˢ univ := fun z hz ↦ by
      simp only [mem_ofPred_eq] at hz
      exact ⟨by simpa only [mem_compl_iff, mem_closedBall_zero_iff] using hz, mem_univ _⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hμ, zero_mul]
  have h2 : ∀ᵐ z : E × E ∂(μ.prod ν), ‖z.2‖ ≤ R₂ := by
    rw [ae_iff]
    have hsub : {z : E × E | ¬‖z.2‖ ≤ R₂} ⊆ univ ×ˢ (closedBall (0 : E) R₂)ᶜ := fun z hz ↦ by
      simp only [mem_ofPred_eq] at hz
      exact ⟨mem_univ _, by simpa only [mem_compl_iff, mem_closedBall_zero_iff] using hz⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hν, mul_zero]
  filter_upwards [h1, h2] with z hz₁ hz₂
  simp only [eNorm_eq_self, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le z.1 z.2).trans (add_le_add hz₁ hz₂))

/-- Any two probability measures with `IsBoundedSupport` have finite `W_∞`
distance. -/
theorem IsBoundedSupport.wassersteinEDist_top_lt_top {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsBoundedSupport μ)
    (hν : IsBoundedSupport ν) : TauCeti.wassersteinEDist ∞ μ ν < ∞ := by
  obtain ⟨R₁, _, h1⟩ := hμ
  obtain ⟨R₂, _, h2⟩ := hν
  exact (wassersteinEDist_top_le_of_compl_closedBall_eq_zero h1 h2).trans_lt ENNReal.ofReal_lt_top

/-- **Support-ball transfer under `W_∞`**: if `W_∞(μ, ν) ≤ ENNReal.ofReal r` (`0 ≤ r`) and `ν`
is supported in `closedBall 0 R`, then `μ` is supported in `closedBall 0 (R + r)`. -/
theorem compl_closedBall_eq_zero_of_wassersteinEDist_top_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    {r R : ℝ} (hr : 0 ≤ r) (hW : TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal r)
    (hν : ν (closedBall (0 : E) R)ᶜ = 0) :
    μ (closedBall (0 : E) (R + r))ᶜ = 0 := by
  have hstep (n : ℕ) : μ (closedBall (0 : E) (R + r + ((n : ℝ) + 1)⁻¹))ᶜ = 0 := by
    let δ : ℝ := r + ((n : ℝ) + 1)⁻¹
    have hδ_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hδ_lt : ENNReal.ofReal r < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1 (hW.trans_lt hδ_lt)
    let A : Set E := (closedBall (0 : E) (R + δ))ᶜ
    let B : Set E := (closedBall (0 : E) R)ᶜ
    have hA : MeasurableSet A := isClosed_closedBall.measurableSet.compl
    have hB : MeasurableSet B := isClosed_closedBall.measurableSet.compl
    have hπ_ae : ∀ᵐ z : E × E ∂π, edist z.1 z.2 ≤ ENNReal.ofReal δ := by
      rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable, eLpNormEssSup] at hπ_lt
      exact ae_le_of_ae_lt (ae_lt_of_essSup_lt hπ_lt)
    have hnull_ed : π {z : E × E | ENNReal.ofReal δ < edist z.1 z.2} = 0 := by
      have hsub : {z : E × E | ENNReal.ofReal δ < edist z.1 z.2} =
          {z : E × E | ¬edist z.1 z.2 ≤ ENNReal.ofReal δ} := by
        ext z; simp only [mem_ofPred_eq, not_le]
      rw [hsub, ← ae_iff]
      exact hπ_ae
    have hnull_B : π (univ ×ˢ B) = 0 := by
      have hsnd : π (univ ×ˢ B) = π.snd B := by
        rw [Measure.snd_apply hB]
        congr 1; ext z; simp
      rw [hsnd, hπ.snd_eq, hν]
    have hsub : A ×ˢ univ ⊆ (univ ×ˢ B) ∪ {z : E × E | ENNReal.ofReal δ < edist z.1 z.2} := by
      intro z hz
      by_cases hzB : z.2 ∈ B
      · exact Or.inl ⟨mem_univ _, hzB⟩
      · refine Or.inr ?_
        by_contra hle
        rw [mem_ofPred_eq, not_lt] at hle
        have hdist : dist z.1 z.2 ≤ δ := by
          rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
          exact hle
        have hy : ‖z.2‖ ≤ R := mem_closedBall_zero_iff.1 (notMem_compl_iff.1 hzB)
        apply hz.1
        rw [mem_closedBall_zero_iff]
        calc ‖z.1‖ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := norm_le_norm_add_norm_sub' z.1 z.2
          _ = ‖z.2‖ + dist z.1 z.2 := by rw [dist_eq_norm]
          _ ≤ R + δ := add_le_add hy hdist
    have hfst : μ A = π (A ×ˢ univ) := by
      rw [← hπ.fst_eq, Measure.fst_apply hA]
      congr 1; ext z; simp
    have hμA : μ A = 0 := by
      rw [hfst]
      exact measure_mono_null hsub (measure_union_null hnull_B hnull_ed)
    simpa only [A, δ, add_assoc] using hμA
  have hcover : (closedBall (0 : E) (R + r))ᶜ ⊆
      ⋃ n : ℕ, (closedBall (0 : E) (R + r + ((n : ℝ) + 1)⁻¹))ᶜ := by
    intro x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    rw [one_div] at hn
    linarith
  exact measure_mono_null hcover (measure_iUnion_null hstep)

/-- Support-set inclusion transfer under `W_∞`: if `W_∞(μ, ν) ≤ ENNReal.ofReal r` (`0 ≤ r`) and
`ν.support ⊆ closedBall 0 R`, then `μ.support ⊆ closedBall 0 (R + r)`. -/
theorem support_subset_closedBall_of_wassersteinEDist_top_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    {r R : ℝ} (hr : 0 ≤ r) (hW : TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal r)
    (hν : ν.support ⊆ closedBall (0 : E) R) :
    μ.support ⊆ closedBall (0 : E) (R + r) := by
  refine support_subset_closedBall_of_compl_closedBall_eq_zero ?_
  exact compl_closedBall_eq_zero_of_wassersteinEDist_top_le hr hW
    (measure_mono_null (compl_subset_compl.2 hν) Measure.measure_compl_support)

/-- A curve of probability measures has uniformly compact support on `S` if every slice vanishes
outside one common closed ball `closedBall 0 R` (`0 ≤ R`). -/
def IsUniformCompactSupport {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ S, (γ t : Measure E) (closedBall (0 : E) R)ᶜ = 0

/-- Definitional unfolding of `IsUniformCompactSupport`. -/
theorem isUniformCompactSupport_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsUniformCompactSupport γ S =
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ S, (γ t : Measure E) (closedBall (0 : E) R)ᶜ = 0 :=
  rfl

@[simp, grind =]
theorem isUniformCompactSupport_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsUniformCompactSupport γ S ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ S, (γ t : Measure E) (closedBall (0 : E) R)ᶜ = 0 :=
  Iff.rfl

/-- Subset monotonicity of `IsUniformCompactSupport`. -/
theorem IsUniformCompactSupport.mono {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {γ : ℝ → ProbabilityMeasure E} {S₁ S₂ : Set ℝ} (h : IsUniformCompactSupport γ S₂)
    (hS : S₁ ⊆ S₂) : IsUniformCompactSupport γ S₁ := by
  obtain ⟨R, hR, hRS⟩ := h
  exact ⟨R, hR, fun t ht ↦ hRS t (hS ht)⟩

/-- Pointwise `IsBoundedSupport` extracted from
`IsUniformCompactSupport`. -/
theorem IsUniformCompactSupport.isBoundedSupport {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ}
    (h : IsUniformCompactSupport γ S) {t : ℝ} (ht : t ∈ S) :
    IsBoundedSupport (γ t : Measure E) := by
  obtain ⟨R, hR, hRS⟩ := h
  exact ⟨R, hR, hRS t ht⟩

/-- Clamping preserves `IsUniformCompactSupport` on `[-τ, 0]`. -/
theorem IsUniformCompactSupport.comp_historyClamp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {τ₀ τ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (h : IsUniformCompactSupport γ (Icc (-τ₀) 0)) :
    IsUniformCompactSupport (fun s ↦ γ (historyClamp τ₀ s)) (Icc (-τ) 0) := by
  obtain ⟨R, hR, hRS⟩ := h
  exact ⟨R, hR, fun s _ ↦ hRS _ (historyClamp_mem_Icc hτ₀ s)⟩

/-- Narrowly continuous curves with uniformly compact support on `S`. -/
def IsNarrowBoundedContOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) : Prop :=
  ContinuousOn γ S ∧ IsUniformCompactSupport γ S

/-- Definitional unfolding of `IsNarrowBoundedContOn`. -/
theorem isNarrowBoundedContOn_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsNarrowBoundedContOn γ S = (ContinuousOn γ S ∧ IsUniformCompactSupport γ S) :=
  rfl

@[simp, grind =]
theorem isNarrowBoundedContOn_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsNarrowBoundedContOn γ S ↔ ContinuousOn γ S ∧ IsUniformCompactSupport γ S :=
  Iff.rfl

/-- Extracts narrow continuity from `IsNarrowBoundedContOn`. -/
theorem IsNarrowBoundedContOn.continuousOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ}
    (h : IsNarrowBoundedContOn γ S) : ContinuousOn γ S :=
  h.1

/-- Extracts uniform compact support from `IsNarrowBoundedContOn`. -/
theorem IsNarrowBoundedContOn.isUniformCompactSupport {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ}
    (h : IsNarrowBoundedContOn γ S) : IsUniformCompactSupport γ S :=
  h.2

/-- Subset monotonicity of `IsNarrowBoundedContOn`. -/
theorem IsNarrowBoundedContOn.mono {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {S₁ S₂ : Set ℝ}
    (h : IsNarrowBoundedContOn γ S₂) (hS : S₁ ⊆ S₂) : IsNarrowBoundedContOn γ S₁ :=
  ⟨h.1.mono hS, h.2.mono hS⟩

/-- Clamping preserves `IsNarrowBoundedContOn` on `[-τ, 0]`. -/
theorem IsNarrowBoundedContOn.comp_historyClamp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {τ₀ τ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (h : IsNarrowBoundedContOn γ (Icc (-τ₀) 0)) :
    IsNarrowBoundedContOn (fun s ↦ γ (historyClamp τ₀ s)) (Icc (-τ) 0) :=
  ⟨h.1.comp (continuous_historyClamp τ₀).continuousOn fun s _ ↦ historyClamp_mem_Icc hτ₀ s,
    h.2.comp_historyClamp hτ₀⟩

/-- Continuity of `γ : ℝ → ProbabilityMeasure E` in `C(S; \mathcal{P}_\infty(E))` equipped with
the `W_∞` distance on `S`. -/
def IsWInftyContinuousOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, IsBoundedSupport (γ t : Measure E)) ∧
  ∀ t ∈ S,
    Tendsto (fun s ↦ TauCeti.wassersteinEDist ∞ (γ s : Measure E) (γ t : Measure E))
      (𝓝[S] t) (𝓝 0)

/-- Definitional unfolding of `IsWInftyContinuousOn`. -/
theorem isWInftyContinuousOn_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsWInftyContinuousOn γ S =
      ((∀ t ∈ S, IsBoundedSupport (γ t : Measure E)) ∧
      ∀ t ∈ S,
        Tendsto (fun s ↦ TauCeti.wassersteinEDist ∞ (γ s : Measure E) (γ t : Measure E))
          (𝓝[S] t) (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isWInftyContinuousOn_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : ℝ → ProbabilityMeasure E) (S : Set ℝ) :
    IsWInftyContinuousOn γ S ↔
      (∀ t ∈ S, IsBoundedSupport (γ t : Measure E)) ∧
      ∀ t ∈ S,
        Tendsto (fun s ↦ TauCeti.wassersteinEDist ∞ (γ s : Measure E) (γ t : Measure E))
          (𝓝[S] t) (𝓝 0) :=
  Iff.rfl

/-- Subset monotonicity of `IsWInftyContinuousOn`. -/
theorem IsWInftyContinuousOn.mono {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {γ : ℝ → ProbabilityMeasure E} {S₁ S₂ : Set ℝ} (h : IsWInftyContinuousOn γ S₂)
    (hS : S₁ ⊆ S₂) : IsWInftyContinuousOn γ S₁ :=
  ⟨fun t ht ↦ h.1 t (hS ht), fun t ht ↦ (h.2 t (hS ht)).mono_left (nhdsWithin_mono t hS)⟩

/-- Clamping preserves `IsWInftyContinuousOn` on `[-τ, 0]`. -/
theorem IsWInftyContinuousOn.comp_historyClamp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {γ : ℝ → ProbabilityMeasure E} {τ₀ τ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (h : IsWInftyContinuousOn γ (Icc (-τ₀) 0)) :
    IsWInftyContinuousOn (fun s ↦ γ (historyClamp τ₀ s)) (Icc (-τ) 0) :=
  ⟨fun s _ ↦ h.1 _ (historyClamp_mem_Icc hτ₀ s), fun t _ ↦
    (h.2 _ (historyClamp_mem_Icc hτ₀ t)).comp
      ((continuous_historyClamp τ₀).continuousWithinAt.tendsto_nhdsWithin fun s _ ↦
        historyClamp_mem_Icc hτ₀ s)⟩

/-- Every `W_∞`-continuous curve on `S` is narrowly continuous on `S`. -/
theorem IsWInftyContinuousOn.continuousOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ} (h : IsWInftyContinuousOn γ S) :
    ContinuousOn γ S := by
  intro t ht
  rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have h1_le_top : (1 : ℝ≥0∞) ≤ ∞ := le_top
  have hW1 : Tendsto (fun s ↦ TauCeti.wassersteinEDist 1 (γ s : Measure E) (γ t : Measure E))
      (𝓝[S] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 t ht)
      (fun _ ↦ bot_le) (fun s ↦ TauCeti.wassersteinEDist_mono_exponent h1_le_top _ _)
  have hmom : TauCeti.HasFiniteMoment 1 (γ t : Measure E) := (h.1 t ht).hasFiniteMoment 1
  exact tendsto_integral_of_tendsto_wassersteinEDist le_rfl ENNReal.one_ne_top
    (Eventually.of_forall fun s ↦ (γ s).prop) hmom hW1 (0 : E) zero_le_one le_rfl g.continuous
    fun y ↦ (g.norm_coe_le_norm y).trans
      (le_mul_of_one_le_right (norm_nonneg _) (by simp))

/-- Every `W_∞`-continuous curve on a compact set `S` has uniformly compact support. -/
theorem IsWInftyContinuousOn.isUniformCompactSupport_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ} (hS : IsCompact S)
    (h : IsWInftyContinuousOn γ S) : IsUniformCompactSupport γ S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun _ ht ↦ ht.elim⟩
  have hopen : ∀ t : ℝ, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ R : ℝ, 0 ≤ R ∧
      (t ∈ S → ∀ s ∈ U ∩ S, (γ s : Measure E) (closedBall (0 : E) R)ᶜ = 0) := by
    intro t
    by_cases ht : t ∈ S
    · obtain ⟨R, hR, hRt⟩ := h.1 t ht
      have hev : ∀ᶠ s in 𝓝 t, s ∈ S →
          TauCeti.wassersteinEDist ∞ (γ s : Measure E) (γ t : Measure E) < 1 :=
        eventually_nhdsWithin_iff.1 ((h.2 t ht).eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨ball t δ, isOpen_ball, mem_ball_self hδ, R + 1, by linarith, fun _ s ⟨hsB, hsS⟩ ↦ ?_⟩
      have hW : TauCeti.wassersteinEDist ∞ (γ s : Measure E) (γ t : Measure E) ≤
          ENNReal.ofReal 1 :=
        (hδ_sub hsB hsS).le.trans_eq ENNReal.ofReal_one.symm
      exact compl_closedBall_eq_zero_of_wassersteinEDist_top_le zero_le_one hW hRt
    · exact ⟨univ, isOpen_univ, mem_univ t, 0, le_rfl, fun htS ↦ (ht htS).elim⟩
  choose U hUo htU R hR0 hUR using hopen
  obtain ⟨F, hFS, hF⟩ := hS.elim_nhds_subcover U (fun t _ ↦ (hUo t).mem_nhds (htU t))
  obtain ⟨t₀, ht₀⟩ := hSne
  obtain ⟨t₁, ht₁F, _⟩ := mem_iUnion₂.1 (hF ht₀)
  refine ⟨F.sup' ⟨t₁, ht₁F⟩ R, (hR0 t₁).trans (Finset.le_sup' R ht₁F), fun s hs ↦ ?_⟩
  obtain ⟨t₂, ht₂F, hsU⟩ := mem_iUnion₂.1 (hF hs)
  refine measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall ?_))
    (hUR t₂ (hFS t₂ ht₂F) s ⟨hsU, hs⟩)
  exact Finset.le_sup' R ht₂F

/-- Every `W_∞`-continuous curve on a compact set `S` is narrowly continuous with uniformly
compact support. -/
theorem IsWInftyContinuousOn.isNarrowBoundedContOn_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ} (hS : IsCompact S)
    (h : IsWInftyContinuousOn γ S) : IsNarrowBoundedContOn γ S :=
  ⟨h.continuousOn, h.isUniformCompactSupport_of_isCompact hS⟩

/-- Every narrowly continuous curve with uniformly compact support on `S` is `W_p`-continuous on
`S` for every `0 < p < ∞`. -/
theorem IsNarrowBoundedContOn.tendsto_wassersteinEDist {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ : ℝ → ProbabilityMeasure E} {S : Set ℝ} (h : IsNarrowBoundedContOn γ S)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {t : ℝ} (ht : t ∈ S) :
    Tendsto (fun s ↦ TauCeti.wassersteinEDist p (γ s : Measure E) (γ t : Measure E))
      (𝓝[S] t) (𝓝 0) := by
  obtain ⟨R, hR, hRS⟩ := h.2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let gFun : E → ℝ := fun y ↦ (min (dist y 0) R) ^ p.toReal
  have hgFun_cont : Continuous gFun :=
    ((continuous_id.dist continuous_const).min continuous_const).rpow_const
      fun _ ↦ Or.inr hp_pos.le
  let g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨gFun, hgFun_cont⟩ (R ^ p.toReal)
    fun x y ↦ by
      have hb (z : E) : 0 ≤ gFun z ∧ gFun z ≤ R ^ p.toReal := by
        have hmin0 : 0 ≤ min (dist z 0) R := le_min dist_nonneg hR
        exact ⟨Real.rpow_nonneg hmin0 p.toReal,
          Real.rpow_le_rpow hmin0 (min_le_right _ _) hp_pos.le⟩
      change |gFun x - gFun y| ≤ R ^ p.toReal
      exact abs_sub_le_iff.2 ⟨by linarith [(hb y).1, (hb x).2], by linarith [(hb x).1, (hb y).2]⟩
  have hg_int (s : ℝ) (hs : s ∈ S) :
      ∫ y, dist y 0 ^ p.toReal ∂(γ s : Measure E) = ∫ y, g y ∂(γ s : Measure E) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_le_of_compl_closedBall_eq_zero (hRS s hs)] with y hy
    change dist y 0 ^ p.toReal = (min (dist y 0) R) ^ p.toReal
    rw [min_eq_left (by simpa only [dist_zero_right] using hy)]
  have hlim_g : Tendsto (fun s ↦ ∫ y, g y ∂(γ s : Measure E)) (𝓝[S] t)
      (𝓝 (∫ y, g y ∂(γ t : Measure E))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h.1 t ht)) g
  have hlim : Tendsto (fun s ↦ ∫ y, dist y 0 ^ p.toReal ∂(γ s : Measure E)) (𝓝[S] t)
      (𝓝 (∫ y, dist y 0 ^ p.toReal ∂(γ t : Measure E))) := by
    rw [hg_int t ht]
    refine hlim_g.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    exact (hg_int s hs).symm
  exact tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow hp0 hp (h.1 t ht) (0 : E)
    ((h.2.isBoundedSupport ht).hasFiniteMoment p)
    (eventually_nhdsWithin_of_forall fun s hs ↦ (h.2.isBoundedSupport hs).hasFiniteMoment p) hlim

end BoundedSupport

/-! ### 2. Support Diameters and Initial Discrepancies -/

section SupportDiameters

/-- Maximum distance `sup_{x ∈ supp μ, y ∈ supp ν} ‖x - y‖` between two measure supports. -/
def supportPairDiam {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ ν.support, r = ‖x - y‖ }

/-- Definitional unfolding of `supportPairDiam`. -/
theorem supportPairDiam_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : Measure E) :
    supportPairDiam μ ν = sSup { r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ ν.support, r = ‖x - y‖ } :=
  rfl

/-- Nonnegativity of `supportPairDiam`. -/
theorem supportPairDiam_nonneg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : Measure E) : 0 ≤ supportPairDiam μ ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Symmetry of `supportPairDiam`. -/
theorem supportPairDiam_comm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : Measure E) :
    supportPairDiam μ ν = supportPairDiam ν μ := by
  rw [supportPairDiam_def, supportPairDiam_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, norm_sub_rev x y⟩
  · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, hx, y, hy, norm_sub_rev y x⟩

/-- Upper bound `‖x - y‖ ≤ supportPairDiam μ ν` when `μ` and `ν` have bounded supports. -/
theorem norm_sub_le_supportPairDiam {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ ν : Measure E} (hμ : IsBoundedSupport μ) (hν : IsBoundedSupport ν) {x y : E}
    (hx : x ∈ μ.support) (hy : y ∈ ν.support) : ‖x - y‖ ≤ supportPairDiam μ ν := by
  obtain ⟨R₁, _, hR₁⟩ := hμ
  obtain ⟨R₂, _, hR₂⟩ := hν
  have hbdd : BddAbove { r : ℝ | ∃ a ∈ μ.support, ∃ b ∈ ν.support, r = ‖a - b‖ } :=
    ⟨R₁ + R₂, fun r ⟨a, ha, b, hb, hr⟩ ↦ by
      rw [hr]
      exact (norm_sub_le a b).trans (add_le_add
        (mem_closedBall_zero_iff.1 (support_subset_closedBall_of_compl_closedBall_eq_zero hR₁ ha))
        (mem_closedBall_zero_iff.1 (support_subset_closedBall_of_compl_closedBall_eq_zero hR₂ hb)))⟩
  exact le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

/-- Maximum distance `max_i sup_{x ∈ supp ν} ‖y i - x‖` between leaders and a follower support. -/
def agentSupportDiam {α E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (y : α → E) (ν : Measure E) : ℝ :=
  sSup { r : ℝ | ∃ i : α, ∃ x ∈ ν.support, r = ‖y i - x‖ }

/-- Definitional unfolding of `agentSupportDiam`. -/
theorem agentSupportDiam_def {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (y : α → E) (ν : Measure E) :
    agentSupportDiam y ν = sSup { r : ℝ | ∃ i : α, ∃ x ∈ ν.support, r = ‖y i - x‖ } :=
  rfl

/-- Nonnegativity of `agentSupportDiam`. -/
theorem agentSupportDiam_nonneg {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (y : α → E) (ν : Measure E) : 0 ≤ agentSupportDiam y ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound `‖y i - x‖ ≤ agentSupportDiam y ν` for finite `α` and bounded-support `ν`. -/
theorem norm_sub_le_agentSupportDiam {α E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [Finite α] {y : α → E} {ν : Measure E} (hν : IsBoundedSupport ν) (i : α) {x : E}
    (hx : x ∈ ν.support) : ‖y i - x‖ ≤ agentSupportDiam y ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨R, _, hR⟩ := hν
  let B : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ ‖y j‖
  have hbdd : BddAbove { r : ℝ | ∃ j : α, ∃ z ∈ ν.support, r = ‖y j - z‖ } :=
    ⟨B + R, fun r ⟨j, z, hz, hr⟩ ↦ by
      rw [hr]
      have hj : ‖y j‖ ≤ B := Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_univ j)
      have hzR : ‖z‖ ≤ R :=
        mem_closedBall_zero_iff.1 (support_subset_closedBall_of_compl_closedBall_eq_zero hR hz)
      exact (norm_sub_le _ _).trans (add_le_add hj hzR)⟩
  exact le_csSup hbdd ⟨i, x, hx, rfl⟩

/-- Maximum distance `sup_{s ∈ S, t ∈ T, x ∈ supp(μ s), y ∈ supp(ν t)} ‖x - y‖`. -/
def supportWindowPairDiam {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : ℝ → Measure E) (S T : Set ℝ) : ℝ :=
  sSup { r : ℝ | ∃ s ∈ S, ∃ t ∈ T, ∃ x ∈ (μ s).support, ∃ y ∈ (ν t).support, r = ‖x - y‖ }

/-- Definitional unfolding of `supportWindowPairDiam`. -/
theorem supportWindowPairDiam_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : ℝ → Measure E) (S T : Set ℝ) :
    supportWindowPairDiam μ ν S T =
      sSup { r : ℝ | ∃ s ∈ S, ∃ t ∈ T, ∃ x ∈ (μ s).support, ∃ y ∈ (ν t).support, r = ‖x - y‖ } :=
  rfl

/-- Nonnegativity of `supportWindowPairDiam`. -/
theorem supportWindowPairDiam_nonneg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : ℝ → Measure E) (S T : Set ℝ) :
    0 ≤ supportWindowPairDiam μ ν S T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Symmetry of `supportWindowPairDiam` swapping both curves and time windows. -/
theorem supportWindowPairDiam_comm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ ν : ℝ → Measure E) (S T : Set ℝ) :
    supportWindowPairDiam μ ν S T = supportWindowPairDiam ν μ T S := by
  rw [supportWindowPairDiam_def, supportWindowPairDiam_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, t, ht, x, hx, y, hy, rfl⟩; exact ⟨t, ht, s, hs, y, hy, x, hx, norm_sub_rev x y⟩
  · rintro ⟨t, ht, s, hs, y, hy, x, hx, rfl⟩; exact ⟨s, hs, t, ht, x, hx, y, hy, norm_sub_rev y x⟩

/-- Upper bound for `‖x - y‖` in `supportWindowPairDiam` under uniform compact
support on `S` and `T`. -/
theorem norm_sub_le_supportWindowPairDiam {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ ν : ℝ → ProbabilityMeasure E} {S T : Set ℝ}
    (hμ : IsUniformCompactSupport μ S) (hν : IsUniformCompactSupport ν T)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ T) {x y : E}
    (hx : x ∈ (μ s : Measure E).support) (hy : y ∈ (ν t : Measure E).support) :
    ‖x - y‖ ≤
      supportWindowPairDiam (fun u ↦ (μ u : Measure E)) (fun v ↦ (ν v : Measure E)) S T := by
  obtain ⟨R₁, _, hR₁⟩ := hμ
  obtain ⟨R₂, _, hR₂⟩ := hν
  have hbdd : BddAbove { r : ℝ | ∃ s' ∈ S, ∃ t' ∈ T, ∃ x' ∈ (μ s' : Measure E).support,
      ∃ y' ∈ (ν t' : Measure E).support, r = ‖x' - y'‖ } :=
    ⟨R₁ + R₂, fun r ⟨s', hs', t', ht', x', hx', y', hy', hr⟩ ↦ by
      rw [hr]
      exact (norm_sub_le _ _).trans (add_le_add
        (mem_closedBall_zero_iff.1
          (support_subset_closedBall_of_compl_closedBall_eq_zero (hR₁ s' hs') hx'))
        (mem_closedBall_zero_iff.1
          (support_subset_closedBall_of_compl_closedBall_eq_zero (hR₂ t' ht') hy')))⟩
  exact le_csSup hbdd ⟨s, hs, t, ht, x, hx, y, hy, rfl⟩

/-- Maximum distance `sup_{i, s ∈ S, t ∈ T, x ∈ supp(ν t)} ‖y i s - x‖`. -/
def agentWindowSupportDiam {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (y : α → ℝ → E) (ν : ℝ → Measure E) (S T : Set ℝ) : ℝ :=
  sSup { r : ℝ | ∃ i : α, ∃ s ∈ S, ∃ t ∈ T, ∃ x ∈ (ν t).support, r = ‖y i s - x‖ }

/-- Definitional unfolding of `agentWindowSupportDiam`. -/
theorem agentWindowSupportDiam_def {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (y : α → ℝ → E) (ν : ℝ → Measure E) (S T : Set ℝ) :
    agentWindowSupportDiam y ν S T =
      sSup { r : ℝ | ∃ i : α, ∃ s ∈ S, ∃ t ∈ T, ∃ x ∈ (ν t).support, r = ‖y i s - x‖ } :=
  rfl

/-- Nonnegativity of `agentWindowSupportDiam`. -/
theorem agentWindowSupportDiam_nonneg {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (y : α → ℝ → E) (ν : ℝ → Measure E) (S T : Set ℝ) :
    0 ≤ agentWindowSupportDiam y ν S T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound for `‖y i s - x‖` in `agentWindowSupportDiam` under continuity on
a compact window `Icc a b` and uniform compact support of `ν` on `T`. -/
theorem norm_sub_le_agentWindowSupportDiam {α E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [Finite α] {y : α → ℝ → E} {a b : ℝ} (hy : ∀ j, ContinuousOn (y j) (Icc a b))
    {ν : ℝ → ProbabilityMeasure E} {T : Set ℝ} (hν : IsUniformCompactSupport ν T)
    (i : α) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ T) {x : E}
    (hx : x ∈ (ν t : Measure E).support) :
    ‖y i s - x‖ ≤ agentWindowSupportDiam y (fun v ↦ (ν v : Measure E)) (Icc a b) T := by
  obtain ⟨R, _, hR⟩ := hν
  have hbdd : BddAbove { r : ℝ | ∃ j : α, ∃ s' ∈ Icc a b, ∃ t' ∈ T,
      ∃ x' ∈ (ν t' : Measure E).support, r = ‖y j s' - x'‖ } :=
    ⟨finWindowRadius y (Icc a b) + R, fun r ⟨j, s', hs', t', ht', x', hx', hr⟩ ↦ by
      rw [hr]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_finWindowRadius hy hs')
        (mem_closedBall_zero_iff.1
          (support_subset_closedBall_of_compl_closedBall_eq_zero (hR t' ht') hx')))⟩
  exact le_csSup hbdd ⟨i, s, hs, t, ht, x, hx, rfl⟩

/-- Maximum norm radius `sup_{s ∈ S, x ∈ supp(ν s)} ‖x‖` over a time set `S`. -/
def supportWindowRadius {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : ℝ → Measure E) (S : Set ℝ) : ℝ :=
  sSup { r : ℝ | ∃ s ∈ S, ∃ x ∈ (ν s).support, r = ‖x‖ }

/-- Definitional unfolding of `supportWindowRadius`. -/
theorem supportWindowRadius_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : ℝ → Measure E) (S : Set ℝ) :
    supportWindowRadius ν S = sSup { r : ℝ | ∃ s ∈ S, ∃ x ∈ (ν s).support, r = ‖x‖ } :=
  rfl

/-- Nonnegativity of `supportWindowRadius`. -/
theorem supportWindowRadius_nonneg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (ν : ℝ → Measure E) (S : Set ℝ) : 0 ≤ supportWindowRadius ν S :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound `‖x‖ ≤ supportWindowRadius ν S` under uniform compact support on `S`. -/
theorem norm_le_supportWindowRadius {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : ℝ → ProbabilityMeasure E} {S : Set ℝ} (hν : IsUniformCompactSupport ν S)
    {s : ℝ} (hs : s ∈ S) {x : E} (hx : x ∈ (ν s : Measure E).support) :
    ‖x‖ ≤ supportWindowRadius (fun t ↦ (ν t : Measure E)) S := by
  obtain ⟨R, _, hR⟩ := hν
  have hbdd : BddAbove { r : ℝ | ∃ t ∈ S, ∃ z ∈ (ν t : Measure E).support, r = ‖z‖ } :=
    ⟨R, fun r ⟨t, ht, z, hz, hr⟩ ↦ by
      rw [hr]
      exact mem_closedBall_zero_iff.1
        (support_subset_closedBall_of_compl_closedBall_eq_zero (hR t ht) hz)⟩
  exact le_csSup hbdd ⟨s, hs, x, hx, rfl⟩

/-- Instantaneous hybrid opinion diameter across leaders and the follower measure support at `t`. -/
def caseOneDiam {d m : ℕ} (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  let νM : Measure (EuclideanSpace ℝ (Fin d)) := (ν t : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportPairDiam νM νM) (max (finDiam fun i ↦ y i t) (agentSupportDiam (fun i ↦ y i t) νM))

/-- Definitional unfolding of `caseOneDiam`. -/
theorem caseOneDiam_def {d m : ℕ} (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    caseOneDiam y ν t =
      max (supportPairDiam (ν t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν t : Measure (EuclideanSpace ℝ (Fin d))))
        (max (finDiam fun i ↦ y i t)
          (agentSupportDiam (fun i ↦ y i t) (ν t : Measure (EuclideanSpace ℝ (Fin d))))) :=
  rfl

/-- Nonnegativity of `caseOneDiam`. -/
theorem caseOneDiam_nonneg {d m : ℕ} (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) : 0 ≤ caseOneDiam y ν t :=
  le_max_of_le_left (supportPairDiam_nonneg _ _)

/-- Instantaneous macroscopic opinion diameter across leader and follower measure supports at
`t`. -/
def caseTwoDiam {d : ℕ} (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  let μM : Measure (EuclideanSpace ℝ (Fin d)) := (μ t : Measure (EuclideanSpace ℝ (Fin d)))
  let νM : Measure (EuclideanSpace ℝ (Fin d)) := (ν t : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportPairDiam νM νM) (max (supportPairDiam μM μM) (supportPairDiam νM μM))

/-- Definitional unfolding of `caseTwoDiam`. -/
theorem caseTwoDiam_def {d : ℕ} (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) :
    caseTwoDiam μ ν t =
      max (supportPairDiam (ν t : Measure (EuclideanSpace ℝ (Fin d)))
            (ν t : Measure (EuclideanSpace ℝ (Fin d))))
        (max (supportPairDiam (μ t : Measure (EuclideanSpace ℝ (Fin d)))
              (μ t : Measure (EuclideanSpace ℝ (Fin d))))
          (supportPairDiam (ν t : Measure (EuclideanSpace ℝ (Fin d)))
            (μ t : Measure (EuclideanSpace ℝ (Fin d))))) :=
  rfl

/-- Nonnegativity of `caseTwoDiam`. -/
theorem caseTwoDiam_nonneg {d : ℕ} (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : 0 ≤ caseTwoDiam μ ν t :=
  le_max_of_le_left (supportPairDiam_nonneg _ _)

/-- Initial hybrid opinion discrepancy over the common delay window `[-τ, 0]`. -/
def caseOneInitDiam {d m : ℕ} (τ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let W : Set ℝ := Icc (-τ) 0
  let gM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportWindowPairDiam gM gM W W)
    (max (pairWindowDist y₀ y₀ W W) (agentWindowSupportDiam y₀ gM W W))

/-- Definitional unfolding of `caseOneInitDiam`. -/
theorem caseOneInitDiam_def {d m : ℕ} (τ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseOneInitDiam τ y₀ g =
      max (supportWindowPairDiam
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ) 0) (Icc (-τ) 0))
        (max (pairWindowDist y₀ y₀ (Icc (-τ) 0) (Icc (-τ) 0))
          (agentWindowSupportDiam y₀ (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ) 0) (Icc (-τ) 0))) :=
  rfl

/-- Nonnegativity of `caseOneInitDiam`. -/
theorem caseOneInitDiam_nonneg {d m : ℕ} (τ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : 0 ≤ caseOneInitDiam τ y₀ g :=
  le_max_of_le_left (supportWindowPairDiam_nonneg _ _ _ _)

/-- Domain-native Case (i) initial discrepancy over `y₀` on `[-τ₁, 0]` and `g` on `[-τ₂, 0]`. -/
def caseOneNativeInitDiam {d m : ℕ} (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let W₁ : Set ℝ := Icc (-τ₁) 0
  let W₂ : Set ℝ := Icc (-τ₂) 0
  let gM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportWindowPairDiam gM gM W₂ W₂)
    (max (pairWindowDist y₀ y₀ W₁ W₁) (agentWindowSupportDiam y₀ gM W₁ W₂))

/-- Definitional unfolding of `caseOneNativeInitDiam`. -/
theorem caseOneNativeInitDiam_def {d m : ℕ} (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseOneNativeInitDiam τ₁ τ₂ y₀ g =
      max (supportWindowPairDiam
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ₂) 0) (Icc (-τ₂) 0))
        (max (pairWindowDist y₀ y₀ (Icc (-τ₁) 0) (Icc (-τ₁) 0))
          (agentWindowSupportDiam y₀ (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ₁) 0) (Icc (-τ₂) 0))) :=
  rfl

/-- Initial macroscopic opinion discrepancy over the common delay window `[-τ, 0]`. -/
def caseTwoInitDiam {d : ℕ} (τ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let W : Set ℝ := Icc (-τ) 0
  let fM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))
  let gM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportWindowPairDiam gM gM W W)
    (max (supportWindowPairDiam fM fM W W) (supportWindowPairDiam fM gM W W))

/-- Definitional unfolding of `caseTwoInitDiam`. -/
theorem caseTwoInitDiam_def {d : ℕ} (τ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseTwoInitDiam τ f g =
      max (supportWindowPairDiam
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ) 0) (Icc (-τ) 0))
        (max (supportWindowPairDiam
              (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
              (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
              (Icc (-τ) 0) (Icc (-τ) 0))
          (supportWindowPairDiam
            (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ) 0) (Icc (-τ) 0))) :=
  rfl

/-- Nonnegativity of `caseTwoInitDiam`. -/
theorem caseTwoInitDiam_nonneg {d : ℕ} (τ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : 0 ≤ caseTwoInitDiam τ f g :=
  le_max_of_le_left (supportWindowPairDiam_nonneg _ _ _ _)

/-- Domain-native Case (ii) initial discrepancy over `f` on `[-τ₁, 0]` and `g` on `[-τ₂, 0]`. -/
def caseTwoNativeInitDiam {d : ℕ} (τ₁ τ₂ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let W₁ : Set ℝ := Icc (-τ₁) 0
  let W₂ : Set ℝ := Icc (-τ₂) 0
  let fM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))
  let gM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))
  max (supportWindowPairDiam gM gM W₂ W₂)
    (max (supportWindowPairDiam fM fM W₁ W₁) (supportWindowPairDiam fM gM W₁ W₂))

/-- Definitional unfolding of `caseTwoNativeInitDiam`. -/
theorem caseTwoNativeInitDiam_def {d : ℕ} (τ₁ τ₂ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseTwoNativeInitDiam τ₁ τ₂ f g =
      max (supportWindowPairDiam
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ₂) 0) (Icc (-τ₂) 0))
        (max (supportWindowPairDiam
              (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
              (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
              (Icc (-τ₁) 0) (Icc (-τ₁) 0))
          (supportWindowPairDiam
            (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
            (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
            (Icc (-τ₁) 0) (Icc (-τ₂) 0))) :=
  rfl

private lemma exists_historyClamp_eq_of_mem {τ₀ τ s : ℝ} (hle : τ₀ ≤ τ) (hs : s ∈ Icc (-τ₀) 0) :
    ∃ u ∈ Icc (-τ) 0, historyClamp τ₀ u = s :=
  ⟨s, ⟨(neg_le_neg hle).trans hs.1, hs.2⟩, historyClamp_eq_self hs⟩

/-- Extending Case (i) initial data from `[-τ₁, 0] × [-τ₂, 0]` to `[-τ, 0]` via
`historyClamp` preserves `caseOneInitDiam` identically. -/
theorem caseOneInitDiam_historyClamp_eq {d m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseOneInitDiam (max τ₁ τ₂) (fun i s ↦ y₀ i (historyClamp τ₁ s))
        (fun s ↦ g (historyClamp τ₂ s)) =
      caseOneNativeInitDiam τ₁ τ₂ y₀ g := by
  let W := Icc (-max τ₁ τ₂) 0
  let W₁ := Icc (-τ₁) 0
  let W₂ := Icc (-τ₂) 0
  let gM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))
  let gcM : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (g (historyClamp τ₂ s) : Measure (EuclideanSpace ℝ (Fin d)))
  have hg : supportWindowPairDiam gcM gcM W W = supportWindowPairDiam gM gM W₂ W₂ := by
    rw [supportWindowPairDiam_def, supportWindowPairDiam_def]
    congr 1; ext r; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨s, _, t, _, x, hx, y, hy, rfl⟩
      exact ⟨_, historyClamp_mem_Icc hτ₂ s, _, historyClamp_mem_Icc hτ₂ t, x, hx, y, hy, rfl⟩
    · rintro ⟨s, hs, t, ht, x, hx, y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_right τ₁ τ₂) hs
      obtain ⟨v, hv, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_right τ₁ τ₂) ht
      exact ⟨u, hu, v, hv, x, hx, y, hy, rfl⟩
  have hy : pairWindowDist (fun i s ↦ y₀ i (historyClamp τ₁ s))
      (fun i s ↦ y₀ i (historyClamp τ₁ s)) W W = pairWindowDist y₀ y₀ W₁ W₁ := by
    rw [pairWindowDist_def, pairWindowDist_def]
    congr 1; ext r; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨i, j, s, _, t, _, rfl⟩
      exact ⟨i, j, _, historyClamp_mem_Icc hτ₁ s, _, historyClamp_mem_Icc hτ₁ t, rfl⟩
    · rintro ⟨i, j, s, hs, t, ht, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_left τ₁ τ₂) hs
      obtain ⟨v, hv, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_left τ₁ τ₂) ht
      exact ⟨i, j, u, hu, v, hv, rfl⟩
  have hyg : agentWindowSupportDiam (fun i s ↦ y₀ i (historyClamp τ₁ s)) gcM W W =
      agentWindowSupportDiam y₀ gM W₁ W₂ := by
    rw [agentWindowSupportDiam_def, agentWindowSupportDiam_def]
    congr 1; ext r; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨i, s, _, t, _, x, hx, rfl⟩
      exact ⟨i, _, historyClamp_mem_Icc hτ₁ s, _, historyClamp_mem_Icc hτ₂ t, x, hx, rfl⟩
    · rintro ⟨i, s, hs, t, ht, x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_left τ₁ τ₂) hs
      obtain ⟨v, hv, rfl⟩ := exists_historyClamp_eq_of_mem (le_max_right τ₁ τ₂) ht
      exact ⟨i, u, hu, v, hv, x, hx, rfl⟩
  rw [caseOneInitDiam_def, caseOneNativeInitDiam_def]
  exact congrArg₂ max hg (congrArg₂ max hy hyg)

/-- Extending Case (ii) initial data from `[-τ₁, 0] × [-τ₂, 0]` to `[-τ, 0]` via
`historyClamp` preserves `caseTwoInitDiam` identically. -/
theorem caseTwoInitDiam_historyClamp_eq {d : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseTwoInitDiam (max τ₁ τ₂) (fun s ↦ f (historyClamp τ₁ s))
        (fun s ↦ g (historyClamp τ₂ s)) =
      caseTwoNativeInitDiam τ₁ τ₂ f g := by
  let W := Icc (-max τ₁ τ₂) 0
  have hpair (a b : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      {τa τb : ℝ} (hτa : 0 ≤ τa) (hτb : 0 ≤ τb) (ha : τa ≤ max τ₁ τ₂) (hb : τb ≤ max τ₁ τ₂) :
      supportWindowPairDiam
          (fun s ↦ (a (historyClamp τa s) : Measure (EuclideanSpace ℝ (Fin d))))
          (fun s ↦ (b (historyClamp τb s) : Measure (EuclideanSpace ℝ (Fin d)))) W W =
        supportWindowPairDiam
          (fun s ↦ (a s : Measure (EuclideanSpace ℝ (Fin d))))
          (fun s ↦ (b s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τa) 0) (Icc (-τb) 0) := by
    rw [supportWindowPairDiam_def, supportWindowPairDiam_def]
    congr 1; ext r; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨s, _, t, _, x, hx, y, hy, rfl⟩
      exact ⟨_, historyClamp_mem_Icc hτa s, _, historyClamp_mem_Icc hτb t, x, hx, y, hy, rfl⟩
    · rintro ⟨s, hs, t, ht, x, hx, y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_historyClamp_eq_of_mem ha hs
      obtain ⟨v, hv, rfl⟩ := exists_historyClamp_eq_of_mem hb ht
      exact ⟨u, hu, v, hv, x, hx, y, hy, rfl⟩
  rw [caseTwoInitDiam_def, caseTwoNativeInitDiam_def,
    hpair g g hτ₂ hτ₂ (le_max_right _ _) (le_max_right _ _),
    hpair f f hτ₁ hτ₁ (le_max_left _ _) (le_max_left _ _),
    hpair f g hτ₁ hτ₂ (le_max_left _ _) (le_max_right _ _)]

end SupportDiameters

/-! ### 3. Empirical Measure Bridges -/

section EmpiricalBridges

/-- The support of `TauCeti.Probability.empiricalMeasureOfFintype x` equals `Set.range x`. -/
theorem support_empiricalMeasureOfFintype_eq_range {κ E : Type*} [Fintype κ] [Nonempty κ]
    [TopologicalSpace E] [T1Space E] [MeasurableSpace E] [OpensMeasurableSpace E] (x : κ → E) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E).support = Set.range x := by
  have hfin : (Set.range x).Finite := Set.finite_range x
  have hnull :
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) (Set.range x)ᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hfin.measurableSet.compl]
    have hzero : ∑ i : κ, (Set.range x)ᶜ.indicator (1 : E → ℝ≥0∞) (x i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [indicator_of_notMem (notMem_compl_iff.2 (mem_range_self i))]
    rw [hzero, mul_zero]
  refine subset_antisymm (Measure.support_subset_of_isClosed hfin.isClosed hnull) ?_
  rintro _ ⟨i, rfl⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVS, hVo, hiV⟩ := mem_nhds_iff.1 hU
  refine lt_of_lt_of_le ?_ (measure_mono hVS)
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hVo.measurableSet]
  have hcard : (Fintype.card κ : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hterm : (1 : ℝ≥0∞) ≤ ∑ j : κ, V.indicator (1 : E → ℝ≥0∞) (x j) := by
    calc (1 : ℝ≥0∞) = V.indicator (1 : E → ℝ≥0∞) (x i) := by rw [indicator_of_mem hiV, Pi.one_apply]
      _ ≤ ∑ j : κ, V.indicator (1 : E → ℝ≥0∞) (x j) :=
          Finset.single_le_sum (f := fun j ↦ V.indicator (1 : E → ℝ≥0∞) (x j))
            (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  exact ENNReal.mul_pos hcard (zero_lt_one.trans_le hterm).ne'

/-- An empirical measure on points inside `closedBall 0 R` vanishes on `(closedBall 0 R)ᶜ`. -/
theorem empiricalMeasureOfFintype_compl_closedBall_eq_zero {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {x : κ → E} {R : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ R) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) (closedBall (0 : E) R)ᶜ = 0 := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply isClosed_closedBall.measurableSet.compl]
  have hzero : ∑ i : κ, (closedBall (0 : E) R)ᶜ.indicator (1 : E → ℝ≥0∞) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [indicator_of_notMem (notMem_compl_iff.2 (mem_closedBall_zero_iff.2 (hx i)))]
  rw [hzero, mul_zero]

/-- Empirical coupling bound in `W_∞`: `W_∞(emp x, emp z) ≤ ⨆ i, edist (x i) (z i)`. -/
theorem wassersteinEDist_top_empiricalMeasureOfFintype_le {κ E : Type*} [Fintype κ] [Nonempty κ]
    [PseudoEMetricSpace E] [MeasurableSpace E] (hd : Measurable fun q : E × E ↦ edist q.1 q.2)
    (x z : κ → E) :
    TauCeti.wassersteinEDist ∞
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) ≤
      ⨆ i : κ, edist (x i) (z i) := by
  classical
  let _ : MeasurableSpace κ := ⊤
  have hms : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  let ρ : Measure κ := ProbabilityTheory.uniformOn (Set.univ : Set κ)
  let π : Measure (E × E) := ρ.map fun i ↦ (x i, z i)
  have hπ : TauCeti.IsCoupling π
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl⟩
  refine (TauCeti.wassersteinEDist_le hπ ∞).trans ?_
  rw [eLpNorm_map_measure hd.aestronglyMeasurable (measurable_of_countable _).aemeasurable,
    eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable, eLpNormEssSup]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun i ↦ ?_)
  exact le_iSup (fun j : κ ↦ edist (x j) (z j)) i

/-- Real-radius empirical `W_∞` coupling bound: if `∀ i, ‖x i - z i‖ ≤ r` (`0 ≤ r`), then
`W_∞(emp x, emp z) ≤ ENNReal.ofReal r`. -/
theorem wassersteinEDist_top_empiricalMeasureOfFintype_le_ofReal {κ E : Type*} [Fintype κ]
    [Nonempty κ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {x z : κ → E} {r : ℝ} (hxz : ∀ i, ‖x i - z i‖ ≤ r) :
    TauCeti.wassersteinEDist ∞
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) ≤ ENNReal.ofReal r := by
  refine (wassersteinEDist_top_empiricalMeasureOfFintype_le measurable_edist x z).trans
    (iSup_le fun i ↦ ?_)
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (hxz i)

/-- Continuity on `S` of `t ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i t)` when
each trajectory `x i` is continuous on `S`. -/
theorem continuousOn_empiricalMeasureOfFintype {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {x : κ → ℝ → E} {S : Set ℝ}
    (hx : ∀ i, ContinuousOn (x i) S) :
    ContinuousOn (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ x i t) S := by
  intro t ht
  rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hint (s : ℝ) :
      ∫ y, g y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i s) : Measure E) =
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, g (x i s) := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype g.continuous.stronglyMeasurable,
      smul_eq_mul]
  simp_rw [hint]
  exact tendsto_const_nhds.mul
    (tendsto_finsetSum Finset.univ fun i _ ↦ (g.continuous.continuousAt.tendsto).comp (hx i t ht))

/-- Uniform compact support on `Icc a b` of the empirical curve `emp (fun i ↦ x i t)` for
continuous particle trajectories `x i` on `Icc a b`. -/
theorem isUniformCompactSupport_empiricalMeasureOfFintype {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {x : κ → ℝ → E} {a b : ℝ}
    (hx : ∀ i, ContinuousOn (x i) (Icc a b)) :
    IsUniformCompactSupport (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ x i t)
      (Icc a b) :=
  ⟨finWindowRadius x (Icc a b), finWindowRadius_nonneg _ _, fun _ ht ↦
    empiricalMeasureOfFintype_compl_closedBall_eq_zero fun _ ↦ norm_le_finWindowRadius hx ht⟩

/-- `W_∞`-continuity on `S` of the empirical curve `emp (fun i ↦ x i t)` when each trajectory
`x i` is continuous on `S`. -/
theorem isWInftyContinuousOn_empiricalMeasureOfFintype {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {x : κ → ℝ → E} {S : Set ℝ} (hx : ∀ i, ContinuousOn (x i) S) :
    IsWInftyContinuousOn (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ x i t)
      S := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · exact ⟨∑ i : κ, ‖x i t‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      empiricalMeasureOfFintype_compl_closedBall_eq_zero (R := ∑ i : κ, ‖x i t‖) fun i ↦
        Finset.single_le_sum (f := fun j ↦ ‖x j t‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact Eventually.of_forall fun _ ↦ le_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hev (i : κ) : ∀ᶠ s in 𝓝[S] t, ‖x i s - x i t‖ ≤ ε.toReal := by
      have htend := (Metric.tendsto_nhds.1 (hx i t ht)) ε.toReal hε_pos
      filter_upwards [htend] with s hs
      rw [dist_eq_norm] at hs
      exact hs.le
    filter_upwards [eventually_all.2 hev] with s hs
    exact (wassersteinEDist_top_empiricalMeasureOfFintype_le_ofReal hs).trans_eq
      (ENNReal.ofReal_toReal hε_top)

/-- Identification of the Case (i) velocity field at an empirical follower measure with
`particleFollowerRHS`. -/
theorem caseOneVel_empiricalMeasureOfFintype_eq_particleFollowerRHS {d m N : ℕ} [NeZero N]
    {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous (uncurry φ))
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    caseOneVel φ ρ τ₁ τ₂ y
        (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s : Measure _))
        t (x i t) =
      particleFollowerRHS φ ρ τ₁ τ₂ y x i t := by
  have hsm : StronglyMeasurable fun z ↦ φ (x i t) z • (z - x i t) :=
    ((hφ.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [caseOneVel_def, particleFollowerRHS_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin]

/-- Identification of the Case (ii) leader velocity field at an empirical leader measure with
`particleLeaderRHS`. -/
theorem caseTwoLeaderVel_empiricalMeasureOfFintype_eq_particleLeaderRHS {d m : ℕ} [NeZero m]
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous (uncurry ψ))
    (τ₁ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin m) (t : ℝ) :
    caseTwoLeaderVel ψ τ₁
        (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ y j s : Measure _))
        t (y i t) =
      particleLeaderRHS ψ τ₁ y i t := by
  have hsm : StronglyMeasurable fun z ↦ ψ (y i t) z • (z - y i t) :=
    ((hψ.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [caseTwoLeaderVel_def, particleLeaderRHS_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin]

/-- Identification of the Case (ii) follower velocity field at empirical leader and follower
measures with `particleFollowerRHS`. -/
theorem caseTwoFollowerVel_empiricalMeasureOfFintype_eq_particleFollowerRHS {d m N : ℕ}
    [NeZero m] [NeZero N] {φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous (uncurry φ)) (hρ : Continuous (uncurry ρ)) (τ₁ τ₂ : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    caseTwoFollowerVel φ ρ τ₁ τ₂
        (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ y j s : Measure _))
        (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s : Measure _))
        t (x i t) =
      particleFollowerRHS φ ρ τ₁ τ₂ y x i t := by
  have hsm₁ : StronglyMeasurable fun z ↦ φ (x i t) z • (z - x i t) :=
    ((hφ.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  have hsm₂ : StronglyMeasurable fun z ↦ ρ (x i t) z • (z - x i t) :=
    ((hρ.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [caseTwoFollowerVel_def, particleFollowerRHS_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm₁,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm₂,
    Fintype.card_fin, Fintype.card_fin]

private lemma supportPairDiam_empirical_eq {κ₁ κ₂ E : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (u : κ₁ → E) (v : κ₂ → E) :
    supportPairDiam (TauCeti.Probability.empiricalMeasureOfFintype u : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype v : Measure E) =
      finCrossDiam u v := by
  rw [supportPairDiam_def, finCrossDiam_def, support_empiricalMeasureOfFintype_eq_range,
    support_empiricalMeasureOfFintype_eq_range]
  congr 1; ext r; simp only [mem_ofPred_eq, mem_range]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

/-- `caseOneDiam` of an empirical follower curve equals `particleDiam`. -/
theorem caseOneDiam_empiricalMeasureOfFintype_eq_particleDiam {d m N : ℕ} [NeZero N]
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    caseOneDiam y (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s) t =
      particleDiam y x t := by
  have hxx : supportPairDiam
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      finDiam (fun j ↦ x j t) := by
    rw [supportPairDiam_empirical_eq, finCrossDiam_def, finDiam_def]
  have hyx : agentSupportDiam (fun i ↦ y i t)
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      finCrossDiam (fun i ↦ y i t) (fun j ↦ x j t) := by
    rw [agentSupportDiam_def, finCrossDiam_def, support_empiricalMeasureOfFintype_eq_range]
    congr 1; ext r; simp only [mem_ofPred_eq, mem_range]; constructor
    · rintro ⟨i, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩
    · rintro ⟨i, j, rfl⟩; exact ⟨i, _, ⟨j, rfl⟩, rfl⟩
  rw [caseOneDiam_def, particleDiam_def, hxx, hyx]

/-- `caseTwoDiam` of empirical leader and follower curves equals `particleDiam`. -/
theorem caseTwoDiam_empiricalMeasureOfFintype_eq_particleDiam {d m N : ℕ} [NeZero m] [NeZero N]
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    caseTwoDiam (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ y i s)
        (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s) t =
      particleDiam y x t := by
  have hxx : supportPairDiam
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      finDiam (fun j ↦ x j t) := by
    rw [supportPairDiam_empirical_eq, finCrossDiam_def, finDiam_def]
  have hyy : supportPairDiam
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ y i t) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ y i t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      finDiam (fun i ↦ y i t) := by
    rw [supportPairDiam_empirical_eq, finCrossDiam_def, finDiam_def]
  have hxy : supportPairDiam
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j t) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ y i t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      finCrossDiam (fun i ↦ y i t) (fun j ↦ x j t) := by
    rw [supportPairDiam_comm, supportPairDiam_empirical_eq]
  rw [caseTwoDiam_def, particleDiam_def, hxx, hyy, hxy]

private lemma supportWindowPairDiam_empirical_eq {κ₁ κ₂ E : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (u : κ₁ → ℝ → E) (v : κ₂ → ℝ → E) (S T : Set ℝ) :
    supportWindowPairDiam
        (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ u i s : Measure E))
        (fun t ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ v j t : Measure E))
        S T =
      pairWindowDist u v S T := by
  rw [supportWindowPairDiam_def, pairWindowDist_def]
  congr 1; ext r; simp only [mem_ofPred_eq]
  simp_rw [support_empiricalMeasureOfFintype_eq_range, mem_range]
  constructor
  · rintro ⟨s, hs, t, ht, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, s, hs, t, ht, rfl⟩
  · rintro ⟨i, j, s, hs, t, ht, rfl⟩; exact ⟨s, hs, t, ht, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

/-- `caseOneInitDiam` of an empirical follower history equals `particleWindowDiam τ y x 0`. -/
theorem caseOneInitDiam_empiricalMeasureOfFintype_eq_particleWindowDiam {d m N : ℕ} [NeZero N]
    (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    caseOneInitDiam τ y (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s) =
      particleWindowDiam τ y x 0 := by
  let W : Set ℝ := Icc (-τ) 0
  have hxx : supportWindowPairDiam
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d))))
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d)))) W W =
      pairWindowDist x x W W :=
    supportWindowPairDiam_empirical_eq x x W W
  have hyx : agentWindowSupportDiam y
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d)))) W W =
      pairWindowDist y x W W := by
    rw [agentWindowSupportDiam_def, pairWindowDist_def]
    congr 1; ext r; simp only [mem_ofPred_eq]
    simp_rw [support_empiricalMeasureOfFintype_eq_range, mem_range]
    constructor
    · rintro ⟨i, s, hs, t, ht, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, s, hs, t, ht, rfl⟩
    · rintro ⟨i, j, s, hs, t, ht, rfl⟩; exact ⟨i, s, hs, t, ht, _, ⟨j, rfl⟩, rfl⟩
  rw [caseOneInitDiam_def, particleWindowDiam_def]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  rw [hxx, hyx]

/-- `caseTwoInitDiam` of empirical leader and follower histories equals
`particleWindowDiam τ y x 0`. -/
theorem caseTwoInitDiam_empiricalMeasureOfFintype_eq_particleWindowDiam {d m N : ℕ}
    [NeZero m] [NeZero N] (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    caseTwoInitDiam τ
        (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ y i s)
        (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s) =
      particleWindowDiam τ y x 0 := by
  let W : Set ℝ := Icc (-τ) 0
  have hxx : supportWindowPairDiam
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d))))
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d)))) W W =
      pairWindowDist x x W W :=
    supportWindowPairDiam_empirical_eq x x W W
  have hyy : supportWindowPairDiam
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ y i s :
        Measure (EuclideanSpace ℝ (Fin d))))
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ y i s :
        Measure (EuclideanSpace ℝ (Fin d)))) W W =
      pairWindowDist y y W W :=
    supportWindowPairDiam_empirical_eq y y W W
  have hyx : supportWindowPairDiam
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ y i s :
        Measure (EuclideanSpace ℝ (Fin d))))
      (fun s ↦ (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ x j s :
        Measure (EuclideanSpace ℝ (Fin d)))) W W =
      pairWindowDist y x W W :=
    supportWindowPairDiam_empirical_eq y x W W
  rw [caseTwoInitDiam_def, particleWindowDiam_def]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  rw [hxx, hyy, hyx]

end EmpiricalBridges

end Papers.arxiv_2508_08157
