module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Khatti, Daniel P. Robinson, Frank E.
   Curtis, "Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure
   Surrogates", arXiv:2505.15788 (v3), https://arxiv.org/abs/2505.15788, DOI:
   https://doi.org/10.5281/zenodo.19688444. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probabilistic Fairness Criteria and Unbiased Stratified Surrogate Estimators

This module formalizes the population probabilistic fairness criteria (demographic parity, disparate
impact, and equal impact) and the unbiasedness of stratified fixed-count mini-batch surrogate
estimators and their gradients from Sections 2.2, 3.2, and Appendix B of Khatti, Robinson, and
Curtis (`arXiv:2505.15788v3`).

## Main declarations
* `Papers.arxiv_2505_15788.SatisfiesProbDemographicParity`: equality of positive-prediction
  conditional probabilities across sensitive groups.
* `Papers.arxiv_2505_15788.SatisfiesProbDisparateImpact`: two-sided threshold ratio inequalities
  for positive-prediction conditional probabilities.
* `Papers.arxiv_2505_15788.SatisfiesProbEqualImpact`: two-sided threshold ratio inequalities
  conditioned on `Y = true` across sensitive groups.
* `Papers.arxiv_2505_15788.satisfiesProbDisparateImpact_one_iff`: equivalence between disparate
  impact at threshold `1` and demographic parity.
* `Papers.arxiv_2505_15788.iidMeasure`: `N`-fold i.i.d. product measure on `Fin N → Ω`.
* `Papers.arxiv_2505_15788.fixedCountEvent`: mini-batch event with `N₀` samples having
  `S (ω i) = false` and `N - N₀` samples having `S (ω i) = true`.
* `Papers.arxiv_2505_15788.popSurrogateDP`: population demographic-parity surrogate difference.
* `Papers.arxiv_2505_15788.sampleSurrogateDP`: stratified sample demographic-parity surrogate.
* `Papers.arxiv_2505_15788.sampleSurrogateDPGrad`: stratified sample surrogate gradient.
* `Papers.arxiv_2505_15788.integral_cond_sampleSurrogateDP`: unbiasedness of `sampleSurrogateDP`
  conditioned on `fixedCountEvent`.
* `Papers.arxiv_2505_15788.hasFDerivAt_integral_cond_sampleSurrogateDP`,
  `Papers.arxiv_2505_15788.fderiv_integral_cond_sampleSurrogateDP`, and
  `Papers.arxiv_2505_15788.integral_cond_sampleSurrogateDPGrad`: unbiasedness of stochastic
  mini-batch surrogate gradients.

## Source correspondence
* `main.tex` Section 2.2 (Demographic Parity, Disparate Impact, and Equal Impact):
  `SatisfiesProbDemographicParity`, `SatisfiesProbDisparateImpact`,
  `satisfiesProbDisparateImpact_one_iff`, `SatisfiesProbEqualImpact`.
* `supplementary.tex` Appendix B (Formal Theorem 3):
  `iidMeasure`, `fixedCountEvent`, `popSurrogateDP`, `sampleSurrogateDP`,
  `integral_cond_sampleSurrogateDP`.
* `main.tex` Section 3.2 (Theorem 3.1, Informal):
  `hasFDerivAt_popSurrogateDP`, `hasFDerivAt_integral_cond_sampleSurrogateDP`,
  `fderiv_integral_cond_sampleSurrogateDP`, `sampleSurrogateDPGrad`,
  `integral_cond_sampleSurrogateDPGrad`.
-/

public section

namespace Papers.arxiv_2505_15788

open scoped ProbabilityTheory ENNReal

/-! ### Population Probabilistic Fairness Criteria -/

/-- Population demographic parity criterion: the conditional probability of a positive prediction
`YHat = true` given `S = true` equals that given `S = false`. -/
@[expose] def SatisfiesProbDemographicParity {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) : Prop :=
  ℙ[{ω | YHat ω = true} | {ω | S ω = true}] = ℙ[{ω | YHat ω = true} | {ω | S ω = false}]

/-- Unfolding characterization of `SatisfiesProbDemographicParity`. -/
theorem satisfiesProbDemographicParity_iff {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) :
    SatisfiesProbDemographicParity ℙ S YHat ↔
      ℙ[{ω | YHat ω = true} | {ω | S ω = true}] =
        ℙ[{ω | YHat ω = true} | {ω | S ω = false}] :=
  Iff.rfl

/-- Population disparate impact criterion with threshold `δ`: each group's positive-prediction
conditional probability is at least `δ` times the other group's. -/
@[expose] def SatisfiesProbDisparateImpact {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) (δ : ℝ≥0∞) : Prop :=
  δ * ℙ[{ω | YHat ω = true} | {ω | S ω = true}] ≤
      ℙ[{ω | YHat ω = true} | {ω | S ω = false}] ∧
    δ * ℙ[{ω | YHat ω = true} | {ω | S ω = false}] ≤
      ℙ[{ω | YHat ω = true} | {ω | S ω = true}]

/-- Unfolding characterization of `SatisfiesProbDisparateImpact`. -/
theorem satisfiesProbDisparateImpact_iff {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) (δ : ℝ≥0∞) :
    SatisfiesProbDisparateImpact ℙ S YHat δ ↔
      δ * ℙ[{ω | YHat ω = true} | {ω | S ω = true}] ≤
          ℙ[{ω | YHat ω = true} | {ω | S ω = false}] ∧
        δ * ℙ[{ω | YHat ω = true} | {ω | S ω = false}] ≤
          ℙ[{ω | YHat ω = true} | {ω | S ω = true}] :=
  Iff.rfl

/-- Disparate impact with threshold `1` is equivalent to demographic parity. -/
theorem satisfiesProbDisparateImpact_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) :
    SatisfiesProbDisparateImpact ℙ S YHat 1 ↔ SatisfiesProbDemographicParity ℙ S YHat := by
  simp only [SatisfiesProbDisparateImpact, SatisfiesProbDemographicParity, one_mul]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

/-- Disparate impact is trivially satisfied at threshold `0`. -/
theorem satisfiesProbDisparateImpact_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S YHat : Ω → Bool) :
    SatisfiesProbDisparateImpact ℙ S YHat 0 := by
  simp [SatisfiesProbDisparateImpact]

/-- Tighter disparate impact thresholds imply looser ones. -/
theorem SatisfiesProbDisparateImpact.mono {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {S YHat : Ω → Bool} {δ₁ δ₂ : ℝ≥0∞}
    (hle : δ₁ ≤ δ₂) (h : SatisfiesProbDisparateImpact ℙ S YHat δ₂) :
    SatisfiesProbDisparateImpact ℙ S YHat δ₁ :=
  ⟨(mul_le_mul_of_nonneg_right hle zero_le).trans h.1,
    (mul_le_mul_of_nonneg_right hle zero_le).trans h.2⟩

/-- Population equal impact criterion with threshold `δ` (`main.tex` §2.2): conditioned on the
positive true label `Y = true`, each sensitive group's positive-prediction conditional probability
is at least `δ` times the other group's. -/
@[expose] def SatisfiesProbEqualImpact {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S Y YHat : Ω → Bool) (δ : ℝ≥0∞) : Prop :=
  δ * ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = true}] ≤
      ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = false}] ∧
    δ * ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = false}] ≤
      ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = true}]

/-- Unfolding characterization of `SatisfiesProbEqualImpact`. -/
theorem satisfiesProbEqualImpact_iff {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S Y YHat : Ω → Bool) (δ : ℝ≥0∞) :
    SatisfiesProbEqualImpact ℙ S Y YHat δ ↔
      δ * ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = true}] ≤
          ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = false}] ∧
        δ * ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = false}] ≤
          ℙ[{ω | YHat ω = true} | {ω | Y ω = true ∧ S ω = true}] :=
  Iff.rfl

/-- Equal impact is trivially satisfied at threshold `0`. -/
theorem satisfiesProbEqualImpact_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (S Y YHat : Ω → Bool) :
    SatisfiesProbEqualImpact ℙ S Y YHat 0 := by
  simp [SatisfiesProbEqualImpact]

/-- Tighter equal impact thresholds imply looser ones. -/
theorem SatisfiesProbEqualImpact.mono {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {S Y YHat : Ω → Bool} {δ₁ δ₂ : ℝ≥0∞}
    (hle : δ₁ ≤ δ₂) (h : SatisfiesProbEqualImpact ℙ S Y YHat δ₂) :
    SatisfiesProbEqualImpact ℙ S Y YHat δ₁ :=
  ⟨(mul_le_mul_of_nonneg_right hle zero_le).trans h.1,
    (mul_le_mul_of_nonneg_right hle zero_le).trans h.2⟩

/-! ### Stratified Fixed-Count Sampling and Unbiased Surrogate Estimator -/

/-- Product measure on `N` independent copies `(Fin N → Ω)` of `(Ω, ℙ)`. -/
@[expose] noncomputable def iidMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (N : ℕ) : MeasureTheory.Measure (Fin N → Ω) :=
  MeasureTheory.Measure.pi (fun _ : Fin N => ℙ)

/-- Definitional equality for `iidMeasure`. -/
theorem iidMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (N : ℕ) :
    iidMeasure ℙ N = MeasureTheory.Measure.pi (fun _ : Fin N => ℙ) := rfl

noncomputable instance {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] (N : ℕ) :
    MeasureTheory.IsProbabilityMeasure (iidMeasure ℙ N) :=
  MeasureTheory.Measure.pi.instIsProbabilityMeasure _

/-- Event that an `N`-sample tuple has exactly `N₀` coordinates with `S (ω i) = false`. -/
@[expose] def fixedCountEvent {Ω : Type*} (S : Ω → Bool) (N N₀ : ℕ) : Set (Fin N → Ω) :=
  {ω : Fin N → Ω | (Finset.univ.filter (fun i => S (ω i) = false)).card = N₀}

/-- Definitional equality for `fixedCountEvent`. -/
theorem fixedCountEvent_def {Ω : Type*} (S : Ω → Bool) (N N₀ : ℕ) :
    fixedCountEvent S N N₀ =
      {ω : Fin N → Ω | (Finset.univ.filter (fun i => S (ω i) = false)).card = N₀} := rfl

/-- Population demographic-parity surrogate difference
`𝔼[ϕ(t(X, false, w)) | S = false] - 𝔼[ϕ(t(X, true, w)) | S = true]`. -/
@[expose] noncomputable def popSurrogateDP {Ω α W : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (X : Ω → α) (S : Ω → Bool)
    (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ) (w : W) : ℝ :=
  (∫ ω, ϕ (t (X ω) false w) ∂ℙ[|{ω | S ω = false}]) -
    (∫ ω, ϕ (t (X ω) true w) ∂ℙ[|{ω | S ω = true}])

/-- Definitional equality for `popSurrogateDP`. -/
theorem popSurrogateDP_def {Ω α W : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (X : Ω → α) (S : Ω → Bool)
    (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ) (w : W) :
    popSurrogateDP ℙ X S ϕ t w =
      (∫ ω, ϕ (t (X ω) false w) ∂ℙ[|{ω | S ω = false}]) -
        (∫ ω, ϕ (t (X ω) true w) ∂ℙ[|{ω | S ω = true}]) := rfl

/-- Sample demographic-parity surrogate estimator computed from `N₀` samples with `S = false`
and `N₁` samples with `S = true`. -/
@[expose] noncomputable def sampleSurrogateDP {Ω α W : Type*}
    (X : Ω → α) (S : Ω → Bool) (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ)
    (N N₀ N₁ : ℕ) (w : W) (ω : Fin N → Ω) : ℝ :=
  ((∑ i ∈ Finset.univ.filter (fun i => S (ω i) = false), ϕ (t (X (ω i)) false w)) / (N₀ : ℝ)) -
    ((∑ i ∈ Finset.univ.filter (fun i => S (ω i) = true), ϕ (t (X (ω i)) true w)) / (N₁ : ℝ))

/-- Definitional equality for `sampleSurrogateDP`. -/
theorem sampleSurrogateDP_def {Ω α W : Type*}
    (X : Ω → α) (S : Ω → Bool) (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ)
    (N N₀ N₁ : ℕ) (w : W) (ω : Fin N → Ω) :
    sampleSurrogateDP X S ϕ t N N₀ N₁ w ω =
      ((∑ i ∈ Finset.univ.filter (fun i => S (ω i) = false),
          ϕ (t (X (ω i)) false w)) / (N₀ : ℝ)) -
        ((∑ i ∈ Finset.univ.filter (fun i => S (ω i) = true),
          ϕ (t (X (ω i)) true w)) / (N₁ : ℝ)) := rfl

private def sliceSet {Ω : Type*} (S : Ω → Bool) {N : ℕ} (I : Finset (Fin N))
    (i : Fin N) : Set Ω :=
  if i ∈ I then {ω | S ω = false} else {ω | S ω = true}

private def sliceEvent {Ω : Type*} (S : Ω → Bool) {N : ℕ} (I : Finset (Fin N)) :
    Set (Fin N → Ω) :=
  Set.univ.pi (sliceSet S I)

private lemma mem_sliceEvent_iff {Ω : Type*} {S : Ω → Bool} {N : ℕ}
    {I : Finset (Fin N)} {ω : Fin N → Ω} :
    ω ∈ sliceEvent S I ↔ ∀ i, S (ω i) = if i ∈ I then false else true := by
  simp only [sliceEvent, sliceSet, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · specialize h i
    by_cases hi : i ∈ I <;> simp_all
  · specialize h i
    by_cases hi : i ∈ I <;> simp_all

private lemma measurableSet_sliceEvent {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Bool} (hS : Measurable S) {N : ℕ} (I : Finset (Fin N)) :
    MeasurableSet (sliceEvent S I) := by
  refine MeasurableSet.univ_pi fun i => ?_
  dsimp [sliceSet]
  split_ifs <;> exact hS (measurableSet_singleton _)

private lemma filter_false_eq_of_mem_sliceEvent {Ω : Type*} {S : Ω → Bool} {N : ℕ}
    {I : Finset (Fin N)} {ω : Fin N → Ω} (hω : ω ∈ sliceEvent S I) :
    Finset.univ.filter (fun i => S (ω i) = false) = I := by
  ext i
  rw [mem_sliceEvent_iff] at hω
  specialize hω i
  by_cases hi : i ∈ I <;> simp [hi, hω]

private lemma filter_true_eq_of_mem_sliceEvent {Ω : Type*} {S : Ω → Bool} {N : ℕ}
    {I : Finset (Fin N)} {ω : Fin N → Ω} (hω : ω ∈ sliceEvent S I) :
    Finset.univ.filter (fun i => S (ω i) = true) = Finset.univ \ I := by
  ext i
  rw [mem_sliceEvent_iff] at hω
  specialize hω i
  by_cases hi : i ∈ I <;> simp [hi, hω]

private lemma sliceEvent_disjoint {Ω : Type*} (S : Ω → Bool) {N : ℕ}
    {I J : Finset (Fin N)} (hIJ : I ≠ J) :
    Disjoint (sliceEvent S I) (sliceEvent S J) :=
  Set.disjoint_left.mpr fun _ hI hJ =>
    hIJ ((filter_false_eq_of_mem_sliceEvent hI).symm.trans (filter_false_eq_of_mem_sliceEvent hJ))

private lemma fixedCountEvent_eq_biUnion {Ω : Type*} (S : Ω → Bool) (N N₀ : ℕ) :
    fixedCountEvent S N N₀ = ⋃ I ∈ Finset.univ.powersetCard N₀, sliceEvent S I := by
  ext ω
  simp only [fixedCountEvent_def, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · intro hcard
    refine ⟨Finset.univ.filter (fun i => S (ω i) = false), hcard, ?_⟩
    rw [mem_sliceEvent_iff]
    intro i
    cases h : S (ω i) <;> simp [h]
  · rintro ⟨I, rfl, hω⟩
    exact congrArg Finset.card (filter_false_eq_of_mem_sliceEvent hω)

private lemma iidMeasure_sliceEvent {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (S : Ω → Bool) {N : ℕ} (I : Finset (Fin N)) :
    iidMeasure ℙ N (sliceEvent S I) =
      ℙ {ω | S ω = false} ^ I.card * ℙ {ω | S ω = true} ^ (N - I.card) := by
  rw [iidMeasure_def, sliceEvent, MeasureTheory.Measure.pi_pi,
    ← Finset.prod_sdiff (Finset.subset_univ I)]
  have hI : ∏ i ∈ I, ℙ (sliceSet S I i) = ℙ {ω | S ω = false} ^ I.card := by
    have : ∀ i ∈ I, ℙ (sliceSet S I i) = ℙ {ω | S ω = false} := fun i hi => by
      simp [sliceSet, hi]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  have hIc : ∏ i ∈ Finset.univ \ I, ℙ (sliceSet S I i) =
      ℙ {ω | S ω = true} ^ (N - I.card) := by
    have : ∀ i ∈ Finset.univ \ I, ℙ (sliceSet S I i) = ℙ {ω | S ω = true} := fun i hi => by
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      simp [sliceSet, hni]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  rw [hI, hIc, mul_comm]

private lemma iidMeasure_fixedCountEvent {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hS : Measurable S) (N N₀ : ℕ) :
    iidMeasure ℙ N (fixedCountEvent S N N₀) =
      (Nat.choose N N₀ : ℝ≥0∞) *
        (ℙ {ω | S ω = false} ^ N₀ * ℙ {ω | S ω = true} ^ (N - N₀)) := by
  rw [fixedCountEvent_eq_biUnion,
    MeasureTheory.measure_biUnion_finset (fun _ _ _ _ hIJ => sliceEvent_disjoint S hIJ)
      (fun I _ => measurableSet_sliceEvent hS I)]
  have hterm : ∀ I ∈ Finset.univ.powersetCard N₀,
      iidMeasure ℙ N (sliceEvent S I) =
        ℙ {ω | S ω = false} ^ N₀ * ℙ {ω | S ω = true} ^ (N - N₀) := by
    intro I hI
    rw [iidMeasure_sliceEvent, (Finset.mem_powersetCard.mp hI).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma iidMeasure_fixedCountEvent_pos {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N N₀ : ℕ} (hN1 : N₀ < N) :
    0 < iidMeasure ℙ N (fixedCountEvent S N N₀) := by
  rw [iidMeasure_fixedCountEvent ℙ hS N N₀]
  refine ENNReal.mul_pos ?_
    (ENNReal.mul_pos (ENNReal.pow_pos hp0 _).ne' (ENNReal.pow_pos hp1 _).ne').ne'
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos hN1.le).ne'

private lemma integrable_restrict_of_cond {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {A : Set Ω} (hA : 0 < ℙ A) {g : Ω → F}
    (hg : MeasureTheory.Integrable g ℙ[|A]) :
    MeasureTheory.Integrable g (ℙ.restrict A) := by
  have heq : ℙ A • ℙ[|A] = ℙ.restrict A := by
    rw [ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel hA.ne' (MeasureTheory.measure_ne_top ℙ A), one_smul]
  rw [← heq]
  exact hg.smul_measure (MeasureTheory.measure_ne_top ℙ A)

private lemma sliceSet_pos {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {S : Ω → Bool}
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N : ℕ} (I : Finset (Fin N)) (j : Fin N) :
    0 < ℙ (sliceSet S I j) := by
  dsimp [sliceSet]
  split_ifs
  · exact hp0
  · exact hp1

private lemma setIntegral_sliceEvent_eval {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N : ℕ} (I : Finset (Fin N)) (j : Fin N) {g : Ω → ℝ}
    (hg : MeasureTheory.Integrable g ℙ[|sliceSet S I j]) :
    ∫ ω in sliceEvent S I, g (ω j) ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (sliceEvent S I)).toReal * ∫ ω, g ω ∂ℙ[|sliceSet S I j] := by
  let ν : Fin N → MeasureTheory.Measure Ω := fun i => ℙ.restrict (sliceSet S I i)
  have hrest : (iidMeasure ℙ N).restrict (sliceEvent S I) = MeasureTheory.Measure.pi ν := by
    rw [iidMeasure_def, sliceEvent, MeasureTheory.Measure.restrict_pi_pi]
  have hmap : (MeasureTheory.Measure.pi ν).map (Function.eval j) =
      (∏ i ∈ Finset.univ.erase j, ν i Set.univ) • ν j := by
    simpa using MeasureTheory.Measure.pi_map_eval ν j
  have hpj_pos : 0 < ℙ (sliceSet S I j) := sliceSet_pos ℙ hp0 hp1 I j
  have hg_rest : MeasureTheory.Integrable g (ν j) :=
    integrable_restrict_of_cond ℙ hpj_pos hg
  have hint_eval :
      MeasureTheory.Integrable g ((MeasureTheory.Measure.pi ν).map (Function.eval j)) := by
    rw [hmap]
    refine hg_rest.smul_measure (ENNReal.prod_ne_top fun i _ => ?_)
    exact MeasureTheory.measure_ne_top (ν i) _
  have h1 : ∫ ω in sliceEvent S I, g (ω j) ∂(iidMeasure ℙ N) =
      (∏ i ∈ Finset.univ.erase j, ℙ (sliceSet S I i)).toReal *
        ∫ x, g x ∂ℙ.restrict (sliceSet S I j) := by
    rw [hrest, ← MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable
      hint_eval.aestronglyMeasurable, hmap, MeasureTheory.integral_smul_measure]
    have hnu : ∀ i, ν i Set.univ = ℙ (sliceSet S I i) := fun i =>
      MeasureTheory.Measure.restrict_apply_univ _
    simp_rw [hnu]
    rfl
  have h2 : ∫ ω, g ω ∂ℙ[|sliceSet S I j] =
      (ℙ (sliceSet S I j))⁻¹.toReal * ∫ x, g x ∂ℙ.restrict (sliceSet S I j) := by
    rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure]
    rfl
  have hpj_ne_top : ℙ (sliceSet S I j) ≠ ∞ := MeasureTheory.measure_ne_top ℙ _
  have hprod : (∏ i ∈ Finset.univ.erase j, ℙ (sliceSet S I i)) =
      iidMeasure ℙ N (sliceEvent S I) * (ℙ (sliceSet S I j))⁻¹ := by
    rw [iidMeasure_def, sliceEvent, MeasureTheory.Measure.pi_pi,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc,
      ENNReal.mul_inv_cancel hpj_pos.ne' hpj_ne_top, mul_one]
  rw [h1, h2, hprod, ENNReal.toReal_mul, mul_assoc]

private lemma integrableOn_sliceEvent_eval {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N : ℕ} (I : Finset (Fin N)) (j : Fin N)
    {g : Ω → ℝ} (hg : MeasureTheory.Integrable g ℙ[|sliceSet S I j]) :
    MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g (ω j)) (sliceEvent S I)
      (iidMeasure ℙ N) := by
  rw [MeasureTheory.IntegrableOn, iidMeasure_def, sliceEvent,
    MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integrable_comp_eval
    (integrable_restrict_of_cond ℙ (sliceSet_pos ℙ hp0 hp1 I j) hg)

private lemma setIntegral_sliceEvent_sampleSurrogateDP {Ω α W : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : Ω → α) {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ) (w : W)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    {I : Finset (Fin N)} (hI : I.card = N₀)
    (hint0 : MeasureTheory.Integrable (fun ω => ϕ (t (X ω) false w)) ℙ[|{ω | S ω = false}])
    (hint1 : MeasureTheory.Integrable (fun ω => ϕ (t (X ω) true w)) ℙ[|{ω | S ω = true}]) :
    ∫ ω in sliceEvent S I, sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (sliceEvent S I)).toReal * popSurrogateDP ℙ X S ϕ t w := by
  let g₀ : Ω → ℝ := fun ω => ϕ (t (X ω) false w)
  let g₁ : Ω → ℝ := fun ω => ϕ (t (X ω) true w)
  have heq : Set.EqOn (sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w)
      (fun ω => ((∑ j ∈ I, g₀ (ω j)) / (N₀ : ℝ)) -
        ((∑ j ∈ Finset.univ \ I, g₁ (ω j)) / ((N - N₀ : ℕ) : ℝ)))
      (sliceEvent S I) := by
    intro ω hω
    simp only [sampleSurrogateDP_def, filter_false_eq_of_mem_sliceEvent hω,
      filter_true_eq_of_mem_sliceEvent hω, g₀, g₁]
  have hint_j0 : ∀ j ∈ I,
      MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g₀ (ω j)) (sliceEvent S I)
        (iidMeasure ℙ N) := by
    intro j hj
    refine integrableOn_sliceEvent_eval ℙ hp0 hp1 I j ?_
    simpa [sliceSet, hj] using hint0
  have hint_j1 : ∀ j ∈ Finset.univ \ I,
      MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g₁ (ω j)) (sliceEvent S I)
        (iidMeasure ℙ N) := by
    intro j hj
    have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
    refine integrableOn_sliceEvent_eval ℙ hp0 hp1 I j ?_
    simpa [sliceSet, hnj] using hint1
  have hint_sum0 : MeasureTheory.IntegrableOn
      (fun ω : Fin N → Ω => (∑ j ∈ I, g₀ (ω j)) / (N₀ : ℝ)) (sliceEvent S I) (iidMeasure ℙ N) :=
    (MeasureTheory.integrable_finsetSum I hint_j0).div_const _
  have hint_sum1 : MeasureTheory.IntegrableOn
      (fun ω : Fin N → Ω => (∑ j ∈ Finset.univ \ I, g₁ (ω j)) / ((N - N₀ : ℕ) : ℝ))
      (sliceEvent S I) (iidMeasure ℙ N) :=
    (MeasureTheory.integrable_finsetSum (Finset.univ \ I) hint_j1).div_const _
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_sliceEvent hS I) heq,
    MeasureTheory.integral_sub hint_sum0 hint_sum1,
    MeasureTheory.integral_div, MeasureTheory.integral_div,
    MeasureTheory.integral_finsetSum I hint_j0,
    MeasureTheory.integral_finsetSum (Finset.univ \ I) hint_j1]
  have hsum0 : ∑ j ∈ I, ∫ ω in sliceEvent S I, g₀ (ω j) ∂(iidMeasure ℙ N) =
      (N₀ : ℝ) * ((iidMeasure ℙ N (sliceEvent S I)).toReal *
        ∫ ω, g₀ ω ∂ℙ[|{ω | S ω = false}]) := by
    have hterm : ∀ j ∈ I, ∫ ω in sliceEvent S I, g₀ (ω j) ∂(iidMeasure ℙ N) =
        (iidMeasure ℙ N (sliceEvent S I)).toReal * ∫ ω, g₀ ω ∂ℙ[|{ω | S ω = false}] := by
      intro j hj
      have hg₀_j : MeasureTheory.Integrable g₀ ℙ[|sliceSet S I j] := by
        simpa [sliceSet, hj] using hint0
      rw [setIntegral_sliceEvent_eval ℙ hp0 hp1 I j hg₀_j]
      simp only [sliceSet, hj, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hI, nsmul_eq_mul]
  have hsum1 : ∑ j ∈ Finset.univ \ I, ∫ ω in sliceEvent S I, g₁ (ω j) ∂(iidMeasure ℙ N) =
      ((N - N₀ : ℕ) : ℝ) * ((iidMeasure ℙ N (sliceEvent S I)).toReal *
        ∫ ω, g₁ ω ∂ℙ[|{ω | S ω = true}]) := by
    have hterm : ∀ j ∈ Finset.univ \ I, ∫ ω in sliceEvent S I, g₁ (ω j) ∂(iidMeasure ℙ N) =
        (iidMeasure ℙ N (sliceEvent S I)).toReal * ∫ ω, g₁ ω ∂ℙ[|{ω | S ω = true}] := by
      intro j hj
      have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hg₁_j : MeasureTheory.Integrable g₁ ℙ[|sliceSet S I j] := by
        simpa [sliceSet, hnj] using hint1
      rw [setIntegral_sliceEvent_eval ℙ hp0 hp1 I j hg₁_j]
      simp only [sliceSet, hnj, ↓reduceIte]
    have hcard : (Finset.univ \ I).card = N - N₀ := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  have hN0_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : ((N - N₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum0, hsum1, mul_div_cancel_left₀ _ hN0_ne, mul_div_cancel_left₀ _ hN1_ne,
    popSurrogateDP_def, ← mul_sub]

/-- Unbiasedness of the stratified sample demographic-parity surrogate estimator conditioned on
having `N₀` samples in group `S = false` and `N - N₀` samples in group `S = true`. -/
theorem integral_cond_sampleSurrogateDP {Ω α W : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : Ω → α) {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (ϕ : ℝ → ℝ) (t : α → Bool → W → ℝ) (w : W)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    (hint0 : MeasureTheory.Integrable (fun ω => ϕ (t (X ω) false w)) ℙ[|{ω | S ω = false}])
    (hint1 : MeasureTheory.Integrable (fun ω => ϕ (t (X ω) true w)) ℙ[|{ω | S ω = true}]) :
    ∫ ω, sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω
        ∂(iidMeasure ℙ N)[|fixedCountEvent S N N₀] =
      popSurrogateDP ℙ X S ϕ t w := by
  have hint_slice : ∀ I ∈ Finset.univ.powersetCard N₀,
      MeasureTheory.IntegrableOn (sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w)
        (sliceEvent S I) (iidMeasure ℙ N) := by
    intro I _
    let g₀ : Ω → ℝ := fun ω => ϕ (t (X ω) false w)
    let g₁ : Ω → ℝ := fun ω => ϕ (t (X ω) true w)
    have heq : Set.EqOn (fun ω => ((∑ j ∈ I, g₀ (ω j)) / (N₀ : ℝ)) -
        ((∑ j ∈ Finset.univ \ I, g₁ (ω j)) / ((N - N₀ : ℕ) : ℝ)))
        (sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w) (sliceEvent S I) := by
      intro ω hω
      simp only [sampleSurrogateDP_def, filter_false_eq_of_mem_sliceEvent hω,
        filter_true_eq_of_mem_sliceEvent hω, g₀, g₁]
    refine MeasureTheory.IntegrableOn.congr_fun ?_ heq (measurableSet_sliceEvent hS I)
    refine MeasureTheory.Integrable.sub ?_ ?_
    · refine (MeasureTheory.integrable_finsetSum I fun j hj => ?_).div_const _
      refine integrableOn_sliceEvent_eval ℙ hp0 hp1 I j ?_
      simpa [sliceSet, hj] using hint0
    · refine (MeasureTheory.integrable_finsetSum (Finset.univ \ I) fun j hj => ?_).div_const _
      have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
      refine integrableOn_sliceEvent_eval ℙ hp0 hp1 I j ?_
      simpa [sliceSet, hnj] using hint1
  have hset : ∫ ω in fixedCountEvent S N N₀,
      sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (fixedCountEvent S N N₀)).toReal * popSurrogateDP ℙ X S ϕ t w := by
    rw [fixedCountEvent_eq_biUnion,
      MeasureTheory.integral_biUnion_finset (Finset.univ.powersetCard N₀)
        (fun I _ => measurableSet_sliceEvent hS I)
        (fun _ _ _ _ hIJ => sliceEvent_disjoint S hIJ) hint_slice]
    have hterm : ∀ I ∈ Finset.univ.powersetCard N₀,
        ∫ ω in sliceEvent S I, sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω ∂(iidMeasure ℙ N) =
          (iidMeasure ℙ N (sliceEvent S I)).toReal * popSurrogateDP ℙ X S ϕ t w := by
      intro I hI
      exact setIntegral_sliceEvent_sampleSurrogateDP ℙ X hS hp0 hp1 ϕ t w hN0 hN1
        (Finset.mem_powersetCard.mp hI).2 hint0 hint1
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← ENNReal.toReal_sum (fun I _ => MeasureTheory.measure_ne_top _ _),
      ← MeasureTheory.measure_biUnion_finset (fun _ _ _ _ hIJ => sliceEvent_disjoint S hIJ)
        (fun I _ => measurableSet_sliceEvent hS I),
      ← fixedCountEvent_eq_biUnion]
  have hpos := iidMeasure_fixedCountEvent_pos ℙ hS hp0 hp1 hN1
  have hne_top : iidMeasure ℙ N (fixedCountEvent S N N₀) ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  have htoReal_ne : (iidMeasure ℙ N (fixedCountEvent S N N₀)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hne_top).ne'
  rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure, smul_eq_mul, hset,
    ENNReal.toReal_inv, ← mul_assoc, inv_mul_cancel₀ htoReal_ne, one_mul]

/-! ### Unbiasedness of Stochastic Surrogate Gradients -/

private lemma hasFDerivAt_group_cond_integral {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) (X : Ω → α) (S : Ω → Bool) (b : Bool)
    (ϕ : ℝ → ℝ) (t : α → Bool → E → ℝ) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    {s : Set E} {w₀ : E} (hs : s ∈ nhds w₀)
    (hint : ∀ w ∈ s, MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}])
    (hg'_meas : MeasureTheory.AEStronglyMeasurable (fun ω => g' ω b w₀) ℙ[|{ω | S ω = b}])
    {B : Ω → ℝ}
    (h_bound : ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s, ‖g' ω b w‖ ≤ B ω)
    (hB : MeasureTheory.Integrable B ℙ[|{ω | S ω = b}])
    (h_diff : ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s,
      HasFDerivAt (fun w' => ϕ (t (X ω) b w')) (g' ω b w) w) :
    HasFDerivAt (fun w => ∫ ω, ϕ (t (X ω) b w) ∂ℙ[|{ω | S ω = b}])
      (∫ ω, g' ω b w₀ ∂ℙ[|{ω | S ω = b}]) w₀ := by
  have hF_meas : ∀ᶠ w in nhds w₀,
      MeasureTheory.AEStronglyMeasurable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}] :=
    Filter.eventually_of_mem hs fun w hw => (hint w hw).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w₀)) ℙ[|{ω | S ω = b}] :=
    hint w₀ (mem_of_mem_nhds hs)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hg'_meas
    h_bound hB h_diff

/-- Differentiation under the conditional expectation sign for `popSurrogateDP`: under dominated
differentiability on a neighborhood of `w₀`, the Fréchet derivative of `popSurrogateDP` equals
the difference of the group-conditional expectations of the sample Fréchet derivatives. -/
theorem hasFDerivAt_popSurrogateDP {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) (X : Ω → α) (S : Ω → Bool)
    (ϕ : ℝ → ℝ) (t : α → Bool → E → ℝ) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    {s : Set E} {w₀ : E} (hs : s ∈ nhds w₀)
    (hint : ∀ b : Bool, ∀ w ∈ s,
      MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}])
    (hg'_meas : ∀ b : Bool,
      MeasureTheory.AEStronglyMeasurable (fun ω => g' ω b w₀) ℙ[|{ω | S ω = b}])
    {B : Bool → Ω → ℝ}
    (h_bound : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s, ‖g' ω b w‖ ≤ B b ω)
    (hB : ∀ b : Bool, MeasureTheory.Integrable (B b) ℙ[|{ω | S ω = b}])
    (h_diff : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s,
      HasFDerivAt (fun w' => ϕ (t (X ω) b w')) (g' ω b w) w) :
    HasFDerivAt (popSurrogateDP ℙ X S ϕ t)
      ((∫ ω, g' ω false w₀ ∂ℙ[|{ω | S ω = false}]) -
        (∫ ω, g' ω true w₀ ∂ℙ[|{ω | S ω = true}])) w₀ :=
  (hasFDerivAt_group_cond_integral ℙ X S false ϕ t g' hs (hint false)
    (hg'_meas false) (h_bound false) (hB false) (h_diff false)).sub
    (hasFDerivAt_group_cond_integral ℙ X S true ϕ t g' hs (hint true)
      (hg'_meas true) (h_bound true) (hB true) (h_diff true))

/-- Under dominated differentiability on a neighborhood of `w₀`, the stratified mini-batch
surrogate expectation has the same Fréchet derivative at `w₀` as the population surrogate. -/
theorem hasFDerivAt_integral_cond_sampleSurrogateDP {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : Ω → α) {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (ϕ : ℝ → ℝ) (t : α → Bool → E → ℝ) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    {s : Set E} {w₀ : E} (hs : s ∈ nhds w₀)
    (hint : ∀ b : Bool, ∀ w ∈ s,
      MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}])
    (hg'_meas : ∀ b : Bool,
      MeasureTheory.AEStronglyMeasurable (fun ω => g' ω b w₀) ℙ[|{ω | S ω = b}])
    {B : Bool → Ω → ℝ}
    (h_bound : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s, ‖g' ω b w‖ ≤ B b ω)
    (hB : ∀ b : Bool, MeasureTheory.Integrable (B b) ℙ[|{ω | S ω = b}])
    (h_diff : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s,
      HasFDerivAt (fun w' => ϕ (t (X ω) b w')) (g' ω b w) w) :
    HasFDerivAt
      (fun w => ∫ ω, sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω
        ∂(iidMeasure ℙ N)[|fixedCountEvent S N N₀])
      (fderiv ℝ (popSurrogateDP ℙ X S ϕ t) w₀) w₀ := by
  have hpop := hasFDerivAt_popSurrogateDP ℙ X S ϕ t g' hs hint hg'_meas h_bound hB h_diff
  rw [hpop.fderiv]
  refine hpop.congr_of_eventuallyEq (Filter.eventually_of_mem hs fun w hw => ?_)
  exact integral_cond_sampleSurrogateDP ℙ X hS hp0 hp1 ϕ t w hN0 hN1
    (hint false w hw) (hint true w hw)

/-- Unbiasedness of the Fréchet derivative of the stratified sample surrogate estimator: the
derivative of the stratified mini-batch expectation equals the population surrogate derivative. -/
theorem fderiv_integral_cond_sampleSurrogateDP {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : Ω → α) {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (ϕ : ℝ → ℝ) (t : α → Bool → E → ℝ) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    {s : Set E} {w₀ : E} (hs : s ∈ nhds w₀)
    (hint : ∀ b : Bool, ∀ w ∈ s,
      MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}])
    (hg'_meas : ∀ b : Bool,
      MeasureTheory.AEStronglyMeasurable (fun ω => g' ω b w₀) ℙ[|{ω | S ω = b}])
    {B : Bool → Ω → ℝ}
    (h_bound : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s, ‖g' ω b w‖ ≤ B b ω)
    (hB : ∀ b : Bool, MeasureTheory.Integrable (B b) ℙ[|{ω | S ω = b}])
    (h_diff : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s,
      HasFDerivAt (fun w' => ϕ (t (X ω) b w')) (g' ω b w) w) :
    fderiv ℝ
      (fun w => ∫ ω, sampleSurrogateDP X S ϕ t N N₀ (N - N₀) w ω
        ∂(iidMeasure ℙ N)[|fixedCountEvent S N N₀]) w₀ =
      fderiv ℝ (popSurrogateDP ℙ X S ϕ t) w₀ :=
  (hasFDerivAt_integral_cond_sampleSurrogateDP ℙ X hS hp0 hp1 ϕ t g' hN0 hN1
    hs hint hg'_meas h_bound hB h_diff).fderiv

/-- Sample demographic-parity surrogate gradient computed from `N₀` samples with `S = false`
and `N₁` samples with `S = true`. -/
@[expose] noncomputable def sampleSurrogateDPGrad {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Ω → Bool) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    (N N₀ N₁ : ℕ) (w : E) (ω : Fin N → Ω) : E →L[ℝ] ℝ :=
  (N₀ : ℝ)⁻¹ • (∑ i ∈ Finset.univ.filter (fun i => S (ω i) = false), g' (ω i) false w) -
    (N₁ : ℝ)⁻¹ • (∑ i ∈ Finset.univ.filter (fun i => S (ω i) = true), g' (ω i) true w)

/-- Definitional equality for `sampleSurrogateDPGrad`. -/
theorem sampleSurrogateDPGrad_def {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Ω → Bool) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    (N N₀ N₁ : ℕ) (w : E) (ω : Fin N → Ω) :
    sampleSurrogateDPGrad S g' N N₀ N₁ w ω =
      (N₀ : ℝ)⁻¹ • (∑ i ∈ Finset.univ.filter (fun i => S (ω i) = false), g' (ω i) false w) -
        (N₁ : ℝ)⁻¹ • (∑ i ∈ Finset.univ.filter (fun i => S (ω i) = true), g' (ω i) true w) := rfl

private lemma setIntegral_sliceEvent_eval_vec {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N : ℕ} (I : Finset (Fin N)) (j : Fin N) {g : Ω → F}
    (hg : MeasureTheory.Integrable g ℙ[|sliceSet S I j]) :
    ∫ ω in sliceEvent S I, g (ω j) ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (sliceEvent S I)).toReal • ∫ ω, g ω ∂ℙ[|sliceSet S I j] := by
  let ν : Fin N → MeasureTheory.Measure Ω := fun i => ℙ.restrict (sliceSet S I i)
  have hrest : (iidMeasure ℙ N).restrict (sliceEvent S I) = MeasureTheory.Measure.pi ν := by
    rw [iidMeasure_def, sliceEvent, MeasureTheory.Measure.restrict_pi_pi]
  have hmap : (MeasureTheory.Measure.pi ν).map (Function.eval j) =
      (∏ i ∈ Finset.univ.erase j, ν i Set.univ) • ν j := by
    simpa using MeasureTheory.Measure.pi_map_eval ν j
  have hpj_pos : 0 < ℙ (sliceSet S I j) := sliceSet_pos ℙ hp0 hp1 I j
  have hg_rest : MeasureTheory.Integrable g (ν j) :=
    integrable_restrict_of_cond ℙ hpj_pos hg
  have hint_eval :
      MeasureTheory.Integrable g ((MeasureTheory.Measure.pi ν).map (Function.eval j)) := by
    rw [hmap]
    refine hg_rest.smul_measure (ENNReal.prod_ne_top fun i _ => ?_)
    exact MeasureTheory.measure_ne_top (ν i) _
  have h1 : ∫ ω in sliceEvent S I, g (ω j) ∂(iidMeasure ℙ N) =
      (∏ i ∈ Finset.univ.erase j, ℙ (sliceSet S I i)).toReal •
        ∫ x, g x ∂ℙ.restrict (sliceSet S I j) := by
    rw [hrest, ← MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable
      hint_eval.aestronglyMeasurable, hmap, MeasureTheory.integral_smul_measure]
    have hnu : ∀ i, ν i Set.univ = ℙ (sliceSet S I i) := fun i =>
      MeasureTheory.Measure.restrict_apply_univ _
    simp_rw [hnu]
    rfl
  have h2 : ∫ ω, g ω ∂ℙ[|sliceSet S I j] =
      (ℙ (sliceSet S I j))⁻¹.toReal • ∫ x, g x ∂ℙ.restrict (sliceSet S I j) := by
    rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure]
  have hpj_ne_top : ℙ (sliceSet S I j) ≠ ∞ := MeasureTheory.measure_ne_top ℙ _
  have hprod : (∏ i ∈ Finset.univ.erase j, ℙ (sliceSet S I i)) =
      iidMeasure ℙ N (sliceEvent S I) * (ℙ (sliceSet S I j))⁻¹ := by
    rw [iidMeasure_def, sliceEvent, MeasureTheory.Measure.pi_pi,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc,
      ENNReal.mul_inv_cancel hpj_pos.ne' hpj_ne_top, mul_one]
  rw [h1, h2, hprod, ENNReal.toReal_mul, mul_smul]

private lemma integrableOn_sliceEvent_eval_vec {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    {N : ℕ} (I : Finset (Fin N)) (j : Fin N)
    {g : Ω → F} (hg : MeasureTheory.Integrable g ℙ[|sliceSet S I j]) :
    MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g (ω j)) (sliceEvent S I)
      (iidMeasure ℙ N) := by
  rw [MeasureTheory.IntegrableOn, iidMeasure_def, sliceEvent,
    MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integrable_comp_eval
    (integrable_restrict_of_cond ℙ (sliceSet_pos ℙ hp0 hp1 I j) hg)

private lemma nsmul_eq_real_smul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (n : ℕ) (x : F) :
    n • x = (n : ℝ) • x := by
  have h : ∑ _i ∈ Finset.range n, x = (n : ℝ) • x := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [← h, Finset.sum_const, Finset.card_range]

private lemma setIntegral_sliceEvent_sampleSurrogateDPGrad {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (g' : Ω → Bool → E → E →L[ℝ] ℝ) (w₀ : E)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    {I : Finset (Fin N)} (hI : I.card = N₀)
    (hint0 : MeasureTheory.Integrable (fun ω => g' ω false w₀) ℙ[|{ω | S ω = false}])
    (hint1 : MeasureTheory.Integrable (fun ω => g' ω true w₀) ℙ[|{ω | S ω = true}]) :
    ∫ ω in sliceEvent S I, sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀ ω ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (sliceEvent S I)).toReal •
        ((∫ ω, g' ω false w₀ ∂ℙ[|{ω | S ω = false}]) -
          (∫ ω, g' ω true w₀ ∂ℙ[|{ω | S ω = true}])) := by
  let g₀ : Ω → E →L[ℝ] ℝ := fun ω => g' ω false w₀
  let g₁ : Ω → E →L[ℝ] ℝ := fun ω => g' ω true w₀
  have heq : Set.EqOn (sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀)
      (fun ω => (N₀ : ℝ)⁻¹ • (∑ j ∈ I, g₀ (ω j)) -
        ((N - N₀ : ℕ) : ℝ)⁻¹ • (∑ j ∈ Finset.univ \ I, g₁ (ω j)))
      (sliceEvent S I) := by
    intro ω hω
    simp only [sampleSurrogateDPGrad_def, filter_false_eq_of_mem_sliceEvent hω,
      filter_true_eq_of_mem_sliceEvent hω, g₀, g₁]
  have hint_j0 : ∀ j ∈ I,
      MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g₀ (ω j)) (sliceEvent S I)
        (iidMeasure ℙ N) := by
    intro j hj
    refine integrableOn_sliceEvent_eval_vec ℙ hp0 hp1 I j ?_
    simpa [sliceSet, hj] using hint0
  have hint_j1 : ∀ j ∈ Finset.univ \ I,
      MeasureTheory.IntegrableOn (fun ω : Fin N → Ω => g₁ (ω j)) (sliceEvent S I)
        (iidMeasure ℙ N) := by
    intro j hj
    have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
    refine integrableOn_sliceEvent_eval_vec ℙ hp0 hp1 I j ?_
    simpa [sliceSet, hnj] using hint1
  have hint_sum0 : MeasureTheory.IntegrableOn
      (fun ω : Fin N → Ω => (N₀ : ℝ)⁻¹ • (∑ j ∈ I, g₀ (ω j))) (sliceEvent S I) (iidMeasure ℙ N) :=
    (MeasureTheory.integrable_finsetSum I hint_j0).smul (N₀ : ℝ)⁻¹
  have hint_sum1 : MeasureTheory.IntegrableOn
      (fun ω : Fin N → Ω => ((N - N₀ : ℕ) : ℝ)⁻¹ • (∑ j ∈ Finset.univ \ I, g₁ (ω j)))
      (sliceEvent S I) (iidMeasure ℙ N) :=
    (MeasureTheory.integrable_finsetSum (Finset.univ \ I) hint_j1).smul ((N - N₀ : ℕ) : ℝ)⁻¹
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_sliceEvent hS I) heq,
    MeasureTheory.integral_sub hint_sum0 hint_sum1,
    MeasureTheory.integral_smul, MeasureTheory.integral_smul,
    MeasureTheory.integral_finsetSum I hint_j0,
    MeasureTheory.integral_finsetSum (Finset.univ \ I) hint_j1]
  have hsum0 : ∑ j ∈ I, ∫ ω in sliceEvent S I, g₀ (ω j) ∂(iidMeasure ℙ N) =
      (N₀ : ℝ) • ((iidMeasure ℙ N (sliceEvent S I)).toReal •
        ∫ ω, g₀ ω ∂ℙ[|{ω | S ω = false}]) := by
    have hterm : ∀ j ∈ I, ∫ ω in sliceEvent S I, g₀ (ω j) ∂(iidMeasure ℙ N) =
        (iidMeasure ℙ N (sliceEvent S I)).toReal • ∫ ω, g₀ ω ∂ℙ[|{ω | S ω = false}] := by
      intro j hj
      have hg₀_j : MeasureTheory.Integrable g₀ ℙ[|sliceSet S I j] := by
        simpa [sliceSet, hj] using hint0
      rw [setIntegral_sliceEvent_eval_vec ℙ hp0 hp1 I j hg₀_j]
      simp only [sliceSet, hj, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hI, nsmul_eq_real_smul]
  have hsum1 : ∑ j ∈ Finset.univ \ I, ∫ ω in sliceEvent S I, g₁ (ω j) ∂(iidMeasure ℙ N) =
      ((N - N₀ : ℕ) : ℝ) • ((iidMeasure ℙ N (sliceEvent S I)).toReal •
        ∫ ω, g₁ ω ∂ℙ[|{ω | S ω = true}]) := by
    have hterm : ∀ j ∈ Finset.univ \ I, ∫ ω in sliceEvent S I, g₁ (ω j) ∂(iidMeasure ℙ N) =
        (iidMeasure ℙ N (sliceEvent S I)).toReal • ∫ ω, g₁ ω ∂ℙ[|{ω | S ω = true}] := by
      intro j hj
      have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hg₁_j : MeasureTheory.Integrable g₁ ℙ[|sliceSet S I j] := by
        simpa [sliceSet, hnj] using hint1
      rw [setIntegral_sliceEvent_eval_vec ℙ hp0 hp1 I j hg₁_j]
      simp only [sliceSet, hnj, ↓reduceIte]
    have hcard : (Finset.univ \ I).card = N - N₀ := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_real_smul]
  have hN0_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : ((N - N₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum0, hsum1, smul_smul, inv_mul_cancel₀ hN0_ne, one_smul,
    smul_smul, inv_mul_cancel₀ hN1_ne, one_smul, ← smul_sub]

/-- Unbiasedness of the stochastic sample surrogate gradient (`main.tex` Theorem 3.1): the
conditional expectation of the stratified mini-batch sample gradient `sampleSurrogateDPGrad`
equals the population surrogate Fréchet derivative `fderiv ℝ (popSurrogateDP ℙ X S ϕ t) w₀`. -/
theorem integral_cond_sampleSurrogateDPGrad {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (X : Ω → α) {S : Ω → Bool} (hS : Measurable S)
    (hp0 : 0 < ℙ {ω | S ω = false}) (hp1 : 0 < ℙ {ω | S ω = true})
    (ϕ : ℝ → ℝ) (t : α → Bool → E → ℝ) (g' : Ω → Bool → E → E →L[ℝ] ℝ)
    {N N₀ : ℕ} (hN0 : 1 ≤ N₀) (hN1 : N₀ < N)
    {s : Set E} {w₀ : E} (hs : s ∈ nhds w₀)
    (hint : ∀ b : Bool, ∀ w ∈ s,
      MeasureTheory.Integrable (fun ω => ϕ (t (X ω) b w)) ℙ[|{ω | S ω = b}])
    (hg'_meas : ∀ b : Bool,
      MeasureTheory.AEStronglyMeasurable (fun ω => g' ω b w₀) ℙ[|{ω | S ω = b}])
    {B : Bool → Ω → ℝ}
    (h_bound : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s, ‖g' ω b w‖ ≤ B b ω)
    (hB : ∀ b : Bool, MeasureTheory.Integrable (B b) ℙ[|{ω | S ω = b}])
    (h_diff : ∀ b : Bool, ∀ᵐ ω ∂ℙ[|{ω | S ω = b}], ∀ w ∈ s,
      HasFDerivAt (fun w' => ϕ (t (X ω) b w')) (g' ω b w) w) :
    ∫ ω, sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀ ω
        ∂(iidMeasure ℙ N)[|fixedCountEvent S N N₀] =
      fderiv ℝ (popSurrogateDP ℙ X S ϕ t) w₀ := by
  have hpop := hasFDerivAt_popSurrogateDP ℙ X S ϕ t g' hs hint hg'_meas h_bound hB h_diff
  rw [hpop.fderiv]
  have hw₀ : w₀ ∈ s := mem_of_mem_nhds hs
  have hint0 : MeasureTheory.Integrable (fun ω => g' ω false w₀) ℙ[|{ω | S ω = false}] :=
    (hB false).mono' (hg'_meas false)
      (by filter_upwards [h_bound false] with ω hω; exact hω w₀ hw₀)
  have hint1 : MeasureTheory.Integrable (fun ω => g' ω true w₀) ℙ[|{ω | S ω = true}] :=
    (hB true).mono' (hg'_meas true)
      (by filter_upwards [h_bound true] with ω hω; exact hω w₀ hw₀)
  have hint_slice : ∀ I ∈ Finset.univ.powersetCard N₀,
      MeasureTheory.IntegrableOn (sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀)
        (sliceEvent S I) (iidMeasure ℙ N) := by
    intro I _
    let g₀ : Ω → E →L[ℝ] ℝ := fun ω => g' ω false w₀
    let g₁ : Ω → E →L[ℝ] ℝ := fun ω => g' ω true w₀
    have heq : Set.EqOn (fun ω => (N₀ : ℝ)⁻¹ • (∑ j ∈ I, g₀ (ω j)) -
        ((N - N₀ : ℕ) : ℝ)⁻¹ • (∑ j ∈ Finset.univ \ I, g₁ (ω j)))
        (sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀) (sliceEvent S I) := by
      intro ω hω
      simp only [sampleSurrogateDPGrad_def, filter_false_eq_of_mem_sliceEvent hω,
        filter_true_eq_of_mem_sliceEvent hω, g₀, g₁]
    have hint_sum0 : MeasureTheory.IntegrableOn
        (fun ω : Fin N → Ω => (N₀ : ℝ)⁻¹ • (∑ j ∈ I, g₀ (ω j)))
        (sliceEvent S I) (iidMeasure ℙ N) := by
      refine (MeasureTheory.integrable_finsetSum I fun j hj => ?_).smul (N₀ : ℝ)⁻¹
      refine integrableOn_sliceEvent_eval_vec ℙ hp0 hp1 I j ?_
      simpa [sliceSet, hj] using hint0
    have hint_sum1 : MeasureTheory.IntegrableOn
        (fun ω : Fin N → Ω => ((N - N₀ : ℕ) : ℝ)⁻¹ • (∑ j ∈ Finset.univ \ I, g₁ (ω j)))
        (sliceEvent S I) (iidMeasure ℙ N) := by
      refine (MeasureTheory.integrable_finsetSum (Finset.univ \ I) fun j hj => ?_).smul
        ((N - N₀ : ℕ) : ℝ)⁻¹
      have hnj : j ∉ I := (Finset.mem_sdiff.mp hj).2
      refine integrableOn_sliceEvent_eval_vec ℙ hp0 hp1 I j ?_
      simpa [sliceSet, hnj] using hint1
    exact MeasureTheory.IntegrableOn.congr_fun (hint_sum0.sub hint_sum1) heq
      (measurableSet_sliceEvent hS I)
  have hset : ∫ ω in fixedCountEvent S N N₀,
      sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀ ω ∂(iidMeasure ℙ N) =
      (iidMeasure ℙ N (fixedCountEvent S N N₀)).toReal •
        ((∫ ω, g' ω false w₀ ∂ℙ[|{ω | S ω = false}]) -
          (∫ ω, g' ω true w₀ ∂ℙ[|{ω | S ω = true}])) := by
    rw [fixedCountEvent_eq_biUnion,
      MeasureTheory.integral_biUnion_finset (Finset.univ.powersetCard N₀)
        (fun I _ => measurableSet_sliceEvent hS I)
        (fun _ _ _ _ hIJ => sliceEvent_disjoint S hIJ) hint_slice]
    have hterm : ∀ I ∈ Finset.univ.powersetCard N₀,
        ∫ ω in sliceEvent S I, sampleSurrogateDPGrad S g' N N₀ (N - N₀) w₀ ω ∂(iidMeasure ℙ N) =
          (iidMeasure ℙ N (sliceEvent S I)).toReal •
            ((∫ ω, g' ω false w₀ ∂ℙ[|{ω | S ω = false}]) -
              (∫ ω, g' ω true w₀ ∂ℙ[|{ω | S ω = true}])) := by
      intro I hI
      exact setIntegral_sliceEvent_sampleSurrogateDPGrad ℙ hS hp0 hp1 g' w₀ hN0 hN1
        (Finset.mem_powersetCard.mp hI).2 hint0 hint1
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul,
      ← ENNReal.toReal_sum (fun I _ => MeasureTheory.measure_ne_top _ _),
      ← MeasureTheory.measure_biUnion_finset (fun _ _ _ _ hIJ => sliceEvent_disjoint S hIJ)
        (fun I _ => measurableSet_sliceEvent hS I),
      ← fixedCountEvent_eq_biUnion]
  have hpos := iidMeasure_fixedCountEvent_pos ℙ hS hp0 hp1 hN1
  have hne_top : iidMeasure ℙ N (fixedCountEvent S N N₀) ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  have htoReal_ne : (iidMeasure ℙ N (fixedCountEvent S N N₀)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hne_top).ne'
  rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure, hset,
    ENNReal.toReal_inv, smul_smul, inv_mul_cancel₀ htoReal_ne, one_smul]

end Papers.arxiv_2505_15788
