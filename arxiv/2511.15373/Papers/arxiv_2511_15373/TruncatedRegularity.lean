module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein,
   "Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications
   to Treatment of Nonresponse", arXiv:2511.15373 (v1), https://arxiv.org/abs/2511.15373v1.
   Original paper copyright (c) 2025 Eitan Greenshtein, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated and Censored Densities and Conditional Mean Regularity

This module formalizes the observation-channel densities under nonresponse (response probabilities,
truncated densities on a response region `A`, censored densities recording nonresponse mass on `Aᶜ`,
and conditional response means) together with the conditional-mean and uniform-continuity regularity
conditions for Empirical Bayes functional estimation under nonresponse in Eitan Greenshtein,
*"Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications to
Treatment of Nonresponse"* (`arXiv:2511.15373v1`).

## Main declarations

* `Papers.arxiv_2511_15373.responseProb`: response probability `∫ y in A, f y θ ∂μ` under
  parameter `θ`.
* `Papers.arxiv_2511_15373.truncatedDensity`: truncated conditional density
  `A.indicator (fun z ↦ f z θ / responseProb μ f A θ) y` supported on the response set `A`.
* `Papers.arxiv_2511_15373.censoredDensity`: censored density equal to `f y θ` on `A` and to the
  nonresponse mass `∫ z in Aᶜ, f z θ ∂μ` outside `A`.
* `Papers.arxiv_2511_15373.condResponseMean`: conditional expectation
  `∫ y in A, h y * f^T(y | θ) ∂μ` of a score `h` given response `y ∈ A`.
* `Papers.arxiv_2511_15373.condResponseMean_eq_of_condIndep`,
  `Papers.arxiv_2511_15373.condNonresponseMean_eq_condResponseMean_of_condIndep`: equality of
  conditional response, conditional nonresponse, and unconditional means under conditional
  independence given `θ`.
* `Papers.arxiv_2511_15373.IsConditionalMeanRegular`: regularity predicate bundling
  conditional-mean representation by a bounded continuous function `h`, uniform positive lower and
  finite upper bounds on `f` over `A × Θ`, joint uniform continuity on `A × Θ`, and `μ`-integrable
  domination on `A`, together with
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.of_isCompact`,
  `Papers.arxiv_2511_15373.sInf_pos_iff_exists_pos_lower_bound`, and
  `Papers.arxiv_2511_15373.bddAbove_iff_exists_upper_bound`.
* `Papers.arxiv_2511_15373.IsConditionalMeanRegular.measure_lt_top`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.exists_pos_le_responseProb`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.exists_truncatedDensity_le_mul_dom`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.truncatedDensity_lower_bound`: finiteness of
  `μ A`, uniform positive lower bound on `responseProb`, integrable domination, and uniform positive
  lower bound for `truncatedDensity`.
* `Papers.arxiv_2511_15373.IsConditionalMeanRegular.isBounded_range_eta`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.uniformContinuous_eta`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.continuous_eta`: boundedness and uniform
  continuity of the target functional `η`.
* `Papers.arxiv_2511_15373.IsConditionalMeanRegular.measurable_truncatedDensity_uncurry`,
  `Papers.arxiv_2511_15373.IsConditionalMeanRegular.integral_eta_eq_setIntegral`:
  joint measurability of `truncatedDensity` and Fubini interchange against any mixing distribution.
* `IsConditionalMeanRegular.exists_entourage_abs_mul_integral_truncatedDensity_sub_lt`:
  uniform equicontinuity on compact subsets of `A` across all mixing distributions `G`.

## Source correspondence

* Section 1.2 (`sts.tex` lines 290–307): conditional response mean and conditional-independence
  motivation (`condResponseMean`, `condResponseMean_eq_of_condIndep`,
  `condNonresponseMean_eq_condResponseMean_of_condIndep`).
* Section 2.1 (`sts.tex` line 488) and Section 2.3 (`sts.tex` lines 616–635):
  response region `A`, truncated density `f^T(y | θ)` (`truncatedDensity`), and censored density
  `f^C(y | θ)` (`censoredDensity`).
* Section 2.2 (`sts.tex` lines 549–583): conditional-mean regularity assumption
  (`IsConditionalMeanRegular`) and boundedness/continuity of `η` (`isBounded_range_eta`,
  `uniformContinuous_eta`, `continuous_eta`).
* Section 2.3 (`sts.tex` lines 718–723) and Section 2.5 (`sts.tex` lines
  895–929): finiteness of `μ A` (`measure_lt_top`), integrable domination of
  `f^T` (`exists_truncatedDensity_le_mul_dom`), Fubini representation of mixture means
  (`integral_eta_eq_setIntegral`), and uniform equicontinuity of `y ↦ h(y) f_G^T(y)` on compact
  subsets of `A` (`exists_entourage_abs_mul_integral_truncatedDensity_sub_lt`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped Uniformity ENNReal

namespace Papers.arxiv_2511_15373

/-! ### Observation-channel densities and conditional response mean -/

section ChannelDefs

variable {Y Θ : Type*} [MeasurableSpace Y]

/-- The probability mass `∫ y in A, f y θ ∂μ` assigned to the response set `A` by the density
`f(· | θ)` with respect to `μ`. -/
noncomputable def responseProb
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (θ : Θ) : ℝ :=
  ∫ y in A, f y θ ∂μ

/-- Unfolding lemma for `responseProb`. -/
lemma responseProb_def (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (θ : Θ) :
    responseProb μ f A θ = ∫ y in A, f y θ ∂μ := by
  rfl

/-- The truncated density `f^T(y | θ) = (f(y | θ) / responseProb μ f A θ) · 1_A(y)` supported on
the response set `A`. -/
noncomputable def truncatedDensity
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : Y) (θ : Θ) : ℝ :=
  A.indicator (fun z ↦ f z θ / responseProb μ f A θ) y

/-- Unfolding lemma for `truncatedDensity`. -/
lemma truncatedDensity_def (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : Y) (θ : Θ) :
    truncatedDensity μ f A y θ = A.indicator (fun z ↦ f z θ / responseProb μ f A θ) y := by
  rfl

/-- The censored density `f^C(y | θ)`, equal to `f(y | θ)` for observed responses `y ∈ A` and to
the nonresponse probability mass `∫ z in Aᶜ, f z θ ∂μ` for censored outcomes `y ∉ A`. -/
noncomputable def censoredDensity
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : Y) (θ : Θ) : ℝ := by
  classical
  exact if y ∈ A then f y θ else ∫ z in Aᶜ, f z θ ∂μ

/-- Indicator-sum representation of `censoredDensity` without decidability assumptions. -/
lemma censoredDensity_def (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (y : Y) (θ : Θ) :
    censoredDensity μ f A y θ =
      A.indicator (fun z ↦ f z θ) y + Aᶜ.indicator (fun _ ↦ ∫ z in Aᶜ, f z θ ∂μ) y := by
  classical
  by_cases hy : y ∈ A <;> simp [censoredDensity, hy]

/-- Conditional response mean `∫ y in A, h y * truncatedDensity μ f A y θ ∂μ` of a function `h`
given response `y ∈ A` under parameter `θ`. -/
noncomputable def condResponseMean
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (h : Y → ℝ) (θ : Θ) : ℝ :=
  ∫ y in A, h y * truncatedDensity μ f A y θ ∂μ

/-- Unfolding lemma for `condResponseMean`. -/
lemma condResponseMean_def
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (h : Y → ℝ) (θ : Θ) :
    condResponseMean μ f A h θ = ∫ y in A, h y * truncatedDensity μ f A y θ ∂μ := by
  rfl

/-- Evaluation of `truncatedDensity` on the response set `A`. -/
@[simp, grind =]
lemma truncatedDensity_of_mem {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {y : Y}
    (hy : y ∈ A) (θ : Θ) :
    truncatedDensity μ f A y θ = f y θ / responseProb μ f A θ :=
  Set.indicator_of_mem hy _

/-- Evaluation of `truncatedDensity` outside the response set `A`. -/
@[simp, grind =]
lemma truncatedDensity_of_notMem {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {y : Y}
    (hy : y ∉ A) (θ : Θ) :
    truncatedDensity μ f A y θ = 0 :=
  Set.indicator_of_notMem hy _

/-- Evaluation of `censoredDensity` on the response set `A`. -/
@[simp, grind =]
lemma censoredDensity_of_mem {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {y : Y}
    (hy : y ∈ A) (θ : Θ) :
    censoredDensity μ f A y θ = f y θ := by
  simp [censoredDensity, hy]

/-- Evaluation of `censoredDensity` outside the response set `A`. -/
@[simp, grind =]
lemma censoredDensity_of_notMem {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {y : Y}
    (hy : y ∉ A) (θ : Θ) :
    censoredDensity μ f A y θ = ∫ z in Aᶜ, f z θ ∂μ := by
  simp [censoredDensity, hy]

/-- Nonnegativity of `responseProb` whenever `f(· | θ)` is nonnegative on `A`, without requiring
measurability of `A`. -/
lemma responseProb_nonneg {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {θ : Θ}
    (hf : ∀ y ∈ A, 0 ≤ f y θ) :
    0 ≤ responseProb μ f A θ := by
  rw [responseProb_def]
  by_cases hgi : Integrable (fun y ↦ f y θ) (μ.restrict A)
  · have hgm : AEStronglyMeasurable (fun y ↦ f y θ) (μ.restrict A) := hgi.aestronglyMeasurable
    let g' := hgm.mk (fun y ↦ f y θ)
    have hg'_meas : Measurable g' := hgm.stronglyMeasurable_mk.measurable
    have hae : (fun y ↦ f y θ) =ᵐ[μ.restrict A] g' := hgm.ae_eq_mk
    let N := toMeasurable (μ.restrict A) {y | f y θ ≠ g' y}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_zero : (μ.restrict A) N = 0 := by
      rw [measure_toMeasurable]
      exact hae
    have ht_meas : MeasurableSet ({y | g' y < 0} \ N) :=
      (measurableSet_lt hg'_meas measurable_const).diff hN_meas
    have ht_disj : ({y | g' y < 0} \ N) ∩ A = ∅ := by
      ext y
      simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred, mem_empty_iff_false, iff_false, not_and]
      intro ⟨hy_lt, hy_notN⟩ hyA
      have hy_eq : f y θ = g' y := by
        by_contra hne
        exact hy_notN (subset_toMeasurable (μ.restrict A) {z | f z θ ≠ g' z} hne)
      linarith [hf y hyA]
    have ht_zero : (μ.restrict A) ({y | g' y < 0} \ N) = 0 := by
      rw [Measure.restrict_apply ht_meas, ht_disj, measure_empty]
    have hlt_zero : (μ.restrict A) {y | g' y < 0} = 0 :=
      measure_mono_null
        (fun y hy ↦ by by_cases h : y ∈ N <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩])
        (measure_union_null ht_zero hN_zero)
    have hg'_nonneg : 0 ≤ᵐ[μ.restrict A] g' := by
      rw [EventuallyLE, ae_iff]
      simpa only [Pi.zero_apply, not_le] using hlt_zero
    exact integral_nonneg_of_ae (hg'_nonneg.trans_eq hae.symm)
  · rw [integral_undef hgi]

/-- Nonnegativity of `truncatedDensity` when `f(· | θ)` is nonnegative on `A`. -/
lemma truncatedDensity_nonneg {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {θ : Θ}
    (hf : ∀ y ∈ A, 0 ≤ f y θ) (y : Y) :
    0 ≤ truncatedDensity μ f A y θ := by
  by_cases hy : y ∈ A
  · rw [truncatedDensity_of_mem hy]
    exact div_nonneg (hf y hy) (responseProb_nonneg hf)
  · rw [truncatedDensity_of_notMem hy]

/-- Ratio formula expressing `condResponseMean` as `(∫ y in A, h y * f y θ ∂μ) / responseProb`. -/
lemma condResponseMean_eq_div {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y}
    (hA : MeasurableSet A) (h : Y → ℝ) (θ : Θ) :
    condResponseMean μ f A h θ = (∫ y in A, h y * f y θ ∂μ) / responseProb μ f A θ := by
  rw [condResponseMean_def, ← integral_div]
  refine setIntegral_congr_fun hA fun y hy ↦ ?_
  rw [truncatedDensity_of_mem hy, mul_div_assoc]

/-- Integrability of `truncatedDensity` over `μ` when `A` is measurable and `f(· | θ)` is
integrable on `A`. -/
lemma integrable_truncatedDensity {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {θ : Θ}
    (hA : MeasurableSet A) (hf : IntegrableOn (fun y ↦ f y θ) A μ) :
    Integrable (fun y ↦ truncatedDensity μ f A y θ) μ := by
  have hdiv : IntegrableOn (fun y ↦ f y θ / responseProb μ f A θ) A μ :=
    hf.div_const (responseProb μ f A θ)
  exact hdiv.integrable_indicator hA

/-- Over the ambient space `Y`, `truncatedDensity` integrates to `1` whenever `A` is measurable and
`responseProb μ f A θ > 0`. -/
theorem integral_truncatedDensity_eq_one {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {θ : Θ}
    (hA : MeasurableSet A) (hpos : 0 < responseProb μ f A θ) :
    ∫ y, truncatedDensity μ f A y θ ∂μ = 1 := by
  simp_rw [truncatedDensity_def]
  rw [integral_indicator hA, integral_div, ← responseProb_def, div_self hpos.ne']

/-- Over the response region `A`, `truncatedDensity` integrates to `1` whenever `A` is measurable
and `responseProb μ f A θ > 0`. -/
theorem setIntegral_truncatedDensity_eq_one {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {θ : Θ}
    (hA : MeasurableSet A) (hpos : 0 < responseProb μ f A θ) :
    ∫ y in A, truncatedDensity μ f A y θ ∂μ = 1 := by
  have hcongr : ∫ y in A, truncatedDensity μ f A y θ ∂μ =
      ∫ y in A, f y θ / responseProb μ f A θ ∂μ :=
    setIntegral_congr_fun hA fun y hy ↦ truncatedDensity_of_mem hy θ
  rw [hcongr, integral_div, ← responseProb_def, div_self hpos.ne']

/-- Under conditional independence of the response indicator of `A` and the conditional mean of `h`
given `θ` (expressed as factorization of `∫ y in A, h y * f y θ ∂μ`), the conditional response mean
equals the unconditional expectation `∫ y, h y * f y θ ∂μ`. -/
theorem condResponseMean_eq_of_condIndep {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y}
    {h : Y → ℝ} {θ : Θ} (hA : MeasurableSet A)
    (hind : ∫ y in A, h y * f y θ ∂μ = (∫ y, h y * f y θ ∂μ) * responseProb μ f A θ)
    (hpos : 0 < responseProb μ f A θ) :
    condResponseMean μ f A h θ = ∫ y, h y * f y θ ∂μ := by
  rw [condResponseMean_eq_div hA, hind, mul_div_cancel_right₀ _ hpos.ne']

/-- When `f(· | θ)` is a normalized probability density (`∫ y, f y θ ∂μ = 1`) with nontrivial
response probability `0 < responseProb μ f A θ < 1` and the response indicator factorizes against
`h`, the conditional nonresponse mean on `Aᶜ` equals both `condResponseMean μ f A h θ` and the
unconditional mean `∫ y, h y * f y θ ∂μ`. -/
theorem condNonresponseMean_eq_condResponseMean_of_condIndep {μ : Measure Y} {f : Y → Θ → ℝ}
    {A : Set Y} {h : Y → ℝ} {θ : Θ} (hA : MeasurableSet A)
    (hind : ∫ y in A, h y * f y θ ∂μ = (∫ y, h y * f y θ ∂μ) * responseProb μ f A θ)
    (hf_int : Integrable (fun y ↦ f y θ) μ)
    (hhf_int : Integrable (fun y ↦ h y * f y θ) μ)
    (hf_one : ∫ y, f y θ ∂μ = 1)
    (hpos : 0 < responseProb μ f A θ)
    (hlt : responseProb μ f A θ < 1) :
    (∫ y in Aᶜ, h y * f y θ ∂μ) / (∫ y in Aᶜ, f y θ ∂μ) = condResponseMean μ f A h θ ∧
      condResponseMean μ f A h θ = ∫ y, h y * f y θ ∂μ := by
  have hresp : condResponseMean μ f A h θ = ∫ y, h y * f y θ ∂μ :=
    condResponseMean_eq_of_condIndep hA hind hpos
  refine ⟨?_, hresp⟩
  have hcompl_f : ∫ y in Aᶜ, f y θ ∂μ = 1 - responseProb μ f A θ := by
    have hsum := integral_add_compl hA hf_int
    rw [← responseProb_def, hf_one] at hsum
    linarith
  have hcompl_hf :
      ∫ y in Aᶜ, h y * f y θ ∂μ = (∫ y, h y * f y θ ∂μ) * (1 - responseProb μ f A θ) := by
    have hsum := integral_add_compl hA hhf_int
    rw [hind] at hsum
    linarith
  have hne : 1 - responseProb μ f A θ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [hcompl_hf, hcompl_f, mul_div_cancel_right₀ _ hne, hresp]

end ChannelDefs

/-! ### Conditional-mean and uniform-continuity regularity -/

section ConditionalMeanRegular

/-- Equivalence between `0 < sInf (f.uncurry '' (A ×ˢ Set.univ))` and the existence of a uniform
positive lower bound `c > 0` for `f` on `A × Θ`, when `A` and `Θ` are nonempty and `f ≥ 0` on
`A`. -/
theorem sInf_pos_iff_exists_pos_lower_bound {Y Θ : Type*} [Nonempty Θ]
    {f : Y → Θ → ℝ} {A : Set Y} (hA : A.Nonempty) (hf : ∀ y ∈ A, ∀ θ : Θ, 0 ≤ f y θ) :
    0 < sInf (f.uncurry '' (A ×ˢ Set.univ)) ↔ ∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ := by
  obtain ⟨y₀, hy₀⟩ := hA
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hne : (f.uncurry '' (A ×ˢ Set.univ)).Nonempty :=
    ⟨f y₀ θ₀, ⟨(y₀, θ₀), ⟨hy₀, mem_univ θ₀⟩, rfl⟩⟩
  have hbdd : BddBelow (f.uncurry '' (A ×ˢ Set.univ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨y, θ⟩, ⟨hy, -⟩, rfl⟩
    exact hf y hy θ
  constructor
  · intro hpos
    refine ⟨sInf (f.uncurry '' (A ×ˢ Set.univ)), hpos, fun y hy θ ↦ ?_⟩
    exact csInf_le hbdd ⟨(y, θ), ⟨hy, mem_univ θ⟩, rfl⟩
  · rintro ⟨c, hc_pos, hc⟩
    refine lt_of_lt_of_le hc_pos (le_csInf hne ?_)
    rintro _ ⟨⟨y, θ⟩, ⟨hy, -⟩, rfl⟩
    exact hc y hy θ

/-- Equivalence between `BddAbove (f.uncurry '' (A ×ˢ Set.univ))` and the existence of a finite
uniform upper bound `M` for `f` on `A × Θ`. -/
theorem bddAbove_iff_exists_upper_bound {Y Θ : Type*} {f : Y → Θ → ℝ} {A : Set Y} :
    BddAbove (f.uncurry '' (A ×ˢ Set.univ)) ↔ ∃ M : ℝ, ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun y hy θ ↦ hM ⟨(y, θ), ⟨hy, mem_univ θ⟩, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨y, θ⟩, ⟨hy, -⟩, rfl⟩
    exact hM y hy θ

variable {Y Θ : Type*} [MeasurableSpace Y] [UniformSpace Y] [UniformSpace Θ]

/-- Conditional-mean regularity of a target functional `η : Θ → ℝ` with respect to an observation
family `f : Y → Θ → ℝ` on a response region `A` under dominating measure `μ`:
1. `η θ = condResponseMean μ f A h θ` for a bounded continuous function `h : Y → ℝ`;
2. `f` is bounded away from zero on `A × Θ` (`∃ c > 0, ∀ y ∈ A, ∀ θ, c ≤ f y θ`);
3. `(y, θ) ↦ f y θ` is uniformly continuous on `A ×ˢ Set.univ`;
4. `f` is uniformly bounded above on `A × Θ`;
5. `f(· | θ)` is dominated on `A` uniformly in `θ` by a `μ`-integrable function `g`. -/
def IsConditionalMeanRegular
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (η : Θ → ℝ) : Prop :=
  (∃ h : Y → ℝ, Continuous h ∧ Bornology.IsBounded (Set.range h) ∧
    ∀ θ : Θ, η θ = condResponseMean μ f A h θ) ∧
  (∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ) ∧
  UniformContinuousOn f.uncurry (A ×ˢ Set.univ) ∧
  (∃ M : ℝ, ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M) ∧
  (∃ g : Y → ℝ, Integrable g μ ∧ ∀ θ : Θ, ∀ y ∈ A, f y θ ≤ g y)

/-- Unfolding lemma for `IsConditionalMeanRegular`. -/
lemma isConditionalMeanRegular_def
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (η : Θ → ℝ) :
    IsConditionalMeanRegular μ f A η =
      ((∃ h : Y → ℝ, Continuous h ∧ Bornology.IsBounded (Set.range h) ∧
        ∀ θ : Θ, η θ = condResponseMean μ f A h θ) ∧
      (∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ) ∧
      UniformContinuousOn f.uncurry (A ×ˢ Set.univ) ∧
      (∃ M : ℝ, ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M) ∧
      (∃ g : Y → ℝ, Integrable g μ ∧ ∀ θ : Θ, ∀ y ∈ A, f y θ ≤ g y)) := by
  rfl

/-- Logical equivalence unfolding `IsConditionalMeanRegular`. -/
@[simp, grind =]
lemma isConditionalMeanRegular_iff
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ} :
    IsConditionalMeanRegular μ f A η ↔
      (∃ h : Y → ℝ, Continuous h ∧ Bornology.IsBounded (Set.range h) ∧
        ∀ θ : Θ, η θ = condResponseMean μ f A h θ) ∧
      (∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ) ∧
      UniformContinuousOn f.uncurry (A ×ˢ Set.univ) ∧
      (∃ M : ℝ, ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M) ∧
      (∃ g : Y → ℝ, Integrable g μ ∧ ∀ θ : Θ, ∀ y ∈ A, f y θ ≤ g y) := by
  rfl

/-- Accessor for the bounded continuous function `h` representing `η` via `condResponseMean`. -/
theorem IsConditionalMeanRegular.exists_condMean
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) :
    ∃ h : Y → ℝ, Continuous h ∧ Bornology.IsBounded (Set.range h) ∧
      ∀ θ : Θ, η θ = condResponseMean μ f A h θ :=
  hCond.1

/-- Accessor for the uniform positive lower bound `c > 0` on `f` over `A × Θ`. -/
theorem IsConditionalMeanRegular.exists_pos_lower_bound
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) :
    ∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ :=
  hCond.2.1

/-- Accessor for joint uniform continuity of `f.uncurry` on `A ×ˢ Set.univ`. -/
theorem IsConditionalMeanRegular.uniformContinuousOn
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) :
    UniformContinuousOn f.uncurry (A ×ˢ Set.univ) :=
  hCond.2.2.1

/-- Accessor for the uniform upper bound `M` on `f` over `A × Θ`. -/
theorem IsConditionalMeanRegular.exists_upper_bound
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) :
    ∃ M : ℝ, ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M :=
  hCond.2.2.2.1

/-- Accessor for the `μ`-integrable envelope `g` dominating `f(· | θ)` on `A`. -/
theorem IsConditionalMeanRegular.exists_integrable_dominator
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) :
    ∃ g : Y → ℝ, Integrable g μ ∧ ∀ θ : Θ, ∀ y ∈ A, f y θ ≤ g y :=
  hCond.2.2.2.2

/-- Sufficient criterion for `IsConditionalMeanRegular` when `A` is a compact measurable set of
finite `μ`-measure, `Θ` is compact, `f.uncurry` is continuous and uniformly bounded below by a
positive constant on `A × Θ`, and `η` is represented via `condResponseMean` for a bounded
continuous score `h`. -/
theorem IsConditionalMeanRegular.of_isCompact [CompactSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hA_comp : IsCompact A) (hA_meas : MeasurableSet A) (hμ_top : μ A < ⊤)
    (hf_cont : ContinuousOn f.uncurry (A ×ˢ Set.univ))
    (hc : ∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ f y θ)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (Set.range h))
    (hη : ∀ θ : Θ, η θ = condResponseMean μ f A h θ) :
    IsConditionalMeanRegular μ f A η := by
  have hprod_comp : IsCompact (A ×ˢ (Set.univ : Set Θ)) := hA_comp.prod isCompact_univ
  have huc : UniformContinuousOn f.uncurry (A ×ˢ Set.univ) :=
    hprod_comp.uniformContinuousOn_of_continuous hf_cont
  obtain ⟨M, _, hM⟩ := (hprod_comp.image_of_continuousOn hf_cont).isBounded.exists_pos_norm_le
  have hM_bound : ∀ y ∈ A, ∀ θ : Θ, f y θ ≤ M := fun y hy θ ↦
    (le_abs_self (f y θ)).trans <| by
      simpa only [Real.norm_eq_abs] using hM (f y θ) ⟨(y, θ), ⟨hy, mem_univ θ⟩, rfl⟩
  have hg_int : Integrable (A.indicator fun _ : Y ↦ M) μ :=
    (integrableOn_const (C := M) hμ_top.ne).integrable_indicator hA_meas
  refine ⟨⟨h, hh_cont, hh_bdd, hη⟩, hc, huc, ⟨M, hM_bound⟩,
    ⟨A.indicator fun _ ↦ M, hg_int, fun θ y hy ↦ ?_⟩⟩
  rw [Set.indicator_of_mem hy]
  exact hM_bound y hy θ

/-- Under `IsConditionalMeanRegular` with nonempty parameter space `Θ`, the response region `A` has
finite measure `μ A < ⊤` because a strictly positive constant `c > 0` is dominated on `A` by the
integrable envelope `g`. -/
theorem IsConditionalMeanRegular.measure_lt_top [Nonempty Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) :
    μ A < ⊤ := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨g, hg_int, hg⟩ := hCond.exists_integrable_dominator
  have hle : ∫⁻ _ in A, ENNReal.ofReal c ∂μ ≤ ∫⁻ y in A, ‖g y‖ₑ ∂μ := by
    refine setLIntegral_mono' hA fun y hy ↦ ?_
    have hcg : c ≤ ‖g y‖ := (hc y hy θ₀).trans ((hg θ₀ y hy).trans (le_abs_self (g y)))
    exact (ENNReal.ofReal_le_ofReal hcg).trans_eq (ofReal_norm (g y))
  rw [setLIntegral_const] at hle
  have hlt : ENNReal.ofReal c * μ A < ⊤ := hle.trans_lt hg_int.integrableOn.2
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc_ne] at hlt
  exact lt_irrefl ⊤ hlt

/-- Under `IsConditionalMeanRegular`, each density section `y ↦ f y θ` is integrable on `A`
whenever `Y` carries an `OpensMeasurableSpace` and `A` is measurable. -/
theorem IsConditionalMeanRegular.integrableOn_f [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (θ : Θ) :
    IntegrableOn (fun y ↦ f y θ) A μ := by
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨g, hg_int, hg⟩ := hCond.exists_integrable_dominator
  have hcont : ContinuousOn (fun y ↦ f y θ) A :=
    hCond.uniformContinuousOn.continuousOn.comp (Continuous.prodMk_left θ).continuousOn
      fun y hy ↦ ⟨hy, mem_univ θ⟩
  refine hg_int.integrableOn.mono' (hcont.aestronglyMeasurable hA) ?_
  refine ae_restrict_of_forall_mem hA fun y hy ↦ ?_
  have hf_nonneg : 0 ≤ f y θ := hc_pos.le.trans (hc y hy θ)
  rw [Real.norm_of_nonneg hf_nonneg]
  exact hg θ y hy

/-- Under `IsConditionalMeanRegular` with `0 < μ A`, the response probability `responseProb μ f A θ`
is bounded away from zero uniformly across all `θ : Θ`. -/
theorem IsConditionalMeanRegular.exists_pos_le_responseProb [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ δ > 0, ∀ θ : Θ, δ ≤ responseProb μ f A θ := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
    have hμ_top : μ A < ⊤ := hCond.measure_lt_top hA
    have hμ_real : 0 < μ.real A := ENNReal.toReal_pos hμA.ne' hμ_top.ne
    refine ⟨c * μ.real A, mul_pos hc_pos hμ_real, fun θ ↦ ?_⟩
    have hconst_int : IntegrableOn (fun _ : Y ↦ c) A μ := integrableOn_const hμ_top.ne
    have hmono := setIntegral_mono_on hconst_int (hCond.integrableOn_f hA θ) hA
      fun y hy ↦ hc y hy θ
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    exact ⟨1, zero_lt_one, fun θ ↦ isEmptyElim θ⟩

/-- Strict positivity of `responseProb μ f A θ` for every `θ : Θ` under `IsConditionalMeanRegular`
when `0 < μ A`. -/
theorem IsConditionalMeanRegular.responseProb_pos [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) (θ : Θ) :
    0 < responseProb μ f A θ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
  exact lt_of_lt_of_le hδ_pos (hδ θ)

/-- Under `IsConditionalMeanRegular` and `0 < μ A`, there exist a `μ`-integrable function `g`
nonnegative on `A` and a positive constant `K > 0` such that `truncatedDensity μ f A y θ ≤ K * g y`
for all `y ∈ A` and `θ : Θ`. -/
theorem IsConditionalMeanRegular.exists_truncatedDensity_le_mul_dom [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ g : Y → ℝ, ∃ K > 0, Integrable g μ ∧ (∀ y ∈ A, 0 ≤ g y) ∧
      ∀ y ∈ A, ∀ θ : Θ, truncatedDensity μ f A y θ ≤ K * g y := by
  obtain ⟨g₀, hg₀_int, hg₀⟩ := hCond.exists_integrable_dominator
  obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  refine ⟨fun y ↦ |g₀ y|, δ⁻¹, inv_pos.mpr hδ_pos, hg₀_int.abs, fun y _ ↦ abs_nonneg (g₀ y), ?_⟩
  intro y hy θ
  rw [truncatedDensity_of_mem hy]
  have hf_nonneg : 0 ≤ f y θ := hc_pos.le.trans (hc y hy θ)
  have hf_le_abs : f y θ ≤ |g₀ y| := (hg₀ θ y hy).trans (le_abs_self (g₀ y))
  calc f y θ / responseProb μ f A θ
      ≤ f y θ / δ := div_le_div_of_nonneg_left hf_nonneg hδ_pos (hδ θ)
    _ ≤ |g₀ y| / δ := div_le_div_of_nonneg_right hf_le_abs hδ_pos.le
    _ = δ⁻¹ * |g₀ y| := by rw [div_eq_inv_mul]

/-- Under `IsConditionalMeanRegular`, `0 < μ A`, and `responseProb μ f A θ ≤ 1`, the truncated
density `truncatedDensity μ f A y θ` is uniformly bounded away from zero on `A × Θ`. -/
theorem IsConditionalMeanRegular.truncatedDensity_lower_bound [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A)
    (hprob : ∀ θ : Θ, responseProb μ f A θ ≤ 1) :
    ∃ c > 0, ∀ y ∈ A, ∀ θ : Θ, c ≤ truncatedDensity μ f A y θ := by
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  refine ⟨c, hc_pos, fun y hy θ ↦ ?_⟩
  have hpos : 0 < responseProb μ f A θ := hCond.responseProb_pos hA hμA θ
  rw [truncatedDensity_of_mem hy]
  calc c = c / 1 := (div_one c).symm
    _ ≤ c / responseProb μ f A θ := div_le_div_of_nonneg_left hc_pos.le hpos (hprob θ)
    _ ≤ f y θ / responseProb μ f A θ := div_le_div_of_nonneg_right (hc y hy θ) hpos.le

/-- Helper: integrability of `y ↦ h y * f y θ` on `A` for any bounded continuous `h`. -/
private lemma IsConditionalMeanRegular.integrableOn_mul_f [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (Set.range h)) (θ : Θ) :
    IntegrableOn (fun y ↦ h y * f y θ) A μ := by
  obtain ⟨B, _, hB⟩ := hh_bdd.exists_pos_norm_le
  have hf_int : IntegrableOn (fun y ↦ f y θ) A μ := hCond.integrableOn_f hA θ
  have haesm : AEStronglyMeasurable (fun y ↦ h y * f y θ) (μ.restrict A) :=
    (hh_cont.continuousOn.aestronglyMeasurable hA).mul hf_int.aestronglyMeasurable
  refine (hf_int.norm.const_mul B).mono' haesm ?_
  refine ae_restrict_of_forall_mem hA fun y _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB (h y) (mem_range_self y)) (norm_nonneg (f y θ))

/-- Helper: uniform bound `‖condResponseMean μ f A h θ‖ ≤ B` when `‖h y‖ ≤ B` for all `y`. -/
private lemma IsConditionalMeanRegular.norm_condResponseMean_le [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A)
    {h : Y → ℝ} (hh_cont : Continuous h) {B : ℝ} (hB : ∀ y, ‖h y‖ ≤ B) (θ : Θ) :
    ‖condResponseMean μ f A h θ‖ ≤ B := by
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  have hpos : 0 < responseProb μ f A θ := hCond.responseProb_pos hA hμA θ
  have hf_nonneg : ∀ y ∈ A, 0 ≤ f y θ := fun y hy ↦ hc_pos.le.trans (hc y hy θ)
  have hbdd : Bornology.IsBounded (Set.range h) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa using hB y
  have h_int_trunc : IntegrableOn (fun y ↦ truncatedDensity μ f A y θ) A μ :=
    (integrable_truncatedDensity hA (hCond.integrableOn_f hA θ)).integrableOn
  have h_int_prod : IntegrableOn (fun y ↦ h y * truncatedDensity μ f A y θ) A μ := by
    have heq : EqOn (fun y ↦ (h y * f y θ) / responseProb μ f A θ)
        (fun y ↦ h y * truncatedDensity μ f A y θ) A := fun y hy ↦ by
      dsimp only
      rw [truncatedDensity_of_mem hy, mul_div_assoc]
    have hdiv : IntegrableOn (fun y ↦ (h y * f y θ) / responseProb μ f A θ) A μ :=
      (hCond.integrableOn_mul_f hA hh_cont hbdd θ).div_const _
    exact hdiv.congr_fun heq hA
  calc ‖condResponseMean μ f A h θ‖
      = ‖∫ y in A, h y * truncatedDensity μ f A y θ ∂μ‖ := rfl
    _ ≤ ∫ y in A, ‖h y * truncatedDensity μ f A y θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in A, B * truncatedDensity μ f A y θ ∂μ := by
        refine setIntegral_mono_on h_int_prod.norm (h_int_trunc.const_mul B) hA fun y hy ↦ ?_
        have ht_nn : 0 ≤ truncatedDensity μ f A y θ := truncatedDensity_nonneg hf_nonneg y
        rw [norm_mul, Real.norm_of_nonneg ht_nn]
        exact mul_le_mul_of_nonneg_right (hB y) ht_nn
    _ = B * ∫ y in A, truncatedDensity μ f A y θ ∂μ := integral_const_mul B _
    _ = B := by rw [setIntegral_truncatedDensity_eq_one hA hpos, mul_one]

/-- Under `IsConditionalMeanRegular` and `0 < μ A`, the target functional `η` has bounded range. -/
theorem IsConditionalMeanRegular.isBounded_range_eta [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) :
    Bornology.IsBounded (Set.range η) := by
  obtain ⟨h, hh_cont, hh_bdd, hη⟩ := hCond.exists_condMean
  obtain ⟨B, _, hB⟩ := hh_bdd.exists_pos_norm_le
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨B, ?_⟩
  rintro _ ⟨θ, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, hη θ]
  exact hCond.norm_condResponseMean_le hA hμA hh_cont (fun y ↦ hB (h y) (mem_range_self y)) θ

/-- Under `IsConditionalMeanRegular` and `0 < μ A`, the target functional `η` is uniformly
continuous on `Θ`. -/
theorem IsConditionalMeanRegular.uniformContinuous_eta [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) :
    UniformContinuous η := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨h, hh_cont, hh_bdd, hη⟩ := hCond.exists_condMean
    obtain ⟨B, hB_pos, hB⟩ := hh_bdd.exists_pos_norm_le
    have hBy : ∀ y, ‖h y‖ ≤ B := fun y ↦ hB (h y) (mem_range_self y)
    obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
    have hμ_top : μ A < ⊤ := hCond.measure_lt_top hA
    have hμ_real_pos : 0 < μ.real A := ENNReal.toReal_pos hμA.ne' hμ_top.ne
    rw [(𝓤 Θ).basis_sets.uniformContinuous_iff Metric.uniformity_basis_dist]
    intro ε hε
    set C_scale : ℝ := 2 * B * μ.real A / δ
    have hC_pos : 0 < C_scale := div_pos (mul_pos (mul_pos two_pos hB_pos) hμ_real_pos) hδ_pos
    set ε₀ : ℝ := ε / (2 * C_scale)
    have hε₀_pos : 0 < ε₀ := div_pos hε (mul_pos two_pos hC_pos)
    have huc := (((𝓤 Y).basis_sets.uniformity_prod (𝓤 Θ).basis_sets).uniformContinuousOn_iff
      Metric.uniformity_basis_dist).mp hCond.uniformContinuousOn
    obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hUV⟩ := huc ε₀ hε₀_pos
    refine ⟨V, hV, fun θ₁ θ₂ hθ ↦ ?_⟩
    have hf_diff : ∀ y ∈ A, ‖f y θ₁ - f y θ₂‖ ≤ ε₀ := fun y hy ↦ by
      have hdist : dist (f y θ₁) (f y θ₂) < ε₀ :=
        hUV (y, θ₁) ⟨hy, mem_univ θ₁⟩ (y, θ₂) ⟨hy, mem_univ θ₂⟩ ⟨refl_mem_uniformity hU, hθ⟩
      exact (Real.dist_eq (f y θ₁) (f y θ₂) ▸ hdist).le
    have hD₁_pos : 0 < responseProb μ f A θ₁ := lt_of_lt_of_le hδ_pos (hδ θ₁)
    have hD₂_pos : 0 < responseProb μ f A θ₂ := lt_of_lt_of_le hδ_pos (hδ θ₂)
    have hD_diff : ‖responseProb μ f A θ₂ - responseProb μ f A θ₁‖ ≤ ε₀ * μ.real A := by
      have hsub : responseProb μ f A θ₂ - responseProb μ f A θ₁ =
          ∫ y in A, (f y θ₂ - f y θ₁) ∂μ :=
        (integral_sub (hCond.integrableOn_f hA θ₂) (hCond.integrableOn_f hA θ₁)).symm
      rw [hsub]
      calc ‖∫ y in A, (f y θ₂ - f y θ₁) ∂μ‖
          ≤ ∫ y in A, ‖f y θ₂ - f y θ₁‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in A, ε₀ ∂μ := by
            refine setIntegral_mono_on
              ((hCond.integrableOn_f hA θ₂).sub (hCond.integrableOn_f hA θ₁)).norm
              (integrableOn_const hμ_top.ne) hA fun y hy ↦ ?_
            rw [norm_sub_rev]
            exact hf_diff y hy
        _ = ε₀ * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    set N : Θ → ℝ := fun θ ↦ ∫ y in A, h y * f y θ ∂μ
    have hN_diff : ‖N θ₁ - N θ₂‖ ≤ B * ε₀ * μ.real A := by
      have hsub : N θ₁ - N θ₂ = ∫ y in A, h y * (f y θ₁ - f y θ₂) ∂μ := by
        have h1 := hCond.integrableOn_mul_f hA hh_cont hh_bdd θ₁
        have h2 := hCond.integrableOn_mul_f hA hh_cont hh_bdd θ₂
        simpa only [mul_sub] using (integral_sub h1 h2).symm
      rw [hsub]
      have h_int_diff : IntegrableOn (fun y ↦ h y * (f y θ₁ - f y θ₂)) A μ :=
        ((hCond.integrableOn_mul_f hA hh_cont hh_bdd θ₁).sub
          (hCond.integrableOn_mul_f hA hh_cont hh_bdd θ₂)).congr
            (ae_of_all _ fun y ↦ (mul_sub (h y) (f y θ₁) (f y θ₂)).symm)
      calc ‖∫ y in A, h y * (f y θ₁ - f y θ₂) ∂μ‖
          ≤ ∫ y in A, ‖h y * (f y θ₁ - f y θ₂)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in A, B * ε₀ ∂μ := by
            refine setIntegral_mono_on h_int_diff.norm (integrableOn_const hμ_top.ne) hA
              fun y hy ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (hBy y) (hf_diff y hy) (norm_nonneg _) hB_pos.le
        _ = B * ε₀ * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hη₂_le : ‖N θ₂ / responseProb μ f A θ₂‖ ≤ B := by
      rw [← condResponseMean_eq_div hA]
      exact hCond.norm_condResponseMean_le hA hμA hh_cont hBy θ₂
    have halg : η θ₁ - η θ₂ =
        (N θ₁ - N θ₂) / responseProb μ f A θ₁ +
          (N θ₂ / responseProb μ f A θ₂) *
            ((responseProb μ f A θ₂ - responseProb μ f A θ₁) / responseProb μ f A θ₁) := by
      rw [hη θ₁, hη θ₂, condResponseMean_eq_div hA, condResponseMean_eq_div hA]
      have h1 : responseProb μ f A θ₁ ≠ 0 := hD₁_pos.ne'
      have h2 : responseProb μ f A θ₂ ≠ 0 := hD₂_pos.ne'
      field_simp
      ring
    rw [mem_ofPred, Real.dist_eq, ← Real.norm_eq_abs, halg]
    calc ‖(N θ₁ - N θ₂) / responseProb μ f A θ₁ +
            (N θ₂ / responseProb μ f A θ₂) *
              ((responseProb μ f A θ₂ - responseProb μ f A θ₁) / responseProb μ f A θ₁)‖
        ≤ ‖(N θ₁ - N θ₂) / responseProb μ f A θ₁‖ +
            ‖(N θ₂ / responseProb μ f A θ₂) *
              ((responseProb μ f A θ₂ - responseProb μ f A θ₁) / responseProb μ f A θ₁)‖ :=
          norm_add_le _ _
      _ ≤ B * ε₀ * μ.real A / δ + B * (ε₀ * μ.real A / δ) := by
          gcongr
          · rw [norm_div, Real.norm_of_nonneg hD₁_pos.le]
            exact div_le_div₀ (by positivity) hN_diff hδ_pos (hδ θ₁)
          · rw [norm_mul]
            refine mul_le_mul hη₂_le ?_ (norm_nonneg _) hB_pos.le
            rw [norm_div, Real.norm_of_nonneg hD₁_pos.le]
            exact div_le_div₀ (by positivity) hD_diff hδ_pos (hδ θ₁)
      _ = C_scale * ε₀ := by
          dsimp only [C_scale]
          ring
      _ = ε / 2 := by
          dsimp only [ε₀]
          field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    exact uniformContinuous_of_const fun θ₁ _ ↦ isEmptyElim θ₁

/-- Under `IsConditionalMeanRegular` and `0 < μ A`, the target functional `η` is continuous on
`Θ`. -/
theorem IsConditionalMeanRegular.continuous_eta [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hA : MeasurableSet A) (hμA : 0 < μ A) :
    Continuous η :=
  (hCond.uniformContinuous_eta hA hμA).continuous

end ConditionalMeanRegular

/-! ### Joint measurability, Fubini representation, and equicontinuity on compacts -/

section MixtureEquicontinuity

variable {Y Θ : Type*} [MeasurableSpace Y] [UniformSpace Y] [UniformSpace Θ] [MeasurableSpace Θ]

/-- Under `IsConditionalMeanRegular`, `responseProb μ f A : Θ → ℝ` is measurable whenever
`f.uncurry` is jointly measurable and `A` is measurable (using `μ A < ⊤` when `Θ` is nonempty). -/
theorem IsConditionalMeanRegular.measurable_responseProb
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry) (hA : MeasurableSet A) :
    Measurable (responseProb μ f A) := by
  by_cases hΘ : Nonempty Θ
  · have hμA : μ A < ⊤ := hCond.measure_lt_top hA
    have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hμA⟩
    exact (hf.stronglyMeasurable.integral_prod_left (μ := μ.restrict A)).measurable
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    intro s _
    rw [Set.eq_empty_of_isEmpty (responseProb μ f A ⁻¹' s)]
    exact MeasurableSet.empty

/-- Joint measurability of `(y, θ) ↦ truncatedDensity μ f A y θ` on `Y × Θ` under
`IsConditionalMeanRegular` when `f.uncurry` is jointly measurable and `A` is measurable. -/
theorem IsConditionalMeanRegular.measurable_truncatedDensity_uncurry
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry) (hA : MeasurableSet A) :
    Measurable (truncatedDensity μ f A).uncurry := by
  have hprob : Measurable (responseProb μ f A) := hCond.measurable_responseProb hf hA
  have hdiv : Measurable (fun p : Y × Θ ↦ f p.1 p.2 / responseProb μ f A p.2) :=
    hf.div (hprob.comp measurable_snd)
  have heq : (truncatedDensity μ f A).uncurry =
      (A ×ˢ (Set.univ : Set Θ)).indicator (fun p : Y × Θ ↦ f p.1 p.2 / responseProb μ f A p.2) := by
    ext ⟨y, θ⟩
    by_cases hy : y ∈ A <;> simp [Function.uncurry, hy]
  rw [heq]
  exact hdiv.indicator (hA.prod MeasurableSet.univ)

/-- Integrability of `θ ↦ truncatedDensity μ f A y θ` under any mixing probability measure `G` on
`Θ` under `IsConditionalMeanRegular` and `0 < μ A`. -/
theorem IsConditionalMeanRegular.integrable_truncatedDensity_probMeasure [OpensMeasurableSpace Y]
    {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A) (y : Y) (G : ProbabilityMeasure Θ) :
    Integrable (fun θ ↦ truncatedDensity μ f A y θ) (G : Measure Θ) := by
  by_cases hy : y ∈ A
  · obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
    obtain ⟨M, hM⟩ := hCond.exists_upper_bound
    obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
    have hmeas : Measurable (fun θ ↦ truncatedDensity μ f A y θ) :=
      (hCond.measurable_truncatedDensity_uncurry hf hA).of_uncurry_left
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max M 1 / δ) (ae_of_all _ fun θ ↦ ?_)
    have hf_nn : 0 ≤ f y θ := hc_pos.le.trans (hc y hy θ)
    have ht_nn : 0 ≤ truncatedDensity μ f A y θ := truncatedDensity_nonneg
      (fun z hz ↦ hc_pos.le.trans (hc z hz θ)) y
    rw [Real.norm_of_nonneg ht_nn, truncatedDensity_of_mem hy]
    calc f y θ / responseProb μ f A θ
        ≤ f y θ / δ := div_le_div_of_nonneg_left hf_nn hδ_pos (hδ θ)
      _ ≤ max M 1 / δ := div_le_div_of_nonneg_right ((hM y hy θ).trans (le_max_left M 1)) hδ_pos.le
  · simp_rw [truncatedDensity_of_notMem hy]
    exact integrable_zero _ _ _

/-- Fubini representation of the mixture mean `∫ θ, η θ ∂G` as the `A`-integral of `h y` against
the truncated mixture density `∫ θ, truncatedDensity μ f A y θ ∂G`. -/
theorem IsConditionalMeanRegular.integral_eta_eq_setIntegral
    [OpensMeasurableSpace Y] {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (Set.range h))
    (hη : ∀ θ : Θ, η θ = condResponseMean μ f A h θ) (G : ProbabilityMeasure Θ) :
    ∫ θ, η θ ∂(G : Measure Θ) =
      ∫ y in A, h y * (∫ θ, truncatedDensity μ f A y θ ∂(G : Measure Θ)) ∂μ := by
  have hΘ : Nonempty Θ := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have h0 : (G : Measure Θ) Set.univ = 0 := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set Θ), measure_empty]
    exact one_ne_zero ((measure_univ (μ := (G : Measure Θ))).symm.trans h0)
  have hμ_top : μ A < ⊤ := hCond.measure_lt_top hA
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hμ_top⟩
  obtain ⟨B, hB_pos, hB⟩ := hh_bdd.exists_pos_norm_le
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨M, hM⟩ := hCond.exists_upper_bound
  obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
  let F : Y → Θ → ℝ := fun y θ ↦ h y * truncatedDensity μ f A y θ
  have hprod_meas : Measurable F.uncurry :=
    (hh_cont.measurable.comp measurable_fst).mul (hCond.measurable_truncatedDensity_uncurry hf hA)
  have hprod_int : Integrable F.uncurry ((μ.restrict A).prod (G : Measure Θ)) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (B * (max M 1 / δ)) ?_
    have haeA : ∀ᵐ p : Y × Θ ∂(μ.restrict A).prod (G : Measure Θ), p.1 ∈ A := by
      rw [ae_iff]
      have hset : {p : Y × Θ | ¬p.1 ∈ A} = Aᶜ ×ˢ (Set.univ : Set Θ) := by
        ext ⟨y, θ⟩
        simp
      rw [hset, Measure.prod_prod, Measure.restrict_apply hA.compl, compl_inter_self,
        measure_empty, zero_mul]
    filter_upwards [haeA] with ⟨y, θ⟩ (hy : y ∈ A)
    have hf_nn : 0 ≤ f y θ := hc_pos.le.trans (hc y hy θ)
    have ht_nn : 0 ≤ truncatedDensity μ f A y θ :=
      truncatedDensity_nonneg (fun z hz ↦ hc_pos.le.trans (hc z hz θ)) y
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Real.norm_of_nonneg ht_nn, truncatedDensity_of_mem hy]
    refine mul_le_mul (hB (h y) (mem_range_self y)) ?_
      (div_nonneg hf_nn (hδ_pos.trans_le (hδ θ)).le) hB_pos.le
    calc f y θ / responseProb μ f A θ
        ≤ f y θ / δ := div_le_div_of_nonneg_left hf_nn hδ_pos (hδ θ)
      _ ≤ max M 1 / δ := div_le_div_of_nonneg_right ((hM y hy θ).trans (le_max_left M 1)) hδ_pos.le
  calc ∫ θ, η θ ∂(G : Measure Θ)
      = ∫ θ, (∫ y in A, F y θ ∂μ) ∂(G : Measure Θ) :=
        integral_congr_ae (ae_of_all _ fun θ ↦ hη θ)
    _ = ∫ y in A, (∫ θ, F y θ ∂(G : Measure Θ)) ∂μ :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ y in A, h y * (∫ θ, truncatedDensity μ f A y θ ∂(G : Measure Θ)) ∂μ :=
        setIntegral_congr_fun hA fun y _ ↦ integral_const_mul (h y) _

/-- Uniform equicontinuity of the weighted truncated mixture density
`y ↦ h y * ∫ θ, truncatedDensity μ f A y θ ∂G` on any compact subset `C ⊆ A` uniformly across all
mixing probability distributions `G : ProbabilityMeasure Θ`. -/
theorem IsConditionalMeanRegular.exists_entourage_abs_mul_integral_truncatedDensity_sub_lt
    [OpensMeasurableSpace Y] {μ : Measure Y} {f : Y → Θ → ℝ} {A : Set Y} {η : Θ → ℝ}
    (hCond : IsConditionalMeanRegular μ f A η) (hf : Measurable f.uncurry)
    (hA : MeasurableSet A) (hμA : 0 < μ A)
    {h : Y → ℝ} (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (Set.range h))
    {C : Set Y} (hC : IsCompact C) (hCA : C ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓤 Y, IsOpen U ∧ SetRel.IsSymm U ∧
      ∀ y ∈ C, ∀ y' ∈ C, (y, y') ∈ U → ∀ G : ProbabilityMeasure Θ,
        |(h y * ∫ θ, truncatedDensity μ f A y θ ∂(G : Measure Θ)) -
          (h y' * ∫ θ, truncatedDensity μ f A y' θ ∂(G : Measure Θ))| < ε := by
  obtain ⟨B, hB_pos, hB⟩ := hh_bdd.exists_pos_norm_le
  have hBy : ∀ z, |h z| ≤ B := fun z ↦ by
    simpa only [Real.norm_eq_abs] using hB (h z) (mem_range_self z)
  obtain ⟨c, hc_pos, hc⟩ := hCond.exists_pos_lower_bound
  obtain ⟨M, hM⟩ := hCond.exists_upper_bound
  obtain ⟨δ, hδ_pos, hδ⟩ := hCond.exists_pos_le_responseProb hA hμA
  set K₀ : ℝ := max M 1 / δ
  have hK₀_pos : 0 < K₀ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hδ_pos
  set ε₁ : ℝ := (ε / 3) * δ / B
  have hε₁_pos : 0 < ε₁ := div_pos (mul_pos (by linarith) hδ_pos) hB_pos
  have huc_f := (((𝓤 Y).basis_sets.uniformity_prod (𝓤 Θ).basis_sets).uniformContinuousOn_iff
    Metric.uniformity_basis_dist).mp hCond.uniformContinuousOn
  obtain ⟨⟨U₁, V₁⟩, ⟨hU₁, hV₁⟩, hUV₁⟩ := huc_f ε₁ hε₁_pos
  set ε₂ : ℝ := (ε / 3) / K₀
  have hε₂_pos : 0 < ε₂ := div_pos (by linarith) hK₀_pos
  have huc_h := ((𝓤 Y).basis_sets.uniformContinuousOn_iff Metric.uniformity_basis_dist).mp
    (hC.uniformContinuousOn_of_continuous hh_cont.continuousOn)
  obtain ⟨U₂, hU₂, hU₂_dist⟩ := huc_h ε₂ hε₂_pos
  obtain ⟨U, ⟨hU_mem, hU_open, hU_symm⟩, hU_sub⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp (Filter.inter_mem hU₁ hU₂)
  refine ⟨U, hU_mem, hU_open, hU_symm, fun y hyC y' hy'C hyy' G ↦ ?_⟩
  have hyA : y ∈ A := hCA hyC
  have hy'A : y' ∈ A := hCA hy'C
  obtain ⟨hyU₁, hyU₂⟩ := hU_sub hyy'
  set ψ : Y → ℝ := fun z ↦ ∫ θ, truncatedDensity μ f A z θ ∂(G : Measure Θ)
  have hψ_bound : |ψ y'| ≤ K₀ := by
    have h_int := hCond.integrable_truncatedDensity_probMeasure hf hA hμA y' G
    rw [← Real.norm_eq_abs]
    calc ‖∫ θ, truncatedDensity μ f A y' θ ∂(G : Measure Θ)‖
        ≤ ∫ θ, ‖truncatedDensity μ f A y' θ‖ ∂(G : Measure Θ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, K₀ ∂(G : Measure Θ) := by
          refine integral_mono h_int.norm (integrable_const K₀) fun θ ↦ ?_
          have hf_nn : 0 ≤ f y' θ := hc_pos.le.trans (hc y' hy'A θ)
          have ht_nn : 0 ≤ truncatedDensity μ f A y' θ :=
            truncatedDensity_nonneg (fun z hz ↦ hc_pos.le.trans (hc z hz θ)) y'
          rw [Real.norm_of_nonneg ht_nn, truncatedDensity_of_mem hy'A]
          calc f y' θ / responseProb μ f A θ
              ≤ f y' θ / δ := div_le_div_of_nonneg_left hf_nn hδ_pos (hδ θ)
            _ ≤ max M 1 / δ :=
              div_le_div_of_nonneg_right ((hM y' hy'A θ).trans (le_max_left M 1)) hδ_pos.le
      _ = K₀ := by simp
  have hψ_diff : |ψ y - ψ y'| ≤ ε₁ / δ := by
    have h_int_y := hCond.integrable_truncatedDensity_probMeasure hf hA hμA y G
    have h_int_y' := hCond.integrable_truncatedDensity_probMeasure hf hA hμA y' G
    have hsub : ψ y - ψ y' =
        ∫ θ, (truncatedDensity μ f A y θ - truncatedDensity μ f A y' θ) ∂(G : Measure Θ) :=
      (integral_sub h_int_y h_int_y').symm
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖∫ θ, (truncatedDensity μ f A y θ - truncatedDensity μ f A y' θ) ∂(G : Measure Θ)‖
        ≤ ∫ θ, ‖truncatedDensity μ f A y θ - truncatedDensity μ f A y' θ‖ ∂(G : Measure Θ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ε₁ / δ ∂(G : Measure Θ) := by
          refine integral_mono (h_int_y.sub h_int_y').norm (integrable_const _) fun θ ↦ ?_
          have hpos : 0 < responseProb μ f A θ := hCond.responseProb_pos hA hμA θ
          have hf_lt : dist (f y θ) (f y' θ) < ε₁ :=
            hUV₁ (y, θ) ⟨hyA, mem_univ θ⟩ (y', θ) ⟨hy'A, mem_univ θ⟩
              ⟨hyU₁, refl_mem_uniformity hV₁⟩
          have hf_le : |f y θ - f y' θ| ≤ ε₁ := (Real.dist_eq (f y θ) (f y' θ) ▸ hf_lt).le
          rw [truncatedDensity_of_mem hyA, truncatedDensity_of_mem hy'A, ← sub_div, norm_div,
            Real.norm_eq_abs, Real.norm_of_nonneg hpos.le]
          exact div_le_div₀ hε₁_pos.le hf_le hδ_pos (hδ θ)
      _ = ε₁ / δ := by simp
  have hh_diff : |h y - h y'| ≤ ε₂ := by
    have hh_lt : dist (h y) (h y') < ε₂ := hU₂_dist y hyC y' hy'C hyU₂
    exact (Real.dist_eq (h y) (h y') ▸ hh_lt).le
  have hsplit : h y * ψ y - h y' * ψ y' = h y * (ψ y - ψ y') + (h y - h y') * ψ y' := by ring
  rw [hsplit]
  calc |h y * (ψ y - ψ y') + (h y - h y') * ψ y'|
      ≤ |h y * (ψ y - ψ y')| + |(h y - h y') * ψ y'| := abs_add_le _ _
    _ = |h y| * |ψ y - ψ y'| + |h y - h y'| * |ψ y'| := by rw [abs_mul, abs_mul]
    _ ≤ B * (ε₁ / δ) + ε₂ * K₀ := by
        have hByy : |h y| ≤ B := hBy y
        gcongr
    _ = ε / 3 + ε / 3 := by
        have h1 : B * (ε₁ / δ) = ε / 3 := by
          dsimp only [ε₁]
          field_simp [hB_pos.ne', hδ_pos.ne']
        have h2 : ε₂ * K₀ = ε / 3 := by
          dsimp only [ε₂]
          field_simp [hK₀_pos.ne']
        rw [h1, h2]
    _ < ε := by linarith

end MixtureEquicontinuity

end Papers.arxiv_2511_15373
