module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Xu, Wei Zhao, "Privacy-Constrained
   Signals", arXiv:2511.21196 (v1), https://arxiv.org/abs/2511.21196. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.21196/README.md.
-/

public import Papers.arxiv_2511_21196.PosteriorMeanPrivacy

/-!
# Counterexample for Proposition 3 Frontier Attainment (`arXiv:2511.21196v1`)

This module formalizes a compiling counterexample on a canonical 4-state carrier `Θ = Fin 4`
for Erratum 4 (`Proposition \ref{prp:expectation}`, item `(2)`, `pcs.tex`, lines 521–524 &
Appendix A.2, lines 795–796):

- `prop3Stat`: the one-dimensional privacy statistic `f = ![-2, 0, 1, 2]` on `Θ = Fin 4`.
- `prop3Prior`: the prior `(1/8) δ_{-2} + (5/8) δ_0 + (1/8) δ_1 + (1/8) δ_2`.
- `prop3KappaBar`: the upper-bound posterior-mean distribution
  `(1/2) δ_{-1/2} + (1/4) δ_{1/2} + (1/4) δ_1`, which satisfies `prop3KappaBar ≤_{cx} μ₀^θ.map f`.
- `prop3Gamma`: the belief distribution `(1/4) δ_{ν_b} + (1/2) δ_{δ_0} + (1/4) δ_{ν_c}` with
  barycenter `prop3Prior`, where `ν_b = (1/2) δ_{-2} + (1/2) δ_1` (mean `-1/2`) and
  `ν_c = (1/2) δ_0 + (1/2) δ_2` (mean `1`).
- `counterexample_prop3_frontier_attainment`: proves that `prop3Gamma` lies in the Blackwell
  frontier `frontier (posteriorMeanPermissibleSet ...)`, even though
  `κ_{prop3Gamma} = (1/4) δ_{-1/2} + (1/2) δ_0 + (1/4) δ_1 ≠ prop3KappaBar`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_21196

section Proposition3Counterexample

private lemma diracProba_toMeasure_fin4 (x : Fin 4) :
    (diracProba x : Measure (Fin 4)) = Measure.dirac x := rfl

/-- One-dimensional privacy statistic `f : Fin 4 → ℝ` taking values `-2, 0, 1, 2`. -/
def prop3Stat : Fin 4 → ℝ := ![(-2 : ℝ), 0, 1, 2]

lemma prop3Stat_bdd : ∃ C : ℝ, ∀ θ : Fin 4, |prop3Stat θ| ≤ C :=
  ⟨2, fun i ↦ by fin_cases i <;> norm_num [prop3Stat]⟩

/-- Prior distribution `(1/8) δ_{-2} + (5/8) δ_0 + (1/8) δ_1 + (1/8) δ_2` on `Fin 4`. -/
def prop3Prior : ProbabilityMeasure (Fin 4) :=
  ⟨ENNReal.ofReal (1 / 8) • Measure.dirac 0 + ENNReal.ofReal (5 / 8) • Measure.dirac 1 +
      ENNReal.ofReal (1 / 8) • Measure.dirac 2 + ENNReal.ofReal (1 / 8) • Measure.dirac 3,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

/-- Upper-bound posterior-mean distribution `(1/2) δ_{-1/2} + (1/4) δ_{1/2} + (1/4) δ_1`, which
is a mean-preserving contraction of the prior distribution of `prop3Stat`. -/
def prop3KappaBar : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (1 / 2) +
      ENNReal.ofReal (1 / 4) • Measure.dirac 1,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

/-- Point-mass posterior `δ_0` (mean `0`). -/
def prop3BelA : ProbabilityMeasure (Fin 4) := diracProba 1

/-- Two-point posterior `(1/2) δ_{-2} + (1/2) δ_1` (mean `-1/2`). -/
def prop3BelB : ProbabilityMeasure (Fin 4) :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

/-- Two-point posterior `(1/2) δ_0 + (1/2) δ_2` (mean `1`). -/
def prop3BelC : ProbabilityMeasure (Fin 4) :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac 1 + ENNReal.ofReal (1 / 2) • Measure.dirac 3,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

/-- Belief distribution `(1/4) δ_{prop3BelB} + (1/2) δ_{prop3BelA} + (1/4) δ_{prop3BelC}`. -/
def prop3Gamma : ProbabilityMeasure (ProbabilityMeasure (Fin 4)) :=
  ⟨ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
      ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
      ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

private lemma prop3_integral_three_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x₁ x₂ x₃ : α) (w₁ w₂ w₃ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (g : α → ℝ) :
    ∫ z, g z ∂(ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ +
        ENNReal.ofReal w₃ • Measure.dirac x₃) =
      w₁ * g x₁ + w₂ * g x₂ + w₃ * g x₃ := by
  have hi1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable g (ENNReal.ofReal w₃ • Measure.dirac x₃) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃]

private lemma prop3_integral_four_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x₁ x₂ x₃ x₄ : α) (w₁ w₂ w₃ w₄ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (g : α → ℝ) :
    ∫ z, g z ∂(ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ +
        ENNReal.ofReal w₃ • Measure.dirac x₃ +
        ENNReal.ofReal w₄ • Measure.dirac x₄) =
      w₁ * g x₁ + w₂ * g x₂ + w₃ * g x₃ + w₄ * g x₄ := by
  have hi1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable g (ENNReal.ofReal w₃ • Measure.dirac x₃) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi4 : Integrable g (ENNReal.ofReal w₄ • Measure.dirac x₄) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi1.add_measure hi2).add_measure hi3) hi4,
    integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂,
    ENNReal.toReal_ofReal hw₃, ENNReal.toReal_ofReal hw₄]

private lemma prop3_integral_two_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x₁ x₂ : α) (w₁ w₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (g : α → ℝ) :
    ∫ z, g z ∂(ENNReal.ofReal w₁ • Measure.dirac x₁ + ENNReal.ofReal w₂ • Measure.dirac x₂) =
      w₁ * g x₁ + w₂ * g x₂ := by
  have hi1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma prop3_posteriorMean_eq :
    posteriorMean prop3Stat prop3BelA = 0 ∧
    posteriorMean prop3Stat prop3BelB = -1 / 2 ∧
    posteriorMean prop3Stat prop3BelC = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change ∫ z, prop3Stat z ∂(prop3BelA : Measure (Fin 4)) = 0
    simp [prop3BelA, diracProba_toMeasure_fin4, prop3Stat]
  · change ∫ z, prop3Stat z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 2) • Measure.dirac 2) = -1 / 2
    rw [prop3_integral_two_dirac _ _ _ _ (by norm_num) (by norm_num)]
    norm_num [prop3Stat]
  · change ∫ z, prop3Stat z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
      ENNReal.ofReal (1 / 2) • Measure.dirac 3) = 1
    rw [prop3_integral_two_dirac _ _ _ _ (by norm_num) (by norm_num)]
    norm_num [prop3Stat]

private lemma prop3_isTwoPoint :
    IsTwoPointStatisticBelief prop3Stat prop3BelB ∧
    IsTwoPointStatisticBelief prop3Stat prop3BelC := by
  refine ⟨Or.inr ⟨0, 2, by norm_num [prop3Stat], 1 / 2, by norm_num, by norm_num,
      by norm_num [prop3BelB]⟩,
    Or.inr ⟨1, 3, by norm_num [prop3Stat], 1 / 2, by norm_num, by norm_num,
      by norm_num [prop3BelC]⟩⟩

private lemma prop3_integrable_three_dirac (x₁ x₂ x₃ : ℝ) (w₁ w₂ w₃ : ℝ) (g : ℝ → ℝ) :
    Integrable g (ENNReal.ofReal w₁ • Measure.dirac x₁ +
      ENNReal.ofReal w₂ • Measure.dirac x₂ +
      ENNReal.ofReal w₃ • Measure.dirac x₃) :=
  (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- **Counterexample for Erratum 4 (`Proposition \ref{prp:expectation}`, item `(2)`, `pcs.tex`,
lines 521–524 & Appendix A.2, lines 795–796)**: on `Θ = Fin 4` (`prop3Stat = ![-2, 0, 1, 2]`),
`prop3Gamma` has barycenter `prop3Prior`, `prop3KappaBar` is a mean-preserving contraction of the
prior statistic distribution `(prop3Prior : Measure (Fin 4)).map prop3Stat`, and `prop3Gamma` lies
in the Blackwell frontier `frontier (posteriorMeanPermissibleSet ...)`, yet
`posteriorMeanDist ... prop3Gamma ≠ prop3KappaBar`. -/
theorem counterexample_prop3_frontier_attainment :
    TauCeti.Probability.samplingKernel (Fin 4) ∘ₘ
        (prop3Gamma : Measure (ProbabilityMeasure (Fin 4))) =
      (prop3Prior : Measure (Fin 4)) ∧
    ConvexOrder (prop3KappaBar : Measure ℝ)
      ((prop3Prior : Measure (Fin 4)).map prop3Stat) ∧
    prop3Gamma ∈ frontier
      (posteriorMeanPermissibleSet
        prop3Stat (measurable_of_countable prop3Stat) prop3Stat_bdd prop3KappaBar) ∧
    posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat) prop3Stat_bdd prop3Gamma ≠
      prop3KappaBar := by
  have hm := prop3_posteriorMean_eq
  have h_bary : TauCeti.Probability.samplingKernel (Fin 4) ∘ₘ
      (prop3Gamma : Measure (ProbabilityMeasure (Fin 4))) =
      (prop3Prior : Measure (Fin 4)) := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton i)
      (TauCeti.Probability.samplingKernel _).aemeasurable]
    change ∫⁻ ν, TauCeti.Probability.samplingKernel (Fin 4) ν {i} ∂(
        ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
        ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
        ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC) =
      (prop3Prior : Measure (Fin 4)) {i}
    have h_mc := (TauCeti.Probability.samplingKernel (Fin 4)).measurable_coe
      (measurableSet_singleton i)
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ h_mc,
      lintegral_dirac' _ h_mc, lintegral_dirac' _ h_mc]
    simp only [TauCeti.Probability.samplingKernel_apply, smul_eq_mul]
    fin_cases i <;>
      · simp only [prop3BelA, prop3BelB, prop3BelC, prop3Prior, diracProba_toMeasure_fin4,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        norm_num
        rw [← ENNReal.ofReal_mul (by norm_num)]
        try rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have h_prior_cx : ConvexOrder (prop3KappaBar : Measure ℝ)
      ((prop3Prior : Measure (Fin 4)).map prop3Stat) := by
    refine convexOrder_iff_forall_lipschitz.mpr
      ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩,
       hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · exact prop3_integrable_three_dirac _ _ _ _ _ _ id
    · rw [integrable_map_measure aestronglyMeasurable_id
        (measurable_of_countable prop3Stat).aemeasurable]
      exact Integrable.of_finite
    · intro _ φ hφ_conv hφ_lip
      rw [integral_map (measurable_of_countable prop3Stat).aemeasurable
        hφ_lip.continuous.aestronglyMeasurable]
      change ∫ z, φ z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1) ≤
        ∫ i, φ (prop3Stat i) ∂(ENNReal.ofReal (1 / 8) • Measure.dirac 0 +
          ENNReal.ofReal (5 / 8) • Measure.dirac 1 +
          ENNReal.ofReal (1 / 8) • Measure.dirac 2 +
          ENNReal.ofReal (1 / 8) • Measure.dirac 3)
      rw [prop3_integral_three_dirac _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
        prop3_integral_four_dirac _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]
      have h1 := hφ_conv.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ))
        (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) + 3 / 4 = 1)
      have h2 := hφ_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have h3 := hφ_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at h1 h2 h3
      have he1 : (1 / 4 : ℝ) * (-2) + (3 / 4) * 0 = -1 / 2 := by norm_num
      have he2 : (1 / 2 : ℝ) * 0 + (1 / 2) * 1 = 1 / 2 := by norm_num
      have he3 : (1 / 2 : ℝ) * 0 + (1 / 2) * 2 = 1 := by norm_num
      rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
      have hs0 : prop3Stat 0 = -2 := rfl
      have hs1 : prop3Stat 1 = 0 := rfl
      have hs2 : prop3Stat 2 = 1 := rfl
      have hs3 : prop3Stat 3 = 2 := rfl
      rw [hs0, hs1, hs2, hs3]
      linarith
  have h_dist_gamma : (posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat)
      prop3Stat_bdd prop3Gamma : Measure ℝ) =
      ENNReal.ofReal (1 / 4) • Measure.dirac (-1 / 2) +
        ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 4) • Measure.dirac 1 := by
    rw [posteriorMeanDist_coe]
    change (ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
        ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
        ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC).map (posteriorMean prop3Stat) = _
    have hφm := measurable_posteriorMean _ (measurable_of_countable prop3Stat) prop3Stat_bdd
    rw [Measure.map_add _ _ hφm, Measure.map_add _ _ hφm,
      Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hφm, Measure.map_dirac' hφm, Measure.map_dirac' hφm,
      hm.1, hm.2.1, hm.2.2] <;> exact hφm.aemeasurable
  have h_mem : prop3Gamma ∈
      posteriorMeanPermissibleSet
        prop3Stat (measurable_of_countable prop3Stat) prop3Stat_bdd prop3KappaBar := by
    change ConvexOrder (posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat)
      prop3Stat_bdd prop3Gamma : Measure ℝ) (prop3KappaBar : Measure ℝ)
    rw [h_dist_gamma]
    have hprob_g : IsProbabilityMeasure
        (ENNReal.ofReal (1 / 4) • Measure.dirac (-1 / 2 : ℝ) +
          ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1) :=
      ⟨by
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num⟩
    refine convexOrder_iff_forall_lipschitz.mpr
      ⟨hasFiniteFirstMoment_iff.mpr ⟨hprob_g, ?_⟩,
       hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · exact prop3_integrable_three_dirac _ _ _ _ _ _ id
    · exact prop3_integrable_three_dirac _ _ _ _ _ _ id
    · intro _ φ hφ_conv _
      change ∫ z, φ z ∂(ENNReal.ofReal (1 / 4) • Measure.dirac (-1 / 2) +
          ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1) ≤
        ∫ z, φ z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1)
      rw [prop3_integral_three_dirac _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
        prop3_integral_three_dirac _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
      have h0 := hφ_conv.2 (Set.mem_univ (-1 / 2 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at h0
      have he0 : (1 / 2 : ℝ) * (-1 / 2) + (1 / 2) * (1 / 2) = 0 := by norm_num
      rw [he0] at h0
      linarith
  have h_ne : posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat)
      prop3Stat_bdd prop3Gamma ≠ prop3KappaBar := by
    intro heq
    have h0 := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) {0}) heq
    rw [h_dist_gamma] at h0
    simp only [prop3KappaBar, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at h0
    norm_num at h0
  refine ⟨h_bary, h_prior_cx, ⟨h_mem, ?_⟩, h_ne⟩
  rintro ⟨γ', hγ'_mem, hdom, h_not_rev⟩
  rcases hdom with ⟨K, ⟨hK_markov, hK_bary⟩, hγ'_eq⟩
  have h_atom : ∀ ν ∈ ({prop3BelB, prop3BelA, prop3BelC} : Set (ProbabilityMeasure (Fin 4))),
      TauCeti.Probability.samplingKernel (Fin 4) ∘ₘ K ν = (ν : Measure (Fin 4)) := by
    intro ν hν
    by_contra hne_b
    have hpos : (prop3Gamma : Measure (ProbabilityMeasure (Fin 4))) {ν} ≠ 0 := by
      change (ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
          ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
          ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC) {ν} ≠ 0
      rcases hν with rfl | rfl | rfl <;> simp
    exact hpos (measure_mono_null (fun x hx ↦ by rwa [hx]) (ae_iff.mp hK_bary))
  have h_K_A : K prop3BelA = Measure.dirac prop3BelA := by
    have h_bary_A := h_atom prop3BelA (by simp)
    ext U hU
    rw [Measure.dirac_apply' _ hU]
    have h_eval := congrArg (fun m : Measure (Fin 4) ↦ m {(1 : Fin 4)}ᶜ) h_bary_A
    rw [Measure.bind_apply (measurableSet_singleton (1 : Fin 4)).compl
      (TauCeti.Probability.samplingKernel _).aemeasurable] at h_eval
    have h_rhs0 : (prop3BelA : Measure (Fin 4)) {(1 : Fin 4)}ᶜ = 0 := by
      simp [prop3BelA, diracProba_toMeasure_fin4]
    rw [h_rhs0] at h_eval
    have h_eval' : ∫⁻ μ', (μ' : Measure (Fin 4)) {(1 : Fin 4)}ᶜ ∂(K prop3BelA) = 0 := by
      simpa [TauCeti.Probability.samplingKernel_apply] using h_eval
    have h_ae_dirac : ∀ᵐ μ' ∂(K prop3BelA), μ' = prop3BelA := by
      have h0 := (lintegral_eq_zero_iff
        ((Measure.measurable_coe (measurableSet_singleton (1 : Fin 4)).compl).comp
          measurable_subtype_coe)).mp h_eval'
      filter_upwards [h0] with μ' hμ'
      apply ProbabilityMeasure.toMeasure_injective
      ext S hS
      rw [prop3BelA, diracProba_toMeasure_fin4, Measure.dirac_apply' _ hS]
      by_cases h1S : (1 : Fin 4) ∈ S
      · rw [Set.indicator_of_mem h1S, Pi.one_apply]
        have hc := prob_compl_eq_one_sub (μ := (μ' : Measure (Fin 4))) hS
        have hSc0 : (μ' : Measure (Fin 4)) Sᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h1S)) hμ'
        rw [hSc0] at hc
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
      · rw [Set.indicator_of_notMem h1S]
        exact measure_mono_null (Set.subset_compl_singleton_iff.mpr h1S) hμ'
    by_cases hmem : prop3BelA ∈ U
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hUc0 : K prop3BelA Uᶜ = 0 :=
        measure_mono_null
          (show Uᶜ ⊆ {μ' : ProbabilityMeasure (Fin 4) | ¬μ' = prop3BelA} from
            fun μ' hμ' h_eq ↦ hμ' (h_eq ▸ hmem))
          (ae_iff.mp h_ae_dirac)
      have hc := prob_compl_eq_one_sub (μ := K prop3BelA) hU
      rw [hUc0] at hc
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
    · rw [Set.indicator_of_notMem hmem]
      exact measure_mono_null
        (show U ⊆ {μ' : ProbabilityMeasure (Fin 4) | ¬μ' = prop3BelA} from
          fun μ' hμ' h_eq ↦ hmem (h_eq ▸ hμ'))
        (ae_iff.mp h_ae_dirac)
  have h2_bdd : ∀ θ : Fin 4, |prop3Stat θ| ≤ 2 :=
    fun i ↦ by fin_cases i <;> norm_num [prop3Stat]
  let φL : ℝ → ℝ := fun x ↦ max 0 (-1 / 2 - x)
  let φR : ℝ → ℝ := fun x ↦ max 0 (x - 1)
  have h_le_L : ∫ z, φL z ∂(posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat)
      prop3Stat_bdd γ' : Measure ℝ) ≤ 0 := by
    have h_lip : LipschitzWith 1 φL :=
      ((LipschitzWith.const (0 : ℝ)).max
        ((LipschitzWith.const (-1 / 2 : ℝ)).sub LipschitzWith.id)).weaken (by norm_num)
    have h_conv : ConvexOn ℝ Set.univ φL :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        dsimp only [φL]; simp only [smul_eq_mul]
        exact max_le
          (by nlinarith [le_max_left (0 : ℝ) (-1 / 2 - x), le_max_left (0 : ℝ) (-1 / 2 - y)])
          (by nlinarith [le_max_right (0 : ℝ) (-1 / 2 - x), le_max_right (0 : ℝ) (-1 / 2 - y)])⟩
    have h0 := (convexOrder_iff_forall_lipschitz.mp hγ'_mem).2.2 1 φL h_conv h_lip
    have hR0 : ∫ z, φL z ∂(prop3KappaBar : Measure ℝ) = 0 := by
      change ∫ z, φL z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1) = 0
      rw [prop3_integral_three_dirac _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
      norm_num [φL]
    linarith
  have h_le_R : ∫ z, φR z ∂(posteriorMeanDist prop3Stat (measurable_of_countable prop3Stat)
      prop3Stat_bdd γ' : Measure ℝ) ≤ 0 := by
    have h_lip : LipschitzWith 1 φR :=
      ((LipschitzWith.const (0 : ℝ)).max
        (LipschitzWith.id.sub (LipschitzWith.const (1 : ℝ)))).weaken (by norm_num)
    have h_conv : ConvexOn ℝ Set.univ φR :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        dsimp only [φR]; simp only [smul_eq_mul]
        exact max_le (by nlinarith [le_max_left (0 : ℝ) (x - 1), le_max_left (0 : ℝ) (y - 1)])
          (by nlinarith [le_max_right (0 : ℝ) (x - 1), le_max_right (0 : ℝ) (y - 1)])⟩
    have h0 := (convexOrder_iff_forall_lipschitz.mp hγ'_mem).2.2 1 φR h_conv h_lip
    have hR0 : ∫ z, φR z ∂(prop3KappaBar : Measure ℝ) = 0 := by
      change ∫ z, φR z ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (1 / 2) +
          ENNReal.ofReal (1 / 4) • Measure.dirac 1) = 0
      rw [prop3_integral_three_dirac _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
      norm_num [φR]
    linarith
  have hφ_meas :=
    measurable_posteriorMean prop3Stat (measurable_of_countable prop3Stat) prop3Stat_bdd
  have h_supp_γ' : ∀ᵐ ν' ∂(γ' : Measure (ProbabilityMeasure (Fin 4))),
      -1 / 2 ≤ posteriorMean prop3Stat ν' ∧ posteriorMean prop3Stat ν' ≤ 1 := by
    have h_int_L' : Integrable (fun ν' ↦ φL (posteriorMean prop3Stat ν'))
        (γ' : Measure (ProbabilityMeasure (Fin 4))) :=
      Integrable.of_bound
        ((continuous_const.max (continuous_const.sub continuous_id)).measurable.comp
          hφ_meas).aestronglyMeasurable 3 (ae_of_all _ fun ν' ↦ by
            have hb := abs_le.mp (abs_posteriorMean_le h2_bdd ν')
            dsimp [φL]; rw [abs_of_nonneg (le_max_left _ _)]
            exact max_le (by norm_num) (by linarith [hb.1, hb.2]))
    have h_int_R' : Integrable (fun ν' ↦ φR (posteriorMean prop3Stat ν'))
        (γ' : Measure (ProbabilityMeasure (Fin 4))) :=
      Integrable.of_bound
        ((continuous_const.max (continuous_id.sub continuous_const)).measurable.comp
          hφ_meas).aestronglyMeasurable 3 (ae_of_all _ fun ν' ↦ by
            have hb := abs_le.mp (abs_posteriorMean_le h2_bdd ν')
            dsimp [φR]; rw [abs_of_nonneg (le_max_left _ _)]
            exact max_le (by norm_num) (by linarith [hb.1, hb.2]))
    have h_ae_L : ∀ᵐ ν' ∂(γ' : Measure (ProbabilityMeasure (Fin 4))),
        φL (posteriorMean prop3Stat ν') = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun ν' ↦ le_max_left _ _) h_int_L').mp (le_antisymm ?_
          (integral_nonneg fun _ ↦ le_max_left _ _))
      have h_cont_L : Continuous φL := by dsimp [φL]; fun_prop
      rw [posteriorMeanDist_coe,
        integral_map hφ_meas.aemeasurable h_cont_L.aestronglyMeasurable] at h_le_L
      exact h_le_L
    have h_ae_R : ∀ᵐ ν' ∂(γ' : Measure (ProbabilityMeasure (Fin 4))),
        φR (posteriorMean prop3Stat ν') = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun ν' ↦ le_max_left _ _) h_int_R').mp (le_antisymm ?_
          (integral_nonneg fun _ ↦ le_max_left _ _))
      have h_cont_R : Continuous φR := by dsimp [φR]; fun_prop
      rw [posteriorMeanDist_coe,
        integral_map hφ_meas.aemeasurable h_cont_R.aestronglyMeasurable] at h_le_R
      exact h_le_R
    filter_upwards [h_ae_L, h_ae_R] with ν' hL0 hR0
    dsimp only [φL, φR] at hL0 hR0
    exact ⟨by linarith [le_max_right (0 : ℝ) (-1 / 2 - posteriorMean prop3Stat ν')],
      by linarith [le_max_right (0 : ℝ) (posteriorMean prop3Stat ν' - 1)]⟩
  have h_supp_K : ∀ ν ∈ ({prop3BelB, prop3BelC} : Set (ProbabilityMeasure (Fin 4))),
      ∀ᵐ ν' ∂(K ν), -1 / 2 ≤ posteriorMean prop3Stat ν' ∧ posteriorMean prop3Stat ν' ≤ 1 := by
    intro ν hν
    let bad := {ν' : ProbabilityMeasure (Fin 4) |
      ¬(-1 / 2 ≤ posteriorMean prop3Stat ν' ∧ posteriorMean prop3Stat ν' ≤ 1)}
    have hbad_meas : MeasurableSet bad :=
      ((measurableSet_Ici.preimage hφ_meas).inter (measurableSet_Iic.preimage hφ_meas)).compl
    have hγ'_bad : (γ' : Measure (ProbabilityMeasure (Fin 4))) bad = 0 := ae_iff.mp h_supp_γ'
    rw [hγ'_eq, Measure.bind_apply hbad_meas K.aemeasurable] at hγ'_bad
    have h_ae_bad := (lintegral_eq_zero_iff (K.measurable_coe hbad_meas)).mp hγ'_bad
    have hpos : (prop3Gamma : Measure (ProbabilityMeasure (Fin 4))) {ν} ≠ 0 := by
      change (ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
          ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
          ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC) {ν} ≠ 0
      rcases hν with rfl | rfl <;> simp
    have hK_bad0 : K ν bad = 0 := by
      by_contra hne0
      exact hpos (measure_mono_null (fun x hx ↦ by rwa [hx]) h_ae_bad)
    exact ae_iff.mpr hK_bad0
  have h_int_K_eq : ∀ ν : ProbabilityMeasure (Fin 4),
      TauCeti.Probability.samplingKernel (Fin 4) ∘ₘ K ν = (ν : Measure (Fin 4)) →
      ∫ ν', posteriorMean prop3Stat ν' ∂(K ν) = posteriorMean prop3Stat ν := by
    intro ν hb
    rw [← Measure.snd_compProd, Measure.snd] at hb
    have h_eq := congrArg (fun m : Measure (Fin 4) ↦ ∫ θ, prop3Stat θ ∂m) hb
    have h_int_prod : Integrable (fun p : ProbabilityMeasure (Fin 4) × Fin 4 ↦ prop3Stat p.2)
        (K ν ⊗ₘ TauCeti.Probability.samplingKernel (Fin 4)) :=
      Integrable.of_bound
        ((measurable_of_countable prop3Stat).comp measurable_snd).aestronglyMeasurable 2
        (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using h2_bdd p.2)
    rw [integral_map measurable_snd.aemeasurable
        (measurable_of_countable prop3Stat).aestronglyMeasurable,
      Measure.integral_compProd h_int_prod] at h_eq
    change (∫ ν', ∫ θ, prop3Stat θ ∂(ν' : Measure (Fin 4)) ∂(K ν)) =
      ∫ θ, prop3Stat θ ∂(ν : Measure (Fin 4))
    simpa [TauCeti.Probability.samplingKernel_apply] using h_eq
  have h_K_B : K prop3BelB = Measure.dirac prop3BelB := by
    have h_ae_eq : ∀ᵐ ν' ∂(K prop3BelB),
        posteriorMean prop3Stat ν' = posteriorMean prop3Stat prop3BelB := by
      have h_ge : ∀ᵐ ν' ∂(K prop3BelB), 0 ≤ posteriorMean prop3Stat ν' - (-1 / 2) := by
        filter_upwards [h_supp_K prop3BelB (by simp)] with ν' hν'
        linarith [hν'.1]
      have h_int_zero : ∫ ν', (posteriorMean prop3Stat ν' - (-1 / 2)) ∂(K prop3BelB) = 0 := by
        rw [integral_sub
          (Integrable.of_bound hφ_meas.aestronglyMeasurable 2
            (ae_of_all _ fun ν' ↦ by
              simpa [Real.norm_eq_abs] using abs_posteriorMean_le h2_bdd ν'))
          (integrable_const _), integral_const, h_int_K_eq prop3BelB (h_atom prop3BelB (by simp)),
          hm.2.1]
        simp [Measure.real]
      have h0 := (integral_eq_zero_iff_of_nonneg_ae h_ge
        ((Integrable.of_bound hφ_meas.aestronglyMeasurable 2
          (ae_of_all _ fun ν' ↦ by
            simpa [Real.norm_eq_abs] using abs_posteriorMean_le h2_bdd ν')).sub
          (integrable_const _))).mp h_int_zero
      filter_upwards [h0] with ν' hν'
      dsimp only [Pi.zero_apply] at hν'
      rw [hm.2.1]
      linarith
    exact twoPointStatisticBelief_dilation_eq_dirac
      (measurable_of_countable prop3Stat) prop3Stat_bdd
      prop3_isTwoPoint.1 ⟨K prop3BelB, inferInstance⟩ (h_atom prop3BelB (by simp)) h_ae_eq
  have h_K_C : K prop3BelC = Measure.dirac prop3BelC := by
    have h_ae_eq : ∀ᵐ ν' ∂(K prop3BelC),
        posteriorMean prop3Stat ν' = posteriorMean prop3Stat prop3BelC := by
      have h_ge : ∀ᵐ ν' ∂(K prop3BelC), 0 ≤ 1 - posteriorMean prop3Stat ν' := by
        filter_upwards [h_supp_K prop3BelC (by simp)] with ν' hν'
        linarith [hν'.2]
      have h_int_zero : ∫ ν', (1 - posteriorMean prop3Stat ν') ∂(K prop3BelC) = 0 := by
        rw [integral_sub (integrable_const _)
          (Integrable.of_bound hφ_meas.aestronglyMeasurable 2
            (ae_of_all _ fun ν' ↦ by
              simpa [Real.norm_eq_abs] using abs_posteriorMean_le h2_bdd ν')),
          integral_const, h_int_K_eq prop3BelC (h_atom prop3BelC (by simp)), hm.2.2]
        simp [Measure.real]
      have h0 := (integral_eq_zero_iff_of_nonneg_ae h_ge
        ((integrable_const _).sub
          (Integrable.of_bound hφ_meas.aestronglyMeasurable 2
            (ae_of_all _ fun ν' ↦ by
              simpa [Real.norm_eq_abs] using abs_posteriorMean_le h2_bdd ν')))).mp
        h_int_zero
      filter_upwards [h0] with ν' hν'
      dsimp only [Pi.zero_apply] at hν'
      rw [hm.2.2]
      linarith
    exact twoPointStatisticBelief_dilation_eq_dirac
      (measurable_of_countable prop3Stat) prop3Stat_bdd
      prop3_isTwoPoint.2 ⟨K prop3BelC, inferInstance⟩ (h_atom prop3BelC (by simp)) h_ae_eq
  have h_γ'_eq_gamma : γ' = prop3Gamma := by
    apply ProbabilityMeasure.toMeasure_injective
    ext U hU
    rw [hγ'_eq, Measure.bind_apply hU K.aemeasurable]
    change ∫⁻ ν, K ν U ∂(ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelB +
        ENNReal.ofReal (1 / 2) • Measure.dirac prop3BelA +
        ENNReal.ofReal (1 / 4) • Measure.dirac prop3BelC) = _
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ (K.measurable_coe hU),
      lintegral_dirac' _ (K.measurable_coe hU), lintegral_dirac' _ (K.measurable_coe hU),
      h_K_B, h_K_A, h_K_C]
    simp [prop3Gamma]
  rw [h_γ'_eq_gamma] at h_not_rev
  exact h_not_rev (BlackwellDom.refl prop3Gamma)

end Proposition3Counterexample

end Papers.arxiv_2511_21196
