module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05526.IHDR

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Intervals of Measures, Equivalence with FGCSs, and Interval Deep Evidential Classification

This module formalizes Sections 5.1 and 5.3, Appendix E, and Corollary 1 (`aoas-sample.tex:767-769`)
of Caprio, Manchingal, and Cuzzolin, *Credal and Interval Deep Evidential Classifications*
(`arXiv:2512.05526v1`).

## Main declarations

* `Papers.arxiv_2512_05526.intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.intervalOfMeasures`,
  `Papers.arxiv_2512_05526.idecInterval`: intervals of probability measures on general
  measurable spaces and finite label sets.
* `Papers.arxiv_2512_05526.lowerProb_intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.upperProb_intervalOfDensityMeasures`,
  `Papers.arxiv_2512_05526.isCredalSet_intervalOfMeasures`,
  `Papers.arxiv_2512_05526.lowerProb_idecInterval`,
  `Papers.arxiv_2512_05526.upperProb_idecInterval`: closed-form lower and upper probability
  envelopes (Proposition 5.2, Eqs. (8)–(9), `aoas-sample.tex:730-745`).
* `Papers.arxiv_2512_05526.cornerMeasure`,
  `Papers.arxiv_2512_05526.intervalOfMeasures_eq_credalHull_corners`,
  `Papers.arxiv_2512_05526.idecInterval_isFGCS_equiv`: exact extreme-corner representation and
  FGCS equivalence.
* `Papers.arxiv_2512_05526.exIntWeights`, `Papers.arxiv_2512_05526.exIntSimplex`,
  `Papers.arxiv_2512_05526.exInt_lowerProb_singletons`,
  `Papers.arxiv_2512_05526.exInt_upperProb_singletons`: §5.1 Example (`aoas-sample.tex:676-708`).
* `Papers.arxiv_2512_05526.xiParam`, `Papers.arxiv_2512_05526.IsHDR`,
  `Papers.arxiv_2512_05526.isIHDR_idecInterval_iff_isHDR`,
  `Papers.arxiv_2512_05526.isAugmentedHDR`, `Papers.arxiv_2512_05526.augHDR`,
  `Papers.arxiv_2512_05526.optimalDStar`,
  `Papers.arxiv_2512_05526.idecConservativeness_eq`: Coolen IHDR equivalence, optimal
  imprecision parameter `d*`, and degree of conservativeness (`aoas-sample.tex:845-854, 1098-1100`).

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 5.1 (Definition 5.1, Eqs. (8)–(9),
  `aoas-sample.tex:667-745`), Section 5.3 (`aoas-sample.tex:835-854`), Appendix E
  (`aoas-sample.tex:1098-1100`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section IntervalsOfMeasures

section GeneralInterval

variable {Y : Type*} [MeasurableSpace Y]

/-- General interval of probability measures `\mathcal{I}(\ell, u)` on a measurable space
`(Y, \mu)` obtained by normalizing measurable densities `h` sandwiched between `ℓ` and `u`. -/
def intervalOfDensityMeasures (μ : Measure Y) (ℓ u : Y → ℝ) : Set (Measure Y) :=
  { P : Measure Y | ∃ h : Y → ℝ,
    Measurable h ∧ Integrable h μ ∧ (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∫ z, h z ∂μ ∧
      P = μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ)) }

/-- Definitional unfolding of `intervalOfDensityMeasures`. -/
lemma intervalOfDensityMeasures_def (μ : Measure Y) (ℓ u : Y → ℝ) :
    intervalOfDensityMeasures μ ℓ u =
      { P : Measure Y | ∃ h : Y → ℝ,
        Measurable h ∧ Integrable h μ ∧ (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∫ z, h z ∂μ ∧
          P = μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ)) } := by rfl

/-- Membership characterization for `intervalOfDensityMeasures`. -/
lemma mem_intervalOfDensityMeasures_iff {μ : Measure Y} {ℓ u : Y → ℝ}
    {P : Measure Y} :
    P ∈ intervalOfDensityMeasures μ ℓ u ↔
      ∃ h : Y → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧
        0 < ∫ z, h z ∂μ ∧
        P = μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ)) := by rfl

private lemma integrable_of_nonneg_le {μ : Measure Y} {f u : Y → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfu : ∀ y, f y ≤ u y) (hf_m : Measurable f) (hu_int : Integrable u μ) :
    Integrable f μ := by
  refine hu_int.mono' hf_m.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (hf0 y)]
  exact hfu y

private lemma withDensity_normalized_isProbabilityMeasure {μ : Measure Y} {h : Y → ℝ}
    (hh_nn : ∀ y, 0 ≤ h y) (hh_int : Integrable h μ) (hh_pos : 0 < ∫ z, h z ∂μ) :
    IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))) := by
  refine ⟨?_⟩
  let Z : ℝ := ∫ z, h z ∂μ
  let g : Y → ℝ := fun y ↦ h y / Z
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg (hh_nn y) hh_pos.le
  have hg_int : Integrable g μ := hh_int.div_const Z
  have hg_sum : ∫ y, g y ∂μ = 1 := by rw [integral_div]; exact div_self hh_pos.ne'
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn), hg_sum,
    ENNReal.ofReal_one]

/-- Every element of `intervalOfDensityMeasures μ ℓ u` is a probability measure when `0 ≤ ℓ`. -/
lemma isProbabilityMeasure_of_mem_intervalOfDensityMeasures {μ : Measure Y} {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) {P : Measure Y} (hP : P ∈ intervalOfDensityMeasures μ ℓ u) :
    IsProbabilityMeasure P := by
  obtain ⟨h, _, hh_int, hh_lu, hh_pos, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hP
  exact withDensity_normalized_isProbabilityMeasure (fun y ↦ (hℓ0 y).trans (hh_lu y).1)
    hh_int hh_pos

/-- `intervalOfDensityMeasures μ ℓ u` is nonempty whenever `0 ≤ ℓ ≤ u`, `ℓ` is measurable, `u`
is integrable, and `0 < ∫ z, ℓ z ∂μ`. -/
lemma nonempty_intervalOfDensityMeasures {μ : Measure Y} {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_int : Integrable u μ)
    (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) : (intervalOfDensityMeasures μ ℓ u).Nonempty :=
  ⟨_, mem_intervalOfDensityMeasures_iff.mpr
    ⟨ℓ, hℓ_m, integrable_of_nonneg_le hℓ0 hlu hℓ_m hu_int,
      fun y ↦ ⟨le_rfl, hlu y⟩, hℓ_pos, rfl⟩⟩

end GeneralInterval

private lemma isFiniteMeasure_count {Y : Type*} [Finite Y] [MeasurableSpace Y] :
    IsFiniteMeasure (Measure.count : Measure Y) := by
  refine ⟨?_⟩
  rw [Measure.count_apply MeasurableSet.univ]
  simp

section DiscreteInterval

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Finite discrete interval of probability measures `\mathcal{I}(\ell, u)` obtained by
normalizing weights `h : Y → ℝ` with `ℓ y ≤ h y ≤ u y`. -/
def intervalOfMeasures (ℓ u : Y → ℝ) : Set (Measure Y) :=
  { P : Measure Y | ∃ h : Y → ℝ,
    (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∑ z, h z ∧
      P = funToMeasure (fun y ↦ h y / ∑ z, h z) }

/-- Definitional unfolding of `intervalOfMeasures`. -/
lemma intervalOfMeasures_def (ℓ u : Y → ℝ) :
    intervalOfMeasures ℓ u =
      { P : Measure Y | ∃ h : Y → ℝ,
        (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∑ z, h z ∧
          P = funToMeasure (fun y ↦ h y / ∑ z, h z) } := by rfl

/-- Membership characterization for `intervalOfMeasures`. -/
lemma mem_intervalOfMeasures_iff {ℓ u : Y → ℝ} {P : Measure Y} :
    P ∈ intervalOfMeasures ℓ u ↔
      ∃ h : Y → ℝ, (∀ y, ℓ y ≤ h y ∧ h y ≤ u y) ∧ 0 < ∑ z, h z ∧
        P = funToMeasure (fun y ↦ h y / ∑ z, h z) := by rfl

/-- Every element of `intervalOfMeasures ℓ u` is a probability measure when `0 ≤ ℓ`. -/
lemma isProbabilityMeasure_of_mem_intervalOfMeasures {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    {P : Measure Y} (hP : P ∈ intervalOfMeasures ℓ u) : IsProbabilityMeasure P := by
  obtain ⟨h, hh_lu, hh_pos, rfl⟩ := mem_intervalOfMeasures_iff.mp hP
  exact isProbabilityMeasure_funToMeasure
    (fun y ↦ div_nonneg ((hℓ0 y).trans (hh_lu y).1) hh_pos.le)
    (by rw [← Finset.sum_div, div_self hh_pos.ne'])

/-- `intervalOfMeasures ℓ u` is nonempty whenever `ℓ ≤ u` and `0 < ∑ z, ℓ z`. -/
lemma nonempty_intervalOfMeasures {ℓ u : Y → ℝ} (hlu : ∀ y, ℓ y ≤ u y)
    (hℓ_pos : 0 < ∑ z, ℓ z) : (intervalOfMeasures ℓ u).Nonempty :=
  ⟨_, mem_intervalOfMeasures_iff.mpr ⟨ℓ, fun y ↦ ⟨le_rfl, hlu y⟩, hℓ_pos, rfl⟩⟩

private lemma count_withDensity_eq_funToMeasure [MeasurableSingletonClass Y] (g : Y → ℝ) :
    Measure.count.withDensity (fun y ↦ ENNReal.ofReal (g y)) = funToMeasure g := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton, Measure.count_singleton,
    mul_one, funToMeasure_singleton]

/-- On a finite discrete space, `intervalOfDensityMeasures Measure.count ℓ u` coincides with
`intervalOfMeasures ℓ u`. -/
theorem intervalOfDensityMeasures_count_eq_intervalOfMeasures [MeasurableSingletonClass Y]
    (ℓ u : Y → ℝ) :
    intervalOfDensityMeasures (Measure.count : Measure Y) ℓ u = intervalOfMeasures ℓ u := by
  have _ : IsFiniteMeasure (Measure.count : Measure Y) := isFiniteMeasure_count
  ext P
  simp only [mem_intervalOfDensityMeasures_iff, mem_intervalOfMeasures_iff]
  constructor
  · rintro ⟨h, _, _, hh_lu, hh_pos, rfl⟩
    rw [integral_count] at hh_pos ⊢
    exact ⟨h, hh_lu, hh_pos, count_withDensity_eq_funToMeasure _⟩
  · rintro ⟨h, hh_lu, hh_pos, rfl⟩
    refine ⟨h, measurable_of_finite h, Integrable.of_finite, hh_lu, ?_, ?_⟩
    · rwa [integral_count]
    · rw [integral_count]; exact (count_withDensity_eq_funToMeasure _).symm

/-- Proportional interval of measures `\mathcal{I}(\ell, (1+d)\ell)` around a predictive
Categorical distribution `Cat(\pi)`. -/
def idecInterval (π : StdSimplex ℝ≥0 Y) (d : ℝ) : Set (Measure Y) :=
  intervalOfMeasures (fun y ↦ (π.weights y : ℝ)) (fun y ↦ (1 + d) * (π.weights y : ℝ))

/-- Definitional unfolding of `idecInterval`. -/
lemma idecInterval_def (π : StdSimplex ℝ≥0 Y) (d : ℝ) :
    idecInterval π d =
      intervalOfMeasures (fun y ↦ (π.weights y : ℝ)) (fun y ↦ (1 + d) * (π.weights y : ℝ)) := by
  rfl

/-- Membership characterization for `idecInterval`. -/
lemma mem_idecInterval_iff {π : StdSimplex ℝ≥0 Y} {d : ℝ} {P : Measure Y} :
    P ∈ idecInterval π d ↔
      ∃ h : Y → ℝ, (∀ y, (π.weights y : ℝ) ≤ h y ∧ h y ≤ (1 + d) * (π.weights y : ℝ)) ∧
        0 < ∑ z, h z ∧ P = funToMeasure (fun y ↦ h y / ∑ z, h z) := by rfl

/-- Every element of `idecInterval π d` is a probability measure. -/
lemma isProbabilityMeasure_of_mem_idecInterval {π : StdSimplex ℝ≥0 Y} {d : ℝ} {P : Measure Y}
    (hP : P ∈ idecInterval π d) : IsProbabilityMeasure P :=
  isProbabilityMeasure_of_mem_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg) hP

/-- For `d ≥ 0`, the nominal predictive distribution `categoricalMeasure π` lies in
`idecInterval π d`. -/
lemma categoricalMeasure_mem_idecInterval (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d) :
    categoricalMeasure π ∈ idecInterval π d := by
  refine mem_idecInterval_iff.mpr ⟨fun y ↦ (π.weights y : ℝ), fun y ↦ ?_, ?_, ?_⟩
  · exact ⟨le_rfl, le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith)⟩
  · rw [StdSimplex.sum_coe_weights]; exact zero_lt_one
  · have hdiv : (fun y ↦ (π.weights y : ℝ) / ∑ z, (π.weights z : ℝ)) =
        fun y ↦ (π.weights y : ℝ) := by
      ext y; simp [StdSimplex.sum_coe_weights]
    rw [hdiv, funToMeasure_eq_categoricalMeasure _ (fun y ↦ (π.weights y).coe_nonneg)
      π.sum_coe_weights]
    congr 1; ext y; simp [funToSimplex_weights]

/-- For `d ≥ 0`, `idecInterval π d` is nonempty. -/
lemma nonempty_idecInterval (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d) :
    (idecInterval π d).Nonempty :=
  ⟨categoricalMeasure π, categoricalMeasure_mem_idecInterval π hd⟩

end DiscreteInterval

end IntervalsOfMeasures

section PropositionPropCredInt

section GeneralPropCredInt

variable {Y : Type*} [MeasurableSpace Y]

private lemma measureReal_withDensity_normalized {μ : Measure Y} {h : Y → ℝ}
    (hh_nn : ∀ y, 0 ≤ h y) (hh_int : Integrable h μ) (hh_pos : 0 < ∫ z, h z ∂μ)
    {A : Set Y} (hA : MeasurableSet A) :
    (μ.withDensity (fun y ↦ ENNReal.ofReal (h y / ∫ z, h z ∂μ))).real A =
      (∫ y in A, h y ∂μ) / ∫ z, h z ∂μ := by
  let Z : ℝ := ∫ z, h z ∂μ
  let g : Y → ℝ := fun y ↦ h y / Z
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg (hh_nn y) hh_pos.le
  have hg_intOn : IntegrableOn g A μ := (hh_int.div_const Z).integrableOn
  rw [measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hg_intOn (Filter.Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ hg_nn y)]
  exact integral_div Z h

/-- For any interval of density measures `intervalOfDensityMeasures μ ℓ u` with `0 ≤ ℓ ≤ u`,
`ℓ, u` measurable, `u` integrable, and `0 < ∫ z, ℓ z ∂μ`, the lower probability of every
measurable set `A` equals `(∫ y in A, ℓ y ∂μ) / ((∫ y in A, ℓ y ∂μ) + (∫ y in Aᶜ, u y ∂μ))`. -/
theorem lowerProb_intervalOfDensityMeasures (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) {A : Set Y} (hA : MeasurableSet A) :
    lowerProb (intervalOfDensityMeasures μ ℓ u) A =
      (∫ y in A, ℓ y ∂μ) / ((∫ y in A, ℓ y ∂μ) + (∫ y in Aᶜ, u y ∂μ)) := by
  classical
  have hℓ_int : Integrable ℓ μ := integrable_of_nonneg_le hℓ0 hlu hℓ_m hu_int
  let a : ℝ := ∫ y in A, ℓ y ∂μ
  let b : ℝ := ∫ y in Aᶜ, u y ∂μ
  let d_int : ℝ := ∫ y in Aᶜ, ℓ y ∂μ
  have ha_nn : 0 ≤ a := setIntegral_nonneg hA fun y _ ↦ hℓ0 y
  have hd_le_b : d_int ≤ b := setIntegral_mono hℓ_int.integrableOn hu_int.integrableOn hlu
  have hℓ_split : a + d_int = ∫ z, ℓ z ∂μ := integral_add_compl hA hℓ_int
  have hab_pos : 0 < a + b := by linarith
  have hne : (intervalOfDensityMeasures μ ℓ u).Nonempty :=
    nonempty_intervalOfDensityMeasures hℓ0 hlu hℓ_m hu_int hℓ_pos
  apply le_antisymm
  · let hstar : Y → ℝ := fun y ↦ if y ∈ A then ℓ y else u y
    have hhstar_m : Measurable hstar := Measurable.ite hA hℓ_m hu_m
    have hhstar_lu : ∀ y, ℓ y ≤ hstar y ∧ hstar y ≤ u y := fun y ↦ by
      dsimp only [hstar]; split_ifs; exacts [⟨le_rfl, hlu y⟩, ⟨hlu y, le_rfl⟩]
    have hhstar_int : Integrable hstar μ :=
      integrable_of_nonneg_le (fun y ↦ (hℓ0 y).trans (hhstar_lu y).1)
        (fun y ↦ (hhstar_lu y).2) hhstar_m hu_int
    have hhstar_A : ∫ y in A, hstar y ∂μ = a :=
      setIntegral_congr_fun hA fun y hy ↦ by simp [hstar, hy]
    have hhstar_Ac : ∫ y in Aᶜ, hstar y ∂μ = b :=
      setIntegral_congr_fun hA.compl fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hy
    have hhstar_tot : ∫ z, hstar z ∂μ = a + b := by
      rw [← integral_add_compl hA hhstar_int, hhstar_A, hhstar_Ac]
    have hmem :
        μ.withDensity (fun y ↦ ENNReal.ofReal (hstar y / ∫ z, hstar z ∂μ)) ∈
          intervalOfDensityMeasures μ ℓ u :=
      mem_intervalOfDensityMeasures_iff.mpr
        ⟨hstar, hhstar_m, hhstar_int, hhstar_lu, hhstar_tot ▸ hab_pos, rfl⟩
    have hle := lowerProb_le_of_mem hmem A
    rwa [measureReal_withDensity_normalized (fun y ↦ (hℓ0 y).trans (hhstar_lu y).1)
      hhstar_int (hhstar_tot ▸ hab_pos) hA, hhstar_A, hhstar_tot] at hle
  · rw [lowerProb_apply]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨h, _, hh_int, hh_lu, hh_pos, rfl⟩ := mem_intervalOfDensityMeasures_iff.mp hP
    have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hℓ0 y).trans (hh_lu y).1
    dsimp only
    rw [measureReal_withDensity_normalized hh_nn hh_int hh_pos hA]
    let x₁ : ℝ := ∫ y in A, h y ∂μ
    let x₂ : ℝ := ∫ y in Aᶜ, h y ∂μ
    have hx_tot : x₁ + x₂ = ∫ z, h z ∂μ := integral_add_compl hA hh_int
    have ha_le_x₁ : a ≤ x₁ :=
      setIntegral_mono hℓ_int.integrableOn hh_int.integrableOn fun y ↦ (hh_lu y).1
    have hx₂_le_b : x₂ ≤ b :=
      setIntegral_mono hh_int.integrableOn hu_int.integrableOn fun y ↦ (hh_lu y).2
    have hx₂_nn : 0 ≤ x₂ := setIntegral_nonneg hA.compl fun y _ ↦ hh_nn y
    rw [← hx_tot, div_le_div_iff₀ hab_pos (hx_tot ▸ hh_pos)]
    nlinarith [mul_le_mul ha_le_x₁ hx₂_le_b hx₂_nn (ha_nn.trans ha_le_x₁)]

/-- For any interval of density measures `intervalOfDensityMeasures μ ℓ u` with `0 ≤ ℓ ≤ u`,
`ℓ, u` measurable, `u` integrable, and `0 < ∫ z, ℓ z ∂μ`, the upper probability of every
measurable set `A` equals `(∫ y in A, u y ∂μ) / ((∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ))`. -/
theorem upperProb_intervalOfDensityMeasures (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) {A : Set Y} (hA : MeasurableSet A) :
    upperProb (intervalOfDensityMeasures μ ℓ u) A =
      (∫ y in A, u y ∂μ) / ((∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ)) := by
  have hℓ_int : Integrable ℓ μ := integrable_of_nonneg_le hℓ0 hlu hℓ_m hu_int
  have hne : (intervalOfDensityMeasures μ ℓ u).Nonempty :=
    nonempty_intervalOfDensityMeasures hℓ0 hlu hℓ_m hu_int hℓ_pos
  have hprob : ∀ P ∈ intervalOfDensityMeasures μ ℓ u, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_intervalOfDensityMeasures hℓ0 hP
  rw [upperProb_eq_one_sub_lowerProb_compl hne hprob hA,
    lowerProb_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos hA.compl, compl_compl]
  have hc_pos : 0 < (∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ) := by
    have hsplit : (∫ y in A, ℓ y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ) = ∫ z, ℓ z ∂μ :=
      integral_add_compl hA hℓ_int
    have hle : ∫ y in A, ℓ y ∂μ ≤ ∫ y in A, u y ∂μ :=
      setIntegral_mono hℓ_int.integrableOn hu_int.integrableOn hlu
    linarith
  have hcomm : (∫ y in Aᶜ, ℓ y ∂μ) + (∫ y in A, u y ∂μ) =
      (∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ) := add_comm _ _
  rw [hcomm]
  field_simp [hc_pos.ne']
  ring

/-- Reciprocal `(1 + (∫_{Aᶜ} u ∂μ) / (∫_A ℓ ∂μ))⁻¹` form of `lowerProb` on
`intervalOfDensityMeasures μ ℓ u` when `0 < ∫ y in A, ℓ y ∂μ`. -/
theorem lowerProb_intervalOfDensityMeasures_inv (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) {A : Set Y} (hA : MeasurableSet A)
    (hA_pos : 0 < ∫ y in A, ℓ y ∂μ) :
    lowerProb (intervalOfDensityMeasures μ ℓ u) A =
      (1 + (∫ y in Aᶜ, u y ∂μ) / (∫ y in A, ℓ y ∂μ))⁻¹ := by
  rw [lowerProb_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos hA]
  have hb_nn : 0 ≤ ∫ y in Aᶜ, u y ∂μ :=
    setIntegral_nonneg hA.compl fun y _ ↦ (hℓ0 y).trans (hlu y)
  have hsum_pos : 0 < (∫ y in A, ℓ y ∂μ) + (∫ y in Aᶜ, u y ∂μ) := by linarith
  field_simp [hA_pos.ne', hsum_pos.ne']

/-- Reciprocal `(1 + (∫_{Aᶜ} ℓ ∂μ) / (∫_A u ∂μ))⁻¹` form of `upperProb` on
`intervalOfDensityMeasures μ ℓ u` when `0 < ∫ y in A, u y ∂μ`. -/
theorem upperProb_intervalOfDensityMeasures_inv (μ : Measure Y) {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_m : Measurable ℓ) (hu_m : Measurable u)
    (hu_int : Integrable u μ) (hℓ_pos : 0 < ∫ z, ℓ z ∂μ) {A : Set Y} (hA : MeasurableSet A)
    (hA_pos : 0 < ∫ y in A, u y ∂μ) :
    upperProb (intervalOfDensityMeasures μ ℓ u) A =
      (1 + (∫ y in Aᶜ, ℓ y ∂μ) / (∫ y in A, u y ∂μ))⁻¹ := by
  rw [upperProb_intervalOfDensityMeasures μ hℓ0 hlu hℓ_m hu_m hu_int hℓ_pos hA]
  have hd_nn : 0 ≤ ∫ y in Aᶜ, ℓ y ∂μ := setIntegral_nonneg hA.compl fun y _ ↦ hℓ0 y
  have hsum_pos : 0 < (∫ y in A, u y ∂μ) + (∫ y in Aᶜ, ℓ y ∂μ) := by linarith
  field_simp [hA_pos.ne', hsum_pos.ne']

end GeneralPropCredInt

section FinitePropCredInt

private lemma setIntegral_count_finset {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (f : Y → ℝ) (A : Finset Y) :
    ∫ y in (A : Set Y), f y ∂Measure.count = ∑ y ∈ A, f y := by
  classical
  let _ := Fintype.ofFinite Y
  rw [← integral_indicator A.measurableSet, integral_count]
  simp [Set.indicator_apply, Finset.sum_ite_mem]

private lemma setIntegral_count_finset_compl {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Y → ℝ) (A : Finset Y) :
    ∫ y in (A : Set Y)ᶜ, f y ∂Measure.count = ∑ y ∈ Aᶜ, f y := by
  rw [← Finset.coe_compl A]
  exact setIntegral_count_finset f Aᶜ

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Every finite interval of measures `intervalOfMeasures ℓ u` with `0 ≤ ℓ` and `0 < ∑ y, ℓ y`
is a credal set (closed and convex in `ProbabilityMeasure Y`). -/
theorem isCredalSet_intervalOfMeasures (ℓ u : Y → ℝ) (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hℓ_pos : 0 < ∑ y, ℓ y) :
    IsCredalSet (intervalOfMeasures ℓ u) := by
  rw [isCredalSet_iff_measureToFun]
  refine ⟨fun _ hP ↦ isProbabilityMeasure_of_mem_intervalOfMeasures hℓ0 hP, ?_, ?_⟩
  · let box : Set (Y → ℝ) := Set.univ.pi fun y ↦ Set.Icc (ℓ y) (u y)
    let normMap : (Y → ℝ) → (Y → ℝ) := fun h y ↦ h y / ∑ z, h z
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hnorm_cont : ContinuousOn normMap box := by
      rw [continuousOn_pi]
      intro y
      refine (continuous_apply y).continuousOn.div
        (by fun_prop : Continuous fun h : Y → ℝ ↦ ∑ z, h z).continuousOn fun h hh ↦ ?_
      exact (lt_of_lt_of_le hℓ_pos
        (Finset.sum_le_sum fun z _ ↦ (hh z (mem_univ z)).1)).ne'
    have himg : measureToFun '' intervalOfMeasures ℓ u = normMap '' box := by
      ext p
      simp only [mem_image, mem_intervalOfMeasures_iff]
      constructor
      · rintro ⟨P, ⟨h, hh_lu, hh_pos, rfl⟩, rfl⟩
        exact ⟨h, fun y _ ↦ hh_lu y,
          (measureToFun_funToMeasure fun y ↦
            div_nonneg ((hℓ0 y).trans (hh_lu y).1) hh_pos.le).symm⟩
      · rintro ⟨h, hh_box, rfl⟩
        have hh_lu : ∀ y, ℓ y ≤ h y ∧ h y ≤ u y := fun y ↦ hh_box y (mem_univ y)
        have hh_pos : 0 < ∑ z, h z :=
          lt_of_lt_of_le hℓ_pos (Finset.sum_le_sum fun z _ ↦ (hh_lu z).1)
        exact ⟨funToMeasure (normMap h), ⟨h, hh_lu, hh_pos, rfl⟩,
          measureToFun_funToMeasure fun y ↦ div_nonneg ((hℓ0 y).trans (hh_lu y).1) hh_pos.le⟩
    rw [himg]
    exact (hbox_comp.image_of_continuousOn hnorm_cont).isClosed
  · rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
    obtain ⟨h₁, hh₁_lu, hh₁_pos, rfl⟩ := mem_intervalOfMeasures_iff.mp hP₁
    obtain ⟨h₂, hh₂_lu, hh₂_pos, rfl⟩ := mem_intervalOfMeasures_iff.mp hP₂
    let Z₁ : ℝ := ∑ z, h₁ z
    let Z₂ : ℝ := ∑ z, h₂ z
    let D : ℝ := a / Z₁ + b / Z₂
    have hD_pos : 0 < D := by
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · exact add_pos_of_pos_of_nonneg (div_pos ha_pos hh₁_pos) (div_nonneg hb hh₂_pos.le)
      · exact add_pos_of_nonneg_of_pos (div_nonneg ha hh₁_pos.le)
          (div_pos (by linarith) hh₂_pos)
    let t : ℝ := (a / Z₁) / D
    let s : ℝ := (b / Z₂) / D
    have ht0 : 0 ≤ t := div_nonneg (div_nonneg ha hh₁_pos.le) hD_pos.le
    have hs0 : 0 ≤ s := div_nonneg (div_nonneg hb hh₂_pos.le) hD_pos.le
    have hts : t + s = 1 := by dsimp only [t, s]; rw [← add_div, div_self hD_pos.ne']
    let h : Y → ℝ := fun y ↦ t * h₁ y + s * h₂ y
    have hh_lu : ∀ y, ℓ y ≤ h y ∧ h y ≤ u y := fun y ↦ ⟨by
      calc ℓ y = t * ℓ y + s * ℓ y := by rw [← add_mul, hts, one_mul]
        _ ≤ t * h₁ y + s * h₂ y := add_le_add
            (mul_le_mul_of_nonneg_left (hh₁_lu y).1 ht0)
            (mul_le_mul_of_nonneg_left (hh₂_lu y).1 hs0), by
      calc t * h₁ y + s * h₂ y ≤ t * u y + s * u y := add_le_add
            (mul_le_mul_of_nonneg_left (hh₁_lu y).2 ht0)
            (mul_le_mul_of_nonneg_left (hh₂_lu y).2 hs0)
        _ = u y := by rw [← add_mul, hts, one_mul]⟩
    have hh_sum : ∑ z, h z = 1 / D := by
      simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
      change t * Z₁ + s * Z₂ = 1 / D
      have h1 : t * Z₁ = a / D := by
        dsimp only [t]; rw [div_right_comm, div_mul_cancel₀ _ hh₁_pos.ne']
      have h2 : s * Z₂ = b / D := by
        dsimp only [s]; rw [div_right_comm, div_mul_cancel₀ _ hh₂_pos.ne']
      rw [h1, h2, ← add_div, hab]
    have hh_pos : 0 < ∑ z, h z := hh_sum ▸ one_div_pos.mpr hD_pos
    refine ⟨funToMeasure (fun y ↦ h y / ∑ z, h z),
      mem_intervalOfMeasures_iff.mpr ⟨h, hh_lu, hh_pos, rfl⟩, ?_⟩
    ext y
    have hg₁ : ∀ z, 0 ≤ h₁ z / Z₁ := fun z ↦ div_nonneg ((hℓ0 z).trans (hh₁_lu z).1) hh₁_pos.le
    have hg₂ : ∀ z, 0 ≤ h₂ z / Z₂ := fun z ↦ div_nonneg ((hℓ0 z).trans (hh₂_lu z).1) hh₂_pos.le
    have hg : ∀ z, 0 ≤ h z / ∑ w, h w := fun z ↦ div_nonneg ((hℓ0 z).trans (hh_lu z).1) hh_pos.le
    rw [congrFun (measureToFun_funToMeasure hg) y]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [congrFun (measureToFun_funToMeasure hg₁) y, congrFun (measureToFun_funToMeasure hg₂) y,
      hh_sum]
    dsimp only [h, t, s]
    field_simp [hh₁_pos.ne', hh₂_pos.ne', hD_pos.ne']

/-- Every IDEC interval `idecInterval π d` is a credal set. -/
theorem isCredalSet_idecInterval (π : StdSimplex ℝ≥0 Y) (d : ℝ) :
    IsCredalSet (idecInterval π d) :=
  isCredalSet_intervalOfMeasures _ _ (fun y ↦ (π.weights y).coe_nonneg)
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one)

/-- On a finite discrete space with `0 ≤ ℓ ≤ u` and `0 < ∑ y, ℓ y`,
`lowerProb (intervalOfMeasures ℓ u) A` equals
`(∑ y ∈ A, ℓ y) / ((∑ y ∈ A, ℓ y) + (∑ y ∈ Aᶜ, u y))`. -/
theorem lowerProb_intervalOfMeasures [DecidableEq Y] {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) (A : Finset Y) :
    lowerProb (intervalOfMeasures ℓ u) (A : Set Y) =
      (∑ y ∈ A, ℓ y) / ((∑ y ∈ A, ℓ y) + (∑ y ∈ Aᶜ, u y)) := by
  have _ : IsFiniteMeasure (Measure.count : Measure Y) := isFiniteMeasure_count
  rw [← intervalOfDensityMeasures_count_eq_intervalOfMeasures,
    lowerProb_intervalOfDensityMeasures Measure.count hℓ0 hlu (measurable_of_finite ℓ)
      (measurable_of_finite u) Integrable.of_finite (by rwa [integral_count]) A.measurableSet,
    setIntegral_count_finset, setIntegral_count_finset_compl]

/-- On a finite discrete space with `0 ≤ ℓ ≤ u` and `0 < ∑ y, ℓ y`,
`upperProb (intervalOfMeasures ℓ u) A` equals
`(∑ y ∈ A, u y) / ((∑ y ∈ A, u y) + (∑ y ∈ Aᶜ, ℓ y))`. -/
theorem upperProb_intervalOfMeasures [DecidableEq Y] {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) (A : Finset Y) :
    upperProb (intervalOfMeasures ℓ u) (A : Set Y) =
      (∑ y ∈ A, u y) / ((∑ y ∈ A, u y) + (∑ y ∈ Aᶜ, ℓ y)) := by
  have _ : IsFiniteMeasure (Measure.count : Measure Y) := isFiniteMeasure_count
  rw [← intervalOfDensityMeasures_count_eq_intervalOfMeasures,
    upperProb_intervalOfDensityMeasures Measure.count hℓ0 hlu (measurable_of_finite ℓ)
      (measurable_of_finite u) Integrable.of_finite (by rwa [integral_count]) A.measurableSet,
    setIntegral_count_finset, setIntegral_count_finset_compl]

/-- Guarded `(1 + ... / ...)⁻¹` form of `lowerProb_intervalOfMeasures` when `0 < ∑ y ∈ A, ℓ y`. -/
theorem lowerProb_intervalOfMeasures_inv [DecidableEq Y] {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) {A : Finset Y}
    (hA_pos : 0 < ∑ y ∈ A, ℓ y) :
    lowerProb (intervalOfMeasures ℓ u) (A : Set Y) =
      (1 + (∑ y ∈ Aᶜ, u y) / (∑ y ∈ A, ℓ y))⁻¹ := by
  rw [lowerProb_intervalOfMeasures hℓ0 hlu hℓ_pos A]
  have hb_nn : 0 ≤ ∑ y ∈ Aᶜ, u y := Finset.sum_nonneg fun y _ ↦ (hℓ0 y).trans (hlu y)
  have hsum_pos : 0 < (∑ y ∈ A, ℓ y) + (∑ y ∈ Aᶜ, u y) := by linarith
  field_simp [hA_pos.ne', hsum_pos.ne']

/-- Guarded `(1 + ... / ...)⁻¹` form of `upperProb_intervalOfMeasures` when `0 < ∑ y ∈ A, u y`. -/
theorem upperProb_intervalOfMeasures_inv [DecidableEq Y] {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) {A : Finset Y}
    (hA_pos : 0 < ∑ y ∈ A, u y) :
    upperProb (intervalOfMeasures ℓ u) (A : Set Y) =
      (1 + (∑ y ∈ Aᶜ, ℓ y) / (∑ y ∈ A, u y))⁻¹ := by
  rw [upperProb_intervalOfMeasures hℓ0 hlu hℓ_pos A]
  have hd_nn : 0 ≤ ∑ y ∈ Aᶜ, ℓ y := Finset.sum_nonneg fun y _ ↦ hℓ0 y
  have hsum_pos : 0 < (∑ y ∈ A, u y) + (∑ y ∈ Aᶜ, ℓ y) := by linarith
  field_simp [hA_pos.ne', hsum_pos.ne']

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private lemma sum_compl_simplex [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) (A : Finset Y) :
    ∑ y ∈ Aᶜ, (π.weights y : ℝ) = 1 - ∑ y ∈ A, (π.weights y : ℝ) := by
  have hadd := Finset.sum_add_sum_compl A (fun y ↦ (π.weights y : ℝ))
  rw [StdSimplex.sum_coe_weights] at hadd
  linarith

/-- Exact ratio form of `lowerProb` on `idecInterval π d` without `[DecidableEq Y]`. -/
theorem lowerProb_idecInterval_eq_sum_sub (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    (A : Finset Y) :
    lowerProb (idecInterval π d) (A : Set Y) =
      (∑ y ∈ A, (π.weights y : ℝ)) /
        ((∑ y ∈ A, (π.weights y : ℝ)) + (1 + d) * (1 - ∑ y ∈ A, (π.weights y : ℝ))) := by
  classical
  rw [idecInterval_def, lowerProb_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) A, ← Finset.mul_sum,
    sum_compl_simplex]

/-- Exact ratio form of `upperProb` on `idecInterval π d` without `[DecidableEq Y]`. -/
theorem upperProb_idecInterval_eq_sum_sub (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    (A : Finset Y) :
    upperProb (idecInterval π d) (A : Set Y) =
      ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ)) /
        ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ) + (1 - ∑ y ∈ A, (π.weights y : ℝ))) := by
  classical
  rw [idecInterval_def, upperProb_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) A, ← Finset.mul_sum,
    sum_compl_simplex]

/-- Exact ratio formula for `lowerProb` on `idecInterval π d` for any `A : Finset Y`. -/
theorem lowerProb_idecInterval [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    (A : Finset Y) :
    lowerProb (idecInterval π d) (A : Set Y) =
      (∑ y ∈ A, (π.weights y : ℝ)) /
        ((∑ y ∈ A, (π.weights y : ℝ)) + (1 + d) * ∑ y ∈ Aᶜ, (π.weights y : ℝ)) := by
  rw [idecInterval_def, lowerProb_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) A, ← Finset.mul_sum]

/-- Exact ratio formula for `upperProb` on `idecInterval π d` for any `A : Finset Y`. -/
theorem upperProb_idecInterval [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    (A : Finset Y) :
    upperProb (idecInterval π d) (A : Set Y) =
      ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ)) /
        ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ) + ∑ y ∈ Aᶜ, (π.weights y : ℝ)) := by
  rw [idecInterval_def, upperProb_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) A, ← Finset.mul_sum]

/-- Reciprocal formula for `lowerProb (idecInterval π d) A` when `0 < ∑ y ∈ A, π_y`. -/
theorem lowerProb_idecInterval_inv [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    {A : Finset Y} (hA_pos : 0 < ∑ y ∈ A, (π.weights y : ℝ)) :
    lowerProb (idecInterval π d) (A : Set Y) =
      (1 + ((1 + d) * ∑ y ∈ Aᶜ, (π.weights y : ℝ)) / ∑ y ∈ A, (π.weights y : ℝ))⁻¹ := by
  rw [idecInterval_def, lowerProb_intervalOfMeasures_inv (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) hA_pos, ← Finset.mul_sum]

/-- Reciprocal formula for `upperProb (idecInterval π d) A` when `0 < ∑ y ∈ A, π_y`. -/
theorem upperProb_idecInterval_inv [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d)
    {A : Finset Y} (hA_pos : 0 < ∑ y ∈ A, (π.weights y : ℝ)) :
    upperProb (idecInterval π d) (A : Set Y) =
      (1 + (∑ y ∈ Aᶜ, (π.weights y : ℝ)) / ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ)))⁻¹ := by
  have hAu_pos : 0 < ∑ y ∈ A, (1 + d) * (π.weights y : ℝ) := by
    rw [← Finset.mul_sum]; exact mul_pos (by linarith) hA_pos
  rw [idecInterval_def, upperProb_intervalOfMeasures_inv (fun y ↦ (π.weights y).coe_nonneg)
    (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
    (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one) hAu_pos, ← Finset.mul_sum]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private lemma finset_compl_singleton [DecidableEq Y] (j : Y) :
    ({j} : Finset Y)ᶜ = Finset.univ.erase j := by
  ext y; simp [Finset.mem_compl, Finset.mem_erase, eq_comm]

/-- Reciprocal formula for `lowerProb (idecInterval π d) {j}` when `0 < π_j`. -/
theorem lowerProb_idecInterval_singleton [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ}
    (hd : 0 ≤ d) {j : Y} (hj_pos : 0 < (π.weights j : ℝ)) :
    lowerProb (idecInterval π d) {j} =
      (1 + ((1 + d) * ∑ y ∈ Finset.univ.erase j, (π.weights y : ℝ)) / (π.weights j : ℝ))⁻¹ := by
  have h := lowerProb_idecInterval_inv π hd (A := {j}) (by simpa using hj_pos)
  simpa [Finset.coe_singleton, finset_compl_singleton j] using h

/-- Reciprocal formula for `upperProb (idecInterval π d) {j}` when `0 < π_j`. -/
theorem upperProb_idecInterval_singleton [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) {d : ℝ}
    (hd : 0 ≤ d) {j : Y} (hj_pos : 0 < (π.weights j : ℝ)) :
    upperProb (idecInterval π d) {j} =
      (1 + (∑ y ∈ Finset.univ.erase j, (π.weights y : ℝ)) /
        ((1 + d) * (π.weights j : ℝ)))⁻¹ := by
  have h := upperProb_idecInterval_inv π hd (A := {j}) (by simpa using hj_pos)
  simpa [Finset.coe_singleton, finset_compl_singleton j] using h

end FinitePropCredInt

end PropositionPropCredInt

section CornerRepresentationAndCorEquiv

private lemma mem_convexHull_cornerVec {Y : Type*} [DecidableEq Y] {ℓ u : Y → ℝ}
    (hlu : ∀ y, ℓ y ≤ u y) (T : Finset Y) :
    ∀ h : Y → ℝ, (∀ y ∈ T, ℓ y ≤ h y ∧ h y ≤ u y) → (∀ y ∉ T, h y = u y) →
      h ∈ convexHull ℝ
        ((fun S : Finset Y ↦ fun y ↦ if y ∈ S then ℓ y else u y) '' {S : Finset Y | S ⊆ T}) := by
  let cVec : Finset Y → Y → ℝ := fun S y ↦ if y ∈ S then ℓ y else u y
  induction T using Finset.induction_on with
  | empty =>
    intro h _ h_out
    have heq : h = cVec ∅ := by ext y; exact h_out y (Finset.notMem_empty y)
    rw [heq]
    exact subset_convexHull ℝ _ ⟨∅, Finset.Subset.refl ∅, rfl⟩
  | @insert a T ha ih =>
    intro h h_in h_out
    let h_u : Y → ℝ := fun y ↦ if y = a then u a else h y
    have h_u_in : ∀ y ∈ T, ℓ y ≤ h_u y ∧ h_u y ≤ u y := fun y hy ↦ by
      have hne : y ≠ a := fun heq ↦ ha (heq ▸ hy)
      simpa [h_u, hne] using h_in y (Finset.mem_insert_of_mem hy)
    have h_u_out : ∀ y ∉ T, h_u y = u y := fun y hy ↦ by
      dsimp only [h_u]
      split_ifs with heq
      · rw [heq]
      · exact h_out y fun hmem ↦ hy ((Finset.mem_insert.mp hmem).resolve_left heq)
    have h_u_hull_T := ih h_u h_u_in h_u_out
    have h_sub_mono :
        (cVec '' {S : Finset Y | S ⊆ T}) ⊆ (cVec '' {S : Finset Y | S ⊆ insert a T}) := by
      rintro _ ⟨S, hST, rfl⟩; exact ⟨S, hST.trans (Finset.subset_insert a T), rfl⟩
    have h_u_hull : h_u ∈ convexHull ℝ (cVec '' {S : Finset Y | S ⊆ insert a T}) :=
      convexHull_mono h_sub_mono h_u_hull_T
    let h_l : Y → ℝ := fun y ↦ if y = a then ℓ a else h y
    have h_l_hull : h_l ∈ convexHull ℝ (cVec '' {S : Finset Y | S ⊆ insert a T}) := by
      rw [mem_convexHull_iff_exists_fintype] at h_u_hull_T ⊢
      obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := h_u_hull_T
      choose S hST hSz using fun i ↦ hz i
      refine ⟨κ, inferInstance, w, fun i ↦ cVec (insert a (S i)), hw0, hw1,
        fun i ↦ ⟨insert a (S i), Finset.insert_subset_insert a (hST i), rfl⟩, ?_⟩
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = a
      · subst hy
        have heval : ∀ i, cVec (insert y (S i)) y = ℓ y := fun i ↦ by simp [cVec]
        simp_rw [heval, ← Finset.sum_mul, hw1, one_mul]
        simp [h_l]
      · have heval : ∀ i, cVec (insert a (S i)) y = cVec (S i) y := fun i ↦ by simp [cVec, hy]
        have hz' : ∀ i, cVec (S i) y = z i y := fun i ↦ congrFun (hSz i) y
        have hu_sum := congrFun hsum y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu_sum
        simp_rw [heval, hz']
        rw [hu_sum]
        simp [h_l, h_u, hy]
    have ha_bounds := h_in a (Finset.mem_insert_self a T)
    rcases eq_or_lt_of_le (hlu a) with hlu_eq | hlu_lt
    · have heq : h = h_u := by
        ext y; dsimp only [h_u]
        split_ifs with hy
        · subst hy; linarith
        · rfl
      rwa [heq]
    · let t : ℝ := (u a - h a) / (u a - ℓ a)
      have hden_pos : 0 < u a - ℓ a := sub_pos.mpr hlu_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha_bounds.2) hden_pos.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (h a - ℓ a) / (u a - ℓ a) := by
          dsimp only [t]; field_simp [hden_pos.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr ha_bounds.1) hden_pos.le
      have heq : h = (1 - t) • h_u + t • h_l := by
        ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_u, h_l]
        split_ifs with hy
        · subst hy; dsimp only [t]; field_simp [hden_pos.ne']; ring
        · ring
      rw [heq]
      exact (convex_convexHull ℝ _) h_u_hull h_l_hull ht1 ht0 (sub_add_cancel 1 t)

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Corner distribution induced by placing lower mass `ℓ y` on `y ∈ S` and upper mass `u y` on
`y ∉ S`, normalized to a probability measure. -/
def cornerMeasure [DecidableEq Y] (ℓ u : Y → ℝ) (S : Finset Y) : Measure Y :=
  funToMeasure fun y ↦ (if y ∈ S then ℓ y else u y) / ∑ z, (if z ∈ S then ℓ z else u z)

/-- Definitional unfolding of `cornerMeasure`. -/
lemma cornerMeasure_def [DecidableEq Y] (ℓ u : Y → ℝ) (S : Finset Y) :
    cornerMeasure ℓ u S =
      funToMeasure fun y ↦ (if y ∈ S then ℓ y else u y) / ∑ z, (if z ∈ S then ℓ z else u z) := by
  rfl

/-- Every `cornerMeasure ℓ u S` belongs to `intervalOfMeasures ℓ u` when `ℓ ≤ u` and
`0 < ∑ y, ℓ y`. -/
lemma cornerMeasure_mem_intervalOfMeasures [DecidableEq Y] {ℓ u : Y → ℝ}
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) (S : Finset Y) :
    cornerMeasure ℓ u S ∈ intervalOfMeasures ℓ u := by
  refine mem_intervalOfMeasures_iff.mpr ⟨fun y ↦ if y ∈ S then ℓ y else u y, fun y ↦ ?_, ?_, rfl⟩
  · dsimp only; split_ifs; exacts [⟨le_rfl, hlu y⟩, ⟨hlu y, le_rfl⟩]
  · exact lt_of_lt_of_le hℓ_pos
      (Finset.sum_le_sum fun y _ ↦ by split_ifs; exacts [le_rfl, hlu y])

/-- Every `cornerMeasure ℓ u S` is a probability measure when `0 ≤ ℓ ≤ u` and `0 < ∑ y, ℓ y`. -/
lemma isProbabilityMeasure_cornerMeasure [DecidableEq Y] {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) (S : Finset Y) :
    IsProbabilityMeasure (cornerMeasure ℓ u S) :=
  isProbabilityMeasure_of_mem_intervalOfMeasures hℓ0
    (cornerMeasure_mem_intervalOfMeasures hlu hℓ_pos S)

/-- **Exact corner representation of `intervalOfMeasures`**: under `0 ≤ ℓ ≤ u` and `0 < ∑ y, ℓ y`,
`intervalOfMeasures ℓ u` equals the convex hull of the $2^{|\mathcal{Y}|}$ corner measures
`cornerMeasure ℓ u S` (`S : Finset Y`). -/
theorem intervalOfMeasures_eq_credalHull_corners [DecidableEq Y] [MeasurableSingletonClass Y]
    {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) :
    intervalOfMeasures ℓ u = credalHull (Set.range (cornerMeasure ℓ u)) := by
  apply Set.Subset.antisymm
  · intro P hP
    have hP_prob := isProbabilityMeasure_of_mem_intervalOfMeasures hℓ0 hP
    obtain ⟨h, hh_lu, hh_pos, rfl⟩ := mem_intervalOfMeasures_iff.mp hP
    have hh_hull := mem_convexHull_cornerVec hlu Finset.univ h (fun y _ ↦ hh_lu y)
      (fun y hy ↦ absurd (Finset.mem_univ y) hy)
    have hsub_range :
        ((fun S : Finset Y ↦ fun y ↦ if y ∈ S then ℓ y else u y) ''
          {S : Finset Y | S ⊆ Finset.univ}) ⊆
          Set.range (fun S : Finset Y ↦ fun y ↦ if y ∈ S then ℓ y else u y) := by
      rintro _ ⟨S, _, rfl⟩; exact ⟨S, rfl⟩
    have hh_hull' := convexHull_mono hsub_range hh_hull
    rw [mem_convexHull_iff_exists_fintype] at hh_hull'
    obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := hh_hull'
    choose S hSz using fun i ↦ hz i
    let cVec : Finset Y → Y → ℝ := fun S y ↦ if y ∈ S then ℓ y else u y
    have h_coord : ∀ y, h y = ∑ i, w i * cVec (S i) y := fun y ↦ by
      have hy := congrFun hsum y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
      rw [← hy]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) (congrFun (hSz i) y).symm
    let Z_S : κ → ℝ := fun i ↦ ∑ z, cVec (S i) z
    have hZS_pos : ∀ i, 0 < Z_S i := fun i ↦
      lt_of_lt_of_le hℓ_pos
        (Finset.sum_le_sum fun y _ ↦ by dsimp only [cVec]; split_ifs; exacts [le_rfl, hlu y])
    let Z : ℝ := ∑ z, h z
    have hZ_eq : Z = ∑ i, w i * Z_S i := by
      dsimp only [Z, Z_S]; simp_rw [h_coord, Finset.mul_sum]; exact Finset.sum_comm
    let β : κ → ℝ := fun i ↦ w i * Z_S i / Z
    have hβ0 : ∀ i, 0 ≤ β i := fun i ↦ div_nonneg (mul_nonneg (hw0 i) (hZS_pos i).le) hh_pos.le
    have hβ1 : ∑ i, β i = 1 := by
      simp only [β, ← Finset.sum_div, ← hZ_eq]; exact div_self hh_pos.ne'
    rw [mem_credalHull_iff_measureToFun (by
      rintro _ ⟨S', rfl⟩; exact isProbabilityMeasure_cornerMeasure hℓ0 hlu hℓ_pos S')]
    refine ⟨hP_prob, ?_⟩
    rw [measureToFun_funToMeasure fun y ↦ div_nonneg ((hℓ0 y).trans (hh_lu y).1) hh_pos.le,
      mem_convexHull_iff_exists_fintype]
    refine ⟨κ, inferInstance, β, fun i ↦ measureToFun (cornerMeasure ℓ u (S i)),
      hβ0, hβ1, fun i ↦ ⟨cornerMeasure ℓ u (S i), ⟨S i, rfl⟩, rfl⟩, ?_⟩
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hm_corner : ∀ i, measureToFun (cornerMeasure ℓ u (S i)) y = cVec (S i) y / Z_S i :=
      fun i ↦ by
        rw [cornerMeasure_def, measureToFun_funToMeasure]
        intro w
        exact div_nonneg (by split_ifs; exacts [hℓ0 w, (hℓ0 w).trans (hlu w)]) (hZS_pos i).le
    simp_rw [hm_corner]
    rw [h_coord y]
    change (∑ i, w i * Z_S i / Z * (cVec (S i) y / Z_S i)) = (∑ i, w i * cVec (S i) y) / Z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [(hZS_pos i).ne', hh_pos.ne']
  · have hcred := isCredalSet_intervalOfMeasures ℓ u hℓ0 hℓ_pos
    intro P hP
    rw [mem_credalHull_iff_measureToFun (by
      rintro _ ⟨S', rfl⟩; exact isProbabilityMeasure_cornerMeasure hℓ0 hlu hℓ_pos S')] at hP
    have hsub : Set.range (cornerMeasure ℓ u) ⊆ intervalOfMeasures ℓ u := by
      rintro _ ⟨S, rfl⟩; exact cornerMeasure_mem_intervalOfMeasures hlu hℓ_pos S
    have hconv_sub :
        convexHull ℝ (measureToFun '' Set.range (cornerMeasure ℓ u)) ⊆
          measureToFun '' intervalOfMeasures ℓ u :=
      convexHull_min (Set.image_mono hsub) (isCredalSet_iff_measureToFun.mp hcred).2.2
    obtain ⟨Q, hQ, hPQ⟩ := hconv_sub hP.2
    have _ := hP.1
    have _ := hcred.isProbabilityMeasure hQ
    rwa [measureToFun_inj_of_isFiniteMeasure hPQ.symm]

/-- Every finite interval of measures `intervalOfMeasures ℓ u` (`0 ≤ ℓ ≤ u`, `0 < ∑ y, ℓ y`) is
a finitely generated credal set (FGCS). -/
theorem isFGCS_intervalOfMeasures [MeasurableSingletonClass Y] {ℓ u : Y → ℝ}
    (hℓ0 : ∀ y, 0 ≤ ℓ y) (hlu : ∀ y, ℓ y ≤ u y) (hℓ_pos : 0 < ∑ y, ℓ y) :
    IsFGCS (intervalOfMeasures ℓ u) := by
  classical
  rw [intervalOfMeasures_eq_credalHull_corners hℓ0 hlu hℓ_pos]
  refine isFGCS_credalHull (Set.finite_range _) ?_
  rintro _ ⟨S, rfl⟩
  exact isProbabilityMeasure_cornerMeasure hℓ0 hlu hℓ_pos S

/-- On any finite label set `Y` and for any `d ≥ 0`, `idecInterval π d` is a finitely generated
credal set with closed-form ratio lower and upper probabilities on every subset `A : Finset Y`. -/
theorem idecInterval_isFGCS_equiv [DecidableEq Y] [MeasurableSingletonClass Y]
    (π : StdSimplex ℝ≥0 Y) {d : ℝ} (hd : 0 ≤ d) :
    IsFGCS (idecInterval π d) ∧
      ∀ A : Finset Y,
        lowerProb (idecInterval π d) (A : Set Y) =
          (∑ y ∈ A, (π.weights y : ℝ)) /
            ((∑ y ∈ A, (π.weights y : ℝ)) + (1 + d) * ∑ y ∈ Aᶜ, (π.weights y : ℝ)) ∧
        upperProb (idecInterval π d) (A : Set Y) =
          ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ)) /
            ((1 + d) * ∑ y ∈ A, (π.weights y : ℝ) + ∑ y ∈ Aᶜ, (π.weights y : ℝ)) :=
  ⟨isFGCS_intervalOfMeasures (fun y ↦ (π.weights y).coe_nonneg)
      (fun y ↦ le_mul_of_one_le_left (π.weights y).coe_nonneg (by linarith))
      (by rw [StdSimplex.sum_coe_weights]; exact zero_lt_one),
    fun A ↦ ⟨lowerProb_idecInterval π hd A, upperProb_idecInterval π hd A⟩⟩

end CornerRepresentationAndCorEquiv

section IntervalExample

/-- Benchmark probability vector `π' = (7/10, 2/10, 8/100, 2/100)` on `Fin 4`. -/
def exIntWeights : Fin 4 → ℝ := ![7 / 10, 2 / 10, 8 / 100, 2 / 100]

/-- Every entry of `exIntWeights` is nonnegative. -/
lemma exIntWeights_nonneg (y : Fin 4) : 0 ≤ exIntWeights y := by
  fin_cases y <;> norm_num [exIntWeights]

/-- The entries of `exIntWeights` sum to `1`. -/
lemma exIntWeights_sum : ∑ y : Fin 4, exIntWeights y = 1 := by
  rw [Fin.sum_univ_four]; norm_num [exIntWeights]

/-- Simplex parameter `π' ∈ StdSimplex ℝ≥0 (Fin 4)` induced by `exIntWeights`. -/
def exIntSimplex : StdSimplex ℝ≥0 (Fin 4) :=
  funToSimplex exIntWeights exIntWeights_nonneg exIntWeights_sum

/-- Benchmark imprecision parameter `d = 158 / 100`. -/
def exIntD : ℝ := 158 / 100

/-- Definitional unfolding of `exIntD`. -/
lemma exIntD_def : exIntD = 158 / 100 := by rfl

/-- Exact coordinate values of the scaled upper weight vector `(1 + exIntD) * exIntWeights` on
`Fin 4`. -/
theorem exInt_upper_eq (y : Fin 4) :
    (1 + exIntD) * (exIntSimplex.weights y : ℝ) =
      (![1806 / 1000, 516 / 1000, 2064 / 10000, 516 / 10000] : Fin 4 → ℝ) y := by
  fin_cases y <;> norm_num [exIntSimplex, exIntWeights, exIntD]

/-- Sample unnormalized weight vector `h = (12/10, 3/10, 1/10, 4/100)` sandwiched between
`exIntWeights` and `(1 + exIntD) * exIntWeights`. -/
def exIntSampleH : Fin 4 → ℝ := ![12 / 10, 3 / 10, 1 / 10, 4 / 100]

/-- Normalized distribution `p` induced by `exIntSampleH`. -/
def exIntSampleMeasure : Measure (Fin 4) :=
  funToMeasure fun y ↦ exIntSampleH y / ∑ z, exIntSampleH z

/-- `exIntSampleMeasure` belongs to `idecInterval exIntSimplex exIntD`. -/
theorem exIntSampleMeasure_mem_idecInterval :
    exIntSampleMeasure ∈ idecInterval exIntSimplex exIntD := by
  refine mem_idecInterval_iff.mpr ⟨exIntSampleH, fun y ↦ ?_, ?_, rfl⟩
  · fin_cases y <;> norm_num [exIntSampleH, exIntSimplex, exIntWeights, exIntD]
  · rw [Fin.sum_univ_four]; norm_num [exIntSampleH]

/-- Exact normalized singleton probabilities `120/164, 30/164, 10/164, 4/164` of
`exIntSampleMeasure`. -/
theorem exIntSampleMeasure_weights (y : Fin 4) :
    exIntSampleMeasure.real {y} =
      (![120 / 164, 30 / 164, 10 / 164, 4 / 164] : Fin 4 → ℝ) y := by
  have _ : IsProbabilityMeasure exIntSampleMeasure :=
    isProbabilityMeasure_of_mem_idecInterval exIntSampleMeasure_mem_idecInterval
  rw [← measureToFun_apply, exIntSampleMeasure, measureToFun_funToMeasure]
  · have hsum : ∑ z : Fin 4, exIntSampleH z = 164 / 100 := by
      rw [Fin.sum_univ_four]; norm_num [exIntSampleH]
    rw [hsum]; fin_cases y <;> norm_num [exIntSampleH]
  · intro z
    refine div_nonneg ?_ (by rw [Fin.sum_univ_four]; norm_num [exIntSampleH])
    fin_cases z <;> norm_num [exIntSampleH]

/-- Exact singleton lower probabilities of `idecInterval exIntSimplex exIntD` on `Fin 4`. -/
theorem exInt_lowerProb_singletons (y : Fin 4) :
    lowerProb (idecInterval exIntSimplex exIntD) {y} =
      (![700 / 1474, 200 / 2264, 800 / 24536, 200 / 25484] : Fin 4 → ℝ) y := by
  have hy_pos : 0 < (exIntSimplex.weights y : ℝ) := by
    fin_cases y <;> norm_num [exIntSimplex, exIntWeights]
  rw [lowerProb_idecInterval_singleton exIntSimplex (by norm_num [exIntD]) hy_pos,
    Finset.sum_erase_eq_sub (Finset.mem_univ y), StdSimplex.sum_coe_weights]
  fin_cases y <;> norm_num [exIntSimplex, exIntWeights, exIntD]

/-- Exact singleton upper probabilities of `idecInterval exIntSimplex exIntD` on `Fin 4`. -/
theorem exInt_upperProb_singletons (y : Fin 4) :
    upperProb (idecInterval exIntSimplex exIntD) {y} =
      (![1806 / 2106, 516 / 1316, 2064 / 11264, 516 / 10316] : Fin 4 → ℝ) y := by
  have hy_pos : 0 < (exIntSimplex.weights y : ℝ) := by
    fin_cases y <;> norm_num [exIntSimplex, exIntWeights]
  rw [upperProb_idecInterval_singleton exIntSimplex (by norm_num [exIntD]) hy_pos,
    Finset.sum_erase_eq_sub (Finset.mem_univ y), StdSimplex.sum_coe_weights]
  fin_cases y <;> norm_num [exIntSimplex, exIntWeights, exIntD]

end IntervalExample

section CoolenEquivalenceAndConservativeness

section XiAndHDR

/-- Effective significance level $\xi(\gamma, d) = \gamma / (1 + (1 - \gamma) d)$ for
interval-of-measures highest density regions. -/
def xiParam (γ d : ℝ) : ℝ := γ / (1 + (1 - γ) * d)

/-- Definitional unfolding of `xiParam`. -/
lemma xiParam_def (γ d : ℝ) : xiParam γ d = γ / (1 + (1 - γ) * d) := by rfl

/-- Pointwise evaluation of `xiParam`. -/
@[simp, grind =] lemma xiParam_apply (γ d : ℝ) :
    xiParam γ d = γ / (1 + (1 - γ) * d) := by rfl

/-- For `γ ∈ [0, 1]` and `d ≥ 0`, `0 ≤ xiParam γ d`. -/
lemma xiParam_nonneg {γ d : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hd : 0 ≤ d) :
    0 ≤ xiParam γ d :=
  div_nonneg hγ0 (by nlinarith)

/-- For `γ ≤ 1` and `d ≥ 0`, `xiParam γ d ≤ 1`. -/
lemma xiParam_le_one {γ d : ℝ} (hγ1 : γ ≤ 1) (hd : 0 ≤ d) :
    xiParam γ d ≤ 1 := by
  have hden : 0 < 1 + (1 - γ) * d := by nlinarith
  rw [xiParam_apply, div_le_one hden]
  nlinarith

/-- For `γ ∈ [0, 1]` and `d ≥ 0`, `xiParam γ d ≤ γ`. -/
theorem xiParam_le_self {γ d : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hd : 0 ≤ d) :
    xiParam γ d ≤ γ := by
  rw [xiParam_apply]
  exact div_le_self hγ0 (by nlinarith)

/-- For `γ ∈ (0, 1)` and `d ≥ 0`, `xiParam γ d = γ ↔ d = 0`. -/
theorem xiParam_eq_self_iff {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : 0 ≤ d) :
    xiParam γ d = γ ↔ d = 0 := by
  have hden : 0 < 1 + (1 - γ) * d := by nlinarith
  rw [xiParam_apply, div_eq_iff hden.ne']
  constructor
  · intro heq
    rcases mul_eq_zero.mp (show (1 - γ) * d = 0 by nlinarith) with h1 | h2
    · linarith
    · exact h2
  · rintro rfl; ring

/-- A `(1 - γ)`-Highest Density Region (HDR) for a precise probability measure `P` is a
`(1 - γ)`-IHDR of `{P}`. -/
def IsHDR {Y : Type*} [MeasurableSpace Y] (P : Measure Y) (γ : ℝ) (R : Finset Y) : Prop :=
  IsIHDR {P} γ R

/-- Definitional unfolding of `IsHDR`. -/
lemma isHDR_def {Y : Type*} [MeasurableSpace Y] (P : Measure Y) (γ : ℝ) (R : Finset Y) :
    IsHDR P γ R = IsIHDR {P} γ R := by rfl

/-- Characterization of `IsHDR`. -/
lemma isHDR_iff {Y : Type*} [MeasurableSpace Y] {P : Measure Y} {γ : ℝ}
    {R : Finset Y} :
    IsHDR P γ R ↔
      1 - γ ≤ P.real (R : Set Y) ∧
        ∀ T : Finset Y, 1 - γ ≤ P.real (T : Set Y) → R.card ≤ T.card := by
  simp only [isHDR_def, isIHDR_iff, lowerProb_singleton]

/-- Characterization of `IsHDR` for `categoricalMeasure π`. -/
lemma isHDR_categoricalMeasure_iff {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {π : StdSimplex ℝ≥0 Y} {γ : ℝ} {R : Finset Y} :
    IsHDR (categoricalMeasure π) γ R ↔
      1 - γ ≤ ∑ j ∈ R, (π.weights j : ℝ) ∧
        ∀ T : Finset Y, 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ) → R.card ≤ T.card := by
  have hreal : ∀ T : Finset Y,
      (categoricalMeasure π).real (T : Set Y) = ∑ j ∈ T, (π.weights j : ℝ) := fun T ↦ by
    rw [measureReal_eq_sum_measureToFun]
    exact Finset.sum_congr rfl fun j _ ↦ measureToFun_categoricalMeasure π j
  simp only [isHDR_iff, hreal]

end XiAndHDR

section CoolenTheorem

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Coverage equivalence for `idecInterval π d`: for `γ ≤ 1` and `d ≥ 0`,
`lowerProb (idecInterval π d) A ≥ 1 - γ ↔ ∑ j ∈ A, π_j ≥ 1 - xiParam γ d`. -/
theorem lowerProb_idecInterval_ge_iff (π : StdSimplex ℝ≥0 Y) {γ d : ℝ}
    (hγ1 : γ ≤ 1) (hd : 0 ≤ d) (A : Finset Y) :
    1 - γ ≤ lowerProb (idecInterval π d) (A : Set Y) ↔
      1 - xiParam γ d ≤ ∑ j ∈ A, (π.weights j : ℝ) := by
  let S : ℝ := ∑ j ∈ A, (π.weights j : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (π.weights j).coe_nonneg
  have hS1 : S ≤ 1 := by
    rw [← StdSimplex.sum_coe_weights π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun j _ _ ↦ (π.weights j).coe_nonneg
  have hden_pos : 0 < S + (1 + d) * (1 - S) := by nlinarith
  have hden_xi_pos : 0 < 1 + (1 - γ) * d := by nlinarith
  rw [lowerProb_idecInterval_eq_sum_sub π hd A]
  change 1 - γ ≤ S / (S + (1 + d) * (1 - S)) ↔ 1 - γ / (1 + (1 - γ) * d) ≤ S
  rw [le_div_iff₀ hden_pos]
  have h_xi_eq : 1 - γ / (1 + (1 - γ) * d) = ((1 - γ) * (1 + d)) / (1 + (1 - γ) * d) := by
    field_simp [hden_xi_pos.ne']; ring
  rw [h_xi_eq, div_le_iff₀ hden_xi_pos]
  constructor <;> intro h <;> linarith

/-- For `γ ≤ 1` and `d ≥ 0`, `R` is a `(1 - γ)`-IHDR of `idecInterval π d` if and only if `R` is
a `(1 - xiParam γ d)`-HDR of `categoricalMeasure π`. -/
theorem isIHDR_idecInterval_iff_isHDR (π : StdSimplex ℝ≥0 Y) {γ d : ℝ}
    (hγ1 : γ ≤ 1) (hd : 0 ≤ d) (R : Finset Y) :
    IsIHDR (idecInterval π d) γ R ↔ IsHDR (categoricalMeasure π) (xiParam γ d) R := by
  rw [isIHDR_iff, isHDR_categoricalMeasure_iff]
  simp only [lowerProb_idecInterval_ge_iff π hγ1 hd]

end CoolenTheorem

section AugmentedHDRAndOptimalD

/-- Predicate specifying that `R_star` is an augmented `(1 - γ)`-HDR: obtained from a
`(1 - γ)`-HDR `R` of `π`, keeping `R` when `∑_{j ∈ R} π_j > 1 - γ` and inserting a maximizer in
`Finset.univ \ R` when `∑_{j ∈ R} π_j = 1 - γ`. -/
def isAugmentedHDR {Y : Type*} [Fintype Y] [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) (γ : ℝ)
    (R_star : Finset Y) : Prop :=
  ∃ R : Finset Y,
    (1 - γ ≤ ∑ j ∈ R, (π.weights j : ℝ) ∧
      ∀ T : Finset Y, 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ) → R.card ≤ T.card) ∧
    ((1 - γ < ∑ j ∈ R, (π.weights j : ℝ) ∧ R_star = R) ∨
      (∑ j ∈ R, (π.weights j : ℝ) = 1 - γ ∧
        (((Finset.univ \ R).Nonempty ∧
          ∃ j₀ ∈ Finset.univ \ R,
            (∀ j ∈ Finset.univ \ R, (π.weights j : ℝ) ≤ (π.weights j₀ : ℝ)) ∧
            R_star = insert j₀ R) ∨
         (Finset.univ \ R = ∅ ∧ R_star = R))))

/-- Definitional unfolding of `isAugmentedHDR`. -/
lemma isAugmentedHDR_def {Y : Type*} [Fintype Y] [DecidableEq Y] (π : StdSimplex ℝ≥0 Y) (γ : ℝ)
    (R_star : Finset Y) :
    isAugmentedHDR π γ R_star =
      (∃ R : Finset Y,
        (1 - γ ≤ ∑ j ∈ R, (π.weights j : ℝ) ∧
          ∀ T : Finset Y, 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ) → R.card ≤ T.card) ∧
        ((1 - γ < ∑ j ∈ R, (π.weights j : ℝ) ∧ R_star = R) ∨
          (∑ j ∈ R, (π.weights j : ℝ) = 1 - γ ∧
            (((Finset.univ \ R).Nonempty ∧
              ∃ j₀ ∈ Finset.univ \ R,
                (∀ j ∈ Finset.univ \ R, (π.weights j : ℝ) ≤ (π.weights j₀ : ℝ)) ∧
                R_star = insert j₀ R) ∨
             (Finset.univ \ R = ∅ ∧ R_star = R))))) := by rfl

/-- Characterization of `isAugmentedHDR` in terms of `IsHDR (categoricalMeasure π)`. -/
lemma isAugmentedHDR_iff_exists_isHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : StdSimplex ℝ≥0 Y) (γ : ℝ)
    (R_star : Finset Y) :
    isAugmentedHDR π γ R_star ↔
      ∃ R : Finset Y, IsHDR (categoricalMeasure π) γ R ∧
        ((1 - γ < ∑ j ∈ R, (π.weights j : ℝ) ∧ R_star = R) ∨
          (∑ j ∈ R, (π.weights j : ℝ) = 1 - γ ∧
            (((Finset.univ \ R).Nonempty ∧
              ∃ j₀ ∈ Finset.univ \ R,
                (∀ j ∈ Finset.univ \ R, (π.weights j : ℝ) ≤ (π.weights j₀ : ℝ)) ∧
                R_star = insert j₀ R) ∨
             (Finset.univ \ R = ∅ ∧ R_star = R)))) := by
  simp only [isAugmentedHDR_def, isHDR_categoricalMeasure_iff]

/-- Concrete augmented `(1 - γ)`-HDR selector `R_γ^*`: picks a minimum-cardinality `(1 - γ)`-HDR
`R_γ` and, when `∑_{j ∈ R_γ} π_j = 1 - γ` and `Finset.univ \ R_γ` is nonempty, inserts a
maximizer of `π` on `Finset.univ \ R_γ`. -/
noncomputable def augHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) (γ : ℝ) : Finset Y :=
  let feasible : Finset (Finset Y) :=
    Finset.univ.filter fun T : Finset Y ↦ 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)
  if hfeas : feasible.Nonempty then
    let R := (feasible.exists_min_image Finset.card hfeas).choose
    if _ : 1 - γ < ∑ j ∈ R, (π.weights j : ℝ) then R
    else if hne : (Finset.univ \ R).Nonempty then
      insert (Finset.exists_max_image (Finset.univ \ R)
        (fun j ↦ (π.weights j : ℝ)) hne).choose R
    else R
  else Finset.univ

/-- For every `γ ≥ 0`, `augHDR π γ` satisfies `isAugmentedHDR π γ`. -/
theorem augHDR_isAugmentedHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ : 0 ≤ γ) :
    isAugmentedHDR π γ (augHDR π γ) := by
  have hfeas : (Finset.univ.filter fun T : Finset Y ↦
      1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [StdSimplex.sum_coe_weights]; linarith
  let R := ((Finset.univ.filter fun T : Finset Y ↦
      1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)).exists_min_image Finset.card hfeas).choose
  have hR_spec := ((Finset.univ.filter fun T : Finset Y ↦
      1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ)).exists_min_image Finset.card hfeas).choose_spec
  have hR_cov : 1 - γ ≤ ∑ j ∈ R, (π.weights j : ℝ) := (Finset.mem_filter.mp hR_spec.1).2
  have hR_min : ∀ T : Finset Y, 1 - γ ≤ ∑ j ∈ T, (π.weights j : ℝ) → R.card ≤ T.card :=
    fun T hT ↦ hR_spec.2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  dsimp only [augHDR]
  simp only [hfeas, ↓reduceDIte]
  by_cases hgt : 1 - γ < ∑ j ∈ R, (π.weights j : ℝ)
  · have hgt' := hgt; dsimp only [R] at hgt'
    simp only [hgt', ↓reduceDIte]
    exact ⟨R, ⟨hR_cov, hR_min⟩, Or.inl ⟨hgt, rfl⟩⟩
  · have heq : ∑ j ∈ R, (π.weights j : ℝ) = 1 - γ := le_antisymm (not_lt.mp hgt) hR_cov
    have hgt' := hgt; dsimp only [R] at hgt'
    simp only [hgt', ↓reduceDIte]
    by_cases hne : (Finset.univ \ R).Nonempty
    · have hne' := hne; dsimp only [R] at hne'
      simp only [hne', ↓reduceDIte]
      have hj₀ := (Finset.exists_max_image (Finset.univ \ R)
        (fun j ↦ (π.weights j : ℝ)) hne).choose_spec
      exact ⟨R, ⟨hR_cov, hR_min⟩, Or.inr ⟨heq, Or.inl ⟨hne, _, hj₀.1, hj₀.2, rfl⟩⟩⟩
    · have hne' := hne; dsimp only [R] at hne'
      simp only [hne', ↓reduceDIte]
      exact ⟨R, ⟨hR_cov, hR_min⟩,
        Or.inr ⟨heq, Or.inr ⟨Finset.not_nonempty_iff_eq_empty.mp hne, rfl⟩⟩⟩

/-- Any augmented HDR `R_star` (`isAugmentedHDR π γ R_star`) achieves strict coverage
`1 - γ < ∑ j ∈ R_star, π_j` unconditionally for all `γ > 0`. -/
theorem strict_coverage_of_isAugmentedHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    {π : StdSimplex ℝ≥0 Y} {γ : ℝ} (hγ : 0 < γ) {R_star : Finset Y}
    (hR_star : isAugmentedHDR π γ R_star) :
    1 - γ < ∑ j ∈ R_star, (π.weights j : ℝ) := by
  obtain ⟨R, _, hbranch⟩ := hR_star
  rcases hbranch with ⟨hgt, rfl⟩ | ⟨heq, hcomp⟩
  · exact hgt
  · have hsum_compl : ∑ j ∈ Finset.univ \ R, (π.weights j : ℝ) = γ := by
      have hpart := Finset.sum_sdiff (Finset.subset_univ R) (f := fun j ↦ (π.weights j : ℝ))
      rw [StdSimplex.sum_coe_weights, heq] at hpart
      linarith
    rcases hcomp with ⟨_, j₀, hj₀_mem, hj₀_max, rfl⟩ | ⟨hempty, rfl⟩
    · have hj₀_pos : 0 < (π.weights j₀ : ℝ) := by
        by_contra hle
        push Not at hle
        have hsum_le : ∑ j ∈ Finset.univ \ R, (π.weights j : ℝ) ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ (hj₀_max j hj).trans hle
        linarith
      rw [Finset.sum_insert (Finset.mem_sdiff.mp hj₀_mem).2, heq]
      linarith
    · rw [hempty, Finset.sum_empty] at hsum_compl; linarith

/-- `augHDR π γ` achieves strict coverage `1 - γ < ∑ j ∈ augHDR π γ, π_j` unconditionally for
every `γ > 0`. -/
theorem strict_coverage_augHDR {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : StdSimplex ℝ≥0 Y) {γ : ℝ} (hγ : 0 < γ) :
    1 - γ < ∑ j ∈ augHDR π γ, (π.weights j : ℝ) :=
  strict_coverage_of_isAugmentedHDR hγ (augHDR_isAugmentedHDR π hγ.le)

/-- Analytic imprecision parameter `d* = (γ / (1 - cov) - 1) / (1 - γ)` matching effective
significance `xiParam γ d*` to `1 - cov`. -/
def optimalDStar (γ cov : ℝ) : ℝ := (γ / (1 - cov) - 1) / (1 - γ)

/-- Definitional unfolding of `optimalDStar`. -/
lemma optimalDStar_def (γ cov : ℝ) :
    optimalDStar γ cov = (γ / (1 - cov) - 1) / (1 - γ) := by rfl

/-- Pointwise evaluation of `optimalDStar`. -/
@[simp, grind =] lemma optimalDStar_apply (γ cov : ℝ) :
    optimalDStar γ cov = (γ / (1 - cov) - 1) / (1 - γ) := by rfl

/-- For `γ < 1` and `1 - γ < cov < 1`, `0 < optimalDStar γ cov`. -/
lemma optimalDStar_pos {γ cov : ℝ} (hγ1 : γ < 1) (hcov_low : 1 - γ < cov)
    (hcov_high : cov < 1) : 0 < optimalDStar γ cov := by
  have h1c : 0 < 1 - cov := sub_pos.mpr hcov_high
  have hgt : 1 < γ / (1 - cov) := (one_lt_div h1c).mpr (by linarith)
  exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr hγ1)

/-- For `γ < 1` and `1 - γ < cov < 1`, `0 ≤ optimalDStar γ cov`. -/
lemma optimalDStar_nonneg {γ cov : ℝ} (hγ1 : γ < 1) (hcov_low : 1 - γ < cov)
    (hcov_high : cov < 1) : 0 ≤ optimalDStar γ cov :=
  (optimalDStar_pos hγ1 hcov_low hcov_high).le

/-- Exact inverse identity `xiParam γ (optimalDStar γ cov) = 1 - cov` when `0 < γ < 1` and
`cov < 1`. -/
theorem xiParam_optimalDStar_eq {γ cov : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcov_high : cov < 1) : xiParam γ (optimalDStar γ cov) = 1 - cov := by
  rw [xiParam_apply, optimalDStar_apply]
  field_simp [hγ0.ne', (sub_pos.mpr hcov_high).ne', (sub_pos.mpr hγ1).ne']
  ring

/-- `1 - xiParam γ (optimalDStar γ cov) = cov` when `0 < γ < 1` and `cov < 1`. -/
theorem one_sub_xiParam_optimalDStar_eq {γ cov : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcov_high : cov < 1) : 1 - xiParam γ (optimalDStar γ cov) = cov := by
  rw [xiParam_optimalDStar_eq hγ0 hγ1 hcov_high]; ring

private lemma exInt_sum_lt_of_card_lt_three {T : Finset (Fin 4)} (hT : T.card < 3) :
    ∑ j ∈ T, (exIntSimplex.weights j : ℝ) < 19 / 20 := by
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1 | h2
  · obtain rfl := Finset.card_eq_zero.mp h0; norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton]; fin_cases a <;> norm_num [exIntSimplex, exIntWeights]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hab]
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim (hab rfl) | norm_num [exIntSimplex, exIntWeights]

/-- For `exIntSimplex` and `γ = 1 / 20`, `{0, 1, 2}` is a `95 / 100`-HDR with coverage
`98 / 100`. -/
theorem exInt_isHDR :
    IsHDR (categoricalMeasure exIntSimplex) (1 / 20 : ℝ) ({0, 1, 2} : Finset (Fin 4)) := by
  rw [isHDR_categoricalMeasure_iff]
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [exIntSimplex, exIntWeights]
  · by_contra hlt
    push Not at hlt
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    linarith [exInt_sum_lt_of_card_lt_three (hcard ▸ hlt)]

/-- Uniqueness of `{0, 1, 2}` as the `95 / 100`-HDR of `exIntSimplex`. -/
theorem exInt_hdr_unique {R : Finset (Fin 4)}
    (hR : IsHDR (categoricalMeasure exIntSimplex) (1 / 20 : ℝ) R) :
    R = ({0, 1, 2} : Finset (Fin 4)) := by
  rw [isHDR_categoricalMeasure_iff] at hR
  have hcard_le : R.card ≤ 3 := by
    simpa using hR.2 ({0, 1, 2} : Finset (Fin 4)) (by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [exIntSimplex, exIntWeights])
  have hmem : ∀ i : Fin 4, i ≠ 3 → i ∈ R := by
    intro i hi
    by_contra hni
    have hsub : R ⊆ Finset.univ.erase i := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hni (heq ▸ hx), Finset.mem_univ x⟩
    have hsum : ∑ j ∈ R, (exIntSimplex.weights j : ℝ) ≤
        1 - (exIntSimplex.weights i : ℝ) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun j _ _ ↦ (exIntSimplex.weights j).coe_nonneg
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), StdSimplex.sum_coe_weights] at hle
      exact hle
    have hcov := hR.1
    fin_cases i
    · norm_num [exIntSimplex, exIntWeights] at hcov hsum; linarith
    · norm_num [exIntSimplex, exIntWeights] at hcov hsum; linarith
    · norm_num [exIntSimplex, exIntWeights] at hcov hsum; linarith
    · exact absurd rfl hi
  have hsub012 : ({0, 1, 2} : Finset (Fin 4)) ⊆ R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hmem _ (by decide)
  exact (Finset.eq_of_subset_of_card_le hsub012 (by simpa using hcard_le)).symm

/-- At `γ = 1 / 20` on `exIntSimplex`, `augHDR = {0, 1, 2}` has coverage `98 / 100`,
`optimalDStar = 30 / 19`, `xiParam = 1 / 50`, and `{0, 1, 2}` is a `95 / 100`-IHDR of
`idecInterval exIntSimplex (30 / 19)`. -/
theorem exInt_optimalDStar_and_ihdr :
    augHDR exIntSimplex (1 / 20 : ℝ) = ({0, 1, 2} : Finset (Fin 4)) ∧
      ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), (exIntSimplex.weights j : ℝ) = 98 / 100 ∧
      optimalDStar (1 / 20 : ℝ) (98 / 100 : ℝ) = 30 / 19 ∧
      xiParam (1 / 20 : ℝ) (30 / 19 : ℝ) = 1 / 50 ∧
      IsIHDR (idecInterval exIntSimplex (30 / 19 : ℝ)) (1 / 20 : ℝ)
        ({0, 1, 2} : Finset (Fin 4)) := by
  have hcov : ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), (exIntSimplex.weights j : ℝ) = 98 / 100 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [exIntSimplex, exIntWeights]
  have hd_val : optimalDStar (1 / 20 : ℝ) (98 / 100 : ℝ) = 30 / 19 := by norm_num [optimalDStar]
  have hxi_val : xiParam (1 / 20 : ℝ) (30 / 19 : ℝ) = 1 / 50 := by norm_num [xiParam]
  have haug : augHDR exIntSimplex (1 / 20 : ℝ) = ({0, 1, 2} : Finset (Fin 4)) := by
    obtain ⟨R, hR_hdr, hbranch⟩ := (isAugmentedHDR_iff_exists_isHDR exIntSimplex (1 / 20 : ℝ)
      (augHDR exIntSimplex (1 / 20 : ℝ))).mp (augHDR_isAugmentedHDR exIntSimplex (by norm_num))
    obtain rfl := exInt_hdr_unique hR_hdr
    rcases hbranch with ⟨_, heq⟩ | ⟨heq, _⟩
    · exact heq
    · rw [hcov] at heq; norm_num at heq
  have hihdr : IsIHDR (idecInterval exIntSimplex (30 / 19 : ℝ)) (1 / 20 : ℝ)
      ({0, 1, 2} : Finset (Fin 4)) := by
    rw [isIHDR_idecInterval_iff_isHDR exIntSimplex (by norm_num) (by norm_num),
      hxi_val, isHDR_categoricalMeasure_iff, hcov]
    refine ⟨by norm_num, fun T hT ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    linarith [exInt_sum_lt_of_card_lt_three (hcard ▸ hlt)]
  exact ⟨haug, hcov, hd_val, hxi_val, hihdr⟩

end AugmentedHDRAndOptimalD

section ConservativenessAppE

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Whenever `0 ≤ γ < 1`, `0 ≤ d`, and `lowerProb (idecInterval π d) R = 1 - γ`, the degree of
conservativeness `upperProb (idecInterval π d) R - (1 - γ)` equals
`γ * (1 - γ) * d * (2 + d) / ((1 - γ) * (1 + d) ^ 2 + γ)`. -/
theorem idecConservativeness_eq (π : StdSimplex ℝ≥0 Y) {γ d : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 0 ≤ d) (R : Finset Y)
    (hlow : lowerProb (idecInterval π d) (R : Set Y) = 1 - γ) :
    upperProb (idecInterval π d) (R : Set Y) - (1 - γ) =
      γ * (1 - γ) * d * (2 + d) / ((1 - γ) * (1 + d) ^ 2 + γ) := by
  let S : ℝ := ∑ j ∈ R, (π.weights j : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (π.weights j).coe_nonneg
  have hS1 : S ≤ 1 := by
    rw [← StdSimplex.sum_coe_weights π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      fun j _ _ ↦ (π.weights j).coe_nonneg
  have hden_low : 0 < S + (1 + d) * (1 - S) := by nlinarith
  have hden_xi : 0 < 1 + (1 - γ) * d := by nlinarith
  have hlow_eq : S / (S + (1 + d) * (1 - S)) = 1 - γ := by
    rwa [← lowerProb_idecInterval_eq_sum_sub π hd R]
  have hS_mul : S * (1 + (1 - γ) * d) = (1 - γ) * (1 + d) := by
    have hmul := (div_eq_iff hden_low.ne').mp hlow_eq
    linarith
  have hS_val : S = (1 - γ) * (1 + d) / (1 + (1 - γ) * d) :=
    (eq_div_iff hden_xi.ne').mpr hS_mul
  have h1S_val : 1 - S = γ / (1 + (1 - γ) * d) := by
    rw [hS_val]; field_simp [hden_xi.ne']; ring
  have hden_over : 0 < (1 - γ) * (1 + d) ^ 2 + γ := by nlinarith [sq_nonneg (1 + d)]
  rw [upperProb_idecInterval_eq_sum_sub π hd R]
  change ((1 + d) * S) / ((1 + d) * S + (1 - S)) - (1 - γ) =
    γ * (1 - γ) * d * (2 + d) / ((1 - γ) * (1 + d) ^ 2 + γ)
  rw [h1S_val, hS_val]
  field_simp [hden_xi.ne', hden_over.ne']
  ring

/-- When `0 < γ < 1` and `cov = ∑ j ∈ R_star, π_j` satisfies `1 - γ < cov < 1`, setting
`d = optimalDStar γ cov` yields `lowerProb (idecInterval π d) R_star = 1 - γ` and the closed-form
conservativeness identity for `upperProb (idecInterval π d) R_star - (1 - γ)`. -/
theorem idecConservativeness_at_optimalDStar (π : StdSimplex ℝ≥0 Y) {γ cov : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (R_star : Finset Y)
    (hcov_eq : cov = ∑ j ∈ R_star, (π.weights j : ℝ))
    (hcov_low : 1 - γ < cov) (hcov_high : cov < 1) :
    lowerProb (idecInterval π (optimalDStar γ cov)) (R_star : Set Y) = 1 - γ ∧
      upperProb (idecInterval π (optimalDStar γ cov)) (R_star : Set Y) - (1 - γ) =
        γ * (1 - γ) * optimalDStar γ cov * (2 + optimalDStar γ cov) /
          ((1 - γ) * (1 + optimalDStar γ cov) ^ 2 + γ) := by
  let d := optimalDStar γ cov
  have hd : 0 ≤ d := optimalDStar_nonneg hγ1 hcov_low hcov_high
  have hden_xi : 0 < 1 + (1 - γ) * d := by nlinarith
  have hxi : γ / (1 + (1 - γ) * d) = 1 - cov :=
    xiParam_optimalDStar_eq hγ0 hγ1 hcov_high
  have hden_low : 0 < cov + (1 + d) * (1 - cov) := by nlinarith
  have hlow : lowerProb (idecInterval π d) (R_star : Set Y) = 1 - γ := by
    rw [lowerProb_idecInterval_eq_sum_sub π hd R_star, ← hcov_eq, div_eq_iff hden_low.ne']
    have hcov_mul : cov * (1 + (1 - γ) * d) = (1 - γ) * (1 + d) := by
      rw [show cov = 1 - γ / (1 + (1 - γ) * d) by linarith]
      field_simp [hden_xi.ne']; ring
    linarith
  exact ⟨hlow, idecConservativeness_eq π hγ0.le hγ1 hd R_star hlow⟩

end ConservativenessAppE

end CoolenEquivalenceAndConservativeness

end Papers.arxiv_2512_05526

end
