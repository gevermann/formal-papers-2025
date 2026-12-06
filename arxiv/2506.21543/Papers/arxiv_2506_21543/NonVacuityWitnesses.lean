module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_21543.InformationLimits
public import Papers.arxiv_2506_21543.Model
public import Papers.arxiv_2506_21543.SpectralTests
public import Papers.arxiv_2506_21543.UnknownNonAC

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2506_21543.RiskAndLikelihood

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module constructs concrete non-degenerate probability measures on `ℝ` and clique-size
sequences jointly inhabiting the hypotheses and conclusions of the main finite-sample and
asymptotic detection-limit theorems of the formalization.

## Main declarations

- **Finite-sample witness**: `exists_joint_finite_nonvacuity_witness`.
- **Asymptotic witness**: `exists_joint_asymptotic_nonvacuity_witness`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 3.1--3.2 main theorems (`arxiv_draft_May28_2026.tex:208-291`):
  `exists_joint_finite_nonvacuity_witness`, `exists_joint_asymptotic_nonvacuity_witness`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_21543/ErrataWitnesses.lean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2506_21543

/-! ### Private Discrete Measure Helpers -/

private noncomputable def twoPtMeasure (p₀ p₁ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 + ENNReal.ofReal p₁ • Measure.dirac 1

private lemma isProbabilityMeasure_twoPtMeasure {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) : IsProbabilityMeasure (twoPtMeasure p₀ p₁) := by
  refine ⟨?_⟩
  simp [twoPtMeasure, ← ENNReal.ofReal_add hp₀ hp₁, hsum]

private lemma integral_twoPtMeasure {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (g : ℝ → ℝ) :
    ∫ x, g x ∂(twoPtMeasure p₀ p₁) = p₀ * g 0 + p₁ * g 1 := by
  have hi₀ : Integrable g (ENNReal.ofReal p₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable g (ENNReal.ofReal p₁ • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPtMeasure, integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    smul_eq_mul, smul_eq_mul]

private lemma lintegral_twoPtMeasure (p₀ p₁ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(twoPtMeasure p₀ p₁) = ENNReal.ofReal p₀ * f 0 + ENNReal.ofReal p₁ * f 1 := by
  rw [twoPtMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private lemma twoPtMeasure_withDensity_eq {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    twoPtMeasure q₀ q₁ =
      (twoPtMeasure p₀ p₁).withDensity fun x ↦
        ENNReal.ofReal (if x = 0 then q₀ / p₀ else if x = 1 then q₁ / p₁ else 0) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_twoPtMeasure]
  simp only [twoPtMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
    simp [h0, h1, ← ENNReal.ofReal_mul hp₀.le, ← ENNReal.ofReal_mul hp₁.le,
      mul_div_cancel₀ _ hp₀.ne', mul_div_cancel₀ _ hp₁.ne']

private lemma chiSqDiv_twoPtMeasure {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) :
    chiSqDiv (twoPtMeasure q₀ q₁) (twoPtMeasure p₀ p₁) =
      ENNReal.ofReal (p₀ * (q₀ / p₀ - 1) ^ 2 + p₁ * (q₁ / p₁ - 1) ^ 2) := by
  have hwd := twoPtMeasure_withDensity_eq hp₀ hp₁ (q₀ := q₀) (q₁ := q₁)
  let f : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (if x = 0 then q₀ / p₀ else if x = 1 then q₁ / p₁ else 0)
  have hf_meas : Measurable f :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)).ennreal_ofReal
  have hfin : IsFiniteMeasure (twoPtMeasure p₀ p₁) := ⟨by simp [twoPtMeasure]⟩
  have hac : twoPtMeasure q₀ q₁ ≪ twoPtMeasure p₀ p₁ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (twoPtMeasure q₀ q₁).rnDeriv (twoPtMeasure p₀ p₁) =ᵐ[twoPtMeasure p₀ p₁] f := by
    rw [hwd]; exact Measure.rnDeriv_withDensity _ hf_meas
  rw [chiSqDiv_of_ac hac]
  have hcongr : ∫⁻ x, ENNReal.ofReal
        ((((twoPtMeasure q₀ q₁).rnDeriv (twoPtMeasure p₀ p₁) x).toReal - 1) ^ 2)
        ∂(twoPtMeasure p₀ p₁) =
      ∫⁻ x, ENNReal.ofReal (((f x).toReal - 1) ^ 2) ∂(twoPtMeasure p₀ p₁) :=
    lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr, lintegral_twoPtMeasure]
  have h0 : (f 0).toReal = q₀ / p₀ := by
    dsimp [f]; rw [ite_eq_left rfl, ENNReal.toReal_ofReal (div_nonneg hq₀ hp₀.le)]
  have h1 : (f 1).toReal = q₁ / p₁ := by
    dsimp [f]
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, ENNReal.toReal_ofReal (div_nonneg hq₁ hp₁.le)]
  rw [h0, h1, ← ENNReal.ofReal_mul hp₀.le, ← ENNReal.ofReal_mul hp₁.le,
    ← ENNReal.ofReal_add (mul_nonneg hp₀.le (sq_nonneg _)) (mul_nonneg hp₁.le (sq_nonneg _))]

private noncomputable def threePtMeasure (p₀ p₁ p₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 + ENNReal.ofReal p₁ • Measure.dirac 1 +
    ENNReal.ofReal p₂ • Measure.dirac 2

private lemma isProbabilityMeasure_threePtMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) : IsProbabilityMeasure (threePtMeasure p₀ p₁ p₂) := by
  refine ⟨?_⟩
  simp [threePtMeasure, ← ENNReal.ofReal_add hp₀ hp₁,
    ← ENNReal.ofReal_add (add_nonneg hp₀ hp₁) hp₂, hsum]

private lemma threePtMeasure_ae_mem_Icc {p₀ p₁ p₂ : ℝ} :
    ∀ᵐ y ∂(threePtMeasure p₀ p₁ p₂), y ∈ Set.Icc (0 : ℝ) 2 := by
  have hnull : threePtMeasure p₀ p₁ p₂ (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
    simp [threePtMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact ae_iff.mpr hnull

private lemma integral_id_threePtMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) : ∫ y : ℝ, y ∂(threePtMeasure p₀ p₁ p₂) = p₁ + 2 * p₂ := by
  have hi₀ : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal p₀ • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal p₁ • Measure.dirac 1) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi₂ : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal p₂ • Measure.dirac 2) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [threePtMeasure, integral_add_measure (hi₀.add_measure hi₁) hi₂,
    integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma threePtMeasure_eq_withDensity (p₀ p₁ p₂ : ℝ) :
    threePtMeasure p₀ p₁ p₂ =
      (Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2).withDensity fun x ↦
        ENNReal.ofReal (if x = 0 then p₀ else if x = 1 then p₁ else if x = 2 then p₂ else 0) := by
  let ν : Measure ℝ := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  simp only [lintegral_add_measure, lintegral_dirac, threePtMeasure,
    add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;>
    simp [h0, h1, h2]

private lemma twoPtMeasure_ae_mem_Icc {p₀ p₁ : ℝ} :
    ∀ᵐ y ∂(twoPtMeasure p₀ p₁), y ∈ Set.Icc (0 : ℝ) 1 := by
  have hnull : twoPtMeasure p₀ p₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [twoPtMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact ae_iff.mpr hnull

private lemma real_log_nine_lt_three : Real.log 9 < 3 := by
  rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_three_lt_d9]

private lemma real_log_eight_lt_three : Real.log 8 < 3 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

/-! ### Finite-Sample Joint Non-Vacuity Witness -/

/-- Joint finite-sample non-vacuity witness on a non-degenerate graph (`n = 1200`, `k = 1000`,
`δ = 1 / 2`) simultaneously satisfying the exact finite-`n` hypotheses of:
- `testRisk_optimalTest_le_pow_one_sub`,
- `testRisk_spectralTest_le_of_bdd_diff_means`,
- `testRisk_densitySpectralTest_le`, and
- `testRisk_densitySpectralTest_le_of_known_densities`,
together with a separating `OrdConnected` interval `I` for `intervalScanTest`. -/
theorem exists_joint_finite_nonvacuity_witness :
    ∃ (n k : ℕ) (a b δ : ℝ) (ν P Q : Measure ℝ) (p q : ℝ → ℝ) (A B I : Set ℝ),
      2 ≤ k ∧ k < n ∧ 0 < δ ∧ δ < 1 ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ SigmaFinite ν ∧
      MeasurableSet A ∧ P A = 0 ∧ 0 < Q.real A ∧
      I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I ∧
      (∀ᵐ y ∂P, y ∈ Set.Icc a b) ∧ (∀ᵐ y ∂Q, y ∈ Set.Icc a b) ∧
      spectralBddThreshold a b δ n <
        ((k : ℝ) - 1) * (|∫ y, y ∂Q - ∫ y, y ∂P| -
          (b - a) * √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))) ∧
      Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      P = ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
      Q = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) ∧
      MeasurableSet B ∧
      4 * √(Real.log 9 * n + Real.log (4 / δ)) <
        ((k : ℝ) - 1) * ((P.real B - Q.real B) - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))) ∧
      4 * √(Real.log 9 * n + Real.log (4 / δ)) <
        ((k : ℝ) - 1) * (probTvDist P Q - √(2 / (k.choose 2 : ℝ) * Real.log (4 / δ))) ∧
      testRisk (nullMeasure n P) (altMeasure n k P Q)
        (spectralTest n (∫ y, y ∂P) (spectralBddThreshold a b δ n)) ≤ δ ∧
      testRisk (nullMeasure n P) (altMeasure n k P Q)
        (densitySpectralTest n P B (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ ∧
      testRisk (nullMeasure n P) (altMeasure n k P Q)
        (densitySpectralTest n P {x | q x < p x} (4 * √(Real.log 9 * n + Real.log (4 / δ)))) ≤ δ ∧
      testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) ≤ (1 - Q.real A) ^ (k.choose 2) := by
  let ν : Measure ℝ := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2
  let P : Measure ℝ := threePtMeasure (1 / 2) (1 / 2) 0
  let Q : Measure ℝ := threePtMeasure 0 (1 / 2) (1 / 2)
  let p : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 2 else if x = 1 then 1 / 2 else if x = 2 then 0 else 0
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 0 else if x = 1 then 1 / 2 else if x = 2 then 1 / 2 else 0
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_threePtMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_threePtMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hP_wd : P = ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
    threePtMeasure_eq_withDensity (1 / 2) (1 / 2) 0
  have hQ_wd : Q = ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) :=
    threePtMeasure_eq_withDensity 0 (1 / 2) (1 / 2)
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const
        (Measurable.ite (measurableSet_singleton 2) measurable_const measurable_const))
  have hq_meas : Measurable q :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const
        (Measurable.ite (measurableSet_singleton 2) measurable_const measurable_const))
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ by dsimp [p]; split_ifs <;> norm_num
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ by dsimp [q]; split_ifs <;> norm_num
  let I : Set ℝ := Set.Icc (3 / 2 : ℝ) (5 / 2)
  have hPI0 : P I = 0 := by
    simp [P, threePtMeasure, Measure.dirac_apply' _ measurableSet_Icc, I]; norm_num
  have hQI_pos : 0 < Q.real I := by
    have hQI : Q I = ENNReal.ofReal (1 / 2) := by
      simp [Q, threePtMeasure, Measure.dirac_apply' _ measurableSet_Icc, I]; norm_num
    rw [measureReal_def, hQI, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hPA0 : P {2} = 0 := by
    simp [P, threePtMeasure]
  have hQA_pos : 0 < Q.real {2} := by
    have hQA : Q {2} = ENNReal.ofReal (1 / 2) := by
      simp [Q, threePtMeasure]
    rw [measureReal_def, hQA, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hP_Icc : ∀ᵐ y ∂P, y ∈ Set.Icc (0 : ℝ) 2 := threePtMeasure_ae_mem_Icc
  have hQ_Icc : ∀ᵐ y ∂Q, y ∈ Set.Icc (0 : ℝ) 2 := threePtMeasure_ae_mem_Icc
  have hmean_diff : |∫ y, y ∂Q - ∫ y, y ∂P| = 1 := by
    rw [integral_id_threePtMeasure (by norm_num) (by norm_num) (by norm_num),
      integral_id_threePtMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hP0 : P.real {0} = 1 / 2 := by
    have h0 : P {0} = ENNReal.ofReal (1 / 2) := by
      simp [P, threePtMeasure]
    rw [measureReal_def, h0, ENNReal.toReal_ofReal (by norm_num)]
  have hQ0 : Q.real {0} = 0 := by
    have h0 : Q {0} = 0 := by
      simp [Q, threePtMeasure]
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hsub_eq : {x : ℝ | q x < p x} = {0} := by
    ext x; dsimp [p, q]
    by_cases h0 : x = 0
    · simp [h0]
    · by_cases h1 : x = 1
      · simp [h1]
      · by_cases h2 : x = 2 <;> simp [h0, h1, h2]
  have htv_eq : probTvDist P Q = 1 / 2 := by
    rw [probTvDist_eq_measureReal_sub_of_density hp_meas hq_meas hp_nn hq_nn hP_wd hQ_wd,
      hsub_eq, hP0, hQ0]
    norm_num
  have hsqrt_log_n : √(Real.log 9 * (1200 : ℕ) + Real.log (4 / (1 / 2 : ℝ))) < 61 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have h4div : (4 / (1 / 2 : ℝ) : ℝ) = 8 := by norm_num
    rw [h4div, Nat.cast_ofNat]
    linarith [real_log_nine_lt_three, real_log_eight_lt_three]
  have hsqrt_k : √(2 / ((1000 : ℕ).choose 2 : ℝ) * Real.log (4 / (1 / 2 : ℝ))) < 1 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hch : (1000 : ℕ).choose 2 = 499500 := by
      rw [Nat.choose_two_right]
    have h4div : (4 / (1 / 2 : ℝ) : ℝ) = 8 := by norm_num
    rw [hch, h4div]
    linarith [real_log_eight_lt_three]
  have hgap_mean : spectralBddThreshold 0 2 (1 / 2) 1200 <
      ((1000 : ℝ) - 1) * (|∫ y, y ∂Q - ∫ y, y ∂P| -
        (2 - 0) * √(2 / ((1000 : ℕ).choose 2 : ℝ) * Real.log (4 / (1 / 2 : ℝ)))) := by
    rw [spectralBddThreshold_def, hmean_diff]
    linarith [hsqrt_log_n, hsqrt_k]
  have hgap_B : 4 * √(Real.log 9 * (1200 : ℕ) + Real.log (4 / (1 / 2 : ℝ))) <
      ((1000 : ℝ) - 1) * ((P.real {0} - Q.real {0}) -
        √(2 / ((1000 : ℕ).choose 2 : ℝ) * Real.log (4 / (1 / 2 : ℝ)))) := by
    rw [hP0, hQ0]
    linarith [hsqrt_log_n, hsqrt_k]
  have hgap_tv : 4 * √(Real.log 9 * (1200 : ℕ) + Real.log (4 / (1 / 2 : ℝ))) <
      ((1000 : ℝ) - 1) * (probTvDist P Q -
        √(2 / ((1000 : ℕ).choose 2 : ℝ) * Real.log (4 / (1 / 2 : ℝ)))) := by
    rw [htv_eq]
    linarith [hsqrt_log_n, hsqrt_k]
  refine ⟨1200, 1000, 0, 2, 1 / 2, ν, P, Q, p, q, {2}, {0}, I,
    by norm_num, by norm_num, by norm_num, by norm_num, hP_prob, hQ_prob, inferInstance,
    measurableSet_singleton 2, hPA0, hQA_pos, Set.ordConnected_Icc, hPI0, hQI_pos,
    hP_Icc, hQ_Icc, hgap_mean, hp_meas, hq_meas, hp_nn, hq_nn, hP_wd, hQ_wd,
    measurableSet_singleton 0, hgap_B, hgap_tv, ?_, ?_, ?_, ?_⟩
  · exact testRisk_spectralTest_le_of_bdd_diff_means 1200 1000 (by norm_num) (by norm_num)
      hP_Icc hQ_Icc (by norm_num) hgap_mean
  · exact testRisk_densitySpectralTest_le 1200 1000 (by norm_num) (by norm_num)
      (measurableSet_singleton 0) (by norm_num) hgap_B
  · exact testRisk_densitySpectralTest_le_of_known_densities 1200 1000 (by norm_num) (by norm_num)
      hp_meas hq_meas hp_nn hq_nn hP_wd hQ_wd (by norm_num) hgap_tv
  · exact testRisk_optimalTest_le_pow_one_sub 1200 1000 (measurableSet_singleton 2) hPA0

/-! ### Asymptotic Joint Non-Vacuity Witness -/

private lemma tendsto_logb_threshold {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) + C)
      atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb ρ n) atTop atTop :=
    (Real.tendsto_logb_atTop hρ).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ Real.logb ρ (Real.logb ρ n) / Real.logb ρ n)
      atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_logb_div_mul_add_atTop (b := ρ) 1 0 1 one_ne_zero
    simpa [Function.comp_def] using h1.comp hlog
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (hlog.eventually_ge_atTop (max 1 (B - C))).and
      (hdiv.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlog_ge, hdiv_le⟩ := hN n hn
  have hlog_pos : 0 < Real.logb ρ n :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog_ge)
  have hll_le : Real.logb ρ (Real.logb ρ n) ≤ (1 / 2 : ℝ) * Real.logb ρ n :=
    (div_le_iff₀ hlog_pos).mp hdiv_le
  have hB : B - C ≤ Real.logb ρ n := (le_max_right _ _).trans hlog_ge
  linarith

private lemma eventually_toNat_floor_le_and_tendsto {ρ : ℝ} (hρ : 1 < ρ) (C : ℝ) :
    let ω : ℕ → ℝ := fun n ↦ 2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) + C
    (∀ᶠ n in atTop, ((Int.toNat ⌊ω n⌋ : ℕ) : ℤ) ≤ ⌊ω n⌋) ∧
      Tendsto (fun n ↦ Int.toNat ⌊ω n⌋) atTop atTop := by
  intro ω
  have hω : Tendsto ω atTop atTop := tendsto_logb_threshold hρ C
  refine ⟨?_, (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_⟩
  · filter_upwards [hω.eventually_ge_atTop 1] with n hn
    exact (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))).le
  · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hω (max 1 (B + 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hω_ge := hN n hn
    have hfl : 0 ≤ ⌊ω n⌋ := Int.floor_nonneg.mpr (by linarith [le_max_left (1 : ℝ) (B + 1)])
    have hcast : ((Int.toNat ⌊ω n⌋ : ℕ) : ℝ) = (⌊ω n⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl
    have hsub : ω n - 1 < (⌊ω n⌋ : ℝ) := Int.sub_one_lt_floor (ω n)
    linarith [le_max_right (1 : ℝ) (B + 1)]

/-- Joint asymptotic non-vacuity witness showing that the hypotheses of all asymptotic detection
and indistinguishability theorems are jointly inhabited on concrete non-degenerate probability
measures on `ℝ` (`P ≠ Q`, spanning `1 < ρ < 2`, `2 ≤ ρ`, `¬ Q ≪ P`, and `P ≪ Q ≪ P`) and
growing clique-size sequences. -/
theorem exists_joint_asymptotic_nonvacuity_witness :
    ∃ (ν₁ P₁ Q₁ P₂ Q₂ P₃ Q₃ P₄ Q₄ : Measure ℝ) (p₁ q₁ : ℝ → ℝ) (I : Set ℝ)
      (k₁ k₂ k₂' k₃ k₄ : ℕ → ℕ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure Q₁ ∧
      IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure Q₂ ∧
      IsProbabilityMeasure P₃ ∧ IsProbabilityMeasure Q₃ ∧
      IsProbabilityMeasure P₄ ∧ IsProbabilityMeasure Q₄ ∧
      SigmaFinite ν₁ ∧ P₁ ≠ Q₁ ∧ P₂ ≠ Q₂ ∧ P₃ ≠ Q₃ ∧
      Q₁ ≪ P₁ ∧ chiSqDiv Q₁ P₁ ≠ ∞ ∧ 1 + (chiSqDiv Q₁ P₁).toReal < 2 ∧
      (∀ᶠ n in atTop, k₁ n ≤ n) ∧
      (∀ᶠ (n : ℕ) in atTop, (2 + (1 : ℝ)) * Real.log n / (klDiv Q₁ P₁).toReal ≤ k₁ n) ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₁) (altMeasure n (k₁ n) P₁ Q₁)
        (likelihoodScanTest n (k₁ n) P₁ Q₁)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₁) (altMeasure n (k₁ n) P₁ Q₁)
        (optimalTest (nullMeasure n P₁) (altMeasure n (k₁ n) P₁ Q₁))) atTop (nhds 0) ∧
      Tendsto k₁ atTop atTop ∧
      (∀ᶠ n in atTop, (k₂ n : ℤ) ≤
        ⌊2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) n -
          2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal)
            (Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) n) +
          1 - 2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) 2 +
          2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) (Real.exp 1) - 1⌋) ∧
      Tendsto k₂ atTop atTop ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₁) (altMeasure n (k₂ n) P₁ Q₁)
        (optimalTest (nullMeasure n P₁) (altMeasure n (k₂ n) P₁ Q₁))) atTop (nhds 1) ∧
      (∀ᵐ y ∂P₁, y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᵐ y ∂Q₁, y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ y, y ∂P₁ ≠ ∫ y, y ∂Q₁ ∧
      Measurable p₁ ∧ Measurable q₁ ∧ (∀ x, 0 ≤ p₁ x) ∧ (∀ x, 0 ≤ q₁ x) ∧
      P₁ = ν₁.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)) ∧
      Q₁ = ν₁.withDensity (fun x ↦ ENNReal.ofReal (q₁ x)) ∧
      (∀ᶠ n in atTop, k₃ n < n) ∧ Tendsto k₃ atTop atTop ∧
      (∀ᶠ n in atTop, (1 + (1 : ℝ)) *
        (spectralBddThreshold 0 1 (1 / 2) n / |∫ y, y ∂Q₁ - ∫ y, y ∂P₁|) < k₃ n) ∧
      (∀ᶠ n in atTop,
        testRisk (nullMeasure n P₁) (altMeasure n (k₃ n) P₁ Q₁)
          (spectralTest n (∫ y, y ∂P₁) (spectralBddThreshold 0 1 (1 / 2) n)) ≤ 1 / 2) ∧
      (∀ᶠ (n : ℕ) in atTop, (1 + (1 : ℝ)) *
        (4 * √(Real.log 9 * n + Real.log (4 / (1 / 2))) / probTvDist P₁ Q₁) < k₃ n) ∧
      (∀ᶠ n in atTop,
        testRisk (nullMeasure n P₁) (altMeasure n (k₃ n) P₁ Q₁)
          (densitySpectralTest n P₁ {x | q₁ x < p₁ x}
            (4 * √(Real.log 9 * n + Real.log (4 / (1 / 2))))) ≤ 1 / 2) ∧
      Q₂ ≪ P₂ ∧ chiSqDiv Q₂ P₂ ≠ ∞ ∧ 1 ≤ (chiSqDiv Q₂ P₂).toReal ∧
      (∀ᶠ n in atTop, (k₂' n : ℤ) ≤
        ⌊2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) n -
          2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal)
            (Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) n) -
          1 + 2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) (Real.exp 1) - 1⌋) ∧
      Tendsto k₂' atTop atTop ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₂) (altMeasure n (k₂' n) P₂ Q₂)
        (optimalTest (nullMeasure n P₂) (altMeasure n (k₂' n) P₂ Q₂))) atTop (nhds 1) ∧
      ¬ Q₃ ≪ P₃ ∧ I.OrdConnected ∧ P₃ I = 0 ∧ 0 < Q₃.real I ∧
      Tendsto k₄ atTop atTop ∧ (∀ᶠ n in atTop, k₄ n ≤ n / 2) ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₃) (altMeasure n (k₄ n) P₃ Q₃)
        (intervalScanTest n (k₄ n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₃) (altMeasure n (k₄ n) P₃ Q₃)
        (optimalTest (nullMeasure n P₃) (altMeasure n (k₄ n) P₃ Q₃))) atTop (nhds 0) ∧
      P₄ ≪ Q₄ ∧ Q₄ ≪ P₄ ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P₄) (altMeasure n (k₄ n) P₄ Q₄)
        (optimalTest (nullMeasure n P₄) (altMeasure n (k₄ n) P₄ Q₄))) atTop (nhds 0) := by
  let ν₁ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let P₁ : Measure ℝ := twoPtMeasure (1 / 2) (1 / 2)
  let Q₁ : Measure ℝ := twoPtMeasure (1 / 4) (3 / 4)
  let P₂ : Measure ℝ := twoPtMeasure (1 / 4) (3 / 4)
  let Q₂ : Measure ℝ := twoPtMeasure (3 / 4) (1 / 4)
  let P₃ : Measure ℝ := threePtMeasure (1 / 2) (1 / 2) 0
  let Q₃ : Measure ℝ := threePtMeasure 0 (1 / 2) (1 / 2)
  let p₁ : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 2 else if x = 1 then 1 / 2 else 0
  let q₁ : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 4 else if x = 1 then 3 / 4 else 0
  let I : Set ℝ := Set.Icc (3 / 2 : ℝ) (5 / 2)
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hQ₁_prob : IsProbabilityMeasure Q₁ :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hP₂_prob : IsProbabilityMeasure P₂ :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hQ₂_prob : IsProbabilityMeasure Q₂ :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hP₃_prob : IsProbabilityMeasure P₃ :=
    isProbabilityMeasure_threePtMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ₃_prob : IsProbabilityMeasure Q₃ :=
    isProbabilityMeasure_threePtMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by simp [ν₁]⟩
  have hP₁_ne_Q₁ : P₁ ≠ Q₁ := fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) h
    simp [P₁, Q₁, twoPtMeasure, measureReal_def] at h0
  have hP₂_ne_Q₂ : P₂ ≠ Q₂ := fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) h
    simp [P₂, Q₂, twoPtMeasure, measureReal_def] at h0
    norm_num at h0
  have hP₃_ne_Q₃ : P₃ ≠ Q₃ := fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) h
    simp [P₃, Q₃, threePtMeasure, measureReal_def] at h0
  have hwd₁ : Q₁ = P₁.withDensity fun x ↦ ENNReal.ofReal
      (if x = 0 then (1 / 4 : ℝ) / (1 / 2) else if x = 1 then (3 / 4 : ℝ) / (1 / 2) else 0) :=
    twoPtMeasure_withDensity_eq (p₀ := 1 / 2) (p₁ := 1 / 2) (q₀ := 1 / 4) (q₁ := 3 / 4)
      (by norm_num) (by norm_num)
  have hQP₁ : Q₁ ≪ P₁ := by rw [hwd₁]; exact withDensity_absolutelyContinuous _ _
  have hχ₁_eq : chiSqDiv Q₁ P₁ = ENNReal.ofReal (1 / 4) := by
    have hcalc := chiSqDiv_twoPtMeasure (p₀ := 1 / 2) (p₁ := 1 / 2) (q₀ := 1 / 4) (q₁ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hcalc.trans ?_; congr 1; norm_num
  have hχ₁_fin : chiSqDiv Q₁ P₁ ≠ ∞ := by rw [hχ₁_eq]; exact ENNReal.ofReal_ne_top
  have hρ₁_eq : 1 + (chiSqDiv Q₁ P₁).toReal = 5 / 4 := by
    rw [hχ₁_eq, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hkl₁_gt : (1 : ℝ) / 20 < (klDiv Q₁ P₁).toReal := by
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
      (if x = 0 then (1 / 4 : ℝ) / (1 / 2) else if x = 1 then (3 / 4 : ℝ) / (1 / 2) else 0)
    have hf_meas : Measurable f :=
      (Measurable.ite (measurableSet_singleton 0) measurable_const
        (Measurable.ite (measurableSet_singleton 1) measurable_const
          measurable_const)).ennreal_ofReal
    have hrnQ : Q₁.rnDeriv P₁ =ᵐ[Q₁] f := hQP₁ (by
      rw [hwd₁]; exact Measure.rnDeriv_withDensity P₁ hf_meas)
    rw [toReal_klDiv_of_measure_eq hQP₁ (by simp [measure_univ])]
    have hcongr : (fun x ↦ llr Q₁ P₁ x) =ᵐ[Q₁] fun x ↦ Real.log (f x).toReal :=
      hrnQ.mono fun x hx ↦ by simp [llr_def, hx]
    rw [integral_congr_ae hcongr, show Q₁ = twoPtMeasure (1 / 4) (3 / 4) from rfl,
      integral_twoPtMeasure (by norm_num) (by norm_num)]
    have hf0 : (f 0).toReal = 1 / 2 := by
      dsimp [f]; rw [ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hf1 : (f 1).toReal = 3 / 2 := by
      dsimp [f]
      rw [ite_eq_right (by norm_num), ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hf0, hf1, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
      Real.log_div (by norm_num) two_ne_zero]
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have hwd₂ : Q₂ = P₂.withDensity fun x ↦ ENNReal.ofReal
      (if x = 0 then (3 / 4 : ℝ) / (1 / 4) else if x = 1 then (1 / 4 : ℝ) / (3 / 4) else 0) :=
    twoPtMeasure_withDensity_eq (p₀ := 1 / 4) (p₁ := 3 / 4) (q₀ := 3 / 4) (q₁ := 1 / 4)
      (by norm_num) (by norm_num)
  have hQP₂ : Q₂ ≪ P₂ := by rw [hwd₂]; exact withDensity_absolutelyContinuous _ _
  have hχ₂_eq : chiSqDiv Q₂ P₂ = ENNReal.ofReal (4 / 3) := by
    have hcalc := chiSqDiv_twoPtMeasure (p₀ := 1 / 4) (p₁ := 3 / 4) (q₀ := 3 / 4) (q₁ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hcalc.trans ?_; congr 1; norm_num
  have hχ₂_fin : chiSqDiv Q₂ P₂ ≠ ∞ := by rw [hχ₂_eq]; exact ENNReal.ofReal_ne_top
  have hρ₂_eq : 1 + (chiSqDiv Q₂ P₂).toReal = 7 / 3 := by
    rw [hχ₂_eq, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hχ₂_ge : 1 ≤ (chiSqDiv Q₂ P₂).toReal := by
    rw [hχ₂_eq, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  let k₁ : ℕ → ℕ := fun n ↦ Nat.ceil (60 * Real.log n)
  let C₁ : ℝ := 1 - 2 * Real.logb (5 / 4) 2 + 2 * Real.logb (5 / 4) (Real.exp 1) - 1
  let k₂ : ℕ → ℕ := fun n ↦ Int.toNat
    ⌊2 * Real.logb (5 / 4) n - 2 * Real.logb (5 / 4) (Real.logb (5 / 4) n) + C₁⌋
  let C₂ : ℝ := -1 + 2 * Real.logb (7 / 3) (Real.exp 1) - 1
  let k₂' : ℕ → ℕ := fun n ↦ Int.toNat
    ⌊2 * Real.logb (7 / 3) n - 2 * Real.logb (7 / 3) (Real.logb (7 / 3) n) + C₂⌋
  let k₃ : ℕ → ℕ := fun n ↦ Nat.ceil (32 * √(Real.log 9 * n + Real.log 8)) + 1
  let k₄ : ℕ → ℕ := Nat.sqrt
  have hk₁_le_n : ∀ᶠ n in atTop, k₁ n ≤ n := by
    filter_upwards [eventually_ge_atTop 15000] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sq : Real.log n = 2 * Real.log (√(n : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hn_pos.le]
    have hlog_le : Real.log n ≤ 2 * √(n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have hnr : (15000 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_lt : 120 * √(n : ℝ) < (n : ℝ) - 1 := by
      rw [← sub_pos]
      have hsq : (120 * √(n : ℝ)) ^ 2 < ((n : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith
      have hsum_pos : 0 < 120 * √(n : ℝ) + ((n : ℝ) - 1) := by linarith
      nlinarith
    have hceil_lt : (k₁ n : ℝ) < 60 * Real.log n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n))
    exact_mod_cast (by linarith : (k₁ n : ℝ) ≤ n)
  have hk₁_ge_kl : ∀ᶠ (n : ℕ) in atTop,
      (2 + (1 : ℝ)) * Real.log n / (klDiv Q₁ P₁).toReal ≤ k₁ n := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hdiv_le : (2 + (1 : ℝ)) * Real.log n / (klDiv Q₁ P₁).toReal ≤ 60 * Real.log n := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hdiv_le.trans (Nat.le_ceil _)
  have hk₁_scan := tendsto_testRisk_likelihoodScanTest hQP₁ hχ₁_fin hP₁_ne_Q₁
    (by norm_num : (0 : ℝ) < 1) hk₁_le_n hk₁_ge_kl
  have hk₁_opt := tendsto_testRisk_optimalTest_of_klDiv_ge hQP₁ hχ₁_fin hP₁_ne_Q₁
    (by norm_num : (0 : ℝ) < 1) hk₁_le_n hk₁_ge_kl
  have hk₁_tend := tendsto_cliqueSize_of_tendsto_testRisk_optimalTest hQP₁ hk₁_le_n hk₁_opt
  have hk₂_spec := eventually_toNat_floor_le_and_tendsto (by norm_num : (1 : ℝ) < 5 / 4) C₁
  have hk₂_bound : ∀ᶠ n in atTop, (k₂ n : ℤ) ≤
      ⌊2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) n -
        2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal)
          (Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) n) +
        1 - 2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) 2 +
        2 * Real.logb (1 + (chiSqDiv Q₁ P₁).toReal) (Real.exp 1) - 1⌋ := by
    filter_upwards [hk₂_spec.1] with n hn
    rw [hρ₁_eq]
    refine hn.trans_eq ?_
    dsimp [C₁]; ring_nf
  have hk₂_opt := tendsto_testRisk_optimalTest_eq_one_of_le hQP₁ hχ₁_fin hP₁_ne_Q₁
    (by norm_num : (0 : ℝ) < 1) hk₂_bound
  have hk₂'_spec := eventually_toNat_floor_le_and_tendsto (by norm_num : (1 : ℝ) < 7 / 3) C₂
  have hk₂'_bound : ∀ᶠ n in atTop, (k₂' n : ℤ) ≤
      ⌊2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) n -
        2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal)
          (Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) n) -
        1 + 2 * Real.logb (1 + (chiSqDiv Q₂ P₂).toReal) (Real.exp 1) - 1⌋ := by
    filter_upwards [hk₂'_spec.1] with n hn
    refine hn.trans_eq ?_
    rw [hρ₂_eq]; dsimp [C₂]; ring_nf
  have hk₂'_opt := tendsto_testRisk_optimalTest_eq_one_of_two_le_rho hQP₂ hχ₂_fin hχ₂_ge
    (by norm_num : (0 : ℝ) < 1) hk₂'_bound
  have hp₁_meas : Measurable p₁ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have hq₁_meas : Measurable q₁ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := fun x ↦ by dsimp [p₁]; split_ifs <;> norm_num
  have hq₁_nn : ∀ x, 0 ≤ q₁ x := fun x ↦ by dsimp [q₁]; split_ifs <;> norm_num
  have hν₁_eq : twoPtMeasure 1 1 = ν₁ := by simp [twoPtMeasure, ν₁]
  have hP₁_wd : P₁ = ν₁.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)) := by
    have h := twoPtMeasure_withDensity_eq (p₀ := 1) (p₁ := 1) (q₀ := 1 / 2) (q₁ := 1 / 2)
      (by norm_num) (by norm_num)
    rw [hν₁_eq] at h
    refine h.trans ?_; congr 1; funext x; dsimp [p₁]; split_ifs <;> norm_num
  have hQ₁_wd : Q₁ = ν₁.withDensity (fun x ↦ ENNReal.ofReal (q₁ x)) := by
    have h := twoPtMeasure_withDensity_eq (p₀ := 1) (p₁ := 1) (q₀ := 1 / 4) (q₁ := 3 / 4)
      (by norm_num) (by norm_num)
    rw [hν₁_eq] at h
    refine h.trans ?_; congr 1; funext x; dsimp [q₁]; split_ifs <;> norm_num
  have hP₁_Icc : ∀ᵐ y ∂P₁, y ∈ Set.Icc (0 : ℝ) 1 := twoPtMeasure_ae_mem_Icc
  have hQ₁_Icc : ∀ᵐ y ∂Q₁, y ∈ Set.Icc (0 : ℝ) 1 := twoPtMeasure_ae_mem_Icc
  have hmean₁_P : ∫ y, y ∂P₁ = 1 / 2 := by
    rw [show P₁ = twoPtMeasure (1 / 2) (1 / 2) from rfl,
      integral_twoPtMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmean₁_Q : ∫ y, y ∂Q₁ = 3 / 4 := by
    rw [show Q₁ = twoPtMeasure (1 / 4) (3 / 4) from rfl,
      integral_twoPtMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmean₁_ne : ∫ y, y ∂P₁ ≠ ∫ y, y ∂Q₁ := by rw [hmean₁_P, hmean₁_Q]; norm_num
  have hmean₁_abs : |∫ y, y ∂Q₁ - ∫ y, y ∂P₁| = 1 / 4 := by
    rw [hmean₁_P, hmean₁_Q]; norm_num
  have hsub₁_eq : {x : ℝ | q₁ x < p₁ x} = {0} := by
    ext x; dsimp [p₁, q₁]
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1] <;> norm_num
  have htv₁_eq : probTvDist P₁ Q₁ = 1 / 4 := by
    have hP₁0 : P₁.real {0} = 1 / 2 := by
      have h0 : P₁ {0} = ENNReal.ofReal (1 / 2) := by
        simp [P₁, twoPtMeasure]
      rw [measureReal_def, h0, ENNReal.toReal_ofReal (by norm_num)]
    have hQ₁0 : Q₁.real {0} = 1 / 4 := by
      have h0 : Q₁ {0} = ENNReal.ofReal (1 / 4) := by
        simp [Q₁, twoPtMeasure]
      rw [measureReal_def, h0, ENNReal.toReal_ofReal (by norm_num)]
    rw [probTvDist_eq_measureReal_sub_of_density hp₁_meas hq₁_meas hp₁_nn hq₁_nn hP₁_wd hQ₁_wd,
      hsub₁_eq, hP₁0, hQ₁0]
    norm_num
  have hk₃_lt_n : ∀ᶠ n in atTop, k₃ n < n := by
    filter_upwards [eventually_ge_atTop 4000] with n hn
    have hnr : (4000 : ℝ) ≤ n := by exact_mod_cast hn
    have harg_nn : 0 ≤ Real.log 9 * n + Real.log 8 :=
      add_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg n))
        (Real.log_nonneg (by norm_num))
    have harg_lt : Real.log 9 * n + Real.log 8 < 3 * (n : ℝ) + 3 := by
      nlinarith [real_log_nine_lt_three, real_log_eight_lt_three]
    have hsqrt_le : √(Real.log 9 * n + Real.log 8) < √(3 * (n : ℝ) + 3) :=
      Real.sqrt_lt_sqrt harg_nn harg_lt
    have hceil_lt : ((k₃ n : ℕ) : ℝ) < 32 * √(Real.log 9 * n + Real.log 8) + 2 := by
      dsimp [k₃]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * √(Real.log 9 * n + Real.log 8))]
    have hbound_lt : 32 * √(3 * (n : ℝ) + 3) < (n : ℝ) - 2 := by
      have hsq : (32 * √(3 * (n : ℝ) + 3)) ^ 2 < ((n : ℝ) - 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith
    exact_mod_cast (by linarith : (k₃ n : ℝ) < n)
  have hk₃_tend : Tendsto k₃ atTop atTop := by
    have hlow : Tendsto (fun n : ℕ ↦ 32 * √(Real.log 9 * n + Real.log 8)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos (by norm_num))).atTop_add
          tendsto_const_nhds)).const_mul_atTop (by norm_num : (0 : ℝ) < 32)
    exact (tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono (fun n ↦ by
      dsimp [k₃]; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)) hlow)
  have hk₃_gap_mean : ∀ᶠ n in atTop, (1 + (1 : ℝ)) *
      (spectralBddThreshold 0 1 (1 / 2) n / |∫ y, y ∂Q₁ - ∫ y, y ∂P₁|) < k₃ n :=
    Eventually.of_forall fun n ↦ by
      have h4div : (4 / (1 / 2 : ℝ) : ℝ) = 8 := by norm_num
      rw [spectralBddThreshold_def, hmean₁_abs, h4div]
      dsimp [k₃]; push_cast
      have hle : 32 * √(Real.log 9 * n + Real.log 8) ≤
          (Nat.ceil (32 * √(Real.log 9 * n + Real.log 8)) : ℝ) := Nat.le_ceil _
      linarith
  have hk₃_spec := eventually_testRisk_spectralTest_le_of_bdd_diff_means (a := 0) (b := 1)
    (δ := 1 / 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num) hP₁_Icc hQ₁_Icc hmean₁_ne
    hk₃_gap_mean
  have hk₃_gap_tv : ∀ᶠ (n : ℕ) in atTop, (1 + (1 : ℝ)) *
      (4 * √(Real.log 9 * n + Real.log (4 / (1 / 2))) / probTvDist P₁ Q₁) < k₃ n := by
    filter_upwards [hk₃_gap_mean] with n hn
    simpa only [spectralBddThreshold_def, sub_zero, mul_one, hmean₁_abs, htv₁_eq] using hn
  have hk₃_dens := eventually_testRisk_densitySpectralTest_le (δ := 1 / 2) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) hp₁_meas hq₁_meas hp₁_nn hq₁_nn hP₁_wd hQ₁_wd
    hP₁_ne_Q₁ hk₃_gap_tv
  have hQ₃_not_ac : ¬ Q₃ ≪ P₃ := fun hac ↦ by
    have hP₃_2 : P₃ {2} = 0 := by
      simp [P₃, threePtMeasure]
    have hQ₃_2 : Q₃ {2} = ENNReal.ofReal (1 / 2) := by
      simp [Q₃, threePtMeasure]
    have heq := hac hP₃_2
    rw [hQ₃_2] at heq
    simp at heq
  have hI_ord : I.OrdConnected := Set.ordConnected_Icc
  have hP₃I : P₃ I = 0 := by
    simp [P₃, threePtMeasure, Measure.dirac_apply' _ measurableSet_Icc, I]; norm_num
  have hQ₃I : 0 < Q₃.real I := by
    have hQ : Q₃ I = ENNReal.ofReal (1 / 2) := by
      simp [Q₃, threePtMeasure, Measure.dirac_apply' _ measurableSet_Icc, I]; norm_num
    rw [measureReal_def, hQ, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hk₄_tend : Tendsto k₄ atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨B * B, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  have hk₄_le_half : ∀ᶠ n in atTop, k₄ n ≤ n / 2 := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hsq : n < (n / 2).succ ^ 2 := by
      rw [Nat.succ_eq_add_one, sq]
      nlinarith [Nat.div_add_mod n 2, Nat.mod_lt n (by norm_num : 0 < 2)]
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hsq)
  have hk₄_scan := tendsto_testRisk_intervalScanTest ⟨I, hI_ord, hP₃I, hQ₃I⟩ hk₄_tend hk₄_le_half
  have hk₄_opt := tendsto_testRisk_optimalTest_of_exists_ordConnected ⟨I, hI_ord, hP₃I, hQ₃I⟩
    hk₄_tend hk₄_le_half
  obtain ⟨P₄, Q₄, hP₄_prob, hQ₄_prob, hP₄Q₄, hQ₄P₄, hk₄_ac_opt⟩ :=
    exists_mutually_ac_tendsto_testRisk_zero hk₄_tend
  exact ⟨ν₁, P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄, p₁, q₁, I, k₁, k₂, k₂', k₃, k₄,
    hP₁_prob, hQ₁_prob, hP₂_prob, hQ₂_prob, hP₃_prob, hQ₃_prob, hP₄_prob, hQ₄_prob,
    inferInstance, hP₁_ne_Q₁, hP₂_ne_Q₂, hP₃_ne_Q₃,
    hQP₁, hχ₁_fin, by linarith, hk₁_le_n, hk₁_ge_kl, hk₁_scan, hk₁_opt, hk₁_tend,
    hk₂_bound, hk₂_spec.2, hk₂_opt,
    hP₁_Icc, hQ₁_Icc, hmean₁_ne, hp₁_meas, hq₁_meas, hp₁_nn, hq₁_nn, hP₁_wd, hQ₁_wd,
    hk₃_lt_n, hk₃_tend, hk₃_gap_mean, hk₃_spec, hk₃_gap_tv, hk₃_dens,
    hQP₂, hχ₂_fin, hχ₂_ge, hk₂'_bound, hk₂'_spec.2, hk₂'_opt,
    hQ₃_not_ac, hI_ord, hP₃I, hQ₃I, hk₄_tend, hk₄_le_half, hk₄_scan, hk₄_opt,
    hP₄Q₄, hQ₄P₄, hk₄_ac_opt⟩

end Papers.arxiv_2506_21543
