module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.Expectation
public import Papers.arxiv_2502_13263.Models

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Expected Spectral Matrix for Low-Dose Poisson and Bernoulli Phase Retrieval

This module formalizes Lemma `\label{l: expectation Y}` of `arXiv:2502.13263v1` (Section 3,
lines 269–407), establishing integrability of the empirical spectral matrix `spectralMatrix a y`
and proving the exact formulas for `𝔼[Y]` under both the Poisson and Bernoulli phase retrieval
observation models under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_13263.integral_pow_four_gaussianReal`,
  `Papers.arxiv_2502_13263.integral_odd_mul_exp_neg_mul_sq_gaussianReal`,
  `Papers.arxiv_2502_13263.integral_pow_four_mul_exp_neg_mul_sq_gaussianReal`:
  one-dimensional standard Gaussian fourth-moment and exponential-quadratic moment identities.
- `Papers.arxiv_2502_13263.integral_inner_sq_mul_inner_mul_inner_stdGaussian`,
  `Papers.arxiv_2502_13263.integral_one_sub_exp_mul_inner_mul_inner_stdGaussian`:
  entrywise standard Gaussian expectations derived via the three-inner-product representation
  lemma `technical_lemma`.
- `Papers.arxiv_2502_13263.integrable_snd_sq_mul_norm_pow_four_poissonSingleLaw`,
  `Papers.arxiv_2502_13263.integrable_snd_sq_mul_norm_pow_four_bernoulliSingleLaw`,
  `Papers.arxiv_2502_13263.integral_snd_sq_mul_norm_pow_four_bernoulliSingleLaw_le`:
  single-sample fourth-moment integrability and bounds for truncation control.
- `Papers.arxiv_2502_13263.integrable_spectralMatrix_of_isPoissonPhaseRetrieval`,
  `Papers.arxiv_2502_13263.integral_spectralMatrix_eq_expectedPoissonMatrix`,
  `Papers.arxiv_2502_13263.integrable_spectralMatrix_of_isBernoulliPhaseRetrieval`,
  `Papers.arxiv_2502_13263.integral_spectralMatrix_eq_expectedBernoulliMatrix`:
  Lemma `\label{l: expectation Y}` for the Poisson and Bernoulli phase retrieval models.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - Section 3, Lemma `\label{l: expectation Y}` (lines 269–407).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13263

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace unitInterval

/-! ### One-dimensional standard Gaussian moment identities -/

section GaussianOneDimMoments

/-- Fourth moment of a standard normal random variable: `E[g ^ 4] = 3` for `g ~ N(0, 1)`. -/
theorem integral_pow_four_gaussianReal :
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h : ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) (x - ∫ y : ℝ, id y ∂gaussianReal 0 1) ^ (2 * 2)
      ∂gaussianReal 0 1 =
      ((covarianceBilinDual (gaussianReal 0 1)) (ContinuousLinearMap.id ℝ ℝ))
        (ContinuousLinearMap.id ℝ ℝ) ^ 2 * ↑(2 * 2 - 1).doubleFactorial :=
    ProbabilityTheory.IsGaussian.integral_pow_two_mul_sub_dual
      (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) 2
  have hmean : (gaussianReal 0 1)[id] = 0 := by simp
  have hcov : covarianceBilinDual (gaussianReal 0 1)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 1 := by
    rw [covarianceBilinDual_self_eq_variance]
    · simp
    · exact IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)
  simp only [hmean, sub_zero, ContinuousLinearMap.id_apply, hcov, one_pow, one_mul] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

/-- Odd symmetry of weighted exponential-quadratic Gaussian moments:
`E[g ^ k * exp (-c g ^ 2)] = 0` for `g ~ N(0, 1)` whenever `k` is odd. -/
theorem integral_odd_mul_exp_neg_mul_sq_gaussianReal {k : ℕ} (hk : Odd k) (c : ℝ) :
    ∫ t : ℝ, t ^ k * Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  set f : ℝ → ℝ := fun t ↦ gaussianPDFReal 0 1 t • (t ^ k * Real.exp (-c * t ^ 2))
  have hneg : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := by
    simpa using Measure.integral_comp_mul_left f (-1)
  have hodd : ∀ t : ℝ, f (-t) = -f t := by
    intro t
    simp only [f, smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
      neg_sq, hk.neg_pow]
    ring
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-- Fourth-moment Gaussian exponential-quadratic integral:
`E[g ^ 4 * exp (-c g ^ 2)] = 3 * (2c + 1) ^ (-5 / 2)` for `g ~ N(0, 1)` and `0 ≤ c`. -/
theorem integral_pow_four_mul_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, t ^ 4 * Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 =
      3 * (2 * c + 1) ^ (-5 / 2 : ℝ) := by
  let s : ℝ := Real.sqrt (2 * c + 1)
  have hpos : 0 < 2 * c + 1 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 2 * c + 1 := Real.sq_sqrt hpos.le
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun t : ℝ ↦ gaussianPDFReal 0 1 t • (t ^ 4 * Real.exp (-c * t ^ 2))) =
      fun t : ℝ ↦ s⁻¹ ^ 4 * (gaussianPDFReal 0 1 (s * t) * (s * t) ^ 4) := by
    ext t
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hexp : -(t ^ 2) / 2 + (-c * t ^ 2) = -((s * t) ^ 2) / 2 := by
      have : (s * t) ^ 2 = (2 * c + 1) * t ^ 2 := by rw [mul_pow, hs_sq]
      linarith
    calc
      (√(2 * π))⁻¹ * Real.exp (-(t ^ 2) / 2) * (t ^ 4 * Real.exp (-c * t ^ 2))
        = (√(2 * π))⁻¹ * (t ^ 4 * (Real.exp (-(t ^ 2) / 2) * Real.exp (-c * t ^ 2))) := by
            ring
      _ = (√(2 * π))⁻¹ * (t ^ 4 * Real.exp (-((s * t) ^ 2) / 2)) := by
            rw [← Real.exp_add, hexp]
      _ = s⁻¹ ^ 4 * ((√(2 * π))⁻¹ * Real.exp (-((s * t) ^ 2) / 2) * (s * t) ^ 4) := by
            have hs0 : s ≠ 0 := hs_pos.ne'
            field_simp
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ gaussianPDFReal 0 1 u * u ^ 4) s,
    smul_eq_mul, abs_inv, abs_of_pos hs_pos]
  have hgauss : ∫ u : ℝ, gaussianPDFReal 0 1 u * u ^ 4 = 3 := by
    have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      (f := fun u : ℝ ↦ u ^ 4) one_ne_zero
    simp only [smul_eq_mul] at h1
    rw [← h1, integral_pow_four_gaussianReal]
  rw [hgauss]
  calc
    s⁻¹ ^ 4 * (s⁻¹ * 3) = 3 * s⁻¹ ^ 5 := by ring
    _ = 3 * ((2 * c + 1) ^ (1 / 2 : ℝ))⁻¹ ^ 5 := by dsimp only [s]; rw [Real.sqrt_eq_rpow]
    _ = 3 * ((2 * c + 1) ^ (-(1 / 2 : ℝ))) ^ 5 := by rw [Real.rpow_neg hpos.le]
    _ = 3 * (2 * c + 1) ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num

end GaussianOneDimMoments

/-! ### Three-vector standard Gaussian expectations via `technical_lemma` -/

section GaussianThreeVectorMoments

private lemma integral_pow_of_hasLaw_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {g : Ω' → ℝ} (hg : HasLaw g (gaussianReal 0 1) Q) (k : ℕ) :
    ∫ ω, g ω ^ k ∂Q = ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 :=
  hg.integral_comp (f := fun t : ℝ ↦ t ^ k) (Measurable.aestronglyMeasurable (by fun_prop))

private lemma integral_mul_exp_neg_mul_sq_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {g : Ω' → ℝ} (hg : HasLaw g (gaussianReal 0 1) Q) (k : ℕ) (c : ℝ) :
    ∫ ω, g ω ^ k * Real.exp (-c * g ω ^ 2) ∂Q =
      ∫ t : ℝ, t ^ k * Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 :=
  hg.integral_comp (f := fun t : ℝ ↦ t ^ k * Real.exp (-c * t ^ 2))
    (Measurable.aestronglyMeasurable (by fun_prop))

private lemma integral_exp_neg_mul_sq_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {g : Ω' → ℝ} (hg : HasLaw g (gaussianReal 0 1) Q) (c : ℝ) :
    ∫ ω, Real.exp (-c * g ω ^ 2) ∂Q =
      ∫ t : ℝ, Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 :=
  hg.integral_comp (f := fun t : ℝ ↦ Real.exp (-c * t ^ 2))
    (Measurable.aestronglyMeasurable (by fun_prop))

private lemma integrable_pow_of_hasLaw_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {g : Ω' → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) Q) (k : ℕ) :
    Integrable (fun ω ↦ g ω ^ k) Q := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hmem : MemLp g k Q := hg.hasGaussianLaw.memLp (ENNReal.natCast_ne_top k)
    have haesm : AEStronglyMeasurable (fun ω ↦ g ω ^ k) Q :=
      ((measurable_id.pow_const k).comp_aemeasurable hg.aemeasurable).aestronglyMeasurable
    exact (hmem.integrable_norm_pow hk0).mono' haesm
      (Filter.Eventually.of_forall fun ω ↦ by simp [norm_pow])

private lemma integrable_pow_mul_exp_neg_of_hasLaw {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {g : Ω' → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) Q) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ g ω ^ k * Real.exp (-c * g ω ^ 2)) Q := by
  have haesm : AEStronglyMeasurable (fun ω ↦ g ω ^ k * Real.exp (-c * g ω ^ 2)) Q :=
    (((measurable_id.pow_const k).mul
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.pow_const 2)))).comp_aemeasurable
      hg.aemeasurable).aestronglyMeasurable
  refine (integrable_pow_of_hasLaw_gaussianReal hg k).norm.mono' haesm ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  have hnonpos : -c * g ω ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr hnonpos)

private lemma integral_unit_inner_sq_mul_inner_mul_inner_stdGaussian {n : ℕ}
    {u v w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ a : EuclideanSpace ℝ (Fin n), ⟪a, u⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      2 * ⟪u, v⟫ * ⟪u, w⟫ + ⟪v, w⟫ := by
  obtain ⟨g, h₁, h₂, hG, hg, hh₁, hh₂, hgh₁, hgh₂, hh₁₂⟩ :=
    exists_technical_lemma_triple hu hv hw
  let Q := multivariateGaussian 0 (technicalCovMatrix u v w)
  have hrep : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun a ↦ (⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)) =
      Q.map (fun ω ↦ (g ω, ⟪u, v⟫ * g ω + Real.sqrt (1 - ⟪u, v⟫ ^ 2) * h₁ ω,
        ⟪u, w⟫ * g ω + Real.sqrt (1 - ⟪u, w⟫ ^ 2) * h₂ ω)) := by
    simpa only [id_eq] using technical_lemma
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
      hu hv hw hG hg hh₁ hh₂ hgh₁ hgh₂ hh₁₂
  let s₁ : ℝ := Real.sqrt (1 - ⟪u, v⟫ ^ 2)
  let s₂ : ℝ := Real.sqrt (1 - ⟪u, w⟫ ^ 2)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * p.2.1 * p.2.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hpush : ∫ a : EuclideanSpace ℝ (Fin n), ⟪a, u⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ ω, g ω ^ 2 * (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω) ∂Q := by
    have hL : ∫ x, Φ x ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map
        fun a ↦ (⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)) =
        ∫ a, ⟪a, u⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable
    have hR : ∫ x, Φ x ∂(Q.map fun ω ↦ (g ω, ⟪u, v⟫ * g ω + s₁ * h₁ ω,
        ⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
        ∫ ω, g ω ^ 2 * (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω) ∂Q :=
      integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable
    rw [← hL, ← hR, hrep]
  rw [hpush]
  have hind : IndepFun g (fun ω ↦ (h₁ ω, h₂ ω)) Q :=
    indepFun_fst_snd_pair hG hg hh₁ hh₂ hgh₁ hgh₂
  have hm_h1 : MemLp h₁ 2 Q := hh₁.hasGaussianLaw.memLp_two
  have hm_h2 : MemLp h₂ 2 Q := hh₂.hasGaussianLaw.memLp_two
  have hint_g4 : Integrable (fun ω ↦ g ω ^ 4) Q := integrable_pow_of_hasLaw_gaussianReal hg 4
  have hint_g3 : Integrable (fun ω ↦ g ω ^ 3) Q := integrable_pow_of_hasLaw_gaussianReal hg 3
  have hint_g2 : Integrable (fun ω ↦ g ω ^ 2) Q := integrable_pow_of_hasLaw_gaussianReal hg 2
  have hint_h1 : Integrable h₁ Q := hh₁.hasGaussianLaw.integrable
  have hint_h2 : Integrable h₂ Q := hh₂.hasGaussianLaw.integrable
  have hint_h12 : Integrable (fun ω ↦ h₁ ω * h₂ ω) Q := hm_h1.integrable_mul hm_h2
  have hint_g3h2 : Integrable (fun ω ↦ g ω ^ 3 * h₂ ω) Q :=
    (hind.comp (measurable_id.pow_const 3) measurable_snd).integrable_mul hint_g3 hint_h2
  have hint_g3h1 : Integrable (fun ω ↦ g ω ^ 3 * h₁ ω) Q :=
    (hind.comp (measurable_id.pow_const 3) measurable_fst).integrable_mul hint_g3 hint_h1
  have hint_g2h12 : Integrable (fun ω ↦ g ω ^ 2 * (h₁ ω * h₂ ω)) Q :=
    (hind.comp (measurable_id.pow_const 2) (measurable_fst.mul measurable_snd)).integrable_mul
      hint_g2 hint_h12
  have h_g3h2 : ∫ ω, g ω ^ 3 * h₂ ω ∂Q = 0 := by
    change ∫ ω, ((fun x : ℝ ↦ id x ^ 3) ∘ g) ω * (Prod.snd ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω ∂Q = 0
    rw [(hind.comp (measurable_id.pow_const 3) measurable_snd).integral_fun_mul_eq_mul_integral
      hint_g3.aestronglyMeasurable hint_h2.aestronglyMeasurable]
    change (∫ ω, g ω ^ 3 ∂Q) * (∫ ω, h₂ ω ∂Q) = 0
    have hm2 : ∫ ω, h₂ ω ∂Q = 0 := by rw [hh₂.integral_eq]; simp
    rw [hm2, mul_zero]
  have h_g3h1 : ∫ ω, g ω ^ 3 * h₁ ω ∂Q = 0 := by
    change ∫ ω, ((fun x : ℝ ↦ id x ^ 3) ∘ g) ω * (Prod.fst ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω ∂Q = 0
    rw [(hind.comp (measurable_id.pow_const 3) measurable_fst).integral_fun_mul_eq_mul_integral
      hint_g3.aestronglyMeasurable hint_h1.aestronglyMeasurable]
    change (∫ ω, g ω ^ 3 ∂Q) * (∫ ω, h₁ ω ∂Q) = 0
    have hm1 : ∫ ω, h₁ ω ∂Q = 0 := by rw [hh₁.integral_eq]; simp
    rw [hm1, mul_zero]
  have h_g2h12 : ∫ ω, g ω ^ 2 * (h₁ ω * h₂ ω) ∂Q = technicalCorr u v w := by
    change ∫ ω, ((fun x : ℝ ↦ id x ^ 2) ∘ g) ω *
      ((Prod.fst * Prod.snd) ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω ∂Q = technicalCorr u v w
    rw [(hind.comp (measurable_id.pow_const 2)
      (measurable_fst.mul measurable_snd)).integral_fun_mul_eq_mul_integral
      hint_g2.aestronglyMeasurable hint_h12.aestronglyMeasurable]
    change (∫ ω, g ω ^ 2 ∂Q) * (∫ ω, h₁ ω * h₂ ω ∂Q) = technicalCorr u v w
    have hg2_eq : ∫ ω, g ω ^ 2 ∂Q = 1 := by
      rw [integral_pow_of_hasLaw_gaussianReal hg 2,
        TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    rw [hg2_eq, hh₁₂, one_mul]
  have hg4_eq : ∫ ω, g ω ^ 4 ∂Q = 3 := by
    rw [integral_pow_of_hasLaw_gaussianReal hg 4, integral_pow_four_gaussianReal]
  have hexp : (fun ω ↦ g ω ^ 2 * (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
      fun ω ↦ ((⟪u, v⟫ * ⟪u, w⟫) * g ω ^ 4 + (⟪u, v⟫ * s₂) * (g ω ^ 3 * h₂ ω)) +
        ((s₁ * ⟪u, w⟫) * (g ω ^ 3 * h₁ ω) + (s₁ * s₂) * (g ω ^ 2 * (h₁ ω * h₂ ω))) := by
    ext ω; ring
  have hintA : Integrable
      (fun ω ↦ (⟪u, v⟫ * ⟪u, w⟫) * g ω ^ 4 + (⟪u, v⟫ * s₂) * (g ω ^ 3 * h₂ ω)) Q :=
    (hint_g4.const_mul _).add (hint_g3h2.const_mul _)
  have hintB : Integrable
      (fun ω ↦ (s₁ * ⟪u, w⟫) * (g ω ^ 3 * h₁ ω) + (s₁ * s₂) * (g ω ^ 2 * (h₁ ω * h₂ ω))) Q :=
    (hint_g3h1.const_mul _).add (hint_g2h12.const_mul _)
  rw [hexp, integral_add hintA hintB,
    integral_add (hint_g4.const_mul _) (hint_g3h2.const_mul _),
    integral_add (hint_g3h1.const_mul _) (hint_g2h12.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hg4_eq, h_g3h2, h_g3h1, h_g2h12]
  have hs12 : s₁ * s₂ * technicalCorr u v w = ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ :=
    sqrt_mul_sqrt_mul_technicalCorr hu hv hw
  calc
    ⟪u, v⟫ * ⟪u, w⟫ * 3 + ⟪u, v⟫ * s₂ * 0 + (s₁ * ⟪u, w⟫ * 0 + s₁ * s₂ * technicalCorr u v w)
      = 3 * (⟪u, v⟫ * ⟪u, w⟫) + (s₁ * s₂ * technicalCorr u v w) := by ring
    _ = 3 * (⟪u, v⟫ * ⟪u, w⟫) + (⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) := by rw [hs12]
    _ = 2 * ⟪u, v⟫ * ⟪u, w⟫ + ⟪v, w⟫ := by ring

/-- Mixed fourth-moment standard Gaussian expectation
`E[⟪a, x⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫] = 2 * ⟪x, v⟫ * ⟪x, w⟫ + ‖x‖ ^ 2 * ⟪v, w⟫` for arbitrary
vectors `x, v, w ∈ ℝ^n`. -/
theorem integral_inner_sq_mul_inner_mul_inner_stdGaussian {n : ℕ}
    (x v w : EuclideanSpace ℝ (Fin n)) :
    ∫ a : EuclideanSpace ℝ (Fin n), ⟪a, x⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      2 * ⟪x, v⟫ * ⟪x, w⟫ + ‖x‖ ^ 2 * ⟪v, w⟫ := by
  by_cases hx : x = 0
  · rw [hx]; simp
  by_cases hv : v = 0
  · rw [hv]; simp
  by_cases hw : w = 0
  · rw [hw]; simp
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  let v' : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  let w' : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx0]
  have hv' : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hv0]
  have hw' : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ hw0]
  have hscale : (fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫ ^ 2 * ⟪a, v⟫ * ⟪a, w⟫) =
      fun a ↦ (‖x‖ ^ 2 * ‖v‖ * ‖w‖) * (⟪a, u⟫ ^ 2 * ⟪a, v'⟫ * ⟪a, w'⟫) := by
    ext a
    have hax : ⟪a, x⟫ = ‖x‖ * ⟪a, u⟫ := by
      simp [u, inner_smul_right, mul_left_comm, mul_comm, hx0]
    have hav : ⟪a, v⟫ = ‖v‖ * ⟪a, v'⟫ := by
      simp [v', inner_smul_right, mul_left_comm, mul_comm, hv0]
    have haw : ⟪a, w⟫ = ‖w‖ * ⟪a, w'⟫ := by
      simp [w', inner_smul_right, mul_left_comm, mul_comm, hw0]
    rw [hax, hav, haw]
    ring
  rw [hscale, integral_const_mul,
    integral_unit_inner_sq_mul_inner_mul_inner_stdGaussian hu hv' hw']
  have huv : ⟪x, v⟫ = ‖x‖ * ‖v‖ * ⟪u, v'⟫ := by
    simp [u, v', inner_smul_left, inner_smul_right]
    field_simp
  have huw : ⟪x, w⟫ = ‖x‖ * ‖w‖ * ⟪u, w'⟫ := by
    simp [u, w', inner_smul_left, inner_smul_right]
    field_simp
  have hvw : ⟪v, w⟫ = ‖v‖ * ‖w‖ * ⟪v', w'⟫ := by
    simp [v', w', inner_smul_left, inner_smul_right]
    field_simp
  rw [huv, huw, hvw]
  ring

private lemma integral_unit_one_sub_exp_mul_inner_mul_inner_stdGaussian {n : ℕ}
    {u v w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ a : EuclideanSpace ℝ (Fin n), (1 - Real.exp (-c * ⟪a, u⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (2 * c / (2 * c + 1) ^ ((3 : ℝ) / 2)) * ⟪u, v⟫ * ⟪u, w⟫ +
        (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * ⟪v, w⟫ := by
  obtain ⟨g, h₁, h₂, hG, hg, hh₁, hh₂, hgh₁, hgh₂, hh₁₂⟩ :=
    exists_technical_lemma_triple hu hv hw
  let Q := multivariateGaussian 0 (technicalCovMatrix u v w)
  have hrep : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun a ↦ (⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)) =
      Q.map (fun ω ↦ (g ω, ⟪u, v⟫ * g ω + Real.sqrt (1 - ⟪u, v⟫ ^ 2) * h₁ ω,
        ⟪u, w⟫ * g ω + Real.sqrt (1 - ⟪u, w⟫ ^ 2) * h₂ ω)) := by
    simpa only [id_eq] using technical_lemma
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
      hu hv hw hG hg hh₁ hh₂ hgh₁ hgh₂ hh₁₂
  let s₁ : ℝ := Real.sqrt (1 - ⟪u, v⟫ ^ 2)
  let s₂ : ℝ := Real.sqrt (1 - ⟪u, w⟫ ^ 2)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 - Real.exp (-c * p.1 ^ 2)) * p.2.1 * p.2.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hpush : ∫ a : EuclideanSpace ℝ (Fin n),
      (1 - Real.exp (-c * ⟪a, u⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ ω, (1 - Real.exp (-c * g ω ^ 2)) *
        (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω) ∂Q := by
    have hL : ∫ x, Φ x ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map
        fun a ↦ (⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)) =
        ∫ a, (1 - Real.exp (-c * ⟪a, u⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable
    have hR : ∫ x, Φ x ∂(Q.map fun ω ↦ (g ω, ⟪u, v⟫ * g ω + s₁ * h₁ ω,
        ⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
        ∫ ω, (1 - Real.exp (-c * g ω ^ 2)) *
          (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω) ∂Q :=
      integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable
    rw [← hL, ← hR, hrep]
  rw [hpush]
  have hind : IndepFun g (fun ω ↦ (h₁ ω, h₂ ω)) Q :=
    indepFun_fst_snd_pair hG hg hh₁ hh₂ hgh₁ hgh₂
  have hGL1 : HasGaussianLaw h₁ Q :=
    hG.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hGL2 : HasGaussianLaw h₂ Q :=
    hG.map ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hm_h1 : MemLp h₁ 2 Q := hGL1.memLp_two
  have hm_h2 : MemLp h₂ 2 Q := hGL2.memLp_two
  have hint_g2 : Integrable (fun ω ↦ g ω ^ 2) Q := integrable_pow_of_hasLaw_gaussianReal hg 2
  have hint_g1 : Integrable (fun ω ↦ g ω ^ 1) Q := integrable_pow_of_hasLaw_gaussianReal hg 1
  have hint_g0 : Integrable (fun ω ↦ g ω ^ 0) Q := integrable_pow_of_hasLaw_gaussianReal hg 0
  have hint_g2e : Integrable (fun ω ↦ g ω ^ 2 * Real.exp (-c * g ω ^ 2)) Q :=
    integrable_pow_mul_exp_neg_of_hasLaw hg 2 hc
  have hint_g1e : Integrable (fun ω ↦ g ω ^ 1 * Real.exp (-c * g ω ^ 2)) Q :=
    integrable_pow_mul_exp_neg_of_hasLaw hg 1 hc
  have hint_g0e : Integrable (fun ω ↦ g ω ^ 0 * Real.exp (-c * g ω ^ 2)) Q :=
    integrable_pow_mul_exp_neg_of_hasLaw hg 0 hc
  have hint_A2 : Integrable (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2) Q := by
    have : (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2) =
        fun ω ↦ g ω ^ 2 - g ω ^ 2 * Real.exp (-c * g ω ^ 2) := by ext ω; ring
    rw [this]; exact hint_g2.sub hint_g2e
  have hint_A1 : Integrable (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) * g ω) Q := by
    have : (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) * g ω) =
        fun ω ↦ g ω ^ 1 - g ω ^ 1 * Real.exp (-c * g ω ^ 2) := by ext ω; ring
    rw [this]; exact hint_g1.sub hint_g1e
  have hint_A0 : Integrable (fun ω ↦ 1 - Real.exp (-c * g ω ^ 2)) Q := by
    have : (fun ω ↦ 1 - Real.exp (-c * g ω ^ 2)) =
        fun ω ↦ g ω ^ 0 - g ω ^ 0 * Real.exp (-c * g ω ^ 2) := by ext ω; ring
    rw [this]; exact hint_g0.sub hint_g0e
  have hint_h1 : Integrable h₁ Q := hGL1.integrable
  have hint_h2 : Integrable h₂ Q := hGL2.integrable
  have hint_h12 : Integrable (fun ω ↦ h₁ ω * h₂ ω) Q := hm_h1.integrable_mul hm_h2
  let f₁ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-c * t ^ 2)) * t
  let f₀ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-c * t ^ 2)
  have hf₁_meas : Measurable f₁ := by fun_prop
  have hf₀_meas : Measurable f₀ := by fun_prop
  have hint_A1h2 : Integrable (fun ω ↦ f₁ (g ω) * h₂ ω) Q :=
    (hind.comp hf₁_meas measurable_snd).integrable_mul hint_A1 hint_h2
  have hint_A1h1 : Integrable (fun ω ↦ f₁ (g ω) * h₁ ω) Q :=
    (hind.comp hf₁_meas measurable_fst).integrable_mul hint_A1 hint_h1
  have hint_A0h12 : Integrable (fun ω ↦ f₀ (g ω) * (h₁ ω * h₂ ω)) Q :=
    (hind.comp hf₀_meas (measurable_fst.mul measurable_snd)).integrable_mul hint_A0 hint_h12
  have h_A1h2 : ∫ ω, f₁ (g ω) * h₂ ω ∂Q = 0 := by
    change ∫ ω, (f₁ ∘ g) ω * (Prod.snd ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω ∂Q = 0
    rw [(hind.comp hf₁_meas measurable_snd).integral_fun_mul_eq_mul_integral
      hint_A1.aestronglyMeasurable hint_h2.aestronglyMeasurable]
    change (∫ ω, f₁ (g ω) ∂Q) * (∫ ω, h₂ ω ∂Q) = 0
    have hm2 : ∫ ω, h₂ ω ∂Q = 0 := by rw [hh₂.integral_eq]; simp
    rw [hm2, mul_zero]
  have h_A1h1 : ∫ ω, f₁ (g ω) * h₁ ω ∂Q = 0 := by
    change ∫ ω, (f₁ ∘ g) ω * (Prod.fst ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω ∂Q = 0
    rw [(hind.comp hf₁_meas measurable_fst).integral_fun_mul_eq_mul_integral
      hint_A1.aestronglyMeasurable hint_h1.aestronglyMeasurable]
    change (∫ ω, f₁ (g ω) ∂Q) * (∫ ω, h₁ ω ∂Q) = 0
    have hm1 : ∫ ω, h₁ ω ∂Q = 0 := by rw [hh₁.integral_eq]; simp
    rw [hm1, mul_zero]
  have h_A0 : ∫ ω, f₀ (g ω) ∂Q = 1 - (2 * c + 1) ^ (-1 / 2 : ℝ) := by
    have hsub : (fun ω ↦ f₀ (g ω)) = fun ω ↦ (1 : ℝ) - Real.exp (-c * g ω ^ 2) := rfl
    have he := integral_exp_neg_mul_sq_of_hasLaw hg c
    rw [integral_exp_neg_mul_sq_gaussianReal hc] at he
    have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) Q :=
      integrable_const 1
    have hinte : Integrable (fun ω ↦ Real.exp (-c * g ω ^ 2)) Q := by
      simpa using hint_g0e
    rw [hsub, integral_sub hint1 hinte, integral_const, probReal_univ, one_smul, he]
  have h_A0h12 : ∫ ω, f₀ (g ω) * (h₁ ω * h₂ ω) ∂Q =
      (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * technicalCorr u v w := by
    have hprod : (fun ω ↦ f₀ (g ω) * (h₁ ω * h₂ ω)) =
        fun ω ↦ (f₀ ∘ g) ω * ((Prod.fst * Prod.snd) ∘ fun ω ↦ (h₁ ω, h₂ ω)) ω := rfl
    rw [hprod, (hind.comp hf₀_meas
      (measurable_fst.mul measurable_snd)).integral_fun_mul_eq_mul_integral
      hint_A0.aestronglyMeasurable hint_h12.aestronglyMeasurable]
    change (∫ ω, f₀ (g ω) ∂Q) * (∫ ω, h₁ ω * h₂ ω ∂Q) = _
    rw [h_A0, hh₁₂]
  have h_A2 : ∫ ω, (1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2 ∂Q =
      1 - (2 * c + 1) ^ (-3 / 2 : ℝ) := by
    have hsub : (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2) =
        fun ω ↦ g ω ^ 2 - g ω ^ 2 * Real.exp (-c * g ω ^ 2) := by ext ω; ring
    have hg2_eq : ∫ ω, g ω ^ 2 ∂Q = 1 := by
      rw [integral_pow_of_hasLaw_gaussianReal hg 2,
        TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    have hge_eq : ∫ ω, g ω ^ 2 * Real.exp (-c * g ω ^ 2) ∂Q = (2 * c + 1) ^ (-3 / 2 : ℝ) := by
      rw [integral_mul_exp_neg_mul_sq_of_hasLaw hg 2 c,
        integral_sq_mul_exp_neg_mul_sq_gaussianReal hc]
    rw [hsub, integral_sub hint_g2 hint_g2e, hg2_eq, hge_eq]
  have hexp : (fun ω ↦ (1 - Real.exp (-c * g ω ^ 2)) *
        (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
      fun ω ↦ ((⟪u, v⟫ * ⟪u, w⟫) * ((1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2) +
        (⟪u, v⟫ * s₂) * (f₁ (g ω) * h₂ ω)) +
        ((s₁ * ⟪u, w⟫) * (f₁ (g ω) * h₁ ω) + (s₁ * s₂) * (f₀ (g ω) * (h₁ ω * h₂ ω))) := by
    ext ω; dsimp only [f₁, f₀]; ring
  have hint1 : Integrable (fun ω ↦ (⟪u, v⟫ * ⟪u, w⟫) * ((1 - Real.exp (-c * g ω ^ 2)) * g ω ^ 2) +
      (⟪u, v⟫ * s₂) * (f₁ (g ω) * h₂ ω)) Q :=
    (hint_A2.const_mul _).add (hint_A1h2.const_mul _)
  have hint2 : Integrable (fun ω ↦ (s₁ * ⟪u, w⟫) * (f₁ (g ω) * h₁ ω) +
      (s₁ * s₂) * (f₀ (g ω) * (h₁ ω * h₂ ω))) Q :=
    (hint_A1h1.const_mul _).add (hint_A0h12.const_mul _)
  rw [hexp, integral_add hint1 hint2,
    integral_add (hint_A2.const_mul _) (hint_A1h2.const_mul _),
    integral_add (hint_A1h1.const_mul _) (hint_A0h12.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    h_A2, h_A1h2, h_A1h1, h_A0h12]
  have hs12 : s₁ * s₂ * technicalCorr u v w = ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ :=
    sqrt_mul_sqrt_mul_technicalCorr hu hv hw
  have hpos : 0 < 2 * c + 1 := by linarith
  have hdiff : (2 * c + 1) ^ (-1 / 2 : ℝ) - (2 * c + 1) ^ (-3 / 2 : ℝ) =
      2 * c / (2 * c + 1) ^ ((3 : ℝ) / 2) := by
    have hr1 : (2 * c + 1) ^ (-1 / 2 : ℝ) =
        (2 * c + 1) * (2 * c + 1) ^ (-3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (2 * c + 1)]
      rw [← Real.rpow_add hpos]
      norm_num
    have hsub2 : (2 * c + 1) * (2 * c + 1) ^ (-3 / 2 : ℝ) - (2 * c + 1) ^ (-3 / 2 : ℝ) =
        (2 * c) * (2 * c + 1) ^ (-3 / 2 : ℝ) := by ring
    have hneg : (-3 / 2 : ℝ) = -((3 : ℝ) / 2) := by norm_num
    rw [hr1, hsub2, hneg, Real.rpow_neg hpos.le, ← div_eq_mul_inv]
  calc
    ⟪u, v⟫ * ⟪u, w⟫ * (1 - (2 * c + 1) ^ (-3 / 2 : ℝ)) + ⟪u, v⟫ * s₂ * 0 +
        (s₁ * ⟪u, w⟫ * 0 + s₁ * s₂ * ((1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * technicalCorr u v w))
      = ⟪u, v⟫ * ⟪u, w⟫ * (1 - (2 * c + 1) ^ (-3 / 2 : ℝ)) +
          (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * (s₁ * s₂ * technicalCorr u v w) := by ring
    _ = ⟪u, v⟫ * ⟪u, w⟫ * (1 - (2 * c + 1) ^ (-3 / 2 : ℝ)) +
          (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * (⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) := by rw [hs12]
    _ = ((2 * c + 1) ^ (-1 / 2 : ℝ) - (2 * c + 1) ^ (-3 / 2 : ℝ)) * ⟪u, v⟫ * ⟪u, w⟫ +
          (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * ⟪v, w⟫ := by ring
    _ = (2 * c / (2 * c + 1) ^ ((3 : ℝ) / 2)) * ⟪u, v⟫ * ⟪u, w⟫ +
          (1 - (2 * c + 1) ^ (-1 / 2 : ℝ)) * ⟪v, w⟫ := by rw [hdiff]

/-- Bernoulli one-bit standard Gaussian expectation
`E[(1 - exp (-⟪a, x⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫]`. -/
theorem integral_one_sub_exp_mul_inner_mul_inner_stdGaussian {n : ℕ}
    (x v w : EuclideanSpace ℝ (Fin n)) :
    ∫ a : EuclideanSpace ℝ (Fin n), (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) * ⟪x, v⟫ * ⟪x, w⟫ +
        (1 - 1 / √(2 * ‖x‖ ^ 2 + 1)) * ⟪v, w⟫ := by
  by_cases hx : x = 0
  · rw [hx]; simp
  by_cases hv : v = 0
  · rw [hv]; simp
  by_cases hw : w = 0
  · rw [hw]; simp
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  let v' : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  let w' : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx0]
  have hv' : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hv0]
  have hw' : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ hw0]
  have hscale : (fun a : EuclideanSpace ℝ (Fin n) ↦
      (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ⟪a, v⟫ * ⟪a, w⟫) =
      fun a ↦ (‖v‖ * ‖w‖) * ((1 - Real.exp (-(‖x‖ ^ 2) * ⟪a, u⟫ ^ 2)) * ⟪a, v'⟫ * ⟪a, w'⟫) := by
    ext a
    have hax : ⟪a, x⟫ = ‖x‖ * ⟪a, u⟫ := by
      simp [u, inner_smul_right, mul_left_comm, mul_comm, hx0]
    have hav : ⟪a, v⟫ = ‖v‖ * ⟪a, v'⟫ := by
      simp [v', inner_smul_right, mul_left_comm, mul_comm, hv0]
    have haw : ⟪a, w⟫ = ‖w‖ * ⟪a, w'⟫ := by
      simp [w', inner_smul_right, mul_left_comm, mul_comm, hw0]
    have hexp : -(‖x‖ * ⟪a, u⟫) ^ 2 = -(‖x‖ ^ 2) * ⟪a, u⟫ ^ 2 := by ring
    rw [hax, hav, haw, hexp]
    ring
  rw [hscale, integral_const_mul,
    integral_unit_one_sub_exp_mul_inner_mul_inner_stdGaussian hu hv' hw' (sq_nonneg ‖x‖)]
  have huv : ⟪x, v⟫ = ‖x‖ * ‖v‖ * ⟪u, v'⟫ := by
    simp [u, v', inner_smul_left, inner_smul_right]
    field_simp
  have huw : ⟪x, w⟫ = ‖x‖ * ‖w‖ * ⟪u, w'⟫ := by
    simp [u, w', inner_smul_left, inner_smul_right]
    field_simp
  have hvw : ⟪v, w⟫ = ‖v‖ * ‖w‖ * ⟪v', w'⟫ := by
    simp [v', w', inner_smul_left, inner_smul_right]
    field_simp
  have hsqrt : (2 * ‖x‖ ^ 2 + 1) ^ (-1 / 2 : ℝ) = 1 / √(2 * ‖x‖ ^ 2 + 1) := by
    have hpos : 0 ≤ 2 * ‖x‖ ^ 2 + 1 := by positivity
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos]
    norm_num
  rw [huv, huw, hvw, hsqrt]
  ring

end GaussianThreeVectorMoments

/-! ### Single-sample `compProd` integrals and Lemma `\label{l: expectation Y}` -/

section ExpectationY

open scoped Matrix.Norms.L2Operator

private lemma integrable_norm_pow_stdGaussian {n : ℕ} (k : ℕ) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) k
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin n))) k (by simp)
    simpa using hmem.integrable_norm_pow (by positivity)

private lemma ae_mem_zero_one_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 p, y = 1 ∨ y = 0 := by
  have hset : MeasurableSet ({1, 0} : Set ℝ) :=
    (measurableSet_singleton (0 : ℝ)).insert 1
  rw [ae_iff]
  change Ber((1 : ℝ), 0, p) ({1, 0} : Set ℝ)ᶜ = 0
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ hset.compl (by simp) (by simp)

private lemma integrable_id_bernoulliMeasure_one_zero (p : unitInterval) :
    Integrable (fun y : ℝ ↦ y) (bernoulliMeasure (1 : ℝ) 0 p) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_mem_zero_one_bernoulliMeasure p] with y hy
  rcases hy with rfl | rfl <;> simp

private lemma integrable_finset_sum_local {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `p.2 * (p.1 j * p.1 k)` under `poissonSingleLaw n x`. -/
theorem integrable_snd_mul_inner_mul_inner_poissonSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * (p.1 j * p.1 k))
      (poissonSingleLaw n x) := by
  rw [poissonSingleLaw_def,
    Measure.integrable_compProd_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨Filter.Eventually.of_forall fun a ↦ ?_, ?_⟩
  · rw [poissonSingleKernel_apply]
    have hid : Integrable (fun y : ℝ ↦ y) Po(ℝ, poissonRate x a) :=
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (poissonRate x a) 1).integrable le_rfl
    exact hid.mul_const (a j * a k)
  · change Integrable (fun a ↦ ∫ y, ‖y * (a j * a k)‖ ∂poissonSingleKernel n x a)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
    have hinner (a : EuclideanSpace ℝ (Fin n)) :
        ∫ y, ‖y * (a j * a k)‖ ∂poissonSingleKernel n x a =
          ⟪a, x⟫ ^ 2 * |a j * a k| := by
      rw [poissonSingleKernel_apply]
      have hae : ∀ᵐ y ∂Po(ℝ, poissonRate x a),
          ‖y * (a j * a k)‖ = y * |a j * a k| := by
        rw [ae_map_iff (measurable_of_countable _).aemeasurable
          (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
        filter_upwards with m
        simp [Real.norm_eq_abs, abs_mul]
      rw [integral_congr_ae hae, integral_mul_const,
        TauCeti.Probability.integral_id_map_cast_poissonMeasure, coe_poissonRate]
    simp_rw [hinner]
    refine ((integrable_norm_pow_stdGaussian (n := n) 4).const_mul (‖x‖ ^ 2)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_abs, abs_mul]
    have hax : |⟪a, x⟫| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
    have hj : |a j| ≤ ‖a‖ := PiLp.norm_apply_le a j
    have hk : |a k| ≤ ‖a‖ := PiLp.norm_apply_le a k
    have hsq : ⟪a, x⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      nlinarith [sq_abs ⟪a, x⟫, abs_nonneg ⟪a, x⟫, norm_nonneg a, norm_nonneg x]
    have hjk : |a j| * |a k| ≤ ‖a‖ ^ 2 := by nlinarith [abs_nonneg (a j), abs_nonneg (a k)]
    calc
      ⟪a, x⟫ ^ 2 * (|a j| * |a k|) ≤ (‖a‖ ^ 2 * ‖x‖ ^ 2) * ‖a‖ ^ 2 :=
        mul_le_mul hsq hjk (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = ‖x‖ ^ 2 * ‖a‖ ^ 4 := by ring

/-- Entrywise single-sample expectation under `poissonSingleLaw n x`. -/
theorem integral_snd_mul_inner_mul_inner_poissonSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 * (p.1 j * p.1 k) ∂poissonSingleLaw n x =
      expectedPoissonMatrix x j k := by
  have hint := poissonSingleLaw_def n x ▸
    integrable_snd_mul_inner_mul_inner_poissonSingleLaw x j k
  rw [poissonSingleLaw_def, Measure.integral_compProd hint]
  have hinner (a : EuclideanSpace ℝ (Fin n)) :
      ∫ y, y * (a j * a k) ∂poissonSingleKernel n x a = ⟪a, x⟫ ^ 2 * (a j * a k) := by
    rw [poissonSingleKernel_apply, integral_mul_const,
      TauCeti.Probability.integral_id_map_cast_poissonMeasure, coe_poissonRate]
  simp_rw [hinner]
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have hcoord : (fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫ ^ 2 * (a j * a k)) =
      fun a ↦ ⟪a, x⟫ ^ 2 * ⟪a, ej⟫ * ⟪a, ek⟫ := by
    ext a
    simp [ej, ek, EuclideanSpace.inner_single_right, mul_assoc]
  rw [hcoord, integral_inner_sq_mul_inner_mul_inner_stdGaussian]
  by_cases hjk : j = k
  · subst hjk
    simp [ej, ek, expectedPoissonMatrix_apply, EuclideanSpace.inner_single_right]
    ring
  · have horth : ⟪ej, ek⟫ = 0 := by
      simp [ej, ek, EuclideanSpace.inner_single_right, hjk]
    simp [ej, ek, hjk, horth, expectedPoissonMatrix_apply, EuclideanSpace.inner_single_right]
    ring

/-- Integrability of `p.2 * (p.1 j * p.1 k)` under `bernoulliSingleLaw n x`. -/
theorem integrable_snd_mul_inner_mul_inner_bernoulliSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * (p.1 j * p.1 k))
      (bernoulliSingleLaw n x) := by
  rw [bernoulliSingleLaw_def,
    Measure.integrable_compProd_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨Filter.Eventually.of_forall fun a ↦ ?_, ?_⟩
  · rw [bernoulliSingleKernel_apply]
    exact (integrable_id_bernoulliMeasure_one_zero (bernoulliProb x a)).mul_const (a j * a k)
  · change Integrable (fun a ↦ ∫ y, ‖y * (a j * a k)‖ ∂bernoulliSingleKernel n x a)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
    have hinner (a : EuclideanSpace ℝ (Fin n)) :
        ∫ y, ‖y * (a j * a k)‖ ∂bernoulliSingleKernel n x a =
          (1 - Real.exp (-⟪a, x⟫ ^ 2)) * |a j * a k| := by
      rw [bernoulliSingleKernel_apply]
      have hae : ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a),
          ‖y * (a j * a k)‖ = y * |a j * a k| := by
        filter_upwards [ae_mem_zero_one_bernoulliMeasure (bernoulliProb x a)] with y hy
        rcases hy with rfl | rfl <;> simp [Real.norm_eq_abs]
      rw [integral_congr_ae hae, integral_mul_const,
        TauCeti.Probability.integral_id_bernoulliMeasure, coe_bernoulliProb]
    simp_rw [hinner]
    refine (integrable_norm_pow_stdGaussian (n := n) 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))), abs_abs, abs_mul]
    have hle1 : 1 - Real.exp (-⟪a, x⟫ ^ 2) ≤ 1 :=
      sub_le_self 1 (Real.exp_pos _).le
    have hj : |a j| ≤ ‖a‖ := PiLp.norm_apply_le a j
    have hk : |a k| ≤ ‖a‖ := PiLp.norm_apply_le a k
    have hjk : |a j| * |a k| ≤ ‖a‖ ^ 2 := by nlinarith [abs_nonneg (a j), abs_nonneg (a k)]
    calc
      (1 - Real.exp (-⟪a, x⟫ ^ 2)) * (|a j| * |a k|) ≤ 1 * ‖a‖ ^ 2 :=
        mul_le_mul hle1 hjk (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = ‖a‖ ^ 2 := one_mul _

/-- Entrywise single-sample expectation under `bernoulliSingleLaw n x`. -/
theorem integral_snd_mul_inner_mul_inner_bernoulliSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 * (p.1 j * p.1 k) ∂bernoulliSingleLaw n x =
      expectedBernoulliMatrix x j k := by
  have hint := bernoulliSingleLaw_def n x ▸
    integrable_snd_mul_inner_mul_inner_bernoulliSingleLaw x j k
  rw [bernoulliSingleLaw_def, Measure.integral_compProd hint]
  have hinner (a : EuclideanSpace ℝ (Fin n)) :
      ∫ y, y * (a j * a k) ∂bernoulliSingleKernel n x a =
        (1 - Real.exp (-⟪a, x⟫ ^ 2)) * (a j * a k) := by
    rw [bernoulliSingleKernel_apply, integral_mul_const,
      TauCeti.Probability.integral_id_bernoulliMeasure, coe_bernoulliProb]
  simp_rw [hinner]
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have hcoord : (fun a : EuclideanSpace ℝ (Fin n) ↦ (1 - Real.exp (-⟪a, x⟫ ^ 2)) * (a j * a k)) =
      fun a ↦ (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ⟪a, ej⟫ * ⟪a, ek⟫ := by
    ext a
    simp [ej, ek, EuclideanSpace.inner_single_right, mul_assoc]
  rw [hcoord, integral_one_sub_exp_mul_inner_mul_inner_stdGaussian]
  by_cases hjk : j = k
  · subst hjk
    simp [ej, ek, expectedBernoulliMatrix_apply, EuclideanSpace.inner_single_right]
    ring
  · have horth : ⟪ej, ek⟫ = 0 := by
      simp [ej, ek, EuclideanSpace.inner_single_right, hjk]
    simp [ej, ek, hjk, horth, expectedBernoulliMatrix_apply, EuclideanSpace.inner_single_right]
    ring

/-- Second-moment integrability `E[y ^ 2 * ‖a‖ ^ 4] < ∞` under `poissonSingleLaw n x`. -/
theorem integrable_snd_sq_mul_norm_pow_four_poissonSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ^ 2 * ‖p.1‖ ^ 4)
      (poissonSingleLaw n x) := by
  rw [poissonSingleLaw_def,
    Measure.integrable_compProd_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨Filter.Eventually.of_forall fun a ↦ ?_, ?_⟩
  · rw [poissonSingleKernel_apply]
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) Po(ℝ, poissonRate x a) := by
      simpa using (TauCeti.Probability.memLp_id_map_cast_poissonMeasure
        (poissonRate x a) 2).integrable_norm_pow (by norm_num)
    exact hsq.mul_const (‖a‖ ^ 4)
  · change Integrable (fun a ↦ ∫ y, ‖y ^ 2 * ‖a‖ ^ 4‖ ∂poissonSingleKernel n x a)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
    have hinner (a : EuclideanSpace ℝ (Fin n)) :
        ∫ y, ‖y ^ 2 * ‖a‖ ^ 4‖ ∂poissonSingleKernel n x a =
          (⟪a, x⟫ ^ 4 + ⟪a, x⟫ ^ 2) * ‖a‖ ^ 4 := by
      rw [poissonSingleKernel_apply]
      have hnorm : (fun y : ℝ ↦ ‖y ^ 2 * ‖a‖ ^ 4‖) = fun y ↦ y ^ 2 * ‖a‖ ^ 4 := by
        ext y; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hnorm, integral_mul_const,
        TauCeti.Probability.integral_sq_map_cast_poissonMeasure, coe_poissonRate]
      ring
    simp_rw [hinner]
    have hdom : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ 4 * ‖a‖ ^ 8 + ‖x‖ ^ 2 * ‖a‖ ^ 6) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ((integrable_norm_pow_stdGaussian (n := n) 8).const_mul _).add
        ((integrable_norm_pow_stdGaussian (n := n) 6).const_mul _)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hax : |⟪a, x⟫| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
    have hsq : ⟪a, x⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      nlinarith [sq_abs ⟪a, x⟫, abs_nonneg ⟪a, x⟫, norm_nonneg a, norm_nonneg x]
    have h4 : ⟪a, x⟫ ^ 4 ≤ ‖a‖ ^ 4 * ‖x‖ ^ 4 := by
      calc
        ⟪a, x⟫ ^ 4 = (⟪a, x⟫ ^ 2) ^ 2 := by ring
        _ ≤ (‖a‖ ^ 2 * ‖x‖ ^ 2) ^ 2 := sq_le_sq₀ (sq_nonneg _) (by positivity) |>.mpr hsq
        _ = ‖a‖ ^ 4 * ‖x‖ ^ 4 := by ring
    nlinarith [pow_nonneg (norm_nonneg a) 4]

/-- Second-moment integrability `E[y ^ 2 * ‖a‖ ^ 4] < ∞` under `bernoulliSingleLaw n x`. -/
theorem integrable_snd_sq_mul_norm_pow_four_bernoulliSingleLaw {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ^ 2 * ‖p.1‖ ^ 4)
      (bernoulliSingleLaw n x) := by
  rw [bernoulliSingleLaw_def,
    Measure.integrable_compProd_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨Filter.Eventually.of_forall fun a ↦ ?_, ?_⟩
  · rw [bernoulliSingleKernel_apply]
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a)) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards [ae_mem_zero_one_bernoulliMeasure (bernoulliProb x a)] with y hy
      rcases hy with rfl | rfl <;> simp
    exact hsq.mul_const (‖a‖ ^ 4)
  · change Integrable (fun a ↦ ∫ y, ‖y ^ 2 * ‖a‖ ^ 4‖ ∂bernoulliSingleKernel n x a)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
    have hinner (a : EuclideanSpace ℝ (Fin n)) :
        ∫ y, ‖y ^ 2 * ‖a‖ ^ 4‖ ∂bernoulliSingleKernel n x a =
          (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ‖a‖ ^ 4 := by
      rw [bernoulliSingleKernel_apply]
      have hae : ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a),
          ‖y ^ 2 * ‖a‖ ^ 4‖ = y * ‖a‖ ^ 4 := by
        filter_upwards [ae_mem_zero_one_bernoulliMeasure (bernoulliProb x a)] with y hy
        rcases hy with rfl | rfl <;> simp
      rw [integral_congr_ae hae, integral_mul_const,
        TauCeti.Probability.integral_id_bernoulliMeasure, coe_bernoulliProb]
    simp_rw [hinner]
    refine (integrable_norm_pow_stdGaussian (n := n) 4).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self 1 (Real.exp_pos _).le)

/-- Explicit second-moment upper bound `E[y ^ 2 * ‖a‖ ^ 4] ≤ n ^ 2 + 2n` under
`bernoulliSingleLaw n x`. -/
theorem integral_snd_sq_mul_norm_pow_four_bernoulliSingleLaw_le {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂bernoulliSingleLaw n x ≤
      (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
  have hint := bernoulliSingleLaw_def n x ▸
    integrable_snd_sq_mul_norm_pow_four_bernoulliSingleLaw x
  rw [bernoulliSingleLaw_def, Measure.integral_compProd hint]
  have hinner (a : EuclideanSpace ℝ (Fin n)) :
      ∫ y, y ^ 2 * ‖a‖ ^ 4 ∂bernoulliSingleKernel n x a =
        (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ‖a‖ ^ 4 := by
    rw [bernoulliSingleKernel_apply]
    have hae : ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a),
        y ^ 2 * ‖a‖ ^ 4 = y * ‖a‖ ^ 4 := by
      filter_upwards [ae_mem_zero_one_bernoulliMeasure (bernoulliProb x a)] with y hy
      rcases hy with rfl | rfl <;> simp
    rw [integral_congr_ae hae, integral_mul_const,
      TauCeti.Probability.integral_id_bernoulliMeasure, coe_bernoulliProb]
  simp_rw [hinner]
  calc
    ∫ a : EuclideanSpace ℝ (Fin n), (1 - Real.exp (-⟪a, x⟫ ^ 2)) * ‖a‖ ^ 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine integral_mono ?_ (integrable_norm_pow_stdGaussian (n := n) 4) fun a ↦
          mul_le_of_le_one_left (by positivity) (sub_le_self 1 (Real.exp_pos _).le)
        refine (integrable_norm_pow_stdGaussian (n := n) 4).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards with a
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
          (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (sub_le_self 1 (Real.exp_pos _).le)
    _ = (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
        simpa using (ProbabilityTheory.integral_norm_pow_four_stdGaussian (ι := Fin n))

private def matrixEntryCLM {n : ℕ} (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M j k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma matrix_eq_sum_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ j : Fin n, ∑ k : Fin n, M j k • Matrix.single j k (1 : ℝ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Integrability of the random spectral matrix `spectralMatrix (a · ω) (y · ω)` under the
Poisson phase retrieval model. -/
theorem integrable_spectralMatrix_of_isPoissonPhaseRetrieval {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    Integrable (fun ω ↦ spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) P := by
  conv_lhs =>
    ext ω
    rw [matrix_eq_sum_single (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω))]
  refine integrable_finset_sum_local Finset.univ fun j _ ↦
    integrable_finset_sum_local Finset.univ fun k _ ↦ ?_
  refine Integrable.smul_const ?_ _
  simp_rw [spectralMatrix_apply]
  refine (integrable_finset_sum_local Finset.univ fun i _ ↦ ?_).const_mul _
  exact (h.hasLaw_pair i).integrable_comp
    (integrable_snd_mul_inner_mul_inner_poissonSingleLaw x j k)

/-- Lemma `\label{l: expectation Y}` (Poisson model): for `0 < m` and observations
distributed according to `IsPoissonPhaseRetrieval P x a y`,
`𝔼[Y] = 2 x xᵀ + ‖x‖ ^ 2 I_n`. -/
theorem integral_spectralMatrix_eq_expectedPoissonMatrix {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} (hm : 0 < m) {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P = expectedPoissonMatrix x := by
  have hint := integrable_spectralMatrix_of_isPoissonPhaseRetrieval h
  ext j k
  have hentry : (∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P) j k =
      ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) j k ∂P :=
    ((matrixEntryCLM j k).integral_comp_comm hint).symm
  rw [hentry]
  simp_rw [spectralMatrix_apply]
  have hint_i (i : Fin m) : Integrable (fun ω ↦ y i ω * (a i ω j * a i ω k)) P :=
    (h.hasLaw_pair i).integrable_comp
      (integrable_snd_mul_inner_mul_inner_poissonSingleLaw x j k)
  rw [integral_const_mul, integral_finset_sum_local Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin m) :
      ∫ ω, y i ω * (a i ω j * a i ω k) ∂P = expectedPoissonMatrix x j k := by
    change ∫ ω, ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * (p.1 j * p.1 k)) ∘
      fun ω ↦ (a i ω, y i ω)) ω ∂P = expectedPoissonMatrix x j k
    rw [(h.hasLaw_pair i).integral_comp
      (integrable_snd_mul_inner_mul_inner_poissonSingleLaw x j k).aestronglyMeasurable,
      integral_snd_mul_inner_mul_inner_poissonSingleLaw]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- Integrability of the random spectral matrix `spectralMatrix (a · ω) (y · ω)` under the
Bernoulli phase retrieval model. -/
theorem integrable_spectralMatrix_of_isBernoulliPhaseRetrieval {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    Integrable (fun ω ↦ spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω)) P := by
  conv_lhs =>
    ext ω
    rw [matrix_eq_sum_single (spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω))]
  refine integrable_finset_sum_local Finset.univ fun j _ ↦
    integrable_finset_sum_local Finset.univ fun k _ ↦ ?_
  refine Integrable.smul_const ?_ _
  simp_rw [spectralMatrix_apply]
  refine (integrable_finset_sum_local Finset.univ fun i _ ↦ ?_).const_mul _
  exact (h.hasLaw_pair i).integrable_comp
    (integrable_snd_mul_inner_mul_inner_bernoulliSingleLaw x j k)

/-- Lemma `\label{l: expectation Y}` (Bernoulli model): for `0 < m` and observations
distributed according to `IsBernoulliPhaseRetrieval P x a y`,
`𝔼[Y] = (2 / (2 ‖x‖ ^ 2 + 1) ^ (3 / 2)) x xᵀ + (1 - 1 / √(2 ‖x‖ ^ 2 + 1)) I_n`. -/
theorem integral_spectralMatrix_eq_expectedBernoulliMatrix {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} (hm : 0 < m) {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P = expectedBernoulliMatrix x := by
  have hint := integrable_spectralMatrix_of_isBernoulliPhaseRetrieval h
  ext j k
  have hentry : (∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) ∂P) j k =
      ∫ ω, spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) j k ∂P :=
    ((matrixEntryCLM j k).integral_comp_comm hint).symm
  rw [hentry]
  simp_rw [spectralMatrix_apply]
  have hint_i (i : Fin m) : Integrable (fun ω ↦ y i ω * (a i ω j * a i ω k)) P :=
    (h.hasLaw_pair i).integrable_comp
      (integrable_snd_mul_inner_mul_inner_bernoulliSingleLaw x j k)
  rw [integral_const_mul, integral_finset_sum_local Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin m) :
      ∫ ω, y i ω * (a i ω j * a i ω k) ∂P = expectedBernoulliMatrix x j k := by
    change ∫ ω, ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 * (p.1 j * p.1 k)) ∘
      fun ω ↦ (a i ω, y i ω)) ω ∂P = expectedBernoulliMatrix x j k
    rw [(h.hasLaw_pair i).integral_comp
      (integrable_snd_mul_inner_mul_inner_bernoulliSingleLaw x j k).aestronglyMeasurable,
      integral_snd_mul_inner_mul_inner_bernoulliSingleLaw]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

end ExpectationY

end Papers.arxiv_2502_13263
