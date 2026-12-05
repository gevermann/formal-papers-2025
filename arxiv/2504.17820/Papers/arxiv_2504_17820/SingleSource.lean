module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Tomooki Yuasa, "How fake
   news can turn against its spreader", arXiv:2504.17820 (v1), https://arxiv.org/abs/2504.17820v1,
   DOI: https://doi.org/10.1371/journal.pone.0331608. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.WonhamDrift
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Single-Source Information Channel, Bayesian Posterior, and Active Disinformation

Formalizes the single-shot additive signal-plus-noise communication channel, Bayesian posterior
update, passive signal-to-noise ratio mis-specification, active noise-bias disinformation, and
posterior expectation/variance calculus from the Introduction and Overshoot sections of
Dorje C. Brody and Tomooki Yuasa, *How fake news can turn against its spreader*
(`arXiv:2504.17820v1`).

## Main declarations

- `Papers.arxiv_2504_17820.singleChannel`, `Papers.arxiv_2504_17820.biasedChannel`,
  `Papers.arxiv_2504_17820.biasedChannelRV`: additive signal-plus-noise message
  `ξ = σ * X + ε` and noise-bias disinformation channels.
- `Papers.arxiv_2504_17820.bayesUpdate`,
  `Papers.arxiv_2504_17820.condExp_indicator_singleChannel_eq_bayesUpdate`: Bayesian posterior
  update for a general noise density and almost-sure conditional probability identification for
  Gaussian noise.
- `Papers.arxiv_2504_17820.posteriorMean`, `Papers.arxiv_2504_17820.posteriorVar`: posterior
  expectation `∑ k, x k * π k(ξ)` and posterior variance `∑ k, (x k - E[X | ξ])^2 * π k(ξ)`.
- `Papers.arxiv_2504_17820.bayesUpdate_gaussianPDFReal_one`,
  `Papers.arxiv_2504_17820.bayesUpdate_gaussianPDFReal`: identification of the Gaussian
  Bayesian update with `ProbabilityTheory.wonhamPosterior`.
- `Papers.arxiv_2504_17820.hasDerivAt_wonhamPosterior_eq`: derivative formula
  `∂π_k/∂ξ = σ * π_k * (x_k - ∑ j, x_j * π_j)`.
- `Papers.arxiv_2504_17820.strictMono_posteriorMean`: strict monotonicity of the posterior
  expectation `ξ ↦ ∑ k, x k * π k(ξ)` for `σ > 0` and non-degenerate positive priors.
- `Papers.arxiv_2504_17820.activeDisinfo_skew_mean`,
  `Papers.arxiv_2504_17820.activeDisinfo_skew_extreme`: directional skew of the posterior mean
  and extreme alternative shares under active noise bias `f > 0` or `f < 0`.

## Source correspondence

- `FN_Reversal.tex` Eq. (1): `singleChannel`.
- `FN_Reversal.tex` Eq. (2): `bayesUpdate`, `bayesUpdate_gaussianPDFReal_one`,
  `condExp_indicator_singleChannel_eq_bayesUpdate`.
- `FN_Reversal.tex` Eqs. (3)–(4) (unlabelled display equations, lines 128–137):
  `biasedChannel`, `biasedChannelRV`, `biasedChannel_eq_signal_shift`,
  `biasedChannelRV_eq_signal_shift`.
- `FN_Reversal.tex` Eq. (22): `hasDerivAt_wonhamPosterior_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_17820

/-! ### 1. Single-Shot Signal-Plus-Noise Channel and Disinformation Bias -/

section Channel

variable {Ω : Type*}

/-- Single-shot additive signal-plus-noise information variable `ξ(ω) = σ * X(ω) + ε(ω)`
with signal-to-noise ratio `σ` (`FN_Reversal.tex` Eq. (1)). -/
def singleChannel (σ : ℝ) (X ε : Ω → ℝ) (ω : Ω) : ℝ :=
  σ * X ω + ε ω

/-- Definitional unfolding of `singleChannel`. -/
theorem singleChannel_def (σ : ℝ) (X ε : Ω → ℝ) :
    singleChannel σ X ε = fun ω ↦ σ * X ω + ε ω := rfl

/-- Pointwise evaluation of `singleChannel`. -/
@[simp, grind =]
theorem singleChannel_apply (σ : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    singleChannel σ X ε ω = σ * X ω + ε ω := rfl

/-- Actively biased information variable `ξ_bias(ω) = σ * X(ω) + (ε(ω) + f)` where `f` is an
unknown deterministic bias added to the noise (`FN_Reversal.tex` Eq. (3)). -/
def biasedChannel (σ f : ℝ) (X ε : Ω → ℝ) (ω : Ω) : ℝ :=
  σ * X ω + (ε ω + f)

/-- Definitional unfolding of `biasedChannel`. -/
theorem biasedChannel_def (σ f : ℝ) (X ε : Ω → ℝ) :
    biasedChannel σ f X ε = fun ω ↦ σ * X ω + (ε ω + f) := rfl

/-- Pointwise evaluation of `biasedChannel`. -/
@[simp, grind =]
theorem biasedChannel_apply (σ f : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    biasedChannel σ f X ε ω = σ * X ω + (ε ω + f) := rfl

/-- Actively biased information variable `ξ_bias(ω) = σ * X(ω) + (ε(ω) + f(ω))` for a random
noise bias `f : Ω → ℝ` (`FN_Reversal.tex` Eq. (3)). -/
def biasedChannelRV (σ : ℝ) (X ε f : Ω → ℝ) (ω : Ω) : ℝ :=
  σ * X ω + (ε ω + f ω)

/-- Definitional unfolding of `biasedChannelRV`. -/
theorem biasedChannelRV_def (σ : ℝ) (X ε f : Ω → ℝ) :
    biasedChannelRV σ X ε f = fun ω ↦ σ * X ω + (ε ω + f ω) := rfl

/-- Pointwise evaluation of `biasedChannelRV`. -/
@[simp, grind =]
theorem biasedChannelRV_apply (σ : ℝ) (X ε f : Ω → ℝ) (ω : Ω) :
    biasedChannelRV σ X ε f ω = σ * X ω + (ε ω + f ω) := rfl

/-- Shifting the noise by `f` equals adding `f` to the unbiased channel `singleChannel σ X ε`. -/
theorem biasedChannel_eq_add (σ f : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    biasedChannel σ f X ε ω = singleChannel σ X ε ω + f := by
  simp only [biasedChannel_apply, singleChannel_apply]; ring

/-- Signal-shift equivalence (`FN_Reversal.tex` Eq. (4)): for `σ ≠ 0`, a noise bias `f` has the
exact algebraic effect of shifting the signal `X` to `X + f / σ`. -/
theorem biasedChannel_eq_signal_shift {σ : ℝ} (hσ : σ ≠ 0) (f : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    biasedChannel σ f X ε ω = singleChannel σ (fun ω' ↦ X ω' + f / σ) ε ω := by
  simp only [biasedChannel_apply, singleChannel_apply]
  field_simp [hσ]
  ring

/-- Random-bias signal-shift equivalence (`FN_Reversal.tex` Eq. (4)): for `σ ≠ 0`, a random
noise bias `f` shifts the signal `X` to `X + f / σ`. -/
theorem biasedChannelRV_eq_signal_shift {σ : ℝ} (hσ : σ ≠ 0) (X ε f : Ω → ℝ) (ω : Ω) :
    biasedChannelRV σ X ε f ω = singleChannel σ (fun ω' ↦ X ω' + f ω' / σ) ε ω := by
  simp only [biasedChannelRV_apply, singleChannel_apply]
  field_simp [hσ]
  ring

/-- Passive disinformation identity: when the true signal-to-noise ratio is `σ'` while the
receiver assumes `σ`, `singleChannel σ' X ε ω = singleChannel σ X ε ω + (σ' - σ) * X ω`. -/
theorem passiveDisinfo_shift (σ σ' : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    singleChannel σ' X ε ω = singleChannel σ X ε ω + (σ' - σ) * X ω := by
  simp only [singleChannel_apply]; ring

/-- When `0 < σ' < σ` (receiver assumes a higher SNR `σ` than the true `σ'`), the effective
observation horizon `(σ / σ') ^ 2` exceeds `1`, reflecting overconfidence. -/
theorem passiveDisinfo_overconfident_time_gt_one {σ σ' : ℝ} (hσ' : 0 < σ') (hlt : σ' < σ) :
    1 < (σ / σ') ^ 2 := by
  have hratio : 1 < σ / σ' := (one_lt_div hσ').mpr hlt
  nlinarith

/-- When `0 < σ < σ'` (receiver assumes a lower SNR `σ` than the true `σ'`), the effective
observation horizon `(σ / σ') ^ 2` is below `1`, reflecting under-confidence. -/
theorem passiveDisinfo_underconfident_time_lt_one {σ σ' : ℝ} (hσ : 0 < σ) (hlt : σ < σ') :
    (σ / σ') ^ 2 < 1 := by
  have hpos : 0 < σ / σ' := div_pos hσ (hσ.trans hlt)
  have hlt1 : σ / σ' < 1 := (div_lt_one (hσ.trans hlt)).mpr hlt
  nlinarith

end Channel

/-! ### 2. Bayesian Posterior Update and Gaussian Identification -/

section BayesUpdate

variable {ι : Type*} [Fintype ι]

/-- Bayesian posterior probability `π_k(ξ) = p_k * dens(ξ - σ * x_k) / ∑ j, p_j * dens(ξ - σ * x_j)`
upon observing `ξ` with prior weights `p`, candidate values `x`, signal-to-noise ratio `σ`, and
noise density `dens` (`FN_Reversal.tex` Eq. (2)). -/
def bayesUpdate (p x : ι → ℝ) (σ : ℝ) (dens : ℝ → ℝ) (ξ : ℝ) (k : ι) : ℝ :=
  (p k * dens (ξ - σ * x k)) / ∑ j, p j * dens (ξ - σ * x j)

/-- Definitional unfolding of `bayesUpdate`. -/
theorem bayesUpdate_def (p x : ι → ℝ) (σ : ℝ) (dens : ℝ → ℝ) (ξ : ℝ) (k : ι) :
    bayesUpdate p x σ dens ξ k =
      (p k * dens (ξ - σ * x k)) / ∑ j, p j * dens (ξ - σ * x j) := rfl

/-- Nonnegativity of `bayesUpdate` when prior weights and noise density are nonnegative. -/
theorem bayesUpdate_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ι → ℝ) (σ : ℝ)
    {dens : ℝ → ℝ} (hdens : ∀ y, 0 ≤ dens y) (ξ : ℝ) (k : ι) :
    0 ≤ bayesUpdate p x σ dens ξ k :=
  div_nonneg (mul_nonneg (hp k) (hdens _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hdens _))

/-- Normalization: `∑ k, bayesUpdate p x σ dens ξ k = 1` whenever the marginal likelihood
denominator is nonzero. -/
theorem sum_bayesUpdate_eq_one {p x : ι → ℝ} {σ : ℝ} {dens : ℝ → ℝ} {ξ : ℝ}
    (hden : (∑ j, p j * dens (ξ - σ * x j)) ≠ 0) :
    ∑ k, bayesUpdate p x σ dens ξ k = 1 := by
  simp only [bayesUpdate_def, ← Finset.sum_div]
  exact div_self hden

/-- For standard normal noise `dens = gaussianPDFReal 0 1`, the single-shot Bayesian update
`bayesUpdate p x σ (gaussianPDFReal 0 1) ξ k` coincides identically with
`ProbabilityTheory.wonhamPosterior p x σ 1 ξ k`. -/
theorem bayesUpdate_gaussianPDFReal_one (p x : ι → ℝ) (σ ξ : ℝ) (k : ι) :
    bayesUpdate p x σ (gaussianPDFReal 0 1) ξ k = wonhamPosterior p x σ 1 ξ k := by
  have h1 : (0 : ℝ≥0) < 1 := zero_lt_one
  have hpost := wonhamPosterior_eq_of_gaussianPDFReal p x σ h1 ξ k
  simp only [NNReal.coe_one, mul_one] at hpost
  rw [hpost, bayesUpdate_def]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]

/-- For general positive noise variance `v : ℝ≥0` (`0 < v`), rescaling by `√v` identifies
`bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k` with
`wonhamPosterior p x (σ / Real.sqrt (v : ℝ)) 1 (ξ / Real.sqrt (v : ℝ)) k`. -/
theorem bayesUpdate_gaussianPDFReal (p x : ι → ℝ) (σ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    (ξ : ℝ) (k : ι) :
    bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k =
      wonhamPosterior p x (σ / Real.sqrt (v : ℝ)) 1 (ξ / Real.sqrt (v : ℝ)) k := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  have hsq_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  rw [← bayesUpdate_gaussianPDFReal_one, bayesUpdate_def, bayesUpdate_def]
  have hratio (y : ℝ) :
      gaussianPDFReal 0 v (ξ - σ * y) =
        (Real.sqrt (v : ℝ))⁻¹ *
          gaussianPDFReal 0 1 (ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * y) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
    rw [hsqrt, mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹, mul_assoc]
    congr 2
    have harg : ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * y =
        (ξ - σ * y) / Real.sqrt (v : ℝ) := by ring
    rw [harg, div_pow, hsq]
    field_simp [hv_pos.ne']
  simp_rw [hratio]
  have hnum : p k * ((Real.sqrt (v : ℝ))⁻¹ *
      gaussianPDFReal 0 1 (ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * x k)) =
      (Real.sqrt (v : ℝ))⁻¹ * (p k *
        gaussianPDFReal 0 1 (ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * x k)) := by ring
  have hden : (∑ j, p j * ((Real.sqrt (v : ℝ))⁻¹ *
      gaussianPDFReal 0 1 (ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * x j))) =
      (Real.sqrt (v : ℝ))⁻¹ * ∑ j, p j *
        gaussianPDFReal 0 1 (ξ / Real.sqrt (v : ℝ) - σ / Real.sqrt (v : ℝ) * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hsq_ne)]

/-- Passive disinformation posterior identity: when the true channel has SNR `σ'` and the
receiver uses `σ`, the realized posterior `wonhamPosterior p x σ 1 (σ' * X ω + ε ω) k` equals
the true-SNR posterior at a rescaled time `(σ / σ') ^ 2` and observation `(σ / σ') * ξ'`. -/
theorem wonhamPosterior_passive_snr_rescaling (p x : ι → ℝ) {σ σ' : ℝ} (hσ' : σ' ≠ 0)
    (ξ' : ℝ) (k : ι) :
    wonhamPosterior p x σ 1 ξ' k =
      wonhamPosterior p x σ' ((σ / σ') ^ 2) ((σ / σ') * ξ') k := by
  simp only [wonhamPosterior_def, wonhamDenom_def, wonhamWeight_def]
  have hw (j : ι) :
      Real.exp (σ * x j * ξ' - 1 / 2 * σ ^ 2 * x j ^ 2 * 1) =
        Real.exp (σ' * x j * (σ / σ' * ξ') - 1 / 2 * σ' ^ 2 * x j ^ 2 * (σ / σ') ^ 2) := by
    congr 1
    field_simp [hσ']
  simp_rw [hw]

/-- Passive disinformation identity for `bayesUpdate` with Gaussian noise variance `v > 0`. -/
theorem bayesUpdate_passive_snr_rescaling (p x : ι → ℝ) {σ σ' : ℝ} (hσ' : σ' ≠ 0)
    {v : ℝ≥0} (hv : 0 < v) (ξ' : ℝ) (k : ι) :
    bayesUpdate p x σ (gaussianPDFReal 0 v) ξ' k =
      wonhamPosterior p x (σ' / Real.sqrt (v : ℝ)) ((σ / σ') ^ 2)
        ((σ / σ') * (ξ' / Real.sqrt (v : ℝ))) k := by
  rw [bayesUpdate_gaussianPDFReal p x σ hv ξ' k,
    wonhamPosterior_passive_snr_rescaling p x (div_ne_zero hσ'
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)).ne')]
  have hsq_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)).ne'
  have hdiv : (σ / Real.sqrt (v : ℝ)) / (σ' / Real.sqrt (v : ℝ)) = σ / σ' := by
    field_simp [hsq_ne, hσ']
  rw [hdiv]

/-- **Probabilistic Bayes formula (`FN_Reversal.tex` Eq. (2))**: for discrete signal `S` with
prior `P.real (S ⁻¹' {j}) = p j`, independent Gaussian noise `ε ~ N(0, v)` (`0 < v`), and
observation `ξ = singleChannel σ (x ∘ S) ε`, conditioning `1_{S = k}` on `σ(ξ)` equals
`bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ ω) k` almost everywhere. -/
theorem condExp_indicator_singleChannel_eq_bayesUpdate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {ε : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hε_meas : Measurable ε)
    (hε : HasLaw ε (gaussianReal 0 v) P)
    (hIndep : IndepFun S ε P) (σ : ℝ) (x : ι → ℝ) (k : ι) :
    let ξ := singleChannel σ (x ∘ S) ε
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      fun ω ↦ bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ ω) k := by
  classical
  intro ξ
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsq_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  let s : ℝ := Real.sqrt (v : ℝ)
  let B : ℝ≥0 → Ω → ℝ := fun _ ω ↦ s⁻¹ * ε ω
  have hB_law : HasLaw (B 1) (gaussianReal 0 (1 : ℝ≥0)) P := by
    have hmul := gaussianReal_const_mul hε s⁻¹
    have hvar : NNReal.mk ((s⁻¹) ^ 2) (sq_nonneg s⁻¹) * v = (1 : ℝ≥0) := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, s, inv_pow,
        Real.sq_sqrt hv_pos.le]
      field_simp [hv_pos.ne']
    simpa only [B, mul_zero, hvar] using hmul
  have hIndep_B : IndepFun S (B 1) P :=
    hIndep.comp measurable_id (measurable_const.mul measurable_id)
  have hxS_meas : Measurable (x ∘ S) := by
    have hm : Measurable x := by
      intro A _
      have hpre : x ⁻¹' A = ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ x j ∈ A), ({j} : Set ι) := by
        ext j; simp
      rw [hpre]
      exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
    exact hm.comp hS
  let ξ' := driftSignalProcess (σ / s) (x ∘ S) B 1
  have hξ'_meas : Measurable ξ' :=
    ((measurable_const.mul hxS_meas).mul_const ((1 : ℝ≥0) : ℝ)).add
      (measurable_const.mul hε_meas)
  have hξ_eq : ∀ ω, ξ' ω = ξ ω / s := fun ω ↦ by
    simp only [ξ', ξ, driftSignalProcess_apply, singleChannel_apply, Function.comp_apply,
      NNReal.coe_one, mul_one, B]
    ring
  have hm_eq : MeasurableSpace.comap ξ inferInstance = MeasurableSpace.comap ξ' inferInstance := by
    have h1 : ξ' = (fun y : ℝ ↦ y / s) ∘ ξ := funext hξ_eq
    have h2 : ξ = (fun y : ℝ ↦ s * y) ∘ ξ' := funext fun ω ↦ by
      change ξ ω = s * ξ' ω
      rw [hξ_eq ω, mul_div_cancel₀ _ hsq_pos.ne']
    refine le_antisymm ?_ ?_
    · rw [h2, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_const_mul s).comap_le
    · rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.div_const s).comap_le
  have hwon := condExp_indicator_eq_wonhamPosterior hS hp (T := (1 : ℝ≥0)) zero_lt_one
    hB_law hIndep_B (σ / s) x hξ'_meas k
  rw [hm_eq]
  filter_upwards [hwon] with ω hω
  rw [hω, bayesUpdate_gaussianPDFReal p x σ hv (ξ ω) k]
  change wonhamPosterior p x (σ / s) 1 (ξ' ω) k = wonhamPosterior p x (σ / s) 1 (ξ ω / s) k
  rw [hξ_eq ω]

end BayesUpdate

/-! ### 3. Posterior Expectation, Variance, Derivative (Eq. 22), and Active Skew -/

section PosteriorMoments

variable {ι : Type*} [Fintype ι]

/-- Conditional expectation `𝔼[X | ξ] = ∑ k, x_k * π_k(ξ)` under the Wonham posterior. -/
def posteriorMean (p x : ι → ℝ) (σ t ξ : ℝ) : ℝ :=
  ∑ k, x k * wonhamPosterior p x σ t ξ k

/-- Definitional unfolding of `posteriorMean`. -/
theorem posteriorMean_def (p x : ι → ℝ) (σ t ξ : ℝ) :
    posteriorMean p x σ t ξ = ∑ k, x k * wonhamPosterior p x σ t ξ k := rfl

/-- Conditional variance `Var(X | ξ) = ∑ k, (x_k - 𝔼[X | ξ])^2 * π_k(ξ)` under the Wonham
posterior. -/
def posteriorVar (p x : ι → ℝ) (σ t ξ : ℝ) : ℝ :=
  ∑ k, (x k - posteriorMean p x σ t ξ) ^ 2 * wonhamPosterior p x σ t ξ k

/-- Definitional unfolding of `posteriorVar`. -/
theorem posteriorVar_def (p x : ι → ℝ) (σ t ξ : ℝ) :
    posteriorVar p x σ t ξ =
      ∑ k, (x k - posteriorMean p x σ t ξ) ^ 2 * wonhamPosterior p x σ t ξ k := rfl

/-- Nonnegativity of `posteriorVar` when prior weights are nonnegative. -/
theorem posteriorVar_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ι → ℝ) (σ t ξ : ℝ) :
    0 ≤ posteriorVar p x σ t ξ :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (wonhamPosterior_nonneg hp x σ t ξ k)

/-- Strict positivity of `posteriorVar` when all prior weights are strictly positive and at
least two states have distinct signal values `x i ≠ x j`. -/
theorem posteriorVar_pos {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {i j : ι} (hij : x i ≠ x j) (σ t ξ : ℝ) :
    0 < posteriorVar p x σ t ξ := by
  have hne : x i - posteriorMean p x σ t ξ ≠ 0 ∨ x j - posteriorMean p x σ t ξ ≠ 0 := by
    by_contra h
    push Not at h
    exact hij (by linarith [h.1, h.2])
  have hnonneg (k : ι) :
      0 ≤ (x k - posteriorMean p x σ t ξ) ^ 2 * wonhamPosterior p x σ t ξ k :=
    mul_nonneg (sq_nonneg _) (wonhamPosterior_nonneg (fun l ↦ (hp l).le) x σ t ξ k)
  rcases hne with hi | hj
  · exact Finset.sum_pos' (fun k _ ↦ hnonneg k) ⟨i, Finset.mem_univ i,
      mul_pos (sq_pos_of_ne_zero hi) (wonhamPosterior_pos (fun l ↦ (hp l).le) (hp i) x σ t ξ)⟩
  · exact Finset.sum_pos' (fun k _ ↦ hnonneg k) ⟨j, Finset.mem_univ j,
      mul_pos (sq_pos_of_ne_zero hj) (wonhamPosterior_pos (fun l ↦ (hp l).le) (hp j) x σ t ξ)⟩

/-- Exact Wonham posterior derivative formula (`FN_Reversal.tex` Eq. (22)):
`d/dξ π_k(ξ) = σ * π_k(ξ) * (x_k - ∑ j, x_j * π_j(ξ))`. -/
theorem hasDerivAt_wonhamPosterior_eq {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (x : ι → ℝ) (σ t : ℝ) (k : ι) (ξ : ℝ) :
    HasDerivAt (fun u ↦ wonhamPosterior p x σ t u k)
      (σ * wonhamPosterior p x σ t ξ k * (x k - posteriorMean p x σ t ξ)) ξ := by
  have hraw := hasDerivAt_wonhamPosterior hp hp_pos x σ t k ξ
  have hden_pos : 0 < wonhamDenom p x σ t ξ := wonhamDenom_pos hp hp_pos x σ t ξ
  have hden_ne : wonhamDenom p x σ t ξ ≠ 0 := hden_pos.ne'
  have hsum1 : ∑ j, wonhamPosterior p x σ t ξ j = 1 := sum_wonhamPosterior_eq_one hden_ne
  have halg :
      (σ * p k * wonhamWeight σ (x k) t ξ *
        ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ) / (wonhamDenom p x σ t ξ) ^ 2 =
      σ * wonhamPosterior p x σ t ξ k * (x k - posteriorMean p x σ t ξ) := by
    have hsplit :
        (∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ) / wonhamDenom p x σ t ξ =
        x k - posteriorMean p x σ t ξ := by
      rw [Finset.sum_div, posteriorMean_def]
      have hterm (j : ι) :
          ((x k - x j) * p j * wonhamWeight σ (x j) t ξ) / wonhamDenom p x σ t ξ =
          x k * wonhamPosterior p x σ t ξ j - x j * wonhamPosterior p x σ t ξ j := by
        rw [wonhamPosterior_def]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    calc
      (σ * p k * wonhamWeight σ (x k) t ξ *
          ∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ) / (wonhamDenom p x σ t ξ) ^ 2
        = σ * ((p k * wonhamWeight σ (x k) t ξ) / wonhamDenom p x σ t ξ) *
            ((∑ j, (x k - x j) * p j * wonhamWeight σ (x j) t ξ) / wonhamDenom p x σ t ξ) := by
          ring
      _ = σ * wonhamPosterior p x σ t ξ k * (x k - posteriorMean p x σ t ξ) := by
          rw [wonhamPosterior_def, hsplit]
  rwa [halg] at hraw

/-- Derivative of the posterior expectation (`FN_Reversal.tex` line 600):
`d/dξ (∑ k, x_k * π_k(ξ)) = σ * Var(X | ξ)`. -/
theorem hasDerivAt_posteriorMean {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (x : ι → ℝ) (σ t ξ : ℝ) :
    HasDerivAt (posteriorMean p x σ t) (σ * posteriorVar p x σ t ξ) ξ := by
  have hden_ne : wonhamDenom p x σ t ξ ≠ 0 := (wonhamDenom_pos hp hp_pos x σ t ξ).ne'
  have hsum1 : ∑ k, wonhamPosterior p x σ t ξ k = 1 := sum_wonhamPosterior_eq_one hden_ne
  have hterm (k : ι) :
      HasDerivAt (fun u ↦ x k * wonhamPosterior p x σ t u k)
        (x k * (σ * wonhamPosterior p x σ t ξ k * (x k - posteriorMean p x σ t ξ))) ξ :=
    (hasDerivAt_wonhamPosterior_eq hp hp_pos x σ t k ξ).const_mul (x k)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hfun : (fun u ↦ ∑ k, x k * wonhamPosterior p x σ t u k) = posteriorMean p x σ t := rfl
  rw [hfun] at hsum
  have hid :
      ∑ k, x k * (σ * wonhamPosterior p x σ t ξ k * (x k - posteriorMean p x σ t ξ)) =
      σ * posteriorVar p x σ t ξ := by
    let m := posteriorMean p x σ t ξ
    have hzero : ∑ k, m * (σ * wonhamPosterior p x σ t ξ k * (x k - m)) = 0 := by
      have hfactor :
          (∑ k, m * (σ * wonhamPosterior p x σ t ξ k * (x k - m))) =
          m * σ * (∑ k, x k * wonhamPosterior p x σ t ξ k -
            m * ∑ k, wonhamPosterior p x σ t ξ k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfactor, hsum1, mul_one]
      change m * σ * (m - m) = 0
      ring
    calc
      ∑ k, x k * (σ * wonhamPosterior p x σ t ξ k * (x k - m))
        = (∑ k, x k * (σ * wonhamPosterior p x σ t ξ k * (x k - m))) -
            ∑ k, m * (σ * wonhamPosterior p x σ t ξ k * (x k - m)) := by rw [hzero, sub_zero]
      _ = ∑ k, σ * ((x k - m) ^ 2 * wonhamPosterior p x σ t ξ k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = σ * posteriorVar p x σ t ξ := by
          rw [← Finset.mul_sum, posteriorVar_def]
  rwa [hid] at hsum

/-- Strict monotonicity of the posterior expectation `ξ ↦ ∑ k, x_k * π_k(ξ)` whenever `σ > 0`,
all prior weights are strictly positive, and at least two signal values are distinct
(`FN_Reversal.tex` lines 600–601). -/
theorem strictMono_posteriorMean {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {i j : ι} (hij : x i ≠ x j) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictMono (posteriorMean p x σ t) := by
  refine strictMono_of_deriv_pos fun ξ ↦ ?_
  rw [(hasDerivAt_posteriorMean (fun l ↦ (hp l).le) ⟨i, hp i⟩ x σ t ξ).deriv]
  exact mul_pos hσ (posteriorVar_pos hp hij σ t ξ)

/-- Directional skew of the posterior mean under active disinformation (`FN_Reversal.tex`
lines 138–143): when `σ > 0`, `p_j > 0`, and at least two signal values differ, a positive bias
`f > 0` strictly increases `posteriorMean p x σ t (ξ + f)`, while `f < 0` strictly decreases it. -/
theorem activeDisinfo_skew_mean {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {i j : ι} (hij : x i ≠ x j) {σ : ℝ} (hσ : 0 < σ) (t ξ f : ℝ) :
    (0 < f → posteriorMean p x σ t ξ < posteriorMean p x σ t (ξ + f)) ∧
      (f < 0 → posteriorMean p x σ t (ξ + f) < posteriorMean p x σ t ξ) := by
  have hmono := strictMono_posteriorMean hp hij hσ t
  exact ⟨fun hf ↦ hmono (by linarith), fun hf ↦ hmono (by linarith)⟩

/-- Directional skew of the extreme alternatives under active disinformation (`FN_Reversal.tex`
lines 138–143, Fig. 1): for `k_min` minimizing `x` and `k_max` maximizing `x` with
`x k_min < x k_max`, a positive bias `f > 0` strictly increases `π_{k_max}(ξ + f)` and strictly
decreases `π_{k_min}(ξ + f)`, while `f < 0` has the opposite effect. -/
theorem activeDisinfo_skew_extreme {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k_max : ι} (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max)
    (hstrict : x k_min < x k_max) {σ : ℝ} (hσ : 0 < σ) (t ξ f : ℝ) :
    (0 < f →
        wonhamPosterior p x σ t (ξ + f) k_min < wonhamPosterior p x σ t ξ k_min ∧
        wonhamPosterior p x σ t ξ k_max < wonhamPosterior p x σ t (ξ + f) k_max) ∧
      (f < 0 →
        wonhamPosterior p x σ t ξ k_min < wonhamPosterior p x σ t (ξ + f) k_min ∧
        wonhamPosterior p x σ t (ξ + f) k_max < wonhamPosterior p x σ t ξ k_max) := by
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hσ t
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hσ t
  exact ⟨fun hf ↦ ⟨hanti (by linarith), hmono (by linarith)⟩,
    fun hf ↦ ⟨hanti (by linarith), hmono (by linarith)⟩⟩

/-- General-variance Gaussian `bayesUpdate` directional skew of the posterior mean under active
disinformation `f`. -/
theorem activeDisinfo_skew_mean_gaussian {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {i j : ι} (hij : x i ≠ x j) {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v) (ξ f : ℝ) :
    (0 < f →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k <
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k) ∧
      (f < 0 →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k <
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k) := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, ← posteriorMean_def, add_div]
  have hskew := activeDisinfo_skew_mean hp hij (div_pos hσ hs_pos) 1 (ξ / Real.sqrt (v : ℝ))
    (f / Real.sqrt (v : ℝ))
  exact ⟨fun hf ↦ hskew.1 (div_pos hf hs_pos), fun hf ↦ hskew.2 (div_neg_of_neg_of_pos hf hs_pos)⟩

/-- General-variance Gaussian `bayesUpdate` directional skew of the extreme alternatives under
active disinformation `f` (`FN_Reversal.tex` Eq. (2) & Fig. 1). -/
theorem activeDisinfo_skew_extreme_gaussian {p : ι → ℝ} (hp : ∀ j, 0 < p j) {x : ι → ℝ}
    {k_min k_max : ι} (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max)
    (hstrict : x k_min < x k_max) {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v) (ξ f : ℝ) :
    (0 < f →
        bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min ∧
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max <
          bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k_max) ∧
      (f < 0 →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k_min ∧
        bayesUpdate p x σ (gaussianPDFReal 0 v) (ξ + f) k_max <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max) := by
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, add_div]
  have hskew := activeDisinfo_skew_extreme hp hmin hmax hstrict (div_pos hσ hs_pos) 1
    (ξ / Real.sqrt (v : ℝ)) (f / Real.sqrt (v : ℝ))
  exact ⟨fun hf ↦ hskew.1 (div_pos hf hs_pos), fun hf ↦ hskew.2 (div_neg_of_neg_of_pos hf hs_pos)⟩

end PosteriorMoments

end Papers.arxiv_2504_17820
