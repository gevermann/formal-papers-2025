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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Papers.arxiv_2504_17820.TwoSourceFusion
public import TauCeti.Probability.Distributions.Categorical.Basic

import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multi-Source Information Fusion, Bayesian Sufficiency, and Disinformation Reversal

Formalizes the multi-source (`n`-source) generalization at the end of Section *"Information flow
in continuous time"* (`FN_Reversal.tex` lines 521–542, Eqs. (19)–(20), and lines 310–314) of
Dorje C. Brody and Tomooki Yuasa, *How fake news can turn against its spreader*
(`arXiv:2504.17820v1`), together with its exact `n = 2` reduction and an explicit `3 × 3`
equicorrelation witness exhibiting multi-source disinformation reversal.

## Main declarations

- `Papers.arxiv_2504_17820.multiCombinedSNRSq`, `Papers.arxiv_2504_17820.multiCombinedSNR`,
  `Papers.arxiv_2504_17820.multiSourceCoeff`, `Papers.arxiv_2504_17820.multiCombinedChannel`,
  `Papers.arxiv_2504_17820.multiCombinedNoise`, `Papers.arxiv_2504_17820.multiNoiseResidual`:
  precision-weighted multi-source effective SNR `σ^2 = ∑_{i,j} σ_i R⁻¹_{ij} σ_j`, combined
  channel `ξ = σ⁻¹ ∑_{i,j} σ_i R⁻¹_{ij} ξ_j`, combined noise `ε`, and orthogonal noise residuals
  `δ_j = ε_j - (σ_j / σ) ε`.
- `Papers.arxiv_2504_17820.multiCombinedSNRSq_pos`,
  `Papers.arxiv_2504_17820.multiCombinedChannel_eq_singleChannel`,
  `Papers.arxiv_2504_17820.multiCombinedNoise_hasLaw_and_indepFun_residual`,
  `Papers.arxiv_2504_17820.condExp_pi_eq_condExp_multiCombined`,
  `Papers.arxiv_2504_17820.condExp_indicator_multiSource_eq_bayesUpdate`: strict positivity of
  `σ^2` for positive-definite `R`, single-channel reduction, `N(0, v)` combined noise law,
  independence of `(X, ε)` from `(δ_j)_j`, and Bayesian sufficiency of `ξ` for `(ξ_j)_j`.
- `Papers.arxiv_2504_17820.multiCombinedSNRSq_finTwo`,
  `Papers.arxiv_2504_17820.multiCombinedSNR_finTwo`,
  `Papers.arxiv_2504_17820.multiSourceCoeff_finTwo_zero`,
  `Papers.arxiv_2504_17820.multiSourceCoeff_finTwo_one`,
  `Papers.arxiv_2504_17820.multiCombinedChannel_finTwo`: exact specialization on `Fin 2` with
  `ProbabilityTheory.corrMatrix ρ` to the two-source formulas.
- `Papers.arxiv_2504_17820.multiCombinedChannel_biased`,
  `Papers.arxiv_2504_17820.multiSourceCoeff_neg_iff`,
  `Papers.arxiv_2504_17820.multiSource_reversal_combined_obs`,
  `Papers.arxiv_2504_17820.multiSource_reversal_posteriorMean`,
  `Papers.arxiv_2504_17820.multiSource_reversal_posteriorMean_gaussian`,
  `Papers.arxiv_2504_17820.multiSource_reversal_extreme`,
  `Papers.arxiv_2504_17820.multiSource_reversal_extreme_gaussian`: multi-source disinformation
  shift and contrary posterior reversal when `∑_i σ_i R⁻¹_{i j₀} < 0`.
- `Papers.arxiv_2504_17820.equiCorr3`, `Papers.arxiv_2504_17820.posDef_equiCorr3`,
  `Papers.arxiv_2504_17820.inv_equiCorr3`,
  `Papers.arxiv_2504_17820.multiSource_nonvacuity_witness`,
  `Papers.arxiv_2504_17820.exists_concrete_multiSource_reversal_witness`: explicit `3 × 3`
  symmetric positive-definite equicorrelation matrix (`ρ = 1/2`) and intended-domain non-vacuity
  witness on `(Fin 3) × EuclideanSpace ℝ (Fin 3)` with `σVec = ![3, 3, 1]`.

## Source correspondence

- `FN_Reversal.tex` Eqs. (19)–(20) (unlabelled display equations, lines 528–534) & lines 310–314:
  `multiCombinedSNRSq`, `multiCombinedSNR`, `multiSourceCoeff`, `multiCombinedChannel`,
  `multiCombinedNoise`, `multiNoiseResidual`, `multiCombinedSNRSq_pos`,
  `multiCombinedChannel_eq_singleChannel`, `multiCombinedNoise_hasLaw_and_indepFun_residual`,
  `condExp_pi_eq_condExp_multiCombined`, `condExp_indicator_multiSource_eq_bayesUpdate`.
- `FN_Reversal.tex` lines 538–541: `multiCombinedChannel_biased`, `multiSourceCoeff_neg_iff`,
  `multiSource_reversal_combined_obs`, `multiSource_reversal_posteriorMean`,
  `multiSource_reversal_extreme`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_17820

/-! ### 1. Multi-Source Precision-Weighted Combination and Bayesian Sufficiency -/

section MultiSourceCombination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared multi-source effective signal-to-noise ratio
`σ^2 = ∑_i ∑_j σ_i * R⁻¹_{ij} * σ_j` (`FN_Reversal.tex` Eq. (20), line 533). -/
def multiCombinedSNRSq (σVec : ι → ℝ) (R : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, σVec i * R⁻¹ i j * σVec j

/-- Definitional unfolding of `multiCombinedSNRSq`. -/
theorem multiCombinedSNRSq_def (σVec : ι → ℝ) (R : Matrix ι ι ℝ) :
    multiCombinedSNRSq σVec R = ∑ i, ∑ j, σVec i * R⁻¹ i j * σVec j := rfl

/-- Quadratic-form expression `multiCombinedSNRSq σVec R = σVec ⬝ᵥ R⁻¹.mulVec σVec`. -/
theorem multiCombinedSNRSq_eq_dotProduct (σVec : ι → ℝ) (R : Matrix ι ι ℝ) :
    multiCombinedSNRSq σVec R = σVec ⬝ᵥ R⁻¹.mulVec σVec := by
  simp only [multiCombinedSNRSq_def, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- Multi-source effective signal-to-noise ratio `σ = √(∑_{i,j} σ_i * R⁻¹_{ij} * σ_j)`
(`FN_Reversal.tex` Eq. (20)). -/
def multiCombinedSNR (σVec : ι → ℝ) (R : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (multiCombinedSNRSq σVec R)

/-- Definitional unfolding of `multiCombinedSNR`. -/
theorem multiCombinedSNR_def (σVec : ι → ℝ) (R : Matrix ι ι ℝ) :
    multiCombinedSNR σVec R = Real.sqrt (multiCombinedSNRSq σVec R) := rfl

/-- Precision-weighted combination coefficient `(∑_i σ_i * R⁻¹_{ij}) / σ` for source `j`
(`FN_Reversal.tex` Eq. (19), line 529). -/
def multiSourceCoeff (σVec : ι → ℝ) (R : Matrix ι ι ℝ) (j : ι) : ℝ :=
  (∑ i, σVec i * R⁻¹ i j) / multiCombinedSNR σVec R

/-- Definitional unfolding of `multiSourceCoeff`. -/
theorem multiSourceCoeff_def (σVec : ι → ℝ) (R : Matrix ι ι ℝ) (j : ι) :
    multiSourceCoeff σVec R j = (∑ i, σVec i * R⁻¹ i j) / multiCombinedSNR σVec R := rfl

/-- Multi-source combined information channel `ξ(ω) = ∑_j multiSourceCoeff σVec R j * ξ_j(ω)`
(`FN_Reversal.tex` Eq. (19), line 529). -/
def multiCombinedChannel {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (ξVec : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, multiSourceCoeff σVec R j * ξVec j ω

/-- Definitional unfolding of `multiCombinedChannel`. -/
theorem multiCombinedChannel_def {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (ξVec : ι → Ω → ℝ) :
    multiCombinedChannel σVec R ξVec = fun ω ↦ ∑ j, multiSourceCoeff σVec R j * ξVec j ω := rfl

/-- Pointwise evaluation of `multiCombinedChannel`. -/
@[simp, grind =]
theorem multiCombinedChannel_apply {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (ξVec : ι → Ω → ℝ) (ω : Ω) :
    multiCombinedChannel σVec R ξVec ω = ∑ j, multiSourceCoeff σVec R j * ξVec j ω := rfl

/-- Multi-source combined noise `ε(ω) = ∑_j multiSourceCoeff σVec R j * ε_j(ω)`. -/
def multiCombinedNoise {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, multiSourceCoeff σVec R j * εVec j ω

/-- Definitional unfolding of `multiCombinedNoise`. -/
theorem multiCombinedNoise_def {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) :
    multiCombinedNoise σVec R εVec = fun ω ↦ ∑ j, multiSourceCoeff σVec R j * εVec j ω := rfl

/-- Pointwise evaluation of `multiCombinedNoise`. -/
@[simp, grind =]
theorem multiCombinedNoise_apply {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) (ω : Ω) :
    multiCombinedNoise σVec R εVec ω = ∑ j, multiSourceCoeff σVec R j * εVec j ω := rfl

/-- Orthogonal noise residual `δ_j(ω) = ε_j(ω) - (σ_j / σ) * ε(ω)` for source `j`. -/
def multiNoiseResidual {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) (j : ι) (ω : Ω) : ℝ :=
  εVec j ω - (σVec j / multiCombinedSNR σVec R) * multiCombinedNoise σVec R εVec ω

/-- Definitional unfolding of `multiNoiseResidual`. -/
theorem multiNoiseResidual_def {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) (j : ι) :
    multiNoiseResidual σVec R εVec j =
      fun ω ↦ εVec j ω - (σVec j / multiCombinedSNR σVec R) * multiCombinedNoise σVec R εVec ω :=
  rfl

/-- Pointwise evaluation of `multiNoiseResidual`. -/
@[simp, grind =]
theorem multiNoiseResidual_apply {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (εVec : ι → Ω → ℝ) (j : ι) (ω : Ω) :
    multiNoiseResidual σVec R εVec j ω =
      εVec j ω - (σVec j / multiCombinedSNR σVec R) * multiCombinedNoise σVec R εVec ω := rfl

/-- Strict positivity of `multiCombinedSNRSq σVec R` when `R` is positive definite and `σVec` is
not identically zero (`FN_Reversal.tex` Eq. (20)). -/
theorem multiCombinedSNRSq_pos {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) :
    0 < multiCombinedSNRSq σVec R := by
  have hx : σVec ≠ 0 := Function.ne_iff.mpr hσ
  have hpos := hR.inv.dotProduct_mulVec_pos hx
  rw [star_trivial, ← multiCombinedSNRSq_eq_dotProduct] at hpos
  exact hpos

/-- Strict positivity of `multiCombinedSNR σVec R` when `R.PosDef` and `∃ i, σVec i ≠ 0`. -/
theorem multiCombinedSNR_pos {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) :
    0 < multiCombinedSNR σVec R :=
  Real.sqrt_pos.mpr (multiCombinedSNRSq_pos hR hσ)

/-- Square identity `multiCombinedSNR σVec R ^ 2 = multiCombinedSNRSq σVec R` when `R.PosDef`. -/
theorem multiCombinedSNR_sq {σVec : ι → ℝ} {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    multiCombinedSNR σVec R ^ 2 = multiCombinedSNRSq σVec R := by
  by_cases hσ : ∃ i, σVec i ≠ 0
  · exact Real.sq_sqrt (multiCombinedSNRSq_pos hR hσ).le
  · push Not at hσ
    simp [multiCombinedSNR_def, multiCombinedSNRSq_def, hσ]

/-- Precision-weight normalization identity `∑ j, multiSourceCoeff σVec R j * σVec j = σ`. -/
theorem sum_multiSourceCoeff_mul_snr {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) :
    ∑ j, multiSourceCoeff σVec R j * σVec j = multiCombinedSNR σVec R := by
  have hs : multiCombinedSNR σVec R ≠ 0 := (multiCombinedSNR_pos hR hσ).ne'
  simp only [multiSourceCoeff_def, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  change multiCombinedSNRSq σVec R / multiCombinedSNR σVec R = multiCombinedSNR σVec R
  rw [← multiCombinedSNR_sq hR, sq, mul_div_cancel_right₀ _ hs]

/-- **Multi-source single-channel equivalence (`FN_Reversal.tex` Eq. (19) = Eq. (1),
lines 310–314 & 526–534)**: combining `n` channels `ξ_j = σ_j * X + ε_j` yields
`singleChannel (multiCombinedSNR σVec R) X (multiCombinedNoise σVec R εVec)`. -/
theorem multiCombinedChannel_eq_singleChannel {Ω : Type*} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (ω : Ω) :
    multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω =
      singleChannel (multiCombinedSNR σVec R) X (multiCombinedNoise σVec R εVec) ω := by
  simp only [multiCombinedChannel_apply, singleChannel_apply, multiCombinedNoise_apply,
    mul_add, Finset.sum_add_distrib]
  have h1 : (∑ j, multiSourceCoeff σVec R j * (σVec j * X ω)) =
      (∑ j, multiSourceCoeff σVec R j * σVec j) * X ω := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_multiSourceCoeff_mul_snr hR hσ]

/-- Channel-residual identity: `multiNoiseResidual` computed on `ξVec` coincides with
`multiNoiseResidual` computed on the noise vector `εVec`. -/
theorem multiNoiseResidual_eq_noise {Ω : Type*} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (j : ι) (ω : Ω) :
    multiNoiseResidual σVec R (fun k ↦ singleChannel (σVec k) X (εVec k)) j ω =
      multiNoiseResidual σVec R εVec j ω := by
  have hs : multiCombinedSNR σVec R ≠ 0 := (multiCombinedSNR_pos hR hσ).ne'
  rw [multiNoiseResidual_apply, multiNoiseResidual_apply]
  change singleChannel (σVec j) X (εVec j) ω - (σVec j / multiCombinedSNR σVec R) *
      multiCombinedChannel σVec R (fun k ↦ singleChannel (σVec k) X (εVec k)) ω = _
  rw [multiCombinedChannel_eq_singleChannel hR hσ]
  simp only [singleChannel_apply]
  have hterm : (σVec j / multiCombinedSNR σVec R) *
      (multiCombinedSNR σVec R * X ω + multiCombinedNoise σVec R εVec ω) =
      σVec j * X ω + (σVec j / multiCombinedSNR σVec R) * multiCombinedNoise σVec R εVec ω := by
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hs]
  rw [hterm]
  ring

private def multiNoiseCLM (σVec : ι → ℝ) (R : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j, multiSourceCoeff σVec R j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j

private lemma multiNoiseCLM_apply (σVec : ι → ℝ) (R : Matrix ι ι ℝ) (v : ι → ℝ) :
    multiNoiseCLM σVec R v = ∑ j, multiSourceCoeff σVec R j * v j := by
  simp [multiNoiseCLM, smul_eq_mul]

private def multiNoiseAndResidualCLM (σVec : ι → ℝ) (R : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] ((Unit → ℝ) × (ι → ℝ)) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun _ : Unit ↦ multiNoiseCLM σVec R)
    (ContinuousLinearMap.pi fun j : ι ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j -
        (σVec j / multiCombinedSNR σVec R) • multiNoiseCLM σVec R)

private lemma comap_le_sup_of_comp {Ω α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (f : Ω → γ) (g : Ω → α) (h : Ω → β) (φ : α × β → γ)
    (hφ : Measurable φ) (hcomp : f = φ ∘ fun ω ↦ (g ω, h ω)) :
    MeasurableSpace.comap f inferInstance ≤
      MeasurableSpace.comap g inferInstance ⊔ MeasurableSpace.comap h inferInstance := by
  rw [hcomp, ← MeasurableSpace.comap_comp]
  refine (MeasurableSpace.comap_mono hφ.comap_le).trans ?_
  rw [show (Prod.instMeasurableSpace : MeasurableSpace (α × β)) =
    MeasurableSpace.prod inferInstance inferInstance from rfl,
    MeasurableSpace.comap_prodMk]

/-- **Multi-source combined noise law and orthogonal residual independence**:
when `(εVec ·)` is jointly Gaussian with zero means and covariance `cov[ε_i, ε_j; P] = R_{ij} * v`,
`multiCombinedNoise σVec R εVec` has law `N(0, v)`, has zero covariance with every residual
`multiNoiseResidual σVec R εVec j`, and is independent of the residual vector `(δ_j)_j`. -/
theorem multiCombinedNoise_hasLaw_and_indepFun_residual
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {εVec : ι → Ω → ℝ} {v : ℝ≥0} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0)
    (hε : HasGaussianLaw (fun ω j ↦ εVec j ω) P)
    (hε_mean : ∀ j, P[εVec j] = 0)
    (hcov : ∀ i j, cov[εVec i, εVec j; P] = R i j * (v : ℝ)) :
    let ε := multiCombinedNoise σVec R εVec
    let δ := fun ω j ↦ multiNoiseResidual σVec R εVec j ω
    (∀ j, cov[ε, multiNoiseResidual σVec R εVec j; P] = 0) ∧
      HasLaw ε (gaussianReal 0 v) P ∧
      IndepFun ε δ P := by
  intro ε δ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let σ := multiCombinedSNR σVec R
  have hs : σ ≠ 0 := (multiCombinedSNR_pos hR hσ).ne'
  have hε_coord : ∀ j : ι, HasGaussianLaw (εVec j) P := fun j ↦
    hε.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
  have hε_memLp : ∀ j : ι, MemLp (εVec j) 2 P := fun j ↦ (hε_coord j).memLp_two
  have hε_int : ∀ j : ι, Integrable (εVec j) P := fun j ↦ (hε_coord j).integrable
  have hε_gauss : HasGaussianLaw ε P := by
    refine (hε.map (multiNoiseCLM σVec R)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Function.comp_apply, multiNoiseCLM_apply, ε, multiCombinedNoise_apply]
  have hε_memLp_comb : MemLp ε 2 P := hε_gauss.memLp_two
  have hcov_coord : ∀ j : ι, cov[ε, εVec j; P] = (σVec j / σ) * (v : ℝ) := by
    intro j
    have hsum := covariance_fun_sum_left
      (fun k ↦ (hε_memLp k).const_mul (multiSourceCoeff σVec R k)) (hε_memLp j)
    change cov[fun ω ↦ ∑ k, multiSourceCoeff σVec R k * εVec k ω, εVec j; P] = _
    rw [hsum]
    simp_rw [covariance_const_mul_left, hcov, multiSourceCoeff_def]
    have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit
    have hrearr :
        (∑ k, ((∑ i, σVec i * R⁻¹ i k) / σ) * (R k j * (v : ℝ))) =
          ((v : ℝ) / σ) * ∑ i, σVec i * ∑ k, R⁻¹ i k * R k j := by
      calc
        (∑ k, ((∑ i, σVec i * R⁻¹ i k) / σ) * (R k j * (v : ℝ)))
            = ∑ k, ∑ i, ((v : ℝ) / σ) * (σVec i * (R⁻¹ i k * R k j)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i, ∑ k, ((v : ℝ) / σ) * (σVec i * (R⁻¹ i k * R k j)) := Finset.sum_comm
        _ = ((v : ℝ) / σ) * ∑ i, σVec i * ∑ k, R⁻¹ i k * R k j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hrearr]
    have hrow : (∑ i, σVec i * ∑ k, R⁻¹ i k * R k j) = σVec j := by
      refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ absurd (mem_univ j) hj)).trans ?_
      · have h0 : (∑ k, R⁻¹ i k * R k j) = (R⁻¹ * R) i j := by simp [Matrix.mul_apply]
        rw [h0, hinv, Matrix.one_apply_ne hij, mul_zero]
      · have h1 : (∑ k, R⁻¹ j k * R k j) = (R⁻¹ * R) j j := by simp [Matrix.mul_apply]
        rw [h1, hinv, Matrix.one_apply_eq, mul_one]
    rw [hrow]
    ring
  have hmean_comb : P[ε] = 0 := by
    have hsum_int : ∀ s : Finset ι,
        Integrable (fun ω ↦ ∑ j ∈ s, multiSourceCoeff σVec R j * εVec j ω) P ∧
          P[fun ω ↦ ∑ j ∈ s, multiSourceCoeff σVec R j * εVec j ω] =
            ∑ j ∈ s, multiSourceCoeff σVec R j * P[εVec j] := by
      intro s
      refine Finset.induction_on s ⟨integrable_zero _ _ _, by simp⟩ fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      refine ⟨((hε_int a).const_mul _).add ih.1, ?_⟩
      rw [integral_add ((hε_int a).const_mul _) ih.1, integral_const_mul, ih.2]
    change P[fun ω ↦ ∑ j, multiSourceCoeff σVec R j * εVec j ω] = 0
    rw [(hsum_int Finset.univ).2]
    simp [hε_mean]
  have hvar_comb : Var[ε; P] = (v : ℝ) := by
    rw [← covariance_self hε_gauss.aemeasurable]
    have hsum := covariance_fun_sum_right
      (fun j ↦ (hε_memLp j).const_mul (multiSourceCoeff σVec R j)) hε_memLp_comb
    change cov[ε, fun ω ↦ ∑ j, multiSourceCoeff σVec R j * εVec j ω; P] = _
    rw [hsum]
    simp_rw [covariance_const_mul_right, hcov_coord]
    have hrearr :
        (∑ j, multiSourceCoeff σVec R j * ((σVec j / σ) * (v : ℝ))) =
          ((∑ j, multiSourceCoeff σVec R j * σVec j) / σ) * (v : ℝ) := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrearr, sum_multiSourceCoeff_mul_snr hR hσ, div_self hs, one_mul]
  have hcov_res : ∀ j, cov[ε, multiNoiseResidual σVec R εVec j; P] = 0 := by
    intro j
    have hsub : multiNoiseResidual σVec R εVec j =
        εVec j - fun ω ↦ (σVec j / σ) * ε ω := rfl
    rw [hsub, covariance_sub_right hε_memLp_comb (hε_memLp j)
      (hε_memLp_comb.const_mul (σVec j / σ)),
      covariance_const_mul_right, covariance_self hε_gauss.aemeasurable,
      hcov_coord j, hvar_comb, sub_self]
  have hlaw : HasLaw ε (gaussianReal 0 v) P := by
    have hmap := hε_gauss.map_eq_gaussianReal
    rw [hmean_comb, hvar_comb, Real.toNNReal_coe] at hmap
    exact ⟨hε_gauss.aemeasurable, hmap⟩
  have hgauss_pair : HasGaussianLaw
      (fun ω ↦ (fun (_ : Unit) ↦ ε ω, fun j : ι ↦ multiNoiseResidual σVec R εVec j ω)) P := by
    refine (hε.map (multiNoiseAndResidualCLM σVec R)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    ext
    · simp only [Function.comp_apply, multiNoiseAndResidualCLM, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, multiNoiseCLM_apply]
      rfl
    · simp only [Function.comp_apply, multiNoiseAndResidualCLM, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.proj_apply,
        smul_apply, smul_eq_mul, multiNoiseCLM_apply, multiNoiseResidual_apply]
      rfl
  have hind_unit := hgauss_pair.indepFun_of_covariance_eval fun (_ : Unit) j ↦ hcov_res j
  have hind_eps : IndepFun ε δ P :=
    hind_unit.comp (measurable_pi_apply ()) measurable_id
  exact ⟨hcov_res, hlaw, hind_eps⟩

private lemma condExp_pi_eq_condExp_multiCombined_of_factor
    {Ω α : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → α} {ψ : α → ℝ} {εVec : ι → Ω → ℝ} {v : ℝ≥0} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0)
    (hZ : Measurable Z) (hψ : Measurable ψ) (hε_meas : ∀ j, Measurable (εVec j))
    (hε : HasGaussianLaw (fun ω j ↦ εVec j ω) P)
    (hε_mean : ∀ j, P[εVec j] = 0)
    (hcov : ∀ i j, cov[εVec i, εVec j; P] = R i j * (v : ℝ))
    (hIndep : IndepFun Z (fun ω j ↦ εVec j ω) P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] f)
    (hint : Integrable f P) :
    let X := ψ ∘ Z
    let ξVec := fun j ↦ singleChannel (σVec j) X (εVec j)
    let ξ := multiCombinedChannel σVec R ξVec
    P[f | MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance] =ᵐ[P]
      P[f | MeasurableSpace.comap ξ inferInstance] := by
  intro X ξVec ξ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let ε := multiCombinedNoise σVec R εVec
  let δ := fun ω j ↦ multiNoiseResidual σVec R εVec j ω
  let σ := multiCombinedSNR σVec R
  have hX_meas : Measurable X := hψ.comp hZ
  have hε_meas' : Measurable ε :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hε_meas j)
  have hδ_meas : Measurable δ := Measurable.of_eval fun j ↦
    (hε_meas j).sub (measurable_const.mul hε_meas')
  have hξ_meas : Measurable ξ := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_const.mul hX_meas).add (hε_meas j))
  have hξ_eq : ξ = fun ω ↦ singleChannel σ X ε ω :=
    funext (multiCombinedChannel_eq_singleChannel hR hσ X εVec)
  have hε_δ : IndepFun ε δ P :=
    (multiCombinedNoise_hasLaw_and_indepFun_residual hR hσ hε hε_mean hcov).2.2
  have hξVec_le :
      MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance ≤
        MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap δ inferInstance := by
    refine comap_le_sup_of_comp _ _ _
      (fun p : ℝ × (ι → ℝ) ↦ fun j ↦ (σVec j / σ) * p.1 + p.2 j)
      (Measurable.of_eval fun j ↦
        (measurable_const.mul measurable_fst).add ((measurable_pi_apply j).comp measurable_snd)) ?_
    ext ω j
    have hres := multiNoiseResidual_eq_noise hR hσ X εVec j ω
    have hres_apply : multiNoiseResidual σVec R ξVec j ω =
        ξVec j ω - (σVec j / σ) * ξ ω := rfl
    have hδ_apply : δ ω j = multiNoiseResidual σVec R εVec j ω := rfl
    dsimp only [Function.comp_apply]
    linarith
  have hsup_le_ξVec :
      MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap δ inferInstance ≤
        MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance := by
    refine sup_le ?_ ?_
    · have hcomp : ξ = (fun u : ι → ℝ ↦ ∑ j, multiSourceCoeff σVec R j * u j) ∘
          fun ω j ↦ ξVec j ω := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j)).comap_le
    · have hcomp : δ = (fun u : ι → ℝ ↦ fun j ↦
          u j - (σVec j / σ) * ∑ k, multiSourceCoeff σVec R k * u k) ∘
          fun ω j ↦ ξVec j ω := by
        ext ω j
        have hres := multiNoiseResidual_eq_noise hR hσ X εVec j ω
        exact hres.symm
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (measurable_pi_apply k)))).comap_le
  have hε_le : MeasurableSpace.comap ε inferInstance ≤
      MeasurableSpace.comap (fun ω j ↦ εVec j ω) inferInstance := by
    have hcomp : ε = (fun u : ι → ℝ ↦ ∑ j, multiSourceCoeff σVec R j * u j) ∘
        fun ω j ↦ εVec j ω := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)).comap_le
  have hδ_le : MeasurableSpace.comap δ inferInstance ≤
      MeasurableSpace.comap (fun ω j ↦ εVec j ω) inferInstance := by
    have hcomp : δ = (fun u : ι → ℝ ↦ fun j ↦
        u j - (σVec j / σ) * ∑ k, multiSourceCoeff σVec R k * u k) ∘
        fun ω j ↦ εVec j ω := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (measurable_pi_apply k)))).comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap ε inferInstance ⊔ MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap δ inferInstance) P := by
    refine Indep.sup_left ((IndepFun_iff_Indep _ _ P).mp hε_δ) ?_
      hε_meas'.comap_le hZ.comap_le hδ_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hIndep)
      (sup_le hε_le hδ_le)
  have hξ_le : MeasurableSpace.comap ξ inferInstance ≤
      MeasurableSpace.comap ε inferInstance ⊔ MeasurableSpace.comap Z inferInstance := by
    refine comap_le_sup_of_comp _ _ _ (fun p : ℝ × α ↦ σ * ψ p.2 + p.1)
      ((measurable_const.mul (hψ.comp measurable_snd)).add measurable_fst) ?_
    ext ω; rw [hξ_eq]; simp [singleChannel_apply, X]
  rw [le_antisymm hξVec_le hsup_le_ξVec]
  exact MeasureTheory.condExp_sup_eq_of_indep hInd_sup hξ_le
    (sup_le hε_meas'.comap_le hZ.comap_le) hδ_meas.comap_le (hf.mono le_sup_right) hint

/-- **Bayesian sufficiency of the multi-source combined channel (`FN_Reversal.tex` lines 310–314
& 526–534)**: for any integrable measurable functional `g ∘ X` of the signal, conditioning on the
entire vector of `n` channels `(ξ_j)_{j : ι}` equals conditioning on the single precision-weighted
combined channel `ξ` almost everywhere. -/
theorem condExp_pi_eq_condExp_multiCombined
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {εVec : ι → Ω → ℝ} {v : ℝ≥0} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0)
    (hX_meas : Measurable X) (hε_meas : ∀ j, Measurable (εVec j))
    (hε : HasGaussianLaw (fun ω j ↦ εVec j ω) P)
    (hε_mean : ∀ j, P[εVec j] = 0)
    (hcov : ∀ i j, cov[εVec i, εVec j; P] = R i j * (v : ℝ))
    (hIndep : IndepFun X (fun ω j ↦ εVec j ω) P)
    {g : ℝ → ℝ} (hg : Measurable g) (hint : Integrable (g ∘ X) P) :
    let ξVec := fun j ↦ singleChannel (σVec j) X (εVec j)
    let ξ := multiCombinedChannel σVec R ξVec
    P[g ∘ X | MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance] =ᵐ[P]
      P[g ∘ X | MeasurableSpace.comap ξ inferInstance] := by
  have hf : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (g ∘ X) :=
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact condExp_pi_eq_condExp_multiCombined_of_factor hR hσ hX_meas measurable_id
    hε_meas hε hε_mean hcov hIndep hf hint

/-- **Discrete-signal multi-source Bayes formula (`FN_Reversal.tex` lines 310–314, Eqs. (2),
(19)–(20))**: for a discrete signal `S` with prior `p` and correlated Gaussian noise (`0 < v`,
`R.PosDef`), conditioning `1_{S = k}` on `(ξ_j)_{j : ι}` equals
`bayesUpdate p x (multiCombinedSNR σVec R) (gaussianPDFReal 0 v) (ξ ω) k` almost everywhere. -/
theorem condExp_indicator_multiSource_eq_bayesUpdate
    {Ω κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : κ → ℝ} {S : Ω → κ} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {εVec : ι → Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0)
    (hε_meas : ∀ j, Measurable (εVec j))
    (hε : HasGaussianLaw (fun ω j ↦ εVec j ω) P)
    (hε_mean : ∀ j, P[εVec j] = 0)
    (hcov : ∀ i j, cov[εVec i, εVec j; P] = R i j * (v : ℝ))
    (hIndep : IndepFun S (fun ω j ↦ εVec j ω) P) (x : κ → ℝ) (k : κ) :
    let ξVec := fun j ↦ singleChannel (σVec j) (x ∘ S) (εVec j)
    let ξ := multiCombinedChannel σVec R ξVec
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance] =ᵐ[P]
      fun ω ↦ bayesUpdate p x (multiCombinedSNR σVec R) (gaussianPDFReal 0 v) (ξ ω) k := by
  classical
  intro ξVec ξ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let ε := multiCombinedNoise σVec R εVec
  let σ := multiCombinedSNR σVec R
  have hx_meas : Measurable x := by
    intro A _
    have hpre : x ⁻¹' A =
        ⋃ j ∈ Finset.univ.filter (fun j : κ ↦ x j ∈ A), ({j} : Set κ) := by
      ext j; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap S inferInstance]
      ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ⟨{k}, measurableSet_singleton k, rfl⟩
  have hf_int : Integrable ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hS (measurableSet_singleton k))
  have hsuff := condExp_pi_eq_condExp_multiCombined_of_factor hR hσ hS hx_meas
    hε_meas hε hε_mean hcov hIndep hf_sm hf_int
  have hε_meas' : Measurable ε :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hε_meas j)
  have hε_law : HasLaw ε (gaussianReal 0 v) P :=
    (multiCombinedNoise_hasLaw_and_indepFun_residual hR hσ hε hε_mean hcov).2.1
  have hInd_Sε : IndepFun S ε P :=
    hIndep.comp measurable_id
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j))
  have hsingle := condExp_indicator_singleChannel_eq_bayesUpdate hS hp hv hε_meas' hε_law
    hInd_Sε σ x k
  have hξ_eq : ξ = singleChannel σ (x ∘ S) ε :=
    funext (multiCombinedChannel_eq_singleChannel hR hσ (x ∘ S) εVec)
  rw [← hξ_eq] at hsingle
  exact hsuff.trans hsingle

end MultiSourceCombination

/-! ### 2. Exact `n = 2` Specialization (`Fin 2`) -/

section FinTwoSpecialization

/-- On `Fin 2` with `R = corrMatrix ρ` (`|ρ| < 1`), `multiCombinedSNRSq ![σ₁, σ₂] (corrMatrix ρ)`
equals `(σ₁^2 - 2 * ρ * σ₁ * σ₂ + σ₂^2) / (1 - ρ^2)`. -/
theorem multiCombinedSNRSq_finTwo {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) :
    multiCombinedSNRSq ![σ₁, σ₂] (corrMatrix ρ) =
      (σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2) / (1 - ρ ^ 2) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [multiCombinedSNRSq_def, inv_corrMatrix hρ, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  field_simp [h1]
  ring

/-- On `Fin 2` with `R = corrMatrix ρ` (`|ρ| < 1`), `multiCombinedSNR` equals `combinedSNR`. -/
theorem multiCombinedSNR_finTwo {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) :
    multiCombinedSNR ![σ₁, σ₂] (corrMatrix ρ) = combinedSNR σ₁ σ₂ ρ := by
  rw [multiCombinedSNR_def, multiCombinedSNRSq_finTwo hρ, combinedSNR_def]

/-- On `Fin 2` with `R = corrMatrix ρ` (`|ρ| < 1`), source-0 coefficient equals
`disinfoShiftCoeff1 σ₁ σ₂ ρ`. -/
theorem multiSourceCoeff_finTwo_zero {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) :
    multiSourceCoeff ![σ₁, σ₂] (corrMatrix ρ) 0 = disinfoShiftCoeff1 σ₁ σ₂ ρ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [multiSourceCoeff_def, multiCombinedSNR_finTwo hρ, inv_corrMatrix hρ,
    disinfoShiftCoeff1_def, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  field_simp [h1]
  ring

/-- On `Fin 2` with `R = corrMatrix ρ` (`|ρ| < 1`), source-1 coefficient equals
`disinfoShiftCoeff2 σ₁ σ₂ ρ`. -/
theorem multiSourceCoeff_finTwo_one {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) :
    multiSourceCoeff ![σ₁, σ₂] (corrMatrix ρ) 1 = disinfoShiftCoeff2 σ₁ σ₂ ρ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [multiSourceCoeff_def, multiCombinedSNR_finTwo hρ, inv_corrMatrix hρ,
    disinfoShiftCoeff2_def, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  field_simp [h1]
  ring

/-- On `Fin 2` with `R = corrMatrix ρ` (`|ρ| < 1`), `multiCombinedChannel` reduces identically
to `combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂`. -/
theorem multiCombinedChannel_finTwo {Ω : Type*} {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    multiCombinedChannel ![σ₁, σ₂] (corrMatrix ρ) ![ξ₁, ξ₂] ω =
      combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ ω := by
  rw [multiCombinedChannel_apply, Fin.sum_univ_two,
    multiSourceCoeff_finTwo_zero hρ, multiSourceCoeff_finTwo_one hρ, combinedChannel_apply]
  simp

end FinTwoSpecialization

/-! ### 3. Multi-Source Disinformation Shift and Reversal -/

section MultiSourceReversal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Additive disinformation shift on the multi-source combined channel: adding bias vector `fVec`
shifts `multiCombinedChannel` by `∑ j, multiSourceCoeff σVec R j * fVec j`. -/
theorem multiCombinedChannel_biased {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (fVec : ι → ℝ) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (ω : Ω) :
    multiCombinedChannel σVec R (fun j ↦ biasedChannel (σVec j) (fVec j) X (εVec j)) ω =
      multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω +
        ∑ j, multiSourceCoeff σVec R j * fVec j := by
  simp only [multiCombinedChannel_apply, biasedChannel_apply, singleChannel_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Channel vector in which source `j₀` carries additive disinformation `f₀` and all other
sources `j ≠ j₀` remain unbiased. -/
def singleBiasedChannelVec {Ω : Type*} (σVec : ι → ℝ) (j₀ : ι) (f₀ : ℝ)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (j : ι) (ω : Ω) : ℝ :=
  if j = j₀ then biasedChannel (σVec j₀) f₀ X (εVec j₀) ω
  else singleChannel (σVec j) X (εVec j) ω

omit [Fintype ι] in
/-- Definitional unfolding of `singleBiasedChannelVec`. -/
theorem singleBiasedChannelVec_def {Ω : Type*} (σVec : ι → ℝ) (j₀ : ι) (f₀ : ℝ)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (j : ι) :
    singleBiasedChannelVec σVec j₀ f₀ X εVec j =
      fun ω ↦ if j = j₀ then biasedChannel (σVec j₀) f₀ X (εVec j₀) ω
        else singleChannel (σVec j) X (εVec j) ω :=
  rfl

omit [Fintype ι] in
/-- Pointwise evaluation of `singleBiasedChannelVec`. -/
@[simp, grind =]
theorem singleBiasedChannelVec_apply {Ω : Type*} (σVec : ι → ℝ) (j₀ : ι) (f₀ : ℝ)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (j : ι) (ω : Ω) :
    singleBiasedChannelVec σVec j₀ f₀ X εVec j ω =
      if j = j₀ then biasedChannel (σVec j₀) f₀ X (εVec j₀) ω
      else singleChannel (σVec j) X (εVec j) ω :=
  rfl

/-- Single-source disinformation shift inside an `n`-source system: injecting bias `f₀` into
source `j₀` shifts `multiCombinedChannel` by `multiSourceCoeff σVec R j₀ * f₀`. -/
theorem multiCombinedChannel_biased_single {Ω : Type*} (σVec : ι → ℝ) (R : Matrix ι ι ℝ)
    (j₀ : ι) (f₀ : ℝ) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (ω : Ω) :
    multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω =
      multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω +
        multiSourceCoeff σVec R j₀ * f₀ := by
  have hchan :
      singleBiasedChannelVec σVec j₀ f₀ X εVec =
      fun j ↦ biasedChannel (σVec j) (if j = j₀ then f₀ else 0) X (εVec j) := by
    ext j ω'
    simp only [singleBiasedChannelVec_apply]
    split_ifs with hj
    · subst hj; rfl
    · simp [biasedChannel_apply, singleChannel_apply]
  rw [hchan, multiCombinedChannel_biased]
  congr 1
  refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
    (fun hj₀ ↦ absurd (mem_univ j₀) hj₀)).trans ?_
  simp

/-- Sign equivalence for the multi-source disinformation coefficient (`FN_Reversal.tex`
line 538): when `R.PosDef` and `∃ i, σVec i ≠ 0`,
`multiSourceCoeff σVec R j < 0 ↔ ∑ i, σVec i * R⁻¹ i j < 0`. -/
theorem multiSourceCoeff_neg_iff {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) (j : ι) :
    multiSourceCoeff σVec R j < 0 ↔ ∑ i, σVec i * R⁻¹ i j < 0 := by
  have hs : 0 < multiCombinedSNR σVec R := multiCombinedSNR_pos hR hσ
  rw [multiSourceCoeff_def, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · exact hneg
  · intro hneg
    exact Or.inr ⟨hneg, hs⟩

/-- **Multi-source combined observation reversal (`FN_Reversal.tex` lines 538–541)**:
when `R.PosDef`, `∃ i, σVec i ≠ 0`, and `∑ i, σVec i * R⁻¹ i j₀ < 0`, positive disinformation
`f₀ > 0` in source `j₀` strictly decreases the combined observation `ξ`, while `f₀ < 0` strictly
increases it. -/
theorem multiSource_reversal_combined_obs {Ω : Type*} {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) {j₀ : ι} (hrev : ∑ i, σVec i * R⁻¹ i j₀ < 0)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (f₀ : ℝ) (ω : Ω) :
    let ξ := multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω
    let ξ_bias := multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω
    (0 < f₀ → ξ_bias < ξ) ∧ (f₀ < 0 → ξ < ξ_bias) := by
  intro ξ ξ_bias
  have hc : multiSourceCoeff σVec R j₀ < 0 := (multiSourceCoeff_neg_iff hR hσ j₀).mpr hrev
  have hadd : ξ_bias = ξ + multiSourceCoeff σVec R j₀ * f₀ :=
    multiCombinedChannel_biased_single σVec R j₀ f₀ X εVec ω
  rw [hadd]
  exact ⟨fun hf ↦ by nlinarith, fun hf ↦ by nlinarith⟩

section MultiSourcePosteriorReversal

variable {κ : Type*} [Fintype κ]

/-- **Multi-source posterior mean reversal (`FN_Reversal.tex` lines 538–541)**:
when `R.PosDef`, `∃ i, σVec i ≠ 0`, and `∑ i, σVec i * R⁻¹ i j₀ < 0`, positive disinformation
`f₀ > 0` in source `j₀` strictly decreases the Wonham posterior expectation of `X`, while `f₀ < 0`
strictly increases it. -/
theorem multiSource_reversal_posteriorMean {Ω : Type*} {p : κ → ℝ} (hp : ∀ k, 0 < p k)
    {x : κ → ℝ} {k₁ k₂ : κ} (hk : x k₁ ≠ x k₂) {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) {j₀ : ι} (hrev : ∑ i, σVec i * R⁻¹ i j₀ < 0)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (f₀ : ℝ) (ω : Ω) :
    let σ := multiCombinedSNR σVec R
    let ξ := multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω
    let ξ_bias := multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω
    (0 < f₀ → posteriorMean p x σ 1 ξ_bias < posteriorMean p x σ 1 ξ) ∧
      (f₀ < 0 → posteriorMean p x σ 1 ξ < posteriorMean p x σ 1 ξ_bias) := by
  intro σ ξ ξ_bias
  have hmono := strictMono_posteriorMean hp hk (multiCombinedSNR_pos hR hσ) 1
  have hobs := multiSource_reversal_combined_obs hR hσ hrev X εVec f₀ ω
  exact ⟨fun hf ↦ hmono (hobs.1 hf), fun hf ↦ hmono (hobs.2 hf)⟩

/-- General-variance Gaussian `bayesUpdate` multi-source posterior mean reversal (`0 < v`). -/
theorem multiSource_reversal_posteriorMean_gaussian {Ω : Type*} {p : κ → ℝ} (hp : ∀ k, 0 < p k)
    {x : κ → ℝ} {k₁ k₂ : κ} (hk : x k₁ ≠ x k₂) {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) {j₀ : ι} (hrev : ∑ i, σVec i * R⁻¹ i j₀ < 0)
    {v : ℝ≥0} (hv : 0 < v) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (f₀ : ℝ) (ω : Ω) :
    let σ := multiCombinedSNR σVec R
    let ξ := multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω
    let ξ_bias := multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω
    (0 < f₀ →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k <
          ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k) ∧
      (f₀ < 0 →
        ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k <
          ∑ k, x k * bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k) := by
  intro σ ξ ξ_bias
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hmono := strictMono_posteriorMean hp hk (div_pos (multiCombinedSNR_pos hR hσ) hs_pos) 1
  have hobs := multiSource_reversal_combined_obs hR hσ hrev X εVec f₀ ω
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv, ← posteriorMean_def]
  exact ⟨fun hf ↦ hmono (div_lt_div_of_pos_right (hobs.1 hf) hs_pos),
    fun hf ↦ hmono (div_lt_div_of_pos_right (hobs.2 hf) hs_pos)⟩

/-- **Multi-source extreme-alternative reversal (`FN_Reversal.tex` lines 538–541)**:
for extreme alternatives `x k_min ≤ x k ≤ x k_max` (`x k_min < x k_max`), when `R.PosDef`,
`∃ i, σVec i ≠ 0`, and `∑ i, σVec i * R⁻¹ i j₀ < 0`, positive disinformation `f₀ > 0` in source
`j₀` strictly decreases the Wonham posterior share of `k_max` and strictly increases that of
`k_min`. -/
theorem multiSource_reversal_extreme {Ω : Type*} {p : κ → ℝ} (hp : ∀ k, 0 < p k)
    {x : κ → ℝ} {k_min k_max : κ} (hmin : ∀ k, x k_min ≤ x k) (hmax : ∀ k, x k ≤ x k_max)
    (hstrict : x k_min < x k_max) {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) {j₀ : ι} (hrev : ∑ i, σVec i * R⁻¹ i j₀ < 0)
    (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (f₀ : ℝ) (ω : Ω) :
    let σ := multiCombinedSNR σVec R
    let ξ := multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω
    let ξ_bias := multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω
    (0 < f₀ →
        wonhamPosterior p x σ 1 ξ k_min < wonhamPosterior p x σ 1 ξ_bias k_min ∧
          wonhamPosterior p x σ 1 ξ_bias k_max < wonhamPosterior p x σ 1 ξ k_max) ∧
      (f₀ < 0 →
        wonhamPosterior p x σ 1 ξ_bias k_min < wonhamPosterior p x σ 1 ξ k_min ∧
          wonhamPosterior p x σ 1 ξ k_max < wonhamPosterior p x σ 1 ξ_bias k_max) := by
  intro σ ξ ξ_bias
  have hσ_pos : 0 < σ := multiCombinedSNR_pos hR hσ
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hσ_pos 1
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hσ_pos 1
  have hobs := multiSource_reversal_combined_obs hR hσ hrev X εVec f₀ ω
  exact ⟨fun hf ↦ ⟨hanti (hobs.1 hf), hmono (hobs.1 hf)⟩,
    fun hf ↦ ⟨hanti (hobs.2 hf), hmono (hobs.2 hf)⟩⟩

/-- General-variance Gaussian `bayesUpdate` multi-source extreme-alternative reversal (`0 < v`). -/
theorem multiSource_reversal_extreme_gaussian {Ω : Type*} {p : κ → ℝ} (hp : ∀ k, 0 < p k)
    {x : κ → ℝ} {k_min k_max : κ} (hmin : ∀ k, x k_min ≤ x k) (hmax : ∀ k, x k ≤ x k_max)
    (hstrict : x k_min < x k_max) {σVec : ι → ℝ} {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hσ : ∃ i, σVec i ≠ 0) {j₀ : ι} (hrev : ∑ i, σVec i * R⁻¹ i j₀ < 0)
    {v : ℝ≥0} (hv : 0 < v) (X : Ω → ℝ) (εVec : ι → Ω → ℝ) (f₀ : ℝ) (ω : Ω) :
    let σ := multiCombinedSNR σVec R
    let ξ := multiCombinedChannel σVec R (fun j ↦ singleChannel (σVec j) X (εVec j)) ω
    let ξ_bias := multiCombinedChannel σVec R (singleBiasedChannelVec σVec j₀ f₀ X εVec) ω
    (0 < f₀ →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_min ∧
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_max <
            bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max) ∧
      (f₀ < 0 →
        bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_min <
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_min ∧
          bayesUpdate p x σ (gaussianPDFReal 0 v) ξ k_max <
            bayesUpdate p x σ (gaussianPDFReal 0 v) ξ_bias k_max) := by
  intro σ ξ ξ_bias
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hσ_pos : 0 < σ / Real.sqrt (v : ℝ) := div_pos (multiCombinedSNR_pos hR hσ) hs_pos
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hσ_pos 1
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hσ_pos 1
  have hobs := multiSource_reversal_combined_obs hR hσ hrev X εVec f₀ ω
  simp_rw [bayesUpdate_gaussianPDFReal p x σ hv]
  exact ⟨fun hf ↦ ⟨hanti (div_lt_div_of_pos_right (hobs.1 hf) hs_pos),
      hmono (div_lt_div_of_pos_right (hobs.1 hf) hs_pos)⟩,
    fun hf ↦ ⟨hanti (div_lt_div_of_pos_right (hobs.2 hf) hs_pos),
      hmono (div_lt_div_of_pos_right (hobs.2 hf) hs_pos)⟩⟩

end MultiSourcePosteriorReversal

end MultiSourceReversal

/-! ### 4. Concrete `Fin 3` Positive-Definite Correlation Witness -/

section FinThreeWitness

/-- `3 × 3` equicorrelation matrix with unit diagonal and off-diagonal correlation `1 / 2`. -/
def equiCorr3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 1 else 1 / 2

/-- Definitional unfolding of `equiCorr3`. -/
theorem equiCorr3_def : equiCorr3 = fun i j : Fin 3 ↦ if i = j then 1 else 1 / 2 := rfl

/-- Explicit inverse matrix of `equiCorr3`: `3 / 2` on the diagonal and `-(1 / 2)` off-diagonal. -/
def equiCorr3Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 3 / 2 else -(1 / 2)

/-- Definitional unfolding of `equiCorr3Inv`. -/
theorem equiCorr3Inv_def :
    equiCorr3Inv = fun i j : Fin 3 ↦ if i = j then 3 / 2 else -(1 / 2) := rfl

/-- `equiCorr3` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_equiCorr3 : equiCorr3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [equiCorr3]

/-- `equiCorr3` is positive definite
(`uᵀ R u = (1/2) ∑ u_i^2 + (1/2) (∑ u_i)^2 > 0` for `u ≠ 0`). -/
theorem posDef_equiCorr3 : equiCorr3.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_equiCorr3 fun u hu ↦ ?_
  rw [star_trivial]
  have hquad : u ⬝ᵥ equiCorr3.mulVec u =
      (1 / 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + (1 / 2) * (u 0 + u 1 + u 2) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, equiCorr3]
    norm_num
    ring
  rw [hquad]
  have hsq : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    have h0 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ u 1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ u 2 ^ 2 := sq_nonneg _
    by_contra hle
    push Not at hle
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu2 : u 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    apply hu
    ext i
    fin_cases i <;> simp [hu0, hu1, hu2]
  have hsum : 0 ≤ (1 / 2) * (u 0 + u 1 + u 2) ^ 2 := by positivity
  linarith

/-- Explicit matrix inverse `equiCorr3⁻¹ = equiCorr3Inv`. -/
theorem inv_equiCorr3 : equiCorr3⁻¹ = equiCorr3Inv := by
  rw [Matrix.inv_eq_left_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, equiCorr3, equiCorr3Inv] <;> norm_num

/-- With `σVec = ![3, 3, 1]` and `R = equiCorr3`, source 2 lies strictly in the multi-source
reversal regime: `∑ i, σVec i * equiCorr3⁻¹ i 2 = -(3 / 2) < 0`. -/
theorem equiCorr3_reversal_coeff_neg :
    ∑ i : Fin 3, (![3, 3, 1] : Fin 3 → ℝ) i * equiCorr3⁻¹ i 2 = -(3 / 2) ∧
      ∑ i : Fin 3, (![3, 3, 1] : Fin 3 → ℝ) i * equiCorr3⁻¹ i 2 < 0 := by
  have hval : ∑ i : Fin 3, (![3, 3, 1] : Fin 3 → ℝ) i * equiCorr3⁻¹ i 2 = -(3 / 2) := by
    rw [inv_equiCorr3, Fin.sum_univ_three]
    simp [equiCorr3Inv]
    norm_num
  exact ⟨hval, by linarith⟩

/-- **Three-source intended-domain non-vacuity witness**: on `(Fin 3) × EuclideanSpace ℝ (Fin 3)`
equipped with `(categoricalMeasure p).prod (multivariateGaussian 0 equiCorr3)`, setting
`σVec = ![3, 3, 1]` satisfies ALL hypotheses and conclusions of the multi-source Bayesian
sufficiency and disinformation-reversal theorems jointly. -/
theorem multiSource_nonvacuity_witness (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    (hp_pos : ∀ j, 0 < (p.weights j : ℝ)) (x : Fin 3 → ℝ)
    (hmin : ∀ j, x 0 ≤ x j) (hmax : ∀ j, x j ≤ x 2) (hstrict : x 0 < x 2)
    (f₀ : ℝ) (hf₀ : 0 < f₀) (k : Fin 3) :
    let Ω := (Fin 3) × EuclideanSpace ℝ (Fin 3)
    let P : Measure Ω := (categoricalMeasure p).prod (multivariateGaussian 0 equiCorr3)
    let S : Ω → Fin 3 := Prod.fst
    let εVec : Fin 3 → Ω → ℝ := fun j ω ↦ ω.2.ofLp j
    let σVec : Fin 3 → ℝ := ![3, 3, 1]
    let ξVec : Fin 3 → Ω → ℝ := fun j ↦ singleChannel (σVec j) (x ∘ S) (εVec j)
    let ξ := multiCombinedChannel σVec equiCorr3 ξVec
    let ξ_bias := multiCombinedChannel σVec equiCorr3
      (fun j ↦ if j = 2 then biasedChannel (σVec 2) f₀ (x ∘ S) (εVec 2) else ξVec j)
    IsProbabilityMeasure P ∧
      equiCorr3.PosDef ∧
      HasGaussianLaw (fun ω j ↦ εVec j ω) P ∧
      IndepFun S (fun ω j ↦ εVec j ω) P ∧
      (∀ j, P.real (S ⁻¹' {j}) = (p.weights j : ℝ)) ∧
      (∑ i : Fin 3, σVec i * equiCorr3⁻¹ i 2 < 0) ∧
      (P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω j ↦ ξVec j ω) inferInstance] =ᵐ[P]
        fun ω ↦ bayesUpdate (fun j ↦ (p.weights j : ℝ)) x
          (multiCombinedSNR σVec equiCorr3) (gaussianPDFReal 0 (1 : ℝ≥0)) (ξ ω) k) ∧
      (∀ ω : Ω,
        posteriorMean (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ_bias ω) <
          posteriorMean (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ ω) ∧
        wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ ω) 0 <
          wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ_bias ω) 0 ∧
        wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ_bias ω) 2 <
          wonhamPosterior (fun j ↦ (p.weights j : ℝ)) x
            (multiCombinedSNR σVec equiCorr3) 1 (ξ ω) 2) := by
  intro Ω P S εVec σVec ξVec ξ ξ_bias
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hR : equiCorr3.PosDef := posDef_equiCorr3
  have hσ : ∃ i : Fin 3, σVec i ≠ 0 := ⟨0, by simp [σVec]⟩
  have hrev : ∑ i : Fin 3, σVec i * equiCorr3⁻¹ i 2 < 0 := equiCorr3_reversal_coeff_neg.2
  let γ : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 equiCorr3
  have hγ_id : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) γ :=
    ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
  have hγ_ofLp : HasGaussianLaw (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp) γ :=
    hγ_id.map_equiv_fun (EuclideanSpace.equiv (Fin 3) ℝ)
  have hmp : MeasurePreserving Prod.snd P γ := by
    dsimp [P, γ]; exact measurePreserving_snd
  have hlaw_snd : HasLaw Prod.snd γ P := hmp.hasLaw
  have hofLp_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp) := by fun_prop
  have hε_meas : ∀ j : Fin 3, Measurable (εVec j) := fun j ↦
    (measurable_pi_apply j).comp (hofLp_meas.comp measurable_snd)
  have hε_gauss : HasGaussianLaw (fun ω j ↦ εVec j ω) P := by
    refine ⟨(Measurable.of_eval hε_meas).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ fun j ↦ εVec j ω) =
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hofLp_meas measurable_snd, hlaw_snd.map_eq]
    exact hγ_ofLp.isGaussian_map
  have hε_mean : ∀ j : Fin 3, P[εVec j] = 0 := by
    intro j
    rw [show εVec j = (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp j) ∘ Prod.snd from rfl,
      hlaw_snd.integral_comp (f := fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp j)
        ((measurable_pi_apply j).comp hofLp_meas).aestronglyMeasurable,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp
  have hcov : ∀ i j : Fin 3, cov[εVec i, εVec j; P] = equiCorr3 i j * ((1 : ℝ≥0) : ℝ) := by
    intro i j
    rw [hlaw_snd.covariance_fun_comp
        (f := fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i)
        (g := fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp j)
        ((measurable_pi_apply i).comp hofLp_meas).aemeasurable
        ((measurable_pi_apply j).comp hofLp_meas).aemeasurable,
      ProbabilityTheory.covariance_eval_multivariateGaussian hR.posSemidef i j,
      NNReal.coe_one, mul_one]
  have hInd_Sε : IndepFun S (fun ω j ↦ εVec j ω) P :=
    indepFun_prod measurable_id hofLp_meas
  have hp_law : ∀ j : Fin 3, P.real (S ⁻¹' {j}) = (p.weights j : ℝ) := fun j ↦ by
    have hset : S ⁻¹' {j} = ({j} : Set (Fin 3)) ×ˢ Set.univ := by rw [Set.prod_univ]
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      categoricalMeasure_singleton, ENNReal.coe_toReal]
  refine ⟨hP, hR, hε_gauss, hInd_Sε, hp_law, hrev, ?_, fun ω ↦ ?_⟩
  · exact condExp_indicator_multiSource_eq_bayesUpdate measurable_fst hp_law zero_lt_one
      hR hσ hε_meas hε_gauss hε_mean hcov hInd_Sε x k
  · have hmean := (multiSource_reversal_posteriorMean hp_pos hstrict.ne hR hσ hrev
      (x ∘ S) εVec f₀ ω).1 hf₀
    have hext := (multiSource_reversal_extreme hp_pos hmin hmax hstrict hR hσ hrev
      (x ∘ S) εVec f₀ ω).1 hf₀
    exact ⟨hmean, hext.1, hext.2⟩

/-- Concrete non-vacuous instantiation with uniform prior `(1 / 3, 1 / 3, 1 / 3)` and
`x = ![(-1), 0, 1]`. -/
theorem exists_concrete_multiSource_reversal_witness :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      (∀ j, 0 < (p.weights j : ℝ)) ∧
      ∃ x : Fin 3 → ℝ, (∀ j, x 0 ≤ x j) ∧ (∀ j, x j ≤ x 2) ∧ x 0 < x 2 := by
  let w : Fin 3 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 3 : ℝ≥0))
  have hw_nonneg : 0 ≤ w := fun _ ↦ zero_le
  have hw_total : w.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [w]
  refine ⟨⟨w, hw_nonneg, hw_total⟩, fun j ↦ ?_, ![(-1 : ℝ), 0, 1], ?_, ?_, by norm_num⟩
  · simp [w]
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num

end FinThreeWitness

end Papers.arxiv_2504_17820
