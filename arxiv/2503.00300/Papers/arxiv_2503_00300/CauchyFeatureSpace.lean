module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Tensor-Product Cauchy Random Features, Mixed Sobolev Spaces, and Truncation Bias

Formalizes Section 3.1 and Lemma 3.3 of Chunyang Liao, Deanna Needell, and Hayden Schaeffer,
*Cauchy Random Features for Operator Learning in Sobolev Space* (`arXiv:2503.00300v2`). All
results are proved under standard Lean axioms.

1. **Tensor-product Cauchy density and measure**: `tensorCauchyPDFReal` and
   `tensorCauchyMeasure` on `Fin d → ℝ` with scale parameter `γ : ℝ≥0`, built as the finite
   product of `ProbabilityTheory.cauchyMeasure 0 γ`, together with the density integration
   formula `integral_tensorCauchyMeasure_eq`.
2. **Laplace kernel characteristic identity**: `integral_exp_inner_sub_tensorCauchyMeasure`
   proves that the characteristic function of `tensorCauchyMeasure d γ` equals the `ℓ¹` Laplace
   kernel `laplaceKernel d γ x y = exp (-γ * ∑ j, |x j - y j|)`.
3. **Random feature RKHS `F(ρ)` and mixed-smoothness Sobolev norm `H^p_mix`**:
   `CauchyFeatureSpec`, `rhoNormSq`, `rhoNorm`, and `mixedSobolevNormSq`, together with
   `rhoNormSq_eq_integral_div`, the exact `γ = 1` identity
   `rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one`, and the general comparison
   `rhoNormSq_le_mixedSobolevNormSq_mul_max_pow`
   (`‖f‖_ρ² ≤ ‖f‖_{H¹_mix}² * max(π / γ, π * γ) ^ d`).
4. **Truncated best random feature approximant and bias bound**: `featureRatio`, `truncLe`,
   `truncGt`, `bestRFModel`, `expectedBestRFModel`, and `norm_sub_expectedBestRFModel_sq_le`
   (`‖f(x) - E[f^*(x)]‖² ≤ ‖f‖_ρ⁴ / T²` for `T > 0`).

## Main declarations

- `Papers.arxiv_2503_00300.tensorCauchyPDFReal`,
  `Papers.arxiv_2503_00300.tensorCauchyMeasure`,
  `Papers.arxiv_2503_00300.tensorCauchyMeasure_eq_withDensity`,
  `Papers.arxiv_2503_00300.integrable_tensorCauchyMeasure_iff`,
  `Papers.arxiv_2503_00300.integral_tensorCauchyMeasure_eq`,
  `Papers.arxiv_2503_00300.laplaceKernel`,
  `Papers.arxiv_2503_00300.integral_exp_inner_sub_tensorCauchyMeasure`
- `Papers.arxiv_2503_00300.rhoNormSq`,
  `Papers.arxiv_2503_00300.rhoNorm`,
  `Papers.arxiv_2503_00300.CauchyFeatureSpec`,
  `Papers.arxiv_2503_00300.mixedSobolevNormSq`,
  `Papers.arxiv_2503_00300.rhoNormSq_eq_integral_div`,
  `Papers.arxiv_2503_00300.integrable_featureRatio_sq_of_mixedSobolev_one`,
  `Papers.arxiv_2503_00300.rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one`,
  `Papers.arxiv_2503_00300.rhoNormSq_le_mixedSobolevNormSq_mul_max_pow`
- `Papers.arxiv_2503_00300.featureRatio`,
  `Papers.arxiv_2503_00300.truncLe`,
  `Papers.arxiv_2503_00300.truncGt`,
  `Papers.arxiv_2503_00300.bestRFModel`,
  `Papers.arxiv_2503_00300.expectedBestRFModel`,
  `Papers.arxiv_2503_00300.integral_bestRFModel_eq_expectedBestRFModel`,
  `Papers.arxiv_2503_00300.norm_sub_expectedBestRFModel_le`,
  `Papers.arxiv_2503_00300.norm_sub_expectedBestRFModel_sq_le`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:RF}`:
  - Eq. `\eqref{target_space}` and Eq. `\eqref{kernel}`: `tensorCauchyPDFReal`,
    `tensorCauchyMeasure`, `laplaceKernel`, `integral_exp_inner_sub_tensorCauchyMeasure`,
    `CauchyFeatureSpec`, `rhoNormSq`, `rhoNorm`.
  - Mixed Sobolev comparison (Section 3.1): `mixedSobolevNormSq`,
    `rhoNormSq_eq_integral_div`, `rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one`,
    `rhoNormSq_le_mixedSobolevNormSq_mul_max_pow`.
  - Eq. `\eqref{target_f}`, Eq. `\eqref{rf_best}`, and Lemma `\ref{term1_lem1}`:
    `featureRatio`, `truncLe`, `truncGt`, `bestRFModel`, `expectedBestRFModel`,
    `norm_sub_expectedBestRFModel_sq_le`.

## Formalization notes

- In Section 3.1 of `arXiv:2503.00300v2`, the text states `‖f‖_ρ = ‖f‖_{H¹_mix}` when `γ = 1`.
  Because `ρ(ω) = ∏_{j=1}^d (π (1 + ω_j²))⁻¹`, the exact relation at `γ = 1` is
  `‖f‖_ρ² = π^d ‖f‖_{H¹_mix}²` (`rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one`), consistent
  with the general bound `‖f‖_ρ² ≤ ‖f‖_{H¹_mix}² max(π/γ, πγ)^d` evaluated at `γ = 1`. See
  `Papers/arxiv_2503_00300/README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Papers.arxiv_2503_00300

/-! ### Tensor-product Cauchy distribution and Laplace kernel -/

section TensorCauchy

/-- The tensor-product Cauchy probability density on `Fin d → ℝ` with scale parameter `γ : ℝ≥0`,
defined as `∏ j : Fin d, cauchyPDFReal 0 γ (ω j)`. -/
noncomputable def tensorCauchyPDFReal (d : ℕ) (γ : ℝ≥0) (ω : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, cauchyPDFReal 0 γ (ω j)

/-- Definitional expansion of `tensorCauchyPDFReal`. -/
theorem tensorCauchyPDFReal_def (d : ℕ) (γ : ℝ≥0) (ω : Fin d → ℝ) :
    tensorCauchyPDFReal d γ ω = ∏ j : Fin d, cauchyPDFReal 0 γ (ω j) := rfl

/-- `tensorCauchyPDFReal` is nonnegative for all `γ : ℝ≥0`. -/
theorem tensorCauchyPDFReal_nonneg (d : ℕ) (γ : ℝ≥0) (ω : Fin d → ℝ) :
    0 ≤ tensorCauchyPDFReal d γ ω := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · exact (cauchyPDF_pos 0 hγ (ω j)).le

/-- `tensorCauchyPDFReal` is strictly positive whenever `γ ≠ 0`. -/
theorem tensorCauchyPDFReal_pos {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) (ω : Fin d → ℝ) :
    0 < tensorCauchyPDFReal d γ ω :=
  Finset.prod_pos fun j _ ↦ cauchyPDF_pos 0 hγ (ω j)

/-- Measurability of `tensorCauchyPDFReal d γ`. -/
@[fun_prop]
theorem measurable_tensorCauchyPDFReal (d : ℕ) (γ : ℝ≥0) :
    Measurable (tensorCauchyPDFReal d γ) := by
  unfold tensorCauchyPDFReal
  fun_prop

/-- At unit scale `γ = 1`, `tensorCauchyPDFReal d 1 ω = ∏ j, (π * (1 + (ω j) ^ 2))⁻¹`. -/
theorem tensorCauchyPDFReal_one_apply (d : ℕ) (ω : Fin d → ℝ) :
    tensorCauchyPDFReal d 1 ω = ∏ j : Fin d, (Real.pi * (1 + (ω j) ^ 2))⁻¹ := by
  unfold tensorCauchyPDFReal
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [cauchyPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, one_pow, mul_inv, add_comm ((ω j) ^ 2) 1]

/-- The tensor-product Cauchy probability measure on `Fin d → ℝ` with scale parameter `γ : ℝ≥0`,
defined as the finite product `Measure.pi (fun _ : Fin d ↦ cauchyMeasure 0 γ)`. -/
noncomputable def tensorCauchyMeasure (d : ℕ) (γ : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ cauchyMeasure 0 γ)

/-- Definitional expansion of `tensorCauchyMeasure`. -/
theorem tensorCauchyMeasure_def (d : ℕ) (γ : ℝ≥0) :
    tensorCauchyMeasure d γ = Measure.pi (fun _ : Fin d ↦ cauchyMeasure 0 γ) := rfl

/-- `tensorCauchyMeasure d γ` is a probability measure for every `d` and `γ`. -/
instance instIsProbabilityMeasure_tensorCauchyMeasure (d : ℕ) (γ : ℝ≥0) :
    IsProbabilityMeasure (tensorCauchyMeasure d γ) := by
  unfold tensorCauchyMeasure
  infer_instance

/-- For nonzero scale `γ ≠ 0`, `tensorCauchyMeasure d γ` has Lebesgue density
`tensorCauchyPDFReal d γ`. -/
theorem tensorCauchyMeasure_eq_withDensity {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) :
    tensorCauchyMeasure d γ =
      volume.withDensity (fun ω ↦ ENNReal.ofReal (tensorCauchyPDFReal d γ ω)) := by
  have hsf : ∀ _ : Fin d, SigmaFinite (volume.withDensity (cauchyPDF 0 γ)) := fun _ ↦ by
    rw [← cauchyMeasure_of_scale_ne_zero 0 hγ]
    infer_instance
  rw [tensorCauchyMeasure_def]
  simp_rw [cauchyMeasure_of_scale_ne_zero 0 hγ]
  rw [@TauCeti.pi_withDensity (Fin d) _ (fun _ ↦ ℝ) _
    (fun _ : Fin d ↦ (volume : Measure ℝ)) _ _ (fun _ ↦ measurable_cauchyPDF 0 γ) hsf]
  have hvol : Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = volume := rfl
  have hprod :
      (fun ω : Fin d → ℝ ↦ ∏ i : Fin d, cauchyPDF 0 γ (ω i)) =
        fun ω : Fin d → ℝ ↦ ENNReal.ofReal (tensorCauchyPDFReal d γ ω) := by
    ext ω
    simp only [cauchyPDF_def, tensorCauchyPDFReal_def]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (cauchyPDF_pos 0 hγ (ω i)).le).symm
  rw [hvol, hprod]

/-- Characterization of Bochner integrability under `tensorCauchyMeasure d γ` (`γ ≠ 0`) in terms
of Lebesgue integrability against `tensorCauchyPDFReal d γ`. -/
theorem integrable_tensorCauchyMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) {g : (Fin d → ℝ) → E} :
    Integrable g (tensorCauchyMeasure d γ) ↔
      Integrable (fun ω ↦ tensorCauchyPDFReal d γ ω • g ω) := by
  have hmeas : Measurable (fun ω ↦ ENNReal.ofReal (tensorCauchyPDFReal d γ ω)) := by fun_prop
  rw [tensorCauchyMeasure_eq_withDensity hγ,
    integrable_withDensity_iff_integrable_smul' hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (tensorCauchyPDFReal_nonneg d γ ω)]

/-- Bochner integration against `tensorCauchyMeasure d γ` (`γ ≠ 0`) equals Lebesgue integration
weighted by `tensorCauchyPDFReal d γ`. -/
theorem integral_tensorCauchyMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) (g : (Fin d → ℝ) → E) :
    ∫ ω, g ω ∂tensorCauchyMeasure d γ = ∫ ω, tensorCauchyPDFReal d γ ω • g ω := by
  have hmeas : Measurable (fun ω ↦ ENNReal.ofReal (tensorCauchyPDFReal d γ ω)) := by fun_prop
  rw [tensorCauchyMeasure_eq_withDensity hγ,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (tensorCauchyPDFReal_nonneg d γ ω)]

/-- The `ℓ¹` Laplace kernel `k(x, y) = exp (-γ * ∑ j, |x j - y j|)` on `Fin d → ℝ`. -/
noncomputable def laplaceKernel (d : ℕ) (γ : ℝ≥0) (x y : Fin d → ℝ) : ℝ :=
  Real.exp (-((γ : ℝ) * ∑ j : Fin d, |x j - y j|))

/-- Definitional expansion of `laplaceKernel`. -/
theorem laplaceKernel_def (d : ℕ) (γ : ℝ≥0) (x y : Fin d → ℝ) :
    laplaceKernel d γ x y = Real.exp (-((γ : ℝ) * ∑ j : Fin d, |x j - y j|)) := rfl

/-- **Characteristic function of the tensor-product Cauchy distribution (Laplace kernel
identity).** For `γ ≠ 0`, integrating `exp (i ⟨ω, x - y⟩)` against `tensorCauchyMeasure d γ`
yields `laplaceKernel d γ x y = exp (-γ * ‖x - y‖₁)`. -/
theorem integral_exp_inner_sub_tensorCauchyMeasure {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (x y : Fin d → ℝ) :
    (∫ ω : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * ((x j : ℂ) - (y j : ℂ)))
      ∂tensorCauchyMeasure d γ) = (laplaceKernel d γ x y : ℂ) := by
  have hprod_integrand :
      (fun ω : Fin d → ℝ ↦
        Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * ((x j : ℂ) - (y j : ℂ)))) =
      fun ω : Fin d → ℝ ↦
        ∏ j : Fin d, Complex.exp (((x j - y j : ℝ) : ℂ) * (ω j : ℂ) * Complex.I) := by
    ext ω
    have hsum_mul :
        Complex.I * (∑ j : Fin d, (ω j : ℂ) * ((x j : ℂ) - (y j : ℂ))) =
        ∑ j : Fin d, ((x j - y j : ℝ) : ℂ) * (ω j : ℂ) * Complex.I := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsum_mul, Complex.exp_sum]
  rw [hprod_integrand, tensorCauchyMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (j : Fin d) (z : ℝ) ↦ Complex.exp (((x j - y j : ℝ) : ℂ) * (z : ℂ) * Complex.I))]
  have hfactor : ∀ j : Fin d,
      (∫ z : ℝ, Complex.exp (((x j - y j : ℝ) : ℂ) * (z : ℂ) * Complex.I)
        ∂cauchyMeasure 0 γ) = (Real.exp (-((γ : ℝ) * |x j - y j|)) : ℂ) := by
    intro j
    rw [TauCeti.Probability.integral_cauchyMeasure_eq 0 hγ]
    have hcomm :
        (fun z : ℝ ↦ cauchyPDFReal 0 γ z •
          Complex.exp (((x j - y j : ℝ) : ℂ) * (z : ℂ) * Complex.I)) =
        fun z : ℝ ↦ Complex.exp (((x j - y j : ℝ) : ℂ) * (z : ℂ) * Complex.I) *
          (cauchyPDFReal 0 γ z : ℂ) := by
      ext z
      rw [Complex.real_smul, mul_comm]
    rw [hcomm]
    exact TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ (x j - y j)
  simp_rw [hfactor]
  rw [← Complex.ofReal_prod, laplaceKernel_def, Complex.ofReal_inj, ← Real.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib, Finset.mul_sum]

end TensorCauchy

/-! ### Random feature space `F(ρ)` and mixed-smoothness Sobolev norm `H^p_mix(ℝ^d)` -/

section FeatureSpaceAndSobolev

/-- The density ratio `α(ω) = fHat(ω) / ρ(ω)` with respect to `tensorCauchyPDFReal d γ`. -/
noncomputable def featureRatio (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ)
    (ω : Fin d → ℝ) : ℂ :=
  fHat ω / (tensorCauchyPDFReal d γ ω : ℂ)

/-- Definitional expansion of `featureRatio`. -/
theorem featureRatio_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (ω : Fin d → ℝ) :
    featureRatio d γ fHat ω = fHat ω / (tensorCauchyPDFReal d γ ω : ℂ) := rfl

/-- Squared `ρ`-norm `‖f‖_ρ² = E_{ω ~ ρ}[|fHat(ω) / ρ(ω)|²]`. -/
noncomputable def rhoNormSq (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) : ℝ :=
  ∫ ω : Fin d → ℝ, ‖featureRatio d γ fHat ω‖ ^ 2 ∂tensorCauchyMeasure d γ

/-- Definitional expansion of `rhoNormSq`. -/
theorem rhoNormSq_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) :
    rhoNormSq d γ fHat =
      ∫ ω : Fin d → ℝ, ‖featureRatio d γ fHat ω‖ ^ 2 ∂tensorCauchyMeasure d γ := rfl

/-- Nonnegativity of `rhoNormSq`. -/
theorem rhoNormSq_nonneg (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) :
    0 ≤ rhoNormSq d γ fHat :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The `ρ`-norm `‖f‖_ρ = √(‖f‖_ρ²)`. -/
noncomputable def rhoNorm (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) : ℝ :=
  Real.sqrt (rhoNormSq d γ fHat)

/-- Definitional expansion of `rhoNorm`. -/
theorem rhoNorm_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) :
    rhoNorm d γ fHat = Real.sqrt (rhoNormSq d γ fHat) := rfl

/-- `rhoNorm` squared recovers `rhoNormSq`. -/
@[simp, grind =]
theorem rhoNorm_sq (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) :
    rhoNorm d γ fHat ^ 2 = rhoNormSq d γ fHat :=
  Real.sq_sqrt (rhoNormSq_nonneg d γ fHat)

/-- Nonnegativity of `rhoNorm`. -/
theorem rhoNorm_nonneg (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) :
    0 ≤ rhoNorm d γ fHat :=
  Real.sqrt_nonneg _

/-- A function `f : (Fin d → ℝ) → ℂ` belonging to the Cauchy random feature RKHS `F(ρ)` with
Fourier density `fourierDensity` and finite `ρ`-norm `E_{ω ~ ρ}[|α(ω)|²] < ∞`. -/
structure CauchyFeatureSpec (d : ℕ) (γ : ℝ≥0) where
  /-- Pointwise evaluation of the target function. -/
  toFun : (Fin d → ℝ) → ℂ
  /-- Fourier density `fHat(ω)`. -/
  fourierDensity : (Fin d → ℝ) → ℂ
  /-- Measurability of the Fourier density `fHat`. -/
  measurable_fourierDensity : Measurable fourierDensity
  /-- Square-integrability of `α(ω) = fHat(ω) / ρ(ω)` under `tensorCauchyMeasure d γ`. -/
  integrable_ratio_sq :
    Integrable (fun ω ↦ ‖featureRatio d γ fourierDensity ω‖ ^ 2) (tensorCauchyMeasure d γ)
  /-- Fourier integral representation `f(x) = E_{ω ~ ρ}[α(ω) exp(i ⟨ω, x⟩)]`. -/
  repr_eq : ∀ x : Fin d → ℝ,
    toFun x = ∫ ω : Fin d → ℝ,
      featureRatio d γ fourierDensity ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
      ∂tensorCauchyMeasure d γ

instance instCoeFunCauchyFeatureSpec (d : ℕ) (γ : ℝ≥0) :
    CoeFun (CauchyFeatureSpec d γ) (fun _ ↦ (Fin d → ℝ) → ℂ) where
  coe f := f.toFun

/-- Measurability of `featureRatio d γ f.fourierDensity` for `f : CauchyFeatureSpec d γ`. -/
@[fun_prop]
theorem measurable_featureRatio {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) :
    Measurable (featureRatio d γ f.fourierDensity) :=
  f.measurable_fourierDensity.div
    (Complex.measurable_ofReal.comp (measurable_tensorCauchyPDFReal d γ))

/-- Integrability of `featureRatio d γ f.fourierDensity` under `tensorCauchyMeasure d γ`. -/
theorem integrable_featureRatio {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) :
    Integrable (featureRatio d γ f.fourierDensity) (tensorCauchyMeasure d γ) := by
  refine ((integrable_const (1 : ℝ)).add f.integrable_ratio_sq).mono'
    (measurable_featureRatio f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖featureRatio d γ f.fourierDensity ω‖ - 1)]

/-- Squared Sobolev norm of mixed smoothness `‖f‖_{H^p_mix(ℝ^d)}² =
∫_{ℝ^d} ‖fHat(ω)‖² ∏_{j=1}^d (1 + ω_j²)^p dω`. -/
noncomputable def mixedSobolevNormSq (d : ℕ) (p : ℝ) (fHat : (Fin d → ℝ) → ℂ) : ℝ :=
  ∫ ω : Fin d → ℝ, ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2) ^ p

/-- Definitional expansion of `mixedSobolevNormSq`. -/
theorem mixedSobolevNormSq_def (d : ℕ) (p : ℝ) (fHat : (Fin d → ℝ) → ℂ) :
    mixedSobolevNormSq d p fHat =
      ∫ ω : Fin d → ℝ, ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2) ^ p := rfl

private lemma norm_featureRatio_sq_mul_pdf {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (fHat : (Fin d → ℝ) → ℂ) (ω : Fin d → ℝ) :
    tensorCauchyPDFReal d γ ω • ‖featureRatio d γ fHat ω‖ ^ 2 =
      ‖fHat ω‖ ^ 2 / tensorCauchyPDFReal d γ ω := by
  have hpos := tensorCauchyPDFReal_pos hγ ω
  rw [featureRatio_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    smul_eq_mul, div_pow]
  field_simp [hpos.ne']

/-- For `γ ≠ 0`, the squared `ρ`-norm equals the Lebesgue integral of
`‖fHat ω‖ ^ 2 / tensorCauchyPDFReal d γ ω`. -/
theorem rhoNormSq_eq_integral_div {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (fHat : (Fin d → ℝ) → ℂ) :
    rhoNormSq d γ fHat = ∫ ω : Fin d → ℝ, ‖fHat ω‖ ^ 2 / tensorCauchyPDFReal d γ ω := by
  rw [rhoNormSq_def, integral_tensorCauchyMeasure_eq hγ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact norm_featureRatio_sq_mul_pdf hγ fHat ω

/-- At unit scale `γ = 1`, `rhoNormSq d 1 fHat = π ^ d * mixedSobolevNormSq d 1 fHat`. -/
theorem rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one (d : ℕ) (fHat : (Fin d → ℝ) → ℂ) :
    rhoNormSq d 1 fHat = Real.pi ^ d * mixedSobolevNormSq d 1 fHat := by
  rw [rhoNormSq_eq_integral_div one_ne_zero, mixedSobolevNormSq_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [tensorCauchyPDFReal_one_apply, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have hprod :
      (∏ j : Fin d, ((Real.pi * (1 + (ω j) ^ 2))⁻¹)⁻¹) =
        Real.pi ^ d * ∏ j : Fin d, (1 + (ω j) ^ 2) ^ (1 : ℝ) := by
    simp only [inv_inv, Real.rpow_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  ring

private lemma inv_tensorCauchyPDFReal_le_max_pow_mul_prod {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (ω : Fin d → ℝ) :
    (tensorCauchyPDFReal d γ ω)⁻¹ ≤
      max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d * ∏ j : Fin d, (1 + (ω j) ^ 2) := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  rw [tensorCauchyPDFReal_def, ← Finset.prod_inv_distrib]
  have hfactor : ∀ j : Fin d, (cauchyPDFReal 0 γ (ω j))⁻¹ ≤
      max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) * (1 + (ω j) ^ 2) := fun j ↦ by
    have heq : (cauchyPDFReal 0 γ (ω j))⁻¹ =
        Real.pi * (γ : ℝ) + Real.pi / (γ : ℝ) * (ω j) ^ 2 := by
      rw [cauchyPDFReal_def]; field_simp [Real.pi_ne_zero, hγpos.ne']; ring
    have h1 := le_max_right (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ))
    have h2 := mul_le_mul_of_nonneg_right
      (le_max_left (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ))) (sq_nonneg (ω j))
    linarith
  calc
    (∏ j : Fin d, (cauchyPDFReal 0 γ (ω j))⁻¹) ≤
        ∏ j : Fin d, (max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) * (1 + (ω j) ^ 2)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (cauchyPDF_pos 0 hγ (ω j)).le)
        fun j _ ↦ hfactor j
    _ = max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d * ∏ j : Fin d, (1 + (ω j) ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every Fourier density with finite first-order mixed Sobolev norm has square-integrable
`featureRatio` under `tensorCauchyMeasure d γ` whenever `γ ≠ 0`. -/
theorem integrable_featureRatio_sq_of_mixedSobolev_one {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    {fHat : (Fin d → ℝ) → ℂ}
    (hint : Integrable (fun ω : Fin d → ℝ ↦ ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2))) :
    Integrable (fun ω ↦ ‖featureRatio d γ fHat ω‖ ^ 2) (tensorCauchyMeasure d γ) := by
  rw [integrable_tensorCauchyMeasure_iff hγ]
  have hcongr :
      (fun ω : Fin d → ℝ ↦ tensorCauchyPDFReal d γ ω • ‖featureRatio d γ fHat ω‖ ^ 2) =
        fun ω : Fin d → ℝ ↦ (‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2)) *
          ((∏ j : Fin d, (1 + (ω j) ^ 2))⁻¹ * (tensorCauchyPDFReal d γ ω)⁻¹) := by
    ext ω
    have hprod_pos : 0 < ∏ j : Fin d, (1 + (ω j) ^ 2) := Finset.prod_pos fun _ _ ↦ by positivity
    rw [norm_featureRatio_sq_mul_pdf hγ, div_eq_mul_inv]; field_simp [hprod_pos.ne']
  rw [hcongr]
  have hpoly : Measurable (fun ω : Fin d → ℝ ↦ ∏ j : Fin d, (1 + (ω j) ^ 2)) := by fun_prop
  have hw_meas := hpoly.inv.mul (measurable_tensorCauchyPDFReal d γ).inv
  refine (hint.mul_const (max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d)).mono'
    (hint.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hprod_pos : 0 < ∏ j : Fin d, (1 + (ω j) ^ 2) := Finset.prod_pos fun _ _ ↦ by positivity
  have hw_nonneg : 0 ≤ (∏ j : Fin d, (1 + (ω j) ^ 2))⁻¹ * (tensorCauchyPDFReal d γ ω)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hprod_pos.le) (inv_nonneg.mpr (tensorCauchyPDFReal_pos hγ ω).le)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ‖fHat ω‖) hprod_pos.le) hw_nonneg),
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖fHat ω‖)
  calc
    (∏ j : Fin d, (1 + (ω j) ^ 2)) *
        ((∏ j : Fin d, (1 + (ω j) ^ 2))⁻¹ * (tensorCauchyPDFReal d γ ω)⁻¹)
      = (tensorCauchyPDFReal d γ ω)⁻¹ := by field_simp [hprod_pos.ne']
    _ ≤ max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d * ∏ j : Fin d, (1 + (ω j) ^ 2) :=
      inv_tensorCauchyPDFReal_le_max_pow_mul_prod hγ ω
    _ = (∏ j : Fin d, (1 + (ω j) ^ 2)) *
        max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d := mul_comm _ _

/-- **Comparison between the Cauchy RKHS norm and mixed-smoothness Sobolev norm.**
For `γ ≠ 0` and any Fourier density `fHat` with finite `H¹_mix(ℝ^d)` norm,
`‖f‖_ρ² ≤ ‖f‖_{H¹_mix}² * max(π / γ, π * γ) ^ d`. -/
theorem rhoNormSq_le_mixedSobolevNormSq_mul_max_pow {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    {fHat : (Fin d → ℝ) → ℂ}
    (hint : Integrable (fun ω : Fin d → ℝ ↦ ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2))) :
    rhoNormSq d γ fHat ≤
      mixedSobolevNormSq d 1 fHat * max (Real.pi / (γ : ℝ)) (Real.pi * (γ : ℝ)) ^ d := by
  have hint_div : Integrable (fun ω : Fin d → ℝ ↦ ‖fHat ω‖ ^ 2 / tensorCauchyPDFReal d γ ω) :=
    ((integrable_tensorCauchyMeasure_iff hγ).mp
      (integrable_featureRatio_sq_of_mixedSobolev_one hγ hint)).congr
      (Filter.Eventually.of_forall fun ω ↦ norm_featureRatio_sq_mul_pdf hγ fHat ω)
  have hrpow :
      (fun ω : Fin d → ℝ ↦ ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2) ^ (1 : ℝ)) =
        fun ω : Fin d → ℝ ↦ ‖fHat ω‖ ^ 2 * ∏ j : Fin d, (1 + (ω j) ^ 2) := by
    ext ω; simp [Real.rpow_one]
  rw [rhoNormSq_eq_integral_div hγ, mixedSobolevNormSq_def, hrpow, ← integral_mul_const]
  refine integral_mono hint_div (hint.mul_const _) fun ω ↦ ?_
  rw [div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖fHat ω‖)
  simpa [mul_comm] using inv_tensorCauchyPDFReal_le_max_pow_mul_prod hγ ω

end FeatureSpaceAndSobolev

/-! ### Truncated density ratio, best random feature model, and truncation bias -/

section TruncationAndBestRFModel

/-- Lower-tail truncation `α_{≤ T}(ω) = α(ω) · 1_{‖α(ω)‖ ≤ T}` of `featureRatio d γ fHat`. -/
noncomputable def truncLe (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (ω : Fin d → ℝ) : ℂ :=
  if ‖featureRatio d γ fHat ω‖ ≤ T then featureRatio d γ fHat ω else 0

/-- Unapplied definitional expansion of `truncLe`. -/
theorem truncLe_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) :
    truncLe d γ fHat T =
      fun ω ↦ if ‖featureRatio d γ fHat ω‖ ≤ T then featureRatio d γ fHat ω else 0 := rfl

/-- Pointwise evaluation of `truncLe`. -/
@[simp, grind =]
theorem truncLe_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) (ω : Fin d → ℝ) :
    truncLe d γ fHat T ω =
      if ‖featureRatio d γ fHat ω‖ ≤ T then featureRatio d γ fHat ω else 0 := rfl

/-- Upper-tail truncation `α_{> T}(ω) = α(ω) · 1_{‖α(ω)‖ > T}` of `featureRatio d γ fHat`. -/
noncomputable def truncGt (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (ω : Fin d → ℝ) : ℂ :=
  if T < ‖featureRatio d γ fHat ω‖ then featureRatio d γ fHat ω else 0

/-- Unapplied definitional expansion of `truncGt`. -/
theorem truncGt_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) :
    truncGt d γ fHat T =
      fun ω ↦ if T < ‖featureRatio d γ fHat ω‖ then featureRatio d γ fHat ω else 0 := rfl

/-- Pointwise evaluation of `truncGt`. -/
@[simp, grind =]
theorem truncGt_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) (ω : Fin d → ℝ) :
    truncGt d γ fHat T ω =
      if T < ‖featureRatio d γ fHat ω‖ then featureRatio d γ fHat ω else 0 := rfl

/-- Decomposition `α_{≤ T}(ω) + α_{> T}(ω) = α(ω)` into bounded and tail parts. -/
theorem truncLe_add_truncGt (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (ω : Fin d → ℝ) :
    truncLe d γ fHat T ω + truncGt d γ fHat T ω = featureRatio d γ fHat ω := by
  simp only [truncLe_apply, truncGt_apply]
  by_cases h : ‖featureRatio d γ fHat ω‖ ≤ T
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Pointwise bound `‖truncLe d γ fHat T ω‖ ≤ T` whenever `0 ≤ T`. -/
theorem norm_truncLe_le_of_nonneg {d : ℕ} {γ : ℝ≥0} (fHat : (Fin d → ℝ) → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (ω : Fin d → ℝ) : ‖truncLe d γ fHat T ω‖ ≤ T := by
  rw [truncLe_apply]; split_ifs with h <;> simp [h, hT]

/-- Pointwise contraction `‖truncLe d γ fHat T ω‖ ≤ ‖featureRatio d γ fHat ω‖`. -/
theorem norm_truncLe_le_norm (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (ω : Fin d → ℝ) : ‖truncLe d γ fHat T ω‖ ≤ ‖featureRatio d γ fHat ω‖ := by
  rw [truncLe_apply]; split_ifs <;> simp

/-- Pointwise contraction `‖truncGt d γ fHat T ω‖ ≤ ‖featureRatio d γ fHat ω‖`. -/
theorem norm_truncGt_le_norm (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (ω : Fin d → ℝ) : ‖truncGt d γ fHat T ω‖ ≤ ‖featureRatio d γ fHat ω‖ := by
  rw [truncGt_apply]; split_ifs <;> simp

/-- Measurability of `truncLe` for `f : CauchyFeatureSpec d γ`. -/
@[fun_prop]
theorem measurable_truncLe {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) (T : ℝ) :
    Measurable (truncLe d γ f.fourierDensity T) := by
  rw [truncLe_def]
  exact Measurable.ite (measurableSet_le (measurable_featureRatio f).norm measurable_const)
    (measurable_featureRatio f) measurable_const

/-- Measurability of `truncGt` for `f : CauchyFeatureSpec d γ`. -/
@[fun_prop]
theorem measurable_truncGt {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) (T : ℝ) :
    Measurable (truncGt d γ f.fourierDensity T) := by
  rw [truncGt_def]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_featureRatio f).norm)
    (measurable_featureRatio f) measurable_const

private lemma norm_exp_inner_eq_one {d : ℕ} (ω x : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))‖ = 1 := by
  have hcast : (∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)) = ((∑ j : Fin d, ω j * x j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_exp_I_mul_ofReal]

private lemma measurable_exp_inner {d : ℕ} (x : Fin d → ℝ) :
    Measurable (fun ω : Fin d → ℝ ↦
      Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))) := by fun_prop

/-- Integrability of the truncated random feature integrand under `tensorCauchyMeasure d γ`. -/
theorem integrable_truncLe_mul_exp {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) (T : ℝ)
    (x : Fin d → ℝ) :
    Integrable (fun ω : Fin d → ℝ ↦ truncLe d γ f.fourierDensity T ω *
      Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)))
      (tensorCauchyMeasure d γ) := by
  refine (integrable_featureRatio f).norm.mono'
    ((measurable_truncLe f T).mul (measurable_exp_inner x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_exp_inner_eq_one, mul_one]
  exact norm_truncLe_le_norm d γ f.fourierDensity T ω

/-- The empirical best random feature model
`f^*(x) = N⁻¹ ∑_{k=1}^N α_{≤ T}(ω_k) exp(i ⟨ω_k, x⟩)` constructed from `N` sampled features. -/
noncomputable def bestRFModel (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) (x : Fin d → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : Fin N,
    truncLe d γ fHat T (ωs k) * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ))

/-- Unapplied definitional expansion of `bestRFModel`. -/
theorem bestRFModel_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) (N : ℕ) :
    bestRFModel d γ fHat T N = fun ωs x ↦ (N : ℂ)⁻¹ * ∑ k : Fin N,
      truncLe d γ fHat T (ωs k) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ)) := rfl

/-- Pointwise evaluation of `bestRFModel`. -/
@[simp, grind =]
theorem bestRFModel_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) (x : Fin d → ℝ) :
    bestRFModel d γ fHat T N ωs x = (N : ℂ)⁻¹ * ∑ k : Fin N,
      truncLe d γ fHat T (ωs k) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ)) := rfl

/-- Expected best random feature model
`E_{ω ~ ρ}[α_{≤ T}(ω) exp(i ⟨ω, x⟩)]` at evaluation point `x`. -/
noncomputable def expectedBestRFModel (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ)
    (T : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∫ ω : Fin d → ℝ,
    truncLe d γ fHat T ω * Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
    ∂tensorCauchyMeasure d γ

/-- Unapplied definitional expansion of `expectedBestRFModel`. -/
theorem expectedBestRFModel_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ) :
    expectedBestRFModel d γ fHat T = fun x ↦ ∫ ω : Fin d → ℝ,
      truncLe d γ fHat T ω * Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
      ∂tensorCauchyMeasure d γ := rfl

/-- Pointwise evaluation of `expectedBestRFModel`. -/
@[simp, grind =]
theorem expectedBestRFModel_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ)
    (T : ℝ) (x : Fin d → ℝ) :
    expectedBestRFModel d γ fHat T x = ∫ ω : Fin d → ℝ,
      truncLe d γ fHat T ω * Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
      ∂tensorCauchyMeasure d γ := rfl

/-- Under `N` independent draws from `tensorCauchyMeasure d γ` (`N ≠ 0`), the expectation of
`bestRFModel` equals `expectedBestRFModel`. -/
theorem integral_bestRFModel_eq_expectedBestRFModel {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) (T : ℝ) {N : ℕ} (hN : N ≠ 0) (x : Fin d → ℝ) :
    (∫ ωs : Fin N → Fin d → ℝ, bestRFModel d γ f.fourierDensity T N ωs x
      ∂Measure.pi (fun _ : Fin N ↦ tensorCauchyMeasure d γ)) =
        expectedBestRFModel d γ f.fourierDensity T x := by
  set g : (Fin d → ℝ) → ℂ := fun ω ↦
    truncLe d γ f.fourierDensity T ω * Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
  have hg_int : Integrable g (tensorCauchyMeasure d γ) := integrable_truncLe_mul_exp f T x
  have hmp : ∀ k : Fin N, MeasurePreserving (Function.eval k)
      (Measure.pi (fun _ : Fin N ↦ tensorCauchyMeasure d γ)) (tensorCauchyMeasure d γ) :=
    fun k ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ tensorCauchyMeasure d γ) k
  simp only [bestRFModel_apply]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (f := fun (k : Fin N) (ωs : Fin N → Fin d → ℝ) ↦ g (ωs k))
      fun _ _ ↦ integrable_comp_eval hg_int]
  have hterm : ∀ k : Fin N,
      (∫ ωs : Fin N → Fin d → ℝ, g (ωs k)
        ∂Measure.pi (fun _ : Fin N ↦ tensorCauchyMeasure d γ)) =
          expectedBestRFModel d γ f.fourierDensity T x := fun k ↦ by
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      (by rw [(hmp k).map_eq]; exact hg_int.aestronglyMeasurable),
      (hmp k).map_eq, expectedBestRFModel_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

/-- Unsquared truncation bias bound `‖f(x) - E[f^*(x)]‖ ≤ ‖f‖_ρ² / T` for `T > 0`. -/
theorem norm_sub_expectedBestRFModel_le {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) {T : ℝ} (hT : 0 < T) (x : Fin d → ℝ) :
    ‖f x - expectedBestRFModel d γ f.fourierDensity T x‖ ≤
      rhoNormSq d γ f.fourierDensity / T := by
  set e : (Fin d → ℝ) → ℂ := fun ω ↦ Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))
  have h_full_int :
      Integrable (fun ω ↦ featureRatio d γ f.fourierDensity ω * e ω)
        (tensorCauchyMeasure d γ) := by
    refine (integrable_featureRatio f).norm.mono'
      ((measurable_featureRatio f).mul (measurable_exp_inner x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_exp_inner_eq_one, mul_one]
  have h_le_int := integrable_truncLe_mul_exp f T x
  have h_gt_int :
      Integrable (fun ω ↦ truncGt d γ f.fourierDensity T ω * e ω) (tensorCauchyMeasure d γ) := by
    refine (integrable_featureRatio f).norm.mono'
      ((measurable_truncGt f T).mul (measurable_exp_inner x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_exp_inner_eq_one, mul_one]
    exact norm_truncGt_le_norm d γ f.fourierDensity T ω
  have hsub : f x - expectedBestRFModel d γ f.fourierDensity T x =
      ∫ ω : Fin d → ℝ, truncGt d γ f.fourierDensity T ω * e ω ∂tensorCauchyMeasure d γ := by
    rw [f.repr_eq x, expectedBestRFModel_apply, ← integral_sub h_full_int h_le_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsplit := truncLe_add_truncGt d γ f.fourierDensity T ω
    linear_combination -hsplit * e ω
  rw [hsub]
  calc
    ‖∫ ω : Fin d → ℝ, truncGt d γ f.fourierDensity T ω * e ω ∂tensorCauchyMeasure d γ‖
      ≤ ∫ ω : Fin d → ℝ, ‖truncGt d γ f.fourierDensity T ω * e ω‖ ∂tensorCauchyMeasure d γ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω : Fin d → ℝ, ‖featureRatio d γ f.fourierDensity ω‖ ^ 2 / T
          ∂tensorCauchyMeasure d γ := by
      refine integral_mono h_gt_int.norm (f.integrable_ratio_sq.div_const T) fun ω ↦ ?_
      rw [norm_mul, norm_exp_inner_eq_one, mul_one, truncGt_apply]
      split_ifs with hgt
      · rw [le_div_iff₀ hT]; nlinarith [norm_nonneg (featureRatio d γ f.fourierDensity ω)]
      · rw [norm_zero]; exact div_nonneg (sq_nonneg _) hT.le
    _ = rhoNormSq d γ f.fourierDensity / T := by rw [integral_div, rhoNormSq_def]

/-- **Squared truncation bias bound for the expected best random feature model.**
For `f : CauchyFeatureSpec d γ`, `0 < T`, and `x : Fin d → ℝ`,
`‖f(x) - E[f^*(x)]‖² ≤ ‖f‖_ρ⁴ / T²`. -/
theorem norm_sub_expectedBestRFModel_sq_le {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) {T : ℝ} (hT : 0 < T) (x : Fin d → ℝ) :
    ‖f x - expectedBestRFModel d γ f.fourierDensity T x‖ ^ 2 ≤
      rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 := by
  calc
    ‖f x - expectedBestRFModel d γ f.fourierDensity T x‖ ^ 2
      ≤ (rhoNormSq d γ f.fourierDensity / T) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_expectedBestRFModel_le f hT x) 2
    _ = rhoNormSq d γ f.fourierDensity ^ 2 / T ^ 2 := div_pow _ _ 2

end TruncationAndBestRFModel

end Papers.arxiv_2503_00300
