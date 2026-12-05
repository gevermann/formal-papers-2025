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

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Papers.arxiv_2504_17820.SingleSource
public import TauCeti.Probability.Independence.Sup

import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Two-Source Equal-Variance Normalization, Orthogonal Noise, and Fusion Matrix

Formalizes the first half of Section *"Combining different information sources"* (Eqs. (5)–(12.5))
of Dorje C. Brody and Tomooki Yuasa, *How fake news can turn against its spreader*
(`arXiv:2504.17820v1`).

## Main declarations

- `Papers.arxiv_2504_17820.twoSource_equal_variance_rescaling`: variance normalization for two
  Gaussian signal-plus-noise channels without changing the generated σ-algebra.
- `Papers.arxiv_2504_17820.auxNoise`, `Papers.arxiv_2504_17820.auxSignalRate`,
  `Papers.arxiv_2504_17820.auxChannel`,
  `Papers.arxiv_2504_17820.auxNoise_hasLaw_and_indepFun`: Gram-Schmidt noise orthogonalization
  and auxiliary channel representation.
- `Papers.arxiv_2504_17820.combinedSNR`, `Papers.arxiv_2504_17820.disinfoShiftCoeff1`,
  `Papers.arxiv_2504_17820.disinfoShiftCoeff2`, `Papers.arxiv_2504_17820.combinedNoise`,
  `Papers.arxiv_2504_17820.combinedChannel`, `Papers.arxiv_2504_17820.pureNoiseResidual`,
  `Papers.arxiv_2504_17820.fusionMatrix`, `Papers.arxiv_2504_17820.fusionMatrixInv`:
  sufficient-statistic channel fusion, pure-noise residual, and invertible `2 × 2` linear map.
- `Papers.arxiv_2504_17820.combinedChannel_eq_singleChannel`,
  `Papers.arxiv_2504_17820.combinedNoise_hasLaw`,
  `Papers.arxiv_2504_17820.combinedNoise_hasLaw_and_indepFun_pureNoiseResidual`: single-source
  equivalence, Gaussian noise law `N(0, v)`, and independence of `(X, ε)` from the pure-noise
  residual `δ`.

## Source correspondence

- `FN_Reversal.tex` Eqs. (5)–(8) (lines 210–249): `auxNoise`, `auxSignalRate`, `auxChannel`,
  `eq_add_mul_auxNoise`, `eq_add_mul_auxChannel`, `auxChannel_eq_singleChannel`.
- `FN_Reversal.tex` Eqs. (9)–(12.5) (lines 252–305): `pureNoiseResidual`, `combinedNoise`,
  `combinedSNR`, `combinedChannel`, `fusionMatrix`, `fusionMatrixInv`, `det_fusionMatrix`,
  `fusionMatrixInv_mul_fusionMatrix`, `fusionMatrix_mul_fusionMatrixInv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_17820

/-- Positivity of `1 - ρ^2` when `|ρ| < 1`. -/
theorem one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg ρ]

/-- Nonnegativity of the quadratic form `σ₁^2 - 2 * ρ * σ₁ * σ₂ + σ₂^2` when `|ρ| < 1`. -/
theorem quad_nonneg_of_abs_lt_one (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    0 ≤ σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hid : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 =
      (σ₁ - ρ * σ₂) ^ 2 + (1 - ρ ^ 2) * σ₂ ^ 2 := by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg h1.le (sq_nonneg _))

/-- Strict positivity of `σ₁^2 - 2 * ρ * σ₁ * σ₂ + σ₂^2` when `|ρ| < 1` and
`σ₁ ≠ 0 ∨ σ₂ ≠ 0`. -/
theorem quad_pos_of_abs_lt_one {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) : 0 < σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  rcases hσ with hσ₁ | hσ₂
  · have hid : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 =
        (σ₂ - ρ * σ₁) ^ 2 + (1 - ρ ^ 2) * σ₁ ^ 2 := by ring
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1 (sq_pos_of_ne_zero hσ₁))
  · have hid : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 =
        (σ₁ - ρ * σ₂) ^ 2 + (1 - ρ ^ 2) * σ₂ ^ 2 := by ring
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1 (sq_pos_of_ne_zero hσ₂))

section GaussianPairHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Equality of generated σ-algebras `comap f = comap g` under mutually inverse measurable
maps `φ` and `ψ`. -/
theorem comap_pair_eq_of_linear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) (φ : α → β) (ψ : β → α)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hfg : g = φ ∘ f) (hgf : f = ψ ∘ g) :
    MeasurableSpace.comap f inferInstance = MeasurableSpace.comap g inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [hgf, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hψ.comap_le
  · rw [hfg, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le

private lemma linearComb_clm (a b : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, ∀ p : ℝ × ℝ, L p = a * p.1 + b * p.2 := by
  refine ⟨a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ, fun p ↦ ?_⟩
  simp [smul_eq_mul]

/-- A pair of linear combinations of a bivariate Gaussian vector `(ε₁, ε₂)` has a joint Gaussian
law. -/
theorem hasGaussianLaw_pair_linearComb {ε₁ ε₂ : Ω → ℝ}
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P) (a₁ b₁ a₂ b₂ : ℝ) :
    HasGaussianLaw (fun ω ↦ (a₁ * ε₁ ω + b₁ * ε₂ ω, a₂ * ε₁ ω + b₂ * ε₂ ω)) P := by
  obtain ⟨L₁, hL₁⟩ := linearComb_clm a₁ b₁
  obtain ⟨L₂, hL₂⟩ := linearComb_clm a₂ b₂
  have hmap := hε.map (L₁.prod L₂)
  refine hmap.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [Function.comp_apply, hL₁, hL₂]

/-- Bilinear covariance expansion for two linear combinations of equal-variance `L²` variables
with correlation `ρ`. -/
theorem cov_linearComb {ε₁ ε₂ : Ω → ℝ} (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P)
    [IsFiniteMeasure P] {v ρ : ℝ}
    (hv₁ : Var[ε₁; P] = v) (hv₂ : Var[ε₂; P] = v) (hcov : cov[ε₁, ε₂; P] = ρ * v)
    (hε₁m : AEMeasurable ε₁ P) (hε₂m : AEMeasurable ε₂ P) (a₁ b₁ a₂ b₂ : ℝ) :
    cov[fun ω ↦ a₁ * ε₁ ω + b₁ * ε₂ ω, fun ω ↦ a₂ * ε₁ ω + b₂ * ε₂ ω; P] =
      (a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * ρ + b₁ * b₂) * v := by
  have hadd1 := covariance_add_left (h₁.const_mul a₁) (h₂.const_mul b₁)
    (show MemLp (fun ω ↦ a₂ * ε₁ ω + b₂ * ε₂ ω) 2 P from (h₁.const_mul a₂).add (h₂.const_mul b₂))
  have hadd2 : ∀ (Z : Ω → ℝ), MemLp Z 2 P →
      cov[Z, fun ω ↦ a₂ * ε₁ ω + b₂ * ε₂ ω; P] =
        a₂ * cov[Z, ε₁; P] + b₂ * cov[Z, ε₂; P] := by
    intro Z hZ
    rw [show (fun ω ↦ a₂ * ε₁ ω + b₂ * ε₂ ω) = (fun ω ↦ a₂ * ε₁ ω) + (fun ω ↦ b₂ * ε₂ ω)
        from rfl,
      covariance_add_right hZ (h₁.const_mul a₂) (h₂.const_mul b₂),
      covariance_const_mul_right, covariance_const_mul_right]
  change cov[(fun ω ↦ a₁ * ε₁ ω) + (fun ω ↦ b₁ * ε₂ ω),
      fun ω ↦ a₂ * ε₁ ω + b₂ * ε₂ ω; P] = _
  rw [hadd1, hadd2 _ (h₁.const_mul a₁), hadd2 _ (h₂.const_mul b₁),
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_self hε₁m, covariance_self hε₂m,
    covariance_comm ε₂ ε₁, hv₁, hv₂, hcov]
  ring

/-- Quadratic variance expansion for a linear combination `a * ε₁ + b * ε₂` of equal-variance
`L²` variables with correlation `ρ`. -/
theorem var_linearComb {ε₁ ε₂ : Ω → ℝ} (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P)
    [IsFiniteMeasure P] {v ρ : ℝ}
    (hv₁ : Var[ε₁; P] = v) (hv₂ : Var[ε₂; P] = v) (hcov : cov[ε₁, ε₂; P] = ρ * v)
    (a b : ℝ) :
    Var[fun ω ↦ a * ε₁ ω + b * ε₂ ω; P] = (a ^ 2 + 2 * ρ * a * b + b ^ 2) * v := by
  rw [variance_fun_add (h₁.const_mul a) (h₂.const_mul b),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, hv₁, hv₂, hcov]
  ring

/-- Zero expectation of a linear combination of zero-mean integrable random variables. -/
theorem integral_linearComb {ε₁ ε₂ : Ω → ℝ} (h₁ : Integrable ε₁ P) (h₂ : Integrable ε₂ P)
    (hm₁ : P[ε₁] = 0) (hm₂ : P[ε₂] = 0) (a b : ℝ) :
    P[fun ω ↦ a * ε₁ ω + b * ε₂ ω] = 0 := by
  rw [integral_add (h₁.const_mul a) (h₂.const_mul b),
    integral_const_mul, integral_const_mul, hm₁, hm₂]
  ring

end GaussianPairHelpers

/-! ### 1. Equal-Variance Rescaling and Orthogonal Noise Decomposition -/

section RescalingAndAux

variable {Ω : Type*}

/-- Rescaling a single-source channel `singleChannel σ X ε` by `c` rescales both the SNR `σ`
and the noise `ε` by `c` (`FN_Reversal.tex` lines 218–222). -/
theorem singleChannel_div (σ c : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    singleChannel σ X ε ω / c =
      singleChannel (σ / c) X (fun ω' ↦ ε ω' / c) ω := by
  simp only [singleChannel_apply]
  ring

/-- Dividing a centered Gaussian random variable `ε ~ N(0, v)` (`0 < v`) by `√v` yields a
standard Gaussian `N(0, 1)` variable with mean `0` and variance `1`. -/
theorem hasLaw_div_sqrt_gaussianReal_one {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ε : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hε : HasLaw ε (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ ε ω / Real.sqrt (v : ℝ)) (gaussianReal 0 1) P ∧
      P[fun ω ↦ ε ω / Real.sqrt (v : ℝ)] = 0 ∧
      Var[fun ω ↦ ε ω / Real.sqrt (v : ℝ); P] = 1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hlaw : HasLaw (fun ω ↦ ε ω / Real.sqrt (v : ℝ)) (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hε (Real.sqrt (v : ℝ))
    have hvar : v / NNReal.mk (Real.sqrt (v : ℝ) ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
      ext
      simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, Real.sq_sqrt hv_pos.le]
      exact div_self hv_pos.ne'
    simpa only [zero_div, hvar] using hdiv
  refine ⟨hlaw, ?_, ?_⟩
  · rw [hlaw.integral_eq, integral_id_gaussianReal]
  · rw [hlaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-- Equal-variance normalization (`FN_Reversal.tex` lines 218–222): dividing two channels
`ξᵢ = singleChannel σᵢ X εᵢ` (`εᵢ ~ N(0, vᵢ)`, `0 < vᵢ`) by `√vᵢ` yields unit-variance
normal noises while preserving the joint observation σ-algebra. -/
theorem twoSource_equal_variance_rescaling {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X ε₁ ε₂ : Ω → ℝ) (σ₁ σ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hε₁ : HasLaw ε₁ (gaussianReal 0 v₁) P) (hε₂ : HasLaw ε₂ (gaussianReal 0 v₂) P) :
    let ξ₁ := singleChannel σ₁ X ε₁
    let ξ₂ := singleChannel σ₂ X ε₂
    let s₁ := Real.sqrt (v₁ : ℝ)
    let s₂ := Real.sqrt (v₂ : ℝ)
    (∀ ω, ξ₁ ω / s₁ = singleChannel (σ₁ / s₁) X (fun ω' ↦ ε₁ ω' / s₁) ω) ∧
      (∀ ω, ξ₂ ω / s₂ = singleChannel (σ₂ / s₂) X (fun ω' ↦ ε₂ ω' / s₂) ω) ∧
      HasLaw (fun ω ↦ ε₁ ω / s₁) (gaussianReal 0 1) P ∧
      HasLaw (fun ω ↦ ε₂ ω / s₂) (gaussianReal 0 1) P ∧
      MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance =
        MeasurableSpace.comap (fun ω ↦ (ξ₁ ω / s₁, ξ₂ ω / s₂)) inferInstance := by
  intro ξ₁ ξ₂ s₁ s₂
  have hs₁ : s₁ ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv₁)).ne'
  have hs₂ : s₂ ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv₂)).ne'
  refine ⟨fun ω ↦ singleChannel_div σ₁ s₁ X ε₁ ω, fun ω ↦ singleChannel_div σ₂ s₂ X ε₂ ω,
    (hasLaw_div_sqrt_gaussianReal_one hv₁ hε₁).1,
    (hasLaw_div_sqrt_gaussianReal_one hv₂ hε₂).1, ?_⟩
  refine comap_pair_eq_of_linear _ _
    (fun p : ℝ × ℝ ↦ (p.1 / s₁, p.2 / s₂)) (fun p : ℝ × ℝ ↦ (s₁ * p.1, s₂ * p.2))
    (by fun_prop) (by fun_prop) rfl ?_
  ext ω <;> simp [mul_div_cancel₀ _ hs₁, mul_div_cancel₀ _ hs₂]

/-- Orthogonal noise component `ε̄(ω) = (ε₂(ω) - ρ * ε₁(ω)) / √(1 - ρ^2)`
(`FN_Reversal.tex` lines 231–235). -/
def auxNoise (ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  (ε₂ ω - ρ * ε₁ ω) / Real.sqrt (1 - ρ ^ 2)

/-- Definitional unfolding of `auxNoise`. -/
theorem auxNoise_def (ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) :
    auxNoise ρ ε₁ ε₂ = fun ω ↦ (ε₂ ω - ρ * ε₁ ω) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Pointwise evaluation of `auxNoise`. -/
@[simp, grind =]
theorem auxNoise_apply (ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    auxNoise ρ ε₁ ε₂ ω = (ε₂ ω - ρ * ε₁ ω) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Auxiliary signal-to-noise ratio `σ̄ = (σ₂ - ρ * σ₁) / √(1 - ρ^2)`
(`FN_Reversal.tex` lines 244–248). -/
def auxSignalRate (σ₁ σ₂ ρ : ℝ) : ℝ :=
  (σ₂ - ρ * σ₁) / Real.sqrt (1 - ρ ^ 2)

/-- Definitional unfolding of `auxSignalRate`. -/
theorem auxSignalRate_def (σ₁ σ₂ ρ : ℝ) :
    auxSignalRate σ₁ σ₂ ρ = (σ₂ - ρ * σ₁) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Auxiliary information variable `ξ̄(ω) = (ξ₂(ω) - ρ * ξ₁(ω)) / √(1 - ρ^2)`
(`FN_Reversal.tex` Eq. (7)). -/
def auxChannel (ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  (ξ₂ ω - ρ * ξ₁ ω) / Real.sqrt (1 - ρ ^ 2)

/-- Definitional unfolding of `auxChannel`. -/
theorem auxChannel_def (ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) :
    auxChannel ρ ξ₁ ξ₂ = fun ω ↦ (ξ₂ ω - ρ * ξ₁ ω) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Pointwise evaluation of `auxChannel`. -/
@[simp, grind =]
theorem auxChannel_apply (ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    auxChannel ρ ξ₁ ξ₂ ω = (ξ₂ ω - ρ * ξ₁ ω) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Orthogonal decomposition of `ε₂` in terms of `ε₁` and `auxNoise` when `|ρ| < 1`
(`FN_Reversal.tex` lines 233–235). -/
theorem eq_add_mul_auxNoise {ρ : ℝ} (hρ : |ρ| < 1) (ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    ε₂ ω = ρ * ε₁ ω + Real.sqrt (1 - ρ ^ 2) * auxNoise ρ ε₁ ε₂ ω := by
  have hs : Real.sqrt (1 - ρ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)).ne'
  rw [auxNoise_apply, mul_div_cancel₀ _ hs]
  ring

/-- Auxiliary channel decomposition (`FN_Reversal.tex` Eq. (7)): when `|ρ| < 1`,
`ξ₂(ω) = ρ * ξ₁(ω) + √(1 - ρ^2) * auxChannel ρ ξ₁ ξ₂ ω`. -/
theorem eq_add_mul_auxChannel {ρ : ℝ} (hρ : |ρ| < 1) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    ξ₂ ω = ρ * ξ₁ ω + Real.sqrt (1 - ρ ^ 2) * auxChannel ρ ξ₁ ξ₂ ω :=
  eq_add_mul_auxNoise hρ ξ₁ ξ₂ ω

/-- Signal-plus-noise representation of the auxiliary channel (`FN_Reversal.tex` Eq. (8)):
`auxChannel ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) = singleChannel σ̄ X ε̄`. -/
theorem auxChannel_eq_singleChannel (σ₁ σ₂ ρ : ℝ) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    auxChannel ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω =
      singleChannel (auxSignalRate σ₁ σ₂ ρ) X (auxNoise ρ ε₁ ε₂) ω := by
  simp only [auxChannel_apply, singleChannel_apply, auxSignalRate_def, auxNoise_apply]
  ring

/-- Equivalence of observation σ-algebras generated by `(ξ₁, ξ₂)` and `(ξ₁, auxChannel ρ ξ₁ ξ₂)`
when `|ρ| < 1` (`FN_Reversal.tex` lines 249–250). -/
theorem measurableSpace_comap_pair_eq_comap_auxChannel {ρ : ℝ} (hρ : |ρ| < 1)
    (ξ₁ ξ₂ : Ω → ℝ) :
    MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, ξ₂ ω)) inferInstance =
      MeasurableSpace.comap (fun ω ↦ (ξ₁ ω, auxChannel ρ ξ₁ ξ₂ ω)) inferInstance := by
  refine comap_pair_eq_of_linear _ _
    (fun p : ℝ × ℝ ↦ (p.1, (p.2 - ρ * p.1) / Real.sqrt (1 - ρ ^ 2)))
    (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))
    (by fun_prop) (by fun_prop) rfl ?_
  ext ω
  · rfl
  · exact eq_add_mul_auxChannel hρ ξ₁ ξ₂ ω

/-- Under joint Gaussianity of `(ε₁, ε₂)` with zero means, equal variance `v`, and covariance
`ρ * v` (`|ρ| < 1`), the orthogonal component `auxNoise ρ ε₁ ε₂` is uncorrelated with `ε₁`,
has law `N(0, v)`, and is independent of `ε₁` (`FN_Reversal.tex` lines 230–235). -/
theorem auxNoise_hasLaw_and_indepFun {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} {ρ : ℝ}
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_meas : Measurable ε₁) (hε₂_meas : Measurable ε₂)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ)) (hρ : |ρ| < 1) :
    cov[ε₁, auxNoise ρ ε₁ ε₂; P] = 0 ∧
      HasLaw (auxNoise ρ ε₁ ε₂) (gaussianReal 0 v) P ∧
      IndepFun ε₁ (auxNoise ρ ε₁ ε₂) P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hs2.le
  have h1 : MemLp ε₁ 2 P := hε.fst.memLp_two
  have h2 : MemLp ε₂ 2 P := hε.snd.memLp_two
  have hpair : (fun ω ↦ (ε₁ ω, auxNoise ρ ε₁ ε₂ ω)) =
      fun ω ↦ ((1 : ℝ) * ε₁ ω + 0 * ε₂ ω, (-ρ / s) * ε₁ ω + s⁻¹ * ε₂ ω) := by
    ext ω
    · simp
    · simp only [auxNoise_apply]
      ring
  have hcov_eq : cov[ε₁, auxNoise ρ ε₁ ε₂; P] = 0 := by
    have hcov' := cov_linearComb h1 h2 hε₁_var hε₂_var hcov hε₁_meas.aemeasurable
      hε₂_meas.aemeasurable 1 0 (-ρ / s) s⁻¹
    have hsub : (fun ω ↦ (1 : ℝ) * ε₁ ω + 0 * ε₂ ω) = ε₁ := by ext ω; simp
    have hsub2 : (fun ω ↦ (-ρ / s) * ε₁ ω + s⁻¹ * ε₂ ω) = auxNoise ρ ε₁ ε₂ := by
      ext ω; simp only [auxNoise_apply]; ring
    rw [hsub, hsub2] at hcov'
    rw [hcov']
    have halg : (1 * (-ρ / s) + (1 * s⁻¹ + 0 * (-ρ / s)) * ρ + 0 * s⁻¹) = 0 := by
      field_simp [hs_ne]
      ring
    rw [halg, zero_mul]
  have hgauss_pair : HasGaussianLaw (fun ω ↦ (ε₁ ω, auxNoise ρ ε₁ ε₂ ω)) P := by
    rw [hpair]
    exact hasGaussianLaw_pair_linearComb hε 1 0 (-ρ / s) s⁻¹
  have hgauss_aux : HasGaussianLaw (auxNoise ρ ε₁ ε₂) P := hgauss_pair.snd
  have hmean_aux : P[auxNoise ρ ε₁ ε₂] = 0 := by
    rw [show auxNoise ρ ε₁ ε₂ = fun ω ↦ (-ρ / s) * ε₁ ω + s⁻¹ * ε₂ ω from by
      ext ω; simp only [auxNoise_apply]; ring]
    exact integral_linearComb hε.fst.integrable hε.snd.integrable hε₁_mean hε₂_mean (-ρ / s) s⁻¹
  have hvar_aux : Var[auxNoise ρ ε₁ ε₂; P] = (v : ℝ) := by
    have h := var_linearComb h1 h2 hε₁_var hε₂_var hcov (-ρ / s) s⁻¹
    have hsub2 : (fun ω ↦ (-ρ / s) * ε₁ ω + s⁻¹ * ε₂ ω) = auxNoise ρ ε₁ ε₂ := by
      ext ω; simp only [auxNoise_apply]; ring
    rw [hsub2] at h
    rw [h]
    have halg : ((-ρ / s) ^ 2 + 2 * ρ * (-ρ / s) * s⁻¹ + (s⁻¹) ^ 2) = 1 := by
      field_simp [hs_ne]
      rw [hs_sq]
      ring
    rw [halg, one_mul]
  have hlaw : HasLaw (auxNoise ρ ε₁ ε₂) (gaussianReal 0 v) P := by
    have hmap := hgauss_aux.map_eq_gaussianReal
    rw [hmean_aux, hvar_aux, Real.toNNReal_coe] at hmap
    exact ⟨hgauss_aux.aemeasurable, hmap⟩
  exact ⟨hcov_eq, hlaw, hgauss_pair.indepFun_of_covariance_eq_zero hcov_eq⟩

end RescalingAndAux

/-! ### 2. Combined SNR, Pure-Noise Residual, Combined Channel, and Fusion Matrix -/

section FusionAndMatrix

variable {Ω : Type*}

/-- Effective combined signal-to-noise ratio
`σ = √((σ₁^2 - 2 * ρ * σ₁ * σ₂ + σ₂^2) / (1 - ρ^2))` (`FN_Reversal.tex` Eq. (11)). -/
def combinedSNR (σ₁ σ₂ ρ : ℝ) : ℝ :=
  Real.sqrt ((σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2) / (1 - ρ ^ 2))

/-- Definitional unfolding of `combinedSNR`. -/
theorem combinedSNR_def (σ₁ σ₂ ρ : ℝ) :
    combinedSNR σ₁ σ₂ ρ =
      Real.sqrt ((σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2) / (1 - ρ ^ 2)) := rfl

/-- Symmetry `combinedSNR σ₁ σ₂ ρ = combinedSNR σ₂ σ₁ ρ`. -/
theorem combinedSNR_symm (σ₁ σ₂ ρ : ℝ) :
    combinedSNR σ₁ σ₂ ρ = combinedSNR σ₂ σ₁ ρ := by
  simp only [combinedSNR_def]
  congr 2
  ring

/-- Square of `combinedSNR` when `|ρ| < 1` (`FN_Reversal.tex` Eq. (11)). -/
theorem combinedSNR_sq {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) :
    combinedSNR σ₁ σ₂ ρ ^ 2 = (σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2) / (1 - ρ ^ 2) := by
  rw [combinedSNR_def, Real.sq_sqrt]
  exact div_nonneg (quad_nonneg_of_abs_lt_one σ₁ σ₂ hρ) (one_sub_sq_pos_of_abs_lt_one hρ).le

/-- Strict positivity of `combinedSNR` when `|ρ| < 1` and `σ₁ ≠ 0 ∨ σ₂ ≠ 0`. -/
theorem combinedSNR_pos {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    0 < combinedSNR σ₁ σ₂ ρ := by
  rw [combinedSNR_def]
  exact Real.sqrt_pos.mpr (div_pos (quad_pos_of_abs_lt_one hρ hσ) (one_sub_sq_pos_of_abs_lt_one hρ))

/-- At the proportional boundary `σ₂ = ρ * σ₁` (`|ρ| < 1`), `combinedSNR σ₁ (ρ * σ₁) ρ = |σ₁|`. -/
theorem combinedSNR_eq_of_proportional (σ₁ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    combinedSNR σ₁ (ρ * σ₁) ρ = |σ₁| := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [combinedSNR_def]
  have hid : (σ₁ ^ 2 - 2 * ρ * σ₁ * (ρ * σ₁) + (ρ * σ₁) ^ 2) / (1 - ρ ^ 2) = σ₁ ^ 2 := by
    field_simp [h1]
    ring
  rw [hid, Real.sqrt_sq_eq_abs]

/-- First fusion/disinformation-shift coefficient `(σ₁ - ρ * σ₂) / (σ * (1 - ρ^2))`
(`FN_Reversal.tex` Eqs. (10), (12), (13)). -/
def disinfoShiftCoeff1 (σ₁ σ₂ ρ : ℝ) : ℝ :=
  (σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2))

/-- Definitional unfolding of `disinfoShiftCoeff1`. -/
theorem disinfoShiftCoeff1_def (σ₁ σ₂ ρ : ℝ) :
    disinfoShiftCoeff1 σ₁ σ₂ ρ = (σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) := rfl

/-- Second fusion/disinformation-shift coefficient `(σ₂ - ρ * σ₁) / (σ * (1 - ρ^2))`
(`FN_Reversal.tex` Eqs. (10), (12), (13)). -/
def disinfoShiftCoeff2 (σ₁ σ₂ ρ : ℝ) : ℝ :=
  (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2))

/-- Definitional unfolding of `disinfoShiftCoeff2`. -/
theorem disinfoShiftCoeff2_def (σ₁ σ₂ ρ : ℝ) :
    disinfoShiftCoeff2 σ₁ σ₂ ρ = (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) := rfl

/-- Combined zero-mean normal noise `ε` (`FN_Reversal.tex` Eq. (10)). -/
def combinedNoise (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω

/-- Definitional unfolding of `combinedNoise`. -/
theorem combinedNoise_def (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) :
    combinedNoise σ₁ σ₂ ρ ε₁ ε₂ =
      fun ω ↦ disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω := rfl

/-- Pointwise evaluation of `combinedNoise`. -/
@[simp, grind =]
theorem combinedNoise_apply (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    combinedNoise σ₁ σ₂ ρ ε₁ ε₂ ω =
      disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω := rfl

/-- Equivalence of `combinedNoise` with the radical form in `FN_Reversal.tex` Eq. (10). -/
theorem combinedNoise_eq_paper {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0)
    (ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    combinedNoise σ₁ σ₂ ρ ε₁ ε₂ ω =
      Real.sqrt ((1 - ρ ^ 2) / (σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2)) *
        (((σ₁ - ρ * σ₂) / (1 - ρ ^ 2)) * ε₁ ω +
          ((σ₂ - ρ * σ₁) / (1 - ρ ^ 2)) * ε₂ ω) := by
  have hsqrt : Real.sqrt ((1 - ρ ^ 2) / (σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2)) =
      (combinedSNR σ₁ σ₂ ρ)⁻¹ := by
    rw [combinedSNR_def, ← Real.sqrt_inv, inv_div]
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ hσ).ne'
  rw [hsqrt, combinedNoise_apply, disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
  field_simp [h1, hs]

/-- Combined information channel `ξ` (`FN_Reversal.tex` Eq. (12)). -/
def combinedChannel (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  disinfoShiftCoeff1 σ₁ σ₂ ρ * ξ₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ξ₂ ω

/-- Definitional unfolding of `combinedChannel`. -/
theorem combinedChannel_def (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) :
    combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ =
      fun ω ↦ disinfoShiftCoeff1 σ₁ σ₂ ρ * ξ₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ξ₂ ω := rfl

/-- Pointwise evaluation of `combinedChannel`. -/
@[simp, grind =]
theorem combinedChannel_apply (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ ω =
      disinfoShiftCoeff1 σ₁ σ₂ ρ * ξ₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ξ₂ ω := rfl

/-- Pure-noise residual `δ = ξ₁ / σ₁ - ξ̄ / σ̄` (`FN_Reversal.tex` Eq. (9)). -/
def pureNoiseResidual (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  ξ₁ ω / σ₁ - auxChannel ρ ξ₁ ξ₂ ω / auxSignalRate σ₁ σ₂ ρ

/-- Definitional unfolding of `pureNoiseResidual`. -/
theorem pureNoiseResidual_def (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) :
    pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ =
      fun ω ↦ ξ₁ ω / σ₁ - auxChannel ρ ξ₁ ξ₂ ω / auxSignalRate σ₁ σ₂ ρ := rfl

/-- Pointwise evaluation of `pureNoiseResidual`. -/
@[simp, grind =]
theorem pureNoiseResidual_apply (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ ω =
      ξ₁ ω / σ₁ - auxChannel ρ ξ₁ ξ₂ ω / auxSignalRate σ₁ σ₂ ρ := rfl

/-- Invertible `2 × 2` linear transformation matrix mapping `(ξ₁, ξ₂)` to `(ξ, δ)`
(`FN_Reversal.tex` Eq. (12.5)). -/
def fusionMatrix (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![disinfoShiftCoeff1 σ₁ σ₂ ρ, disinfoShiftCoeff2 σ₁ σ₂ ρ;
     σ₂ / (σ₁ * (σ₂ - ρ * σ₁)), -(1 / (σ₂ - ρ * σ₁))]

/-- Definitional unfolding of `fusionMatrix`. -/
theorem fusionMatrix_def (σ₁ σ₂ ρ : ℝ) :
    fusionMatrix σ₁ σ₂ ρ =
      !![disinfoShiftCoeff1 σ₁ σ₂ ρ, disinfoShiftCoeff2 σ₁ σ₂ ρ;
         σ₂ / (σ₁ * (σ₂ - ρ * σ₁)), -(1 / (σ₂ - ρ * σ₁))] := rfl

@[simp, grind =]
theorem fusionMatrix_zero_zero (σ₁ σ₂ ρ : ℝ) :
    fusionMatrix σ₁ σ₂ ρ 0 0 = disinfoShiftCoeff1 σ₁ σ₂ ρ := rfl

@[simp, grind =]
theorem fusionMatrix_zero_one (σ₁ σ₂ ρ : ℝ) :
    fusionMatrix σ₁ σ₂ ρ 0 1 = disinfoShiftCoeff2 σ₁ σ₂ ρ := rfl

@[simp, grind =]
theorem fusionMatrix_one_zero (σ₁ σ₂ ρ : ℝ) :
    fusionMatrix σ₁ σ₂ ρ 1 0 = σ₂ / (σ₁ * (σ₂ - ρ * σ₁)) := rfl

@[simp, grind =]
theorem fusionMatrix_one_one (σ₁ σ₂ ρ : ℝ) :
    fusionMatrix σ₁ σ₂ ρ 1 1 = -(1 / (σ₂ - ρ * σ₁)) := rfl

/-- Explicit inverse matrix recovering `(ξ₁, ξ₂)` from `(ξ, δ)` (`FN_Reversal.tex` Eq. (12.5)). -/
def fusionMatrixInv (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let σ := combinedSNR σ₁ σ₂ ρ
  !![σ₁ / σ, σ₁ * (σ₂ - ρ * σ₁) ^ 2 / (σ ^ 2 * (1 - ρ ^ 2));
     σ₂ / σ, -(σ₁ * (σ₁ - ρ * σ₂) * (σ₂ - ρ * σ₁)) / (σ ^ 2 * (1 - ρ ^ 2))]

/-- Definitional unfolding of `fusionMatrixInv`. -/
theorem fusionMatrixInv_def (σ₁ σ₂ ρ : ℝ) :
    fusionMatrixInv σ₁ σ₂ ρ =
      !![σ₁ / combinedSNR σ₁ σ₂ ρ,
           σ₁ * (σ₂ - ρ * σ₁) ^ 2 / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2));
         σ₂ / combinedSNR σ₁ σ₂ ρ,
           -(σ₁ * (σ₁ - ρ * σ₂) * (σ₂ - ρ * σ₁)) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2))] :=
  rfl

@[simp, grind =]
theorem fusionMatrixInv_zero_zero (σ₁ σ₂ ρ : ℝ) :
    fusionMatrixInv σ₁ σ₂ ρ 0 0 = σ₁ / combinedSNR σ₁ σ₂ ρ := rfl

@[simp, grind =]
theorem fusionMatrixInv_zero_one (σ₁ σ₂ ρ : ℝ) :
    fusionMatrixInv σ₁ σ₂ ρ 0 1 =
      σ₁ * (σ₂ - ρ * σ₁) ^ 2 / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2)) := rfl

@[simp, grind =]
theorem fusionMatrixInv_one_zero (σ₁ σ₂ ρ : ℝ) :
    fusionMatrixInv σ₁ σ₂ ρ 1 0 = σ₂ / combinedSNR σ₁ σ₂ ρ := rfl

@[simp, grind =]
theorem fusionMatrixInv_one_one (σ₁ σ₂ ρ : ℝ) :
    fusionMatrixInv σ₁ σ₂ ρ 1 1 =
      -(σ₁ * (σ₁ - ρ * σ₂) * (σ₂ - ρ * σ₁)) / (combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2)) := rfl

/-- Row-1 expansion of `pureNoiseResidual` matching the second row of `fusionMatrix`
(`FN_Reversal.tex` Eq. (12.5)). -/
theorem pureNoiseResidual_eq_matrix_row {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ ω =
      (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ξ₁ ω + (-(1 / (σ₂ - ρ * σ₁))) * ξ₂ ω := by
  have hs : Real.sqrt (1 - ρ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)).ne'
  have hsub : σ₂ - ρ * σ₁ ≠ 0 := sub_ne_zero.mpr hσ_nd
  have hsub' : σ₂ - σ₁ * ρ ≠ 0 := by rwa [mul_comm]
  rw [pureNoiseResidual_apply, auxChannel_apply, auxSignalRate_def]
  field_simp [hs, hσ₁, hsub, hsub']
  ring

/-- Cancellation of the signal `X` in `pureNoiseResidual` (`FN_Reversal.tex` Eq. (9)):
`δ = ε₁ / σ₁ - ε̄ / σ̄`, showing `δ` is pure noise. -/
theorem pureNoiseResidual_eq_noise {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    pureNoiseResidual σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω =
      pureNoiseResidual σ₁ σ₂ ρ ε₁ ε₂ ω := by
  rw [pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd,
    pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd]
  simp only [singleChannel_apply]
  have hsub : σ₂ - ρ * σ₁ ≠ 0 := sub_ne_zero.mpr hσ_nd
  have hsub' : σ₂ - σ₁ * ρ ≠ 0 := by rwa [mul_comm]
  field_simp [hσ₁, hsub, hsub']
  ring

/-- Combined single-source form (`FN_Reversal.tex` Eq. (12) = Eq. (1)): holds for ALL `|ρ| < 1`
and `σ₁ ≠ 0 ∨ σ₂ ≠ 0`, including the proportional boundary `σ₂ = ρ * σ₁`. -/
theorem combinedChannel_eq_singleChannel {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) (X ε₁ ε₂ : Ω → ℝ) (ω : Ω) :
    combinedChannel σ₁ σ₂ ρ (singleChannel σ₁ X ε₁) (singleChannel σ₂ X ε₂) ω =
      singleChannel (combinedSNR σ₁ σ₂ ρ) X (combinedNoise σ₁ σ₂ ρ ε₁ ε₂) ω := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ hσ).ne'
  have hsq := combinedSNR_sq (σ₁ := σ₁) (σ₂ := σ₂) hρ
  have hquad : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 = combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2) := by
    rw [hsq]; field_simp [h1]
  simp only [combinedChannel_apply, singleChannel_apply, combinedNoise_apply,
    disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
  have hcoeff :
      ((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2))) * σ₁ +
        ((σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2))) * σ₂ =
      combinedSNR σ₁ σ₂ ρ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (mul_ne_zero hs h1)]
    linear_combination hquad
  calc
    (σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * (σ₁ * X ω + ε₁ ω) +
        (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * (σ₂ * X ω + ε₂ ω)
      = ((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * σ₁ +
          (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * σ₂) * X ω +
          ((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * ε₁ ω +
          (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * ε₂ ω) := by ring
    _ = combinedSNR σ₁ σ₂ ρ * X ω +
          ((σ₁ - ρ * σ₂) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * ε₁ ω +
          (σ₂ - ρ * σ₁) / (combinedSNR σ₁ σ₂ ρ * (1 - ρ ^ 2)) * ε₂ ω) := by rw [hcoeff]

/-- Zero covariance between `combinedNoise` and `pureNoiseResidual` (`FN_Reversal.tex`
lines 261–263). -/
theorem cov_combinedNoise_pureNoiseResidual_eq_zero {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ε₁ ε₂ : Ω → ℝ} (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P)
    (hε₁m : AEMeasurable ε₁ P) (hε₂m : AEMeasurable ε₂ P)
    {v ρ σ₁ σ₂ : ℝ} (hv₁ : Var[ε₁; P] = v) (hv₂ : Var[ε₂; P] = v)
    (hcov : cov[ε₁, ε₂; P] = ρ * v) (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    cov[combinedNoise σ₁ σ₂ ρ ε₁ ε₂, pureNoiseResidual σ₁ σ₂ ρ ε₁ ε₂; P] = 0 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ (Or.inl hσ₁)).ne'
  have hsub : σ₂ - ρ * σ₁ ≠ 0 := sub_ne_zero.mpr hσ_nd
  have hsub' : σ₂ - σ₁ * ρ ≠ 0 := by rwa [mul_comm]
  have hcomb : combinedNoise σ₁ σ₂ ρ ε₁ ε₂ =
      fun ω ↦ disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω := rfl
  have hres : pureNoiseResidual σ₁ σ₂ ρ ε₁ ε₂ =
      fun ω ↦ (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ ω + (-(1 / (σ₂ - ρ * σ₁))) * ε₂ ω :=
    funext (pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd ε₁ ε₂)
  rw [hcomb, hres, cov_linearComb h₁ h₂ hv₁ hv₂ hcov hε₁m hε₂m]
  have halg : disinfoShiftCoeff1 σ₁ σ₂ ρ * (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) +
      (disinfoShiftCoeff1 σ₁ σ₂ ρ * (-(1 / (σ₂ - ρ * σ₁))) +
        disinfoShiftCoeff2 σ₁ σ₂ ρ * (σ₂ / (σ₁ * (σ₂ - ρ * σ₁)))) * ρ +
      disinfoShiftCoeff2 σ₁ σ₂ ρ * (-(1 / (σ₂ - ρ * σ₁))) = 0 := by
    rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
    field_simp [h1, hs, hσ₁, hsub, hsub']
    ring
  rw [halg, zero_mul]

/-- The combined noise `combinedNoise σ₁ σ₂ ρ ε₁ ε₂` has law `N(0, v)` for all `|ρ| < 1` and
`σ₁ ≠ 0 ∨ σ₂ ≠ 0` (`FN_Reversal.tex` Eq. (10)). -/
theorem combinedNoise_hasLaw {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} {ρ σ₁ σ₂ : ℝ}
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ)) (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    HasLaw (combinedNoise σ₁ σ₂ ρ ε₁ ε₂) (gaussianReal 0 v) P := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ hσ).ne'
  have hsq := combinedSNR_sq (σ₁ := σ₁) (σ₂ := σ₂) hρ
  have hquad : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 = combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2) := by
    rw [hsq]; field_simp [h1]
  obtain ⟨L, hL⟩ := linearComb_clm (disinfoShiftCoeff1 σ₁ σ₂ ρ) (disinfoShiftCoeff2 σ₁ σ₂ ρ)
  have hgauss : HasGaussianLaw (combinedNoise σ₁ σ₂ ρ ε₁ ε₂) P := by
    refine (hε.map L).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Function.comp_apply, hL, combinedNoise_apply]
  have hmean : P[combinedNoise σ₁ σ₂ ρ ε₁ ε₂] = 0 :=
    integral_linearComb hε.fst.integrable hε.snd.integrable hε₁_mean hε₂_mean _ _
  have hvar : Var[combinedNoise σ₁ σ₂ ρ ε₁ ε₂; P] = (v : ℝ) := by
    rw [combinedNoise_def, var_linearComb hε.fst.memLp_two hε.snd.memLp_two
      hε₁_var hε₂_var hcov]
    have halg : disinfoShiftCoeff1 σ₁ σ₂ ρ ^ 2 +
        2 * ρ * disinfoShiftCoeff1 σ₁ σ₂ ρ * disinfoShiftCoeff2 σ₁ σ₂ ρ +
        disinfoShiftCoeff2 σ₁ σ₂ ρ ^ 2 = 1 := by
      rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
      field_simp [h1, hs]
      linear_combination (1 - ρ ^ 2) * hquad
    rw [halg, one_mul]
  have hmap := hgauss.map_eq_gaussianReal
  rw [hmean, hvar, Real.toNNReal_coe] at hmap
  exact ⟨hgauss.aemeasurable, hmap⟩

/-- Law and independence properties of `combinedNoise` and `pureNoiseResidual`
(`FN_Reversal.tex` lines 257–290): `ε ~ N(0, v)`, `ε ⟂ δ`, and when `X ⟂ (ε₁, ε₂)`,
the joint pair `(X, ε)` is independent of `δ`. -/
theorem combinedNoise_hasLaw_and_indepFun_pureNoiseResidual
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X ε₁ ε₂ : Ω → ℝ} {v : ℝ≥0} {ρ σ₁ σ₂ : ℝ}
    (hε : HasGaussianLaw (fun ω ↦ (ε₁ ω, ε₂ ω)) P)
    (hX_meas : Measurable X) (hε₁_meas : Measurable ε₁) (hε₂_meas : Measurable ε₂)
    (hε₁_mean : P[ε₁] = 0) (hε₂_mean : P[ε₂] = 0)
    (hε₁_var : Var[ε₁; P] = (v : ℝ)) (hε₂_var : Var[ε₂; P] = (v : ℝ))
    (hcov : cov[ε₁, ε₂; P] = ρ * (v : ℝ)) (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (hIndep : IndepFun X (fun ω ↦ (ε₁ ω, ε₂ ω)) P) :
    let ε := combinedNoise σ₁ σ₂ ρ ε₁ ε₂
    let δ := pureNoiseResidual σ₁ σ₂ ρ ε₁ ε₂
    HasLaw ε (gaussianReal 0 v) P ∧
      IndepFun ε δ P ∧
      IndepFun (fun ω ↦ (X ω, ε ω)) δ P := by
  intro ε δ
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hlaw : HasLaw ε (gaussianReal 0 v) P :=
    combinedNoise_hasLaw hε hε₁_mean hε₂_mean hε₁_var hε₂_var hcov hρ (Or.inl hσ₁)
  have hδ_eq : δ = fun ω ↦ (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ ω +
      (-(1 / (σ₂ - ρ * σ₁))) * ε₂ ω :=
    funext (pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd ε₁ ε₂)
  have hgauss_pair : HasGaussianLaw (fun ω ↦ (ε ω, δ ω)) P := by
    rw [show (fun ω ↦ (ε ω, δ ω)) = fun ω ↦
        (disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω,
          (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ ω + (-(1 / (σ₂ - ρ * σ₁))) * ε₂ ω) by
      ext ω
      · rfl
      · exact congrFun hδ_eq ω]
    exact hasGaussianLaw_pair_linearComb hε _ _ _ _
  have hcov0 : cov[ε, δ; P] = 0 :=
    cov_combinedNoise_pureNoiseResidual_eq_zero hε.fst.memLp_two hε.snd.memLp_two
      hε₁_meas.aemeasurable hε₂_meas.aemeasurable hε₁_var hε₂_var hcov hρ hσ₁ hσ_nd
  have hε_δ : IndepFun ε δ P := hgauss_pair.indepFun_of_covariance_eq_zero hcov0
  have hε_meas : Measurable ε := by
    change Measurable fun ω ↦
      disinfoShiftCoeff1 σ₁ σ₂ ρ * ε₁ ω + disinfoShiftCoeff2 σ₁ σ₂ ρ * ε₂ ω
    fun_prop
  have hδ_meas : Measurable δ := by
    rw [hδ_eq]
    fun_prop
  have hε_le : MeasurableSpace.comap ε inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    have hcomp : ε = (fun p : ℝ × ℝ ↦
        disinfoShiftCoeff1 σ₁ σ₂ ρ * p.1 + disinfoShiftCoeff2 σ₁ σ₂ ρ * p.2) ∘
        fun ω ↦ (ε₁ ω, ε₂ ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le
  have hδ_le : MeasurableSpace.comap δ inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ε₁ ω, ε₂ ω)) inferInstance := by
    have hcomp : δ = (fun p : ℝ × ℝ ↦
        (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * p.1 + (-(1 / (σ₂ - ρ * σ₁))) * p.2) ∘
        fun ω ↦ (ε₁ ω, ε₂ ω) := by
      ext ω
      exact congrFun hδ_eq ω
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun p : ℝ × ℝ ↦ _).comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap ε inferInstance ⊔ MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap δ inferInstance) P := by
    refine ((IndepFun_iff_Indep _ _ P).mp hε_δ).sup_left ?_
      hε_meas.comap_le hX_meas.comap_le hδ_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hIndep)
      (sup_le hε_le hδ_le)
  have hInd_pair : IndepFun (fun ω ↦ (X ω, ε ω)) δ P := by
    rw [IndepFun_iff_Indep, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk, sup_comm]
    exact hInd_sup
  exact ⟨hlaw, hε_δ, hInd_pair⟩

private lemma fusion_nondeg_setup {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    1 - ρ ^ 2 ≠ 0 ∧
      combinedSNR σ₁ σ₂ ρ ≠ 0 ∧
      σ₂ - ρ * σ₁ ≠ 0 ∧
      σ₂ - σ₁ * ρ ≠ 0 ∧
      σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 = combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ (Or.inl hσ₁)).ne'
  have hsub : σ₂ - ρ * σ₁ ≠ 0 := sub_ne_zero.mpr hσ_nd
  have hsub' : σ₂ - σ₁ * ρ ≠ 0 := by rwa [mul_comm]
  have hsq := combinedSNR_sq (σ₁ := σ₁) (σ₂ := σ₂) hρ
  exact ⟨h1, hs, hsub, hsub', by rw [hsq]; field_simp [h1]⟩

/-- Determinant of `fusionMatrix` (`FN_Reversal.tex` Eq. (12.5)):
`det(fusionMatrix) = -(σ / (σ₁ * (σ₂ - ρ * σ₁))) ≠ 0`. -/
theorem det_fusionMatrix {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    (fusionMatrix σ₁ σ₂ ρ).det = -(combinedSNR σ₁ σ₂ ρ / (σ₁ * (σ₂ - ρ * σ₁))) ∧
      (fusionMatrix σ₁ σ₂ ρ).det ≠ 0 := by
  obtain ⟨h1, hs, hsub, hsub', hquad⟩ := fusion_nondeg_setup hρ hσ₁ hσ_nd
  have hdet : (fusionMatrix σ₁ σ₂ ρ).det = -(combinedSNR σ₁ σ₂ ρ / (σ₁ * (σ₂ - ρ * σ₁))) := by
    rw [Matrix.det_fin_two, fusionMatrix_zero_zero, fusionMatrix_one_one,
      fusionMatrix_zero_one, fusionMatrix_one_zero,
      disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
    field_simp [h1, hs, hσ₁, hsub, hsub']
    linear_combination -hquad
  refine ⟨hdet, ?_⟩
  rw [hdet, neg_ne_zero]
  exact div_ne_zero hs (mul_ne_zero hσ₁ hsub)

/-- `fusionMatrix σ₁ σ₂ ρ` is invertible when `|ρ| < 1`, `σ₁ ≠ 0`, and `σ₂ ≠ ρ * σ₁`. -/
theorem isUnit_fusionMatrix {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    IsUnit (fusionMatrix σ₁ σ₂ ρ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_fusionMatrix hρ hσ₁ hσ_nd).2.isUnit)

/-- `fusionMatrix` maps `(ξ₁, ξ₂)` to `(ξ, δ)` (`FN_Reversal.tex` Eq. (12.5)). -/
theorem fusionMatrix_mulVec {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    (fusionMatrix σ₁ σ₂ ρ).mulVec ![ξ₁ ω, ξ₂ ω] =
      ![combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ ω, pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ ω] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, combinedChannel_apply]
  · rw [pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `fusionMatrixInv * fusionMatrix = 1` (`FN_Reversal.tex` Eq. (12.5)). -/
theorem fusionMatrixInv_mul_fusionMatrix {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    fusionMatrixInv σ₁ σ₂ ρ * fusionMatrix σ₁ σ₂ ρ = 1 := by
  obtain ⟨h1, hs, hsub, hsub', hquad⟩ := fusion_nondeg_setup hρ hσ₁ hσ_nd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
  all_goals
    field_simp [h1, hs, hσ₁, hsub, hsub']
  · linear_combination hquad
  · ring
  · ring
  · linear_combination hquad

/-- `fusionMatrix * fusionMatrixInv = 1` (`FN_Reversal.tex` Eq. (12.5)). -/
theorem fusionMatrix_mul_fusionMatrixInv {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    fusionMatrix σ₁ σ₂ ρ * fusionMatrixInv σ₁ σ₂ ρ = 1 := by
  obtain ⟨h1, hs, hsub, hsub', hquad⟩ := fusion_nondeg_setup hρ hσ₁ hσ_nd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
  all_goals
    field_simp [h1, hs, hσ₁, hsub, hsub']
  · linear_combination hquad
  · ring
  · ring
  · linear_combination hquad

/-- Matrix inverse identification `(fusionMatrix σ₁ σ₂ ρ)⁻¹ = fusionMatrixInv σ₁ σ₂ ρ`. -/
theorem inv_fusionMatrix_eq {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    (fusionMatrix σ₁ σ₂ ρ)⁻¹ = fusionMatrixInv σ₁ σ₂ ρ :=
  Matrix.inv_eq_left_inv (fusionMatrixInv_mul_fusionMatrix hρ hσ₁ hσ_nd)

/-- Explicit recovery of `(ξ₁, ξ₂)` from `(ξ, δ)` via `fusionMatrixInv`. -/
theorem fusionMatrixInv_mulVec {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) (ξ₁ ξ₂ : Ω → ℝ) (ω : Ω) :
    (fusionMatrixInv σ₁ σ₂ ρ).mulVec
        ![combinedChannel σ₁ σ₂ ρ ξ₁ ξ₂ ω, pureNoiseResidual σ₁ σ₂ ρ ξ₁ ξ₂ ω] =
      ![ξ₁ ω, ξ₂ ω] := by
  rw [← fusionMatrix_mulVec hρ hσ₁ hσ_nd ξ₁ ξ₂ ω, Matrix.mulVec_mulVec,
    fusionMatrixInv_mul_fusionMatrix hρ hσ₁ hσ_nd, Matrix.one_mulVec]

end FusionAndMatrix

end Papers.arxiv_2504_17820
