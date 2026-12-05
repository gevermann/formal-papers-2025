module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.Model
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Homogeneous Change of Variables for `O(n)`-Invariant Matrix Densities

This module establishes Proposition 2.1 of the paper: the pushforward density formula for
`O(n)`-invariant matrix functions $h(X^{\top} X) f(X^{\top} X)$ on $\mathbb{R}^{n \times k}$
($k \le n$) integrated against Lebesgue measure onto the positive-definite cone under
`TauCeti.symmetricLebesgue k`.

## Main declarations

- `rowsToVecs`, `rowsToVecs_def`, `rowsToVecs_apply`: view an `n × k` real matrix as `n` row
  vectors in `EuclideanSpace ℝ (Fin k)`.
- `vecsRowsEquiv`, `vecsRowsEquiv_def`, `vecsRowsEquiv_apply`, `vecsRowsEquiv_symm_apply`,
  `volume_preserving_vecsRowsEquiv`: volume-preserving measurable equivalence between
  `Fin n → EuclideanSpace ℝ (Fin k)` and `Matrix (Fin n) (Fin k) ℝ`.
- `coe_wishartGram_rowsToVecs`: identification of `wishartGram (rowsToVecs X)` with `Xᵀ * X`.
- `lintegral_gram_withDensity_eq_symmetricLebesgue`,
  `integral_gram_withDensity_eq_symmetricLebesgue`,
  `integral_withDensity_gram_eq_symmetricLebesgue`: change of variables from
  `Matrix (Fin n) (Fin k) ℝ` to `TauCeti.symmetricLebesgue k` on the positive-definite cone
  (Proposition 2.1).

## Source correspondence

- `main.tex` (`\label{prop: density on homogeneous spaces}`):
  `lintegral_gram_withDensity_eq_symmetricLebesgue`,
  `integral_gram_withDensity_eq_symmetricLebesgue`,
  `integral_withDensity_gram_eq_symmetricLebesgue`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Proposition 2.1: Change of Variables for `O(n)`-Invariant Matrix Densities -/

/-- View the rows of an `n × k` real matrix as a tuple of `n` vectors in
`EuclideanSpace ℝ (Fin k)`. -/
def rowsToVecs {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Fin n → EuclideanSpace ℝ (Fin k) :=
  fun a ↦ WithLp.toLp 2 (X a)

/-- Definitional unfolding lemma for `rowsToVecs`. -/
theorem rowsToVecs_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    rowsToVecs X = fun a ↦ WithLp.toLp 2 (X a) := by
  ext a
  rw [rowsToVecs]

/-- Row-wise evaluation of `rowsToVecs`. -/
@[simp]
theorem rowsToVecs_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (a : Fin n) :
    rowsToVecs X a = WithLp.toLp 2 (X a) := by
  rw [rowsToVecs_def]

/-- Measurable equivalence identifying `Fin n → EuclideanSpace ℝ (Fin k)` with
`Matrix (Fin n) (Fin k) ℝ` row-wise. -/
def vecsRowsEquiv (n k : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin k)) ≃ᵐ Matrix (Fin n) (Fin k) ℝ :=
  (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n))
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm).trans
    (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ)

/-- Definitional unfolding lemma for `vecsRowsEquiv`. -/
theorem vecsRowsEquiv_def (n k : ℕ) :
    vecsRowsEquiv n k =
      (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n))
        (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm).trans
        (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ) := by
  rw [vecsRowsEquiv]

/-- Entrywise forward evaluation of `vecsRowsEquiv`. -/
@[simp]
theorem vecsRowsEquiv_apply (n k : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin k))
    (a : Fin n) (i : Fin k) :
    vecsRowsEquiv n k v a i = (v a).ofLp i := by
  rfl

/-- Inverse evaluation of `vecsRowsEquiv`, mapping `X` to `rowsToVecs X`. -/
@[simp]
theorem vecsRowsEquiv_symm_apply (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) :
    (vecsRowsEquiv n k).symm X = rowsToVecs X := by
  ext a i
  rfl

/-- `vecsRowsEquiv n k` preserves Lebesgue measure (`volume`). -/
theorem volume_preserving_vecsRowsEquiv (n k : ℕ) :
    MeasurePreserving (vecsRowsEquiv n k) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin k)).symm (MeasurableEquiv.toLp 2 (Fin k → ℝ))
  have h2 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n))
        (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm) volume volume :=
    volume_preserving_arrowCongr' (Equiv.refl (Fin n)) _ h1
  exact (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℝ).comp h2

/-- The Wishart Gram matrix of `rowsToVecs X` coerces to `Xᵀ * X`. -/
theorem coe_wishartGram_rowsToVecs {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    ((TauCeti.Probability.wishartGram (rowsToVecs X)) : Matrix (Fin k) (Fin k) ℝ) = Xᵀ * X := by
  ext i j
  simp [TauCeti.Probability.coe_wishartGram, rowsToVecs, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Standard Gaussian product measure on `Fin n → EuclideanSpace ℝ (Fin k)`. -/
private def stdGaussVecs (n k : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin k)) :=
  Measure.pi fun _ : Fin n ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)

/-- Standard Gaussian density on `Matrix (Fin n) (Fin k) ℝ`. -/
private def stdGaussMatrixDens (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((n : ℝ) * (k : ℝ)) / 2) * Real.exp (-(Xᵀ * X).trace / 2)

private theorem stdGaussMatrixDens_pos (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) :
    0 < stdGaussMatrixDens n k X := by
  rw [stdGaussMatrixDens]
  positivity

private theorem measurable_stdGaussMatrixDens (n k : ℕ) :
    Measurable (stdGaussMatrixDens n k) := by
  unfold stdGaussMatrixDens
  fun_prop

private theorem map_vecsRowsEquiv_stdGaussVecs (n k : ℕ) :
    (stdGaussVecs n k).map (vecsRowsEquiv n k) =
      (volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
        fun X ↦ ENNReal.ofReal (stdGaussMatrixDens n k X) := by
  let φ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hφ_meas : Measurable φ := by
    dsimp [φ]
    fun_prop
  have hpi : stdGaussVecs n k =
      (volume : Measure (Fin n → EuclideanSpace ℝ (Fin k))).withDensity
        fun v ↦ ∏ a : Fin n, φ (v a) := by
    have h1 : stdGaussVecs n k = Measure.pi fun _ : Fin n ↦ volume.withDensity φ := by
      dsimp [stdGaussVecs]
      congr 1
      funext _
      rw [multivariateGaussian_zero_one, TauCeti.Probability.stdGaussian_eq_withDensity]
    rw [h1, TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ hφ_meas), volume_pi]
  rw [hpi, (vecsRowsEquiv n k).map_withDensity volume (fun v ↦ ∏ a : Fin n, φ (v a)),
    (volume_preserving_vecsRowsEquiv n k).map_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  rw [vecsRowsEquiv_symm_apply]
  dsimp [φ, stdGaussMatrixDens, rowsToVecs]
  have hnonneg : ∀ a : Fin n,
      0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) *
        Real.exp (-‖WithLp.toLp 2 (X a)‖ ^ 2 / 2) := fun _ ↦ by positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ hnonneg a)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, ← Real.rpow_natCast ((2 * Real.pi) ^ (-(k : ℝ) / 2)) n,
    ← Real.rpow_mul (by positivity), ← Real.exp_sum]
  have hexp : -(k : ℝ) / 2 * (n : ℝ) = -((n : ℝ) * (k : ℝ)) / 2 := by ring
  have htrace : ∑ a : Fin n, -‖WithLp.toLp 2 (X a)‖ ^ 2 / 2 = -(Xᵀ * X).trace / 2 := by
    calc
      ∑ a : Fin n, -‖WithLp.toLp 2 (X a)‖ ^ 2 / 2
        = -(∑ a : Fin n, ∑ i : Fin k, (X a i) ^ 2) / 2 := by
            simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
              ← Finset.sum_div, ← Finset.sum_neg_distrib]
      _ = -(∑ i : Fin k, ∑ a : Fin n, X a i * X a i) / 2 := by
            rw [Finset.sum_comm]
            simp_rw [sq]
      _ = -(Xᵀ * X).trace / 2 := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hexp, htrace]

/-- Nonnegative `lintegral` form of Proposition 2.1. -/
theorem lintegral_gram_withDensity_eq_symmetricLebesgue
    {n k : ℕ} (hk : k ≤ n)
    {h : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ S, 0 ≤ h S)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ M, 0 ≤ f M) :
    ∫⁻ X : Matrix (Fin n) (Fin k) ℝ,
        ENNReal.ofReal
          (h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) =
      ∫⁻ S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) in
          {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        ENNReal.ofReal
          (wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            h S * f (S : Matrix (Fin k) (Fin k) ℝ)) ∂TauCeti.symmetricLebesgue k := by
  let tilt : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ := fun S ↦
    (2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) *
      Real.exp ((S : Matrix (Fin k) (Fin k) ℝ).trace / 2) *
      h S * f (S : Matrix (Fin k) (Fin k) ℝ)
  have htilt_nonneg : ∀ S, 0 ≤ tilt S := by
    intro S
    dsimp [tilt]
    have h1 : 0 ≤ h S := hh_nonneg S
    have h2 : 0 ≤ f (S : Matrix (Fin k) (Fin k) ℝ) := hf_nonneg _
    positivity
  have htilt_meas : Measurable tilt := by
    dsimp [tilt]
    have hcoe : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (S : Matrix (Fin k) (Fin k) ℝ) := measurable_subtype_coe
    fun_prop
  have h_eq_tilt : ∀ X : Matrix (Fin n) (Fin k) ℝ,
      ENNReal.ofReal (h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) =
        ENNReal.ofReal (stdGaussMatrixDens n k X) *
          ENNReal.ofReal (tilt (TauCeti.Probability.wishartGram (rowsToVecs X))) := by
    intro X
    rw [← ENNReal.ofReal_mul (stdGaussMatrixDens_pos n k X).le]
    congr 1
    dsimp [stdGaussMatrixDens, tilt]
    rw [coe_wishartGram_rowsToVecs]
    have hpi_pow : (2 * Real.pi) ^ (-((n : ℝ) * (k : ℝ)) / 2) *
        (2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      have hzero : -((n : ℝ) * (k : ℝ)) / 2 + ((n : ℝ) * (k : ℝ)) / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero]
    have hexp_prod : Real.exp (-(Xᵀ * X).trace / 2) * Real.exp ((Xᵀ * X).trace / 2) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(Xᵀ * X).trace / 2 + (Xᵀ * X).trace / 2 = 0 := by ring
      rw [hzero, Real.exp_zero]
    calc
      h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)
        = 1 * 1 * h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X) := by ring
      _ = ((2 * Real.pi) ^ (-((n : ℝ) * (k : ℝ)) / 2) *
            (2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2)) *
          (Real.exp (-(Xᵀ * X).trace / 2) * Real.exp ((Xᵀ * X).trace / 2)) *
          h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X) := by
          rw [hpi_pow, hexp_prod]
      _ = (2 * Real.pi) ^ (-((n : ℝ) * (k : ℝ)) / 2) * Real.exp (-(Xᵀ * X).trace / 2) *
          ((2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) * Real.exp ((Xᵀ * X).trace / 2) *
            h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) := by ring
  have hcomp_lhs :
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        ENNReal.ofReal (stdGaussMatrixDens n k X) *
          ENNReal.ofReal (tilt (TauCeti.Probability.wishartGram (rowsToVecs X)))) =
      (fun X ↦ ENNReal.ofReal (stdGaussMatrixDens n k X)) *
        ((fun S ↦ ENNReal.ofReal (tilt S)) ∘
          TauCeti.Probability.wishartGram ∘ (vecsRowsEquiv n k).symm) := by
    funext X
    simp [Pi.mul_apply, Function.comp_apply, vecsRowsEquiv_symm_apply]
  simp_rw [h_eq_tilt]
  rw [hcomp_lhs, ← lintegral_withDensity_eq_lintegral_mul volume
      (measurable_stdGaussMatrixDens n k).ennreal_ofReal
      (htilt_meas.ennreal_ofReal.comp
        (TauCeti.Probability.measurable_wishartGram.comp (vecsRowsEquiv n k).symm.measurable)),
    ← map_vecsRowsEquiv_stdGaussVecs,
    lintegral_map (htilt_meas.ennreal_ofReal.comp
        (TauCeti.Probability.measurable_wishartGram.comp (vecsRowsEquiv n k).symm.measurable))
      (vecsRowsEquiv n k).measurable]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  dsimp only [stdGaussVecs]
  rw [← lintegral_map htilt_meas.ennreal_ofReal TauCeti.Probability.measurable_wishartGram,
    ← TauCeti.Probability.wishartGramMeasure_eq_map_pi,
    TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hk,
    TauCeti.Probability.nonsingularWishartMeasure_of_posDef Matrix.PosDef.one (by
      have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
      linarith),
    lintegral_withDensity_eq_lintegral_mul (TauCeti.symmetricLebesgue k)
      (TauCeti.Probability.measurable_nonsingularWishartPDF (n : ℝ) 1) htilt_meas.ennreal_ofReal,
    ← lintegral_indicator (TauCeti.measurableSet_posDefMatrix k)]
  refine lintegral_congr fun S ↦ ?_
  dsimp only [Pi.mul_apply]
  by_cases hS : (S : Matrix (Fin k) (Fin k) ℝ).PosDef
  · have hdet : 0 ≤ (S : Matrix (Fin k) (Fin k) ℝ).det := hS.det_pos.le
    have hgamma : 0 < TauCeti.multivariateGamma k ((n : ℝ) / 2) :=
      TauCeti.multivariateGamma_pos (by
        have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        linarith)
    have hnonneg_prod : 0 ≤
        (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin k) (Fin k) ℝ).trace / 2) /
        ((2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / 2) * TauCeti.multivariateGamma k ((n : ℝ) / 2)) := by
      have hrpow := Real.rpow_nonneg hdet (((n : ℝ) - (k : ℝ) - 1) / 2)
      positivity
    rw [indicator_of_mem hS, TauCeti.Probability.nonsingularWishartPDF_of_posDef (n : ℝ) 1 hS,
      inv_one, Matrix.one_mul, Matrix.det_one, Real.one_rpow, mul_one,
      ← ENNReal.ofReal_mul hnonneg_prod]
    congr 1
    simp only [wishartNormConst_def, tilt]
    have hexp_s : Real.exp (-(S : Matrix (Fin k) (Fin k) ℝ).trace / 2) *
        Real.exp ((S : Matrix (Fin k) (Fin k) ℝ).trace / 2) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(S : Matrix (Fin k) (Fin k) ℝ).trace / 2 +
          (S : Matrix (Fin k) (Fin k) ℝ).trace / 2 = 0 := by ring
      rw [hzero, Real.exp_zero]
    have htwo : (2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) /
        (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / 2) = Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos two_pos _).ne']
    calc
      (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          Real.exp (-(S : Matrix (Fin k) (Fin k) ℝ).trace / 2) /
        ((2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / 2) * TauCeti.multivariateGamma k ((n : ℝ) / 2)) *
        ((2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) *
          Real.exp ((S : Matrix (Fin k) (Fin k) ℝ).trace / 2) *
          h S * f (S : Matrix (Fin k) (Fin k) ℝ))
        = ((2 * Real.pi) ^ (((n : ℝ) * (k : ℝ)) / 2) / (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / 2)) /
            TauCeti.multivariateGamma k ((n : ℝ) / 2) *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          (Real.exp (-(S : Matrix (Fin k) (Fin k) ℝ).trace / 2) *
            Real.exp ((S : Matrix (Fin k) (Fin k) ℝ).trace / 2)) *
          h S * f (S : Matrix (Fin k) (Fin k) ℝ) := by ring
      _ = Real.pi ^ (((n : ℝ) * (k : ℝ)) / 2) / TauCeti.multivariateGamma k ((n : ℝ) / 2) *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          h S * f (S : Matrix (Fin k) (Fin k) ℝ) := by rw [htwo, hexp_s, mul_one]
  · rw [indicator_of_notMem hS,
      TauCeti.Probability.nonsingularWishartPDF_of_not_posDef (n : ℝ) 1 hS, zero_mul]

/-- Change of variables from an `O(n)`-invariant density `h(Xᵀ * X)` on
`Matrix (Fin n) (Fin k) ℝ` to `TauCeti.symmetricLebesgue k` on the positive-definite cone
(Proposition 2.1): for `k ≤ n`, measurable `h ≥ 0`, and measurable `f` with
`X ↦ h(wishartGram ...) * f(Xᵀ * X)` integrable, `∫ X, h(wishartGram ...) * f(Xᵀ * X)` equals
`∫ S in {S | S.PosDef}, wishartNormConst n k * det(S)^((n-k-1)/2) * h S * f S`
against `TauCeti.symmetricLebesgue k` (where `rowsToVecs_def` identifies
`fun a ↦ WithLp.toLp 2 (X a)` with `rowsToVecs X`). -/
theorem integral_gram_withDensity_eq_symmetricLebesgue
    {n k : ℕ} (hk : k ≤ n)
    {h : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ S, 0 ≤ h S)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf_meas : Measurable f)
    (hint : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram fun a ↦ WithLp.toLp 2 (X a)) * f (Xᵀ * X))
      volume) :
    ∫ X : Matrix (Fin n) (Fin k) ℝ,
        h (TauCeti.Probability.wishartGram fun a ↦ WithLp.toLp 2 (X a)) * f (Xᵀ * X) =
      ∫ S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) in
          {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        wishartNormConst n k *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          h S * f (S : Matrix (Fin k) (Fin k) ℝ) ∂TauCeti.symmetricLebesgue k := by
  let fPos : Matrix (Fin k) (Fin k) ℝ → ℝ := fun M ↦ max (f M) 0
  let fNeg : Matrix (Fin k) (Fin k) ℝ → ℝ := fun M ↦ max (-f M) 0
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hfPos_nn : ∀ M, 0 ≤ fPos M := fun M ↦ le_max_right _ _
  have hfNeg_nn : ∀ M, 0 ≤ fNeg M := fun M ↦ le_max_right _ _
  have hintPos : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fPos (Xᵀ * X)) volume := by
    have heq : (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fPos (Xᵀ * X)) =
        fun X ↦ max (h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) 0 := by
      funext X
      dsimp [fPos, rowsToVecs]
      rw [mul_max_of_nonneg _ _ (hh_nonneg _), mul_zero]
    rw [heq]
    exact hint.pos_part
  have hintNeg : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fNeg (Xᵀ * X)) volume := by
    have heq : (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fNeg (Xᵀ * X)) =
        fun X ↦ max (-(h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X))) 0 := by
      funext X
      dsimp [fNeg, rowsToVecs]
      rw [mul_max_of_nonneg _ _ (hh_nonneg _), mul_zero, mul_neg]
    rw [heq]
    exact hint.neg_part
  let posSet : Set (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :=
    {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef}
  have hposSet_meas : MeasurableSet posSet := TauCeti.measurableSet_posDefMatrix k
  let rhs : (Matrix (Fin k) (Fin k) ℝ → ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ := fun g S ↦
    posSet.indicator (fun S ↦
      wishartNormConst n k *
        (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) * h S *
        g (S : Matrix (Fin k) (Fin k) ℝ)) S
  have hrhs_meas : ∀ {g : Matrix (Fin k) (Fin k) ℝ → ℝ}, Measurable g → Measurable (rhs g) := by
    intro g hg
    dsimp [rhs]
    have hcoe : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (S : Matrix (Fin k) (Fin k) ℝ) := measurable_subtype_coe
    have hbody : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        wishartNormConst n k *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) * h S *
          g (S : Matrix (Fin k) (Fin k) ℝ) := by
      fun_prop
    exact hbody.indicator hposSet_meas
  have hrhs_nn : ∀ {g : Matrix (Fin k) (Fin k) ℝ → ℝ}, (∀ M, 0 ≤ g M) → ∀ S, 0 ≤ rhs g S := by
    intro g hg S
    dsimp [rhs]
    by_cases hS : S ∈ posSet
    · rw [indicator_of_mem hS]
      have hC : 0 ≤ wishartNormConst n k := (wishartNormConst_pos hk).le
      have hdet : 0 ≤ (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) :=
        Real.rpow_nonneg hS.det_pos.le _
      have hh : 0 ≤ h S := hh_nonneg S
      have hgS : 0 ≤ g (S : Matrix (Fin k) (Fin k) ℝ) := hg _
      exact mul_nonneg (mul_nonneg (mul_nonneg hC hdet) hh) hgS
    · rw [indicator_of_notMem hS]
  have hnonneg_case : ∀ {g : Matrix (Fin k) (Fin k) ℝ → ℝ},
      Measurable g → (∀ M, 0 ≤ g M) →
      Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * g (Xᵀ * X)) volume →
      Integrable (rhs g) (TauCeti.symmetricLebesgue k) ∧
        ∫ X : Matrix (Fin n) (Fin k) ℝ,
          h (TauCeti.Probability.wishartGram (rowsToVecs X)) * g (Xᵀ * X) =
        ∫ S, rhs g S ∂TauCeti.symmetricLebesgue k := by
    intro g hg_meas hg_nn hg_int
    have hlint : ∫⁻ S, ENNReal.ofReal (rhs g S) ∂TauCeti.symmetricLebesgue k =
        ∫⁻ X : Matrix (Fin n) (Fin k) ℝ,
          ENNReal.ofReal (h (TauCeti.Probability.wishartGram (rowsToVecs X)) * g (Xᵀ * X)) := by
      have h_ind : ∀ S, ENNReal.ofReal (rhs g S) =
          posSet.indicator (fun S ↦ ENNReal.ofReal (wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            h S * g (S : Matrix (Fin k) (Fin k) ℝ))) S := by
        intro S
        by_cases hS : S ∈ posSet <;> simp [rhs, hS]
      simp_rw [h_ind]
      rw [lintegral_indicator hposSet_meas,
        ← lintegral_gram_withDensity_eq_symmetricLebesgue hk hh_meas hh_nonneg hg_meas hg_nn]
    have hfin : ∫⁻ S, ENNReal.ofReal (rhs g S) ∂TauCeti.symmetricLebesgue k < ⊤ := by
      rw [hlint]
      exact hg_int.lintegral_lt_top
    have hrhs_int : Integrable (rhs g) (TauCeti.symmetricLebesgue k) :=
      ⟨(hrhs_meas hg_meas).aestronglyMeasurable, by
        simpa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hrhs_nn hg_nn))]
          using hfin⟩
    refine ⟨hrhs_int, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun X ↦ mul_nonneg (hh_nonneg _) (hg_nn _))
        hg_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (hrhs_nn hg_nn)) hrhs_int.aestronglyMeasurable,
      hlint]
  obtain ⟨hrhsPos_int, heqPos⟩ := hnonneg_case hfPos_meas hfPos_nn hintPos
  obtain ⟨hrhsNeg_int, heqNeg⟩ := hnonneg_case hfNeg_meas hfNeg_nn hintNeg
  have hreal_max : ∀ x : ℝ, x = max x 0 - max (-x) 0 := by
    intro x
    rcases le_or_gt (0 : ℝ) x with hle | hgt
    · simp [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
    · simp [max_eq_right hgt.le, max_eq_left (neg_nonneg.mpr hgt.le)]
  have hsplit_lhs :
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) =
      fun X ↦
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fPos (Xᵀ * X) -
        h (TauCeti.Probability.wishartGram (rowsToVecs X)) * fNeg (Xᵀ * X) := by
    funext X
    dsimp [fPos, fNeg]
    calc
      h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)
        = h (TauCeti.Probability.wishartGram (rowsToVecs X)) *
            (max (f (Xᵀ * X)) 0 - max (-f (Xᵀ * X)) 0) := by rw [← hreal_max]
      _ = h (TauCeti.Probability.wishartGram (rowsToVecs X)) * max (f (Xᵀ * X)) 0 -
            h (TauCeti.Probability.wishartGram (rowsToVecs X)) * max (-f (Xᵀ * X)) 0 := by ring
  have hsplit_rhs : ∀ S, rhs f S = rhs fPos S - rhs fNeg S := by
    intro S
    by_cases hS : S ∈ posSet
    · simp only [rhs, indicator_of_mem hS, fPos, fNeg]
      calc
        wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            h S * f (S : Matrix (Fin k) (Fin k) ℝ)
          = wishartNormConst n k *
              (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) * h S *
              (max (f (S : Matrix (Fin k) (Fin k) ℝ)) 0 -
                max (-f (S : Matrix (Fin k) (Fin k) ℝ)) 0) := by rw [← hreal_max]
        _ = wishartNormConst n k *
              (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) * h S *
              max (f (S : Matrix (Fin k) (Fin k) ℝ)) 0 -
            wishartNormConst n k *
              (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) * h S *
              max (-f (S : Matrix (Fin k) (Fin k) ℝ)) 0 := by ring
    · simp [rhs, indicator_of_notMem hS]
  have hrhs_eq : ∫ S, rhs f S ∂TauCeti.symmetricLebesgue k =
      ∫ S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) in
          {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        wishartNormConst n k *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          h S * f (S : Matrix (Fin k) (Fin k) ℝ) ∂TauCeti.symmetricLebesgue k :=
    integral_indicator hposSet_meas
  change ∫ X : Matrix (Fin n) (Fin k) ℝ,
      h (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X) = _
  rw [hsplit_lhs, integral_sub hintPos hintNeg, heqPos, heqNeg,
    ← integral_sub hrhsPos_int hrhsNeg_int]
  have hfun : (fun S ↦ rhs fPos S - rhs fNeg S) = rhs f := by
    funext S
    exact (hsplit_rhs S).symm
  rw [hfun, hrhs_eq]

/-- **Proposition 2.1 (density-measure form, Eaton 1983 Proposition 7.6)**: for `k ≤ n` and a
distribution `ν` on `Matrix (Fin n) (Fin k) ℝ` with Lebesgue density `X ↦ h (Xᵀ * X)`,
integrating any measurable `f (Xᵀ * X)` against `ν` pushes forward to `TauCeti.symmetricLebesgue k`
on `{S | S.PosDef}` with density `C_{n,k} det(S)^((n-k-1)/2) h(S)`. -/
theorem integral_withDensity_gram_eq_symmetricLebesgue
    {n k : ℕ} (hk : k ≤ n)
    {h : Matrix (Fin k) (Fin k) ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ M, 0 ≤ h M)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf_meas : Measurable f)
    (hint : Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * f (Xᵀ * X)) volume) :
    ∫ X : Matrix (Fin n) (Fin k) ℝ, f (Xᵀ * X)
      ∂((volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
        fun X ↦ ENNReal.ofReal (h (Xᵀ * X))) =
      ∫ S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) in
          {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        wishartNormConst n k *
          (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
          h (S : Matrix (Fin k) (Fin k) ℝ) * f (S : Matrix (Fin k) (Fin k) ℝ)
        ∂TauCeti.symmetricLebesgue k := by
  have hgram_meas : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hdens_meas : Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦
      (ENNReal.ofReal (h (Xᵀ * X))).toNNReal :=
    (ENNReal.measurable_ofReal.comp (hh_meas.comp hgram_meas)).ennreal_toNNReal
  have heq_wd : ((volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
      fun X ↦ ENNReal.ofReal (h (Xᵀ * X))) =
      (volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
        fun X ↦ ((ENNReal.ofReal (h (Xᵀ * X))).toNNReal : ℝ≥0∞) :=
    withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
      (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
  rw [heq_wd, integral_withDensity_eq_integral_smul hdens_meas]
  have heq_lhs : ∫ X : Matrix (Fin n) (Fin k) ℝ,
      (ENNReal.ofReal (h (Xᵀ * X))).toNNReal • f (Xᵀ * X) =
      ∫ X : Matrix (Fin n) (Fin k) ℝ, h (Xᵀ * X) * f (Xᵀ * X) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul]
    change (ENNReal.ofReal (h (Xᵀ * X))).toReal * f (Xᵀ * X) = _
    rw [ENNReal.toReal_ofReal (hh_nonneg _)]
  have heq_wishart :
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (TauCeti.Probability.wishartGram fun a ↦ WithLp.toLp 2 (X a)) * f (Xᵀ * X)) =
      fun X ↦ h (Xᵀ * X) * f (Xᵀ * X) := by
    funext X
    rw [← rowsToVecs_def, coe_wishartGram_rowsToVecs]
  rw [heq_lhs, ← heq_wishart]
  exact integral_gram_withDensity_eq_symmetricLebesgue hk
    (h := fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      h (S : Matrix (Fin k) (Fin k) ℝ))
    (hh_meas.comp measurable_subtype_coe) (fun S ↦ hh_nonneg _) hf_meas (heq_wishart ▸ hint)

end Papers.arxiv_2506_02220

end
