module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05496.MMSEBridge
public import Papers.arxiv_2510_05496.MultivariateDeBruijn
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Sum

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Closed-Form Gaussian Validation and Linear Gaussian Channel Theory

This module formalizes the exact analytical closed forms for isotropic Gaussian inputs
`X ∼ N(0, P I_n)` (Proposition 2) and linear Gaussian channels `Y_t = A X + Z_t` (Proposition 3
and orthogonal-matrix specialization) of Wadayama (`arXiv:2510.05496v3`) on
`EuclideanSpace ℝ (Fin n)`, using the canonical `ProbabilityTheory.multivariateGaussian` carrier
and proving every formula directly on the genuine channel density, score, Fisher information,
mutual information, and conditional-expectation MMSE:

1. **Canonical isotropic Gaussian bridge**:
   - Identification of `TauCeti.Probability.multivariateGaussianPDFReal 0 (t • 1)` with
     `isotropicGaussianPDF t` and of `multivariateGaussian 0 (t • 1)` with
     `volume.withDensity (fun x ↦ ENNReal.ofReal (isotropicGaussianPDF t x))`.
   - Measure-convolution identification
     `awgnOutputMeasure μX t = μX ∗ multivariateGaussian 0 (t • 1)`
     and continuity-based uniqueness `awgnMarginalPDF_eq_of_awgnOutputMeasure_eq`.
2. **Proposition 2 — Closed forms for isotropic Gaussian inputs `X ∼ N(0, P I_n)`**:
   - Exact AWGN marginal density `isotropicGaussianPDF (P + t)`, score `-(P + t)⁻¹ • y`, Fisher
     information `n / (P + t)`, posterior mean `(P / (P + t)) • y`, MMSE `n * (P * t / (P + t))`,
     mutual information `(n / 2) log(1 + P / t)`, conditional differential entropy
     `(n / 2) log(2πe (P t / (P + t)))`, and per-symbol normalizations.
   - Random-variable identities for independent `X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` via
     `InformationTheory.mutualInfoRV`, conditional expectation `Prob[X | σ(X + Z)]`, and
     `ProbabilityTheory.mmseGiven`.
3. **Proposition 3 — Genuine closed forms for linear Gaussian channels `Y_t = A X + Z_t`**:
   - Output covariance `linearGaussianOutputCov P t A = P A Aᵀ + t I_n`, posterior precision
     `linearGaussianPosteriorPrecision P t A = P⁻¹ I_n + t⁻¹ Aᵀ A`, and Woodbury matrix inverse
     identities.
   - Exact output law, marginal PDF `multivariateGaussianPDFReal 0 (P A Aᵀ + t I_n)`, Fréchet
     derivative and genuine score `-(P A Aᵀ + t I_n)⁻¹ y`, genuine Fisher information
     `tr((P A Aᵀ + t I_n)⁻¹)`, Gaussian differential entropy
     `(n / 2) log(2πe) + (1 / 2) log det(S)`, genuine analytic and random-variable mutual
     information `(1 / 2) log det(I_n + (P / t) A Aᵀ)`, and genuine conditional expectation and
     random-variable MMSE `tr((P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹)` for nonsingular `A`.
4. **Orthogonal channel specialization (`A Aᵀ = I_n`) and formalization notes**:
   - Recovery of the isotropic Gaussian output covariance, mutual information, Fisher information,
     and MMSE closed forms, plus counterexamples and corrected derivations for two minor algebraic
     typos in `arXiv:2510.05496v3` (see `README.md#formalization-notes`).

## Main declarations

- `Papers.«arxiv-2510.05496».multivariateGaussianPDFReal_zero_smul_one`,
  `Papers.«arxiv-2510.05496».multivariateGaussian_zero_smul_one_eq_withDensity`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_eq_of_awgnOutputMeasure_eq`,
  `Papers.«arxiv-2510.05496».awgnOutputMeasure_eq_conv`.
- `Papers.«arxiv-2510.05496».awgnMarginalPDF_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».awgnScoreVec_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».awgnPosteriorMean_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».awgnMMSE_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».awgnMutualInfo_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».div_awgnMutualInfo_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_toReal_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».integral_sub_condExp_sq_multivariateGaussian_smul_one`,
  `Papers.«arxiv-2510.05496».mmseGiven_multivariateGaussian_smul_one`.
- `Papers.«arxiv-2510.05496».linearGaussianOutputCov`,
  `Papers.«arxiv-2510.05496».linearGaussianPosteriorPrecision`,
  `Papers.«arxiv-2510.05496».inv_linearGaussianPosteriorPrecision_eq`,
  `Papers.«arxiv-2510.05496».linearGaussianOutputMeasure`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_linearGaussian`,
  `Papers.«arxiv-2510.05496».hasFDerivAt_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2510.05496».densityScoreVec_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2510.05496».awgnScoreVec_linearGaussian`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo_linearGaussian`,
  `Papers.«arxiv-2510.05496».shannonDiffEntropy_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2510.05496».awgnMutualInfo_linearGaussian`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_toReal_linearGaussian`,
  `Papers.«arxiv-2510.05496».condExp_linearGaussian`,
  `Papers.«arxiv-2510.05496».integral_sub_condExp_sq_linearGaussian`,
  `Papers.«arxiv-2510.05496».card_mul_mmseGiven_linearGaussian`.
- `Papers.«arxiv-2510.05496».linearGaussianOutputCov_of_orthogonal`,
  `Papers.«arxiv-2510.05496».awgnMutualInfo_linearGaussian_of_orthogonal`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo_linearGaussian_of_orthogonal`,
  `Papers.«arxiv-2510.05496».trace_inv_linearGaussianPosteriorPrecision_of_orthogonal`.
- `Papers.«arxiv-2510.05496».div_awgnMutualInfo_linearGaussian`,
  `Papers.«arxiv-2510.05496».perSymbol_awgnMutualInfo_linearGaussian_ne_unnormalized`,
  `Papers.«arxiv-2510.05496».awgnDiffEntropy_sub_awgnMutualInfo_ne_condEntropy`.

## Source correspondence

- Section III-D, Proposition 2 (`\label{prop:gauss-gexit}`), Section VI-A:
  `awgnMarginalPDF_multivariateGaussian_smul_one`, `awgnScoreVec_multivariateGaussian_smul_one`,
  `awgnFisherInfo_multivariateGaussian_smul_one`, `awgnPosteriorMean_multivariateGaussian_smul_one`,
  `awgnMMSE_multivariateGaussian_smul_one`, `awgnMutualInfo_multivariateGaussian_smul_one`,
  `div_awgnMutualInfo_multivariateGaussian_smul_one`,
  `shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one`,
  `div_shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one`,
  `mutualInfoRV_toReal_multivariateGaussian_smul_one`,
  `div_mutualInfoRV_toReal_multivariateGaussian_smul_one`,
  `integral_sub_condExp_sq_multivariateGaussian_smul_one`,
  `card_mul_mmseGiven_multivariateGaussian_smul_one`,
  `mmseGiven_multivariateGaussian_smul_one`.
- Section III-E, Proposition 3, Equations (35)–(38) (`\label{eq:linear-channel}`,
  `\label{eq:I-linear}`, `\label{eq:mmse-linear}`, `\label{eq:fisher-linear}`):
  `linearGaussianOutputCov`, `linearGaussianPosteriorPrecision`,
  `inv_linearGaussianPosteriorPrecision_eq`,
  `mul_inv_linearGaussianPosteriorPrecision_mul_transpose_eq`, `linearGaussianOutputMeasure`,
  `awgnMarginalPDF_linearGaussian`, `awgnScoreVec_linearGaussian`, `awgnFisherInfo_linearGaussian`,
  `shannonDiffEntropy_multivariateGaussianPDFReal`, `awgnMutualInfo_linearGaussian`,
  `mutualInfoRV_toReal_linearGaussian`, `condExp_linearGaussian`,
  `integral_sub_condExp_sq_linearGaussian`, `card_mul_mmseGiven_linearGaussian`.
- Section VI-C (orthogonal linear channel):
  `linearGaussianOutputCov_of_orthogonal`, `awgnMutualInfo_linearGaussian_of_orthogonal`,
  `awgnFisherInfo_linearGaussian_of_orthogonal`,
  `trace_inv_linearGaussianPosteriorPrecision_of_orthogonal`,
  `mutualInfoRV_toReal_linearGaussian_of_orthogonal`,
  `integral_sub_condExp_sq_linearGaussian_of_orthogonal`.
- Formalization notes counterexamples and corrected forms (`main.tex:568`, `main.tex:1095`):
  `div_awgnMutualInfo_linearGaussian`, `perSymbol_awgnMutualInfo_linearGaussian_ne_unnormalized`,
  `awgnDiffEntropy_sub_awgnMutualInfo_ne_condEntropy`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped Convolution ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 0. Canonical Isotropic Gaussian Bridge -/

section CanonicalIsotropicBridge

private lemma inv_smul_one_matrix {n : ℕ} {t : ℝ} (ht : t ≠ 0) :
    (t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]

private lemma toEuclideanLin_smul_one {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = c • x := by
  ext i
  simp

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  simp

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_self_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖K.toEuclideanLin y‖ ^ 2 = ⟪y, (K.transpose * K).toEuclideanLin y⟫ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma memLp_two_of_map_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hX_meas : Measurable X) (hX_law : Prob.map X = multivariateGaussian m S) :
    MemLp X 2 Prob := by
  refine (memLp_map_measure_iff (f := X) (g := id) aestronglyMeasurable_id
    hX_meas.aemeasurable).mp ?_
  rw [hX_law]
  exact IsGaussian.memLp_two_id

/-- The multivariate Gaussian density `multivariateGaussianPDFReal 0 (t • 1)` agrees pointwise with
`isotropicGaussianPDF t` for every `t > 0`. -/
theorem multivariateGaussianPDFReal_zero_smul_one {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      isotropicGaussianPDF t x := by
  rw [multivariateGaussianPDFReal_def, isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin,
    Fintype.card_fin, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    inv_smul_one_matrix ht.ne']
  dsimp only
  rw [sub_zero, toEuclideanLin_smul_one, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpref : (2 * π) ^ (-(n : ℝ) / 2) * (t ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * π * t) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) ht.le, ← Real.rpow_natCast t n,
      ← Real.rpow_mul ht.le]
    congr 2
    ring
  rw [hpref]
  congr 2
  field_simp [ht.ne']

/-- The canonical isotropic Gaussian measure `multivariateGaussian 0 (t • 1)` equals Lebesgue
measure weighted by `isotropicGaussianPDF t` for `t > 0`. -/
theorem multivariateGaussian_zero_smul_one_eq_withDensity {n : ℕ} {t : ℝ} (ht : 0 < t) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (isotropicGaussianPDF t x) := by
  rw [multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul ht) 0,
    multivariateGaussianPDF_def]
  congr 1
  funext x
  rw [multivariateGaussianPDFReal_zero_smul_one ht x]

/-- Continuity-based uniqueness of the AWGN marginal density: if `awgnOutputMeasure μX t` has
continuous nonnegative Lebesgue density `p`, then `awgnMarginalPDF μX t = p` everywhere. -/
theorem awgnMarginalPDF_eq_of_awgnOutputMeasure_eq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hEq : awgnOutputMeasure μX t = volume.withDensity fun y ↦ ENNReal.ofReal (p y)) :
    awgnMarginalPDF μX t = p := by
  rw [awgnOutputMeasure_def] at hEq
  have hae_enn : (fun y ↦ ENNReal.ofReal (awgnMarginalPDF μX t y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (p y) :=
    (withDensity_eq_iff_of_sigmaFinite
      (continuous_awgnMarginalPDF μX t).measurable.ennreal_ofReal.aemeasurable
      hp_cont.measurable.ennreal_ofReal.aemeasurable).mp hEq
  have hae : awgnMarginalPDF μX t =ᵐ[volume] p := by
    filter_upwards [hae_enn] with y hy
    have hto := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (awgnMarginalPDF_nonneg μX t y),
      ENNReal.toReal_ofReal (hp_nonneg y)] at hto
  exact ((continuous_awgnMarginalPDF μX t).ae_eq_iff_eq volume hp_cont).mp hae

/-- Measure-convolution presentation of `awgnOutputMeasure`: for every Borel probability measure
`μX` and `t > 0`, `awgnOutputMeasure μX t = μX ∗ multivariateGaussian 0 (t • 1)`. -/
theorem awgnOutputMeasure_eq_conv {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    awgnOutputMeasure μX t =
      μX ∗ multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (t • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (t • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hfst : (μX.prod ν).map Prod.fst = μX := by
    simp [Measure.map_fst_prod]
  have hsnd : (μX.prod ν).map Prod.snd = ν := by
    simp [Measure.map_snd_prod]
  have hindep : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin n) × _ → _) Prod.snd (μX.prod ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hfst, hsnd]
    exact Measure.map_id
  have hadd := map_add_eq_awgnOutputMeasure (P := μX.prod ν) measurable_fst measurable_snd hindep
    (hsnd.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht))
  rw [hfst] at hadd
  exact hadd.symm

end CanonicalIsotropicBridge

/-! ### 1. Proposition 2 — Closed Forms for Isotropic Gaussian Inputs `X ∼ N(0, P I_n)` -/

section Proposition2

/-- For `P > 0` and `t > 0`, the AWGN marginal density for `X ∼ N(0, P I_n)` equals
`isotropicGaussianPDF (P + t)`. -/
theorem awgnMarginalPDF_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    awgnMarginalPDF
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t =
      isotropicGaussianPDF (P + t) := by
  have hPt : 0 < P + t := add_pos hP ht
  refine awgnMarginalPDF_eq_of_awgnOutputMeasure_eq _
    (contDiff_isotropicGaussianPDF (P + t) (k := ⊤)).continuous
    (isotropicGaussianPDF_nonneg (P + t)) ?_
  rw [awgnOutputMeasure_eq_conv _ ht,
    multivariateGaussian_conv_multivariateGaussian 0 0
      (Matrix.PosSemidef.one.smul hP.le) (Matrix.PosSemidef.one.smul ht.le),
    add_zero, ← add_smul, multivariateGaussian_zero_smul_one_eq_withDensity hPt]

theorem awgnMarginalPDF_multivariateGaussian_smul_one_apply {n : ℕ} {P t : ℝ} (hP : 0 < P)
    (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t y =
      isotropicGaussianPDF (P + t) y :=
  congrFun (awgnMarginalPDF_multivariateGaussian_smul_one hP ht) y

/-- Closed-form score vector field for isotropic Gaussian inputs (`P > 0`, `t > 0`):
`s_{Y_t}(y) = -(P + t)⁻¹ • y`. -/
theorem awgnScoreVec_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnScoreVec
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t y =
      -((P + t)⁻¹) • y := by
  rw [awgnScoreVec_def, awgnMarginalPDF_multivariateGaussian_smul_one hP ht,
    densityScoreVec_isotropicGaussianPDF (add_pos hP ht)]

/-- Closed-form output Fisher information for isotropic Gaussian inputs (`P > 0`, `t > 0`):
`J(Y_t) = n / (P + t)`. -/
theorem awgnFisherInfo_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    awgnFisherInfo
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t =
      (n : ℝ) / (P + t) := by
  rw [awgnFisherInfo_def, awgnMarginalPDF_multivariateGaussian_smul_one hP ht,
    fisherInfo_isotropicGaussianPDF (add_pos hP ht), finrank_euclideanSpace_fin]

/-- Closed-form posterior mean estimator for isotropic Gaussian inputs (`P > 0`, `t > 0`):
`E[X | Y_t = y] = (P / (P + t)) • y`. -/
theorem awgnPosteriorMean_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnPosteriorMean
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t y =
      (P / (P + t)) • y := by
  have hPt : P + t ≠ 0 := (add_pos hP ht).ne'
  rw [awgnPosteriorMean_eq_add_smul_awgnScoreVec _ ht y,
    awgnScoreVec_multivariateGaussian_smul_one hP ht y, smul_smul]
  nth_rw 1 [← one_smul ℝ y]
  rw [← add_smul]
  congr 1
  field_simp [hPt]
  ring

/-- Closed-form minimum mean-square error for isotropic Gaussian inputs (`P > 0`, `t > 0`):
`mmse(t) = n * (P * t / (P + t))`. -/
theorem awgnMMSE_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    awgnMMSE
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t =
      (n : ℝ) * (P * t / (P + t)) := by
  have hPt : P + t ≠ 0 := (add_pos hP ht).ne'
  rw [awgnMMSE_eq_sub_sq_mul_awgnFisherInfo _ ht,
    awgnFisherInfo_multivariateGaussian_smul_one hP ht]
  field_simp [hPt]
  ring

/-- Closed-form mutual information for isotropic Gaussian inputs (`P > 0`, `t > 0`):
`I(X; Y_t) = (n / 2) log(1 + P / t)`. -/
theorem awgnMutualInfo_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    awgnMutualInfo
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
        t =
      (n : ℝ) / 2 * Real.log (1 + P / t) := by
  have hPt : 0 < P + t := add_pos hP ht
  rw [awgnMutualInfo_apply, awgnDiffEntropy_apply,
    awgnMarginalPDF_multivariateGaussian_smul_one hP ht,
    shannonDiffEntropy_isotropicGaussianPDF hPt, shannonDiffEntropy_awgnNoisePDF ht,
    finrank_euclideanSpace_fin, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp [ht.ne']
  ring

/-- Per-symbol mutual information for isotropic Gaussian inputs (`n > 0`, `P > 0`, `t > 0`):
`(1 / n) I(X; Y_t) = (1 / 2) log(1 + P / t)`. -/
theorem div_awgnMutualInfo_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ} (hn : 0 < n)
    (hP : 0 < P) (ht : 0 < t) :
    (n : ℝ)⁻¹ *
        awgnMutualInfo
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
          t =
      (1 / 2 : ℝ) * Real.log (1 + P / t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [awgnMutualInfo_multivariateGaussian_smul_one hP ht]
  field_simp [hn']

/-- Conditional differential entropy `h(X | Y_t) = h(X) - I(X; Y_t)` for isotropic Gaussian inputs
(`P > 0`, `t > 0`): `h(X | Y_t) = (n / 2) log(2πe (P t / (P + t)))`. -/
theorem shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ}
    (hP : 0 < P) (ht : 0 < t) :
    shannonDiffEntropy (isotropicGaussianPDF P : EuclideanSpace ℝ (Fin n) → ℝ) -
        awgnMutualInfo
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
          t =
      (n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (P * t / (P + t))) := by
  have hPt : 0 < P + t := add_pos hP ht
  have h1Pt : 1 + P / t = (P + t) / t := by
    field_simp [ht.ne']
    ring
  rw [shannonDiffEntropy_isotropicGaussianPDF hP, finrank_euclideanSpace_fin,
    awgnMutualInfo_multivariateGaussian_smul_one hP ht, ← mul_sub, h1Pt,
    ← Real.log_div (by positivity) (div_pos hPt ht).ne']
  congr 2
  field_simp [hP.ne', ht.ne', hPt.ne']

/-- Conditional differential entropy `h(X | Y_t) = h(X) - I(X; Y_t)` expressed directly via
`multivariateGaussianPDFReal 0 (P • 1)`. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal_sub_awgnMutualInfo {n : ℕ} {P t : ℝ}
    (hP : 0 < P) (ht : 0 < t) :
    shannonDiffEntropy
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
          (P • (1 : Matrix (Fin n) (Fin n) ℝ))) -
        awgnMutualInfo
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
          t =
      (n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (P * t / (P + t))) := by
  have hpdf : multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
      (P • (1 : Matrix (Fin n) (Fin n) ℝ)) = isotropicGaussianPDF P :=
    funext (multivariateGaussianPDFReal_zero_smul_one hP)
  rw [hpdf]
  exact shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one hP ht

/-- Per-symbol conditional differential entropy for isotropic Gaussian inputs (`n > 0`, `P > 0`,
`t > 0`): `(1 / n) h(X | Y_t) = (1 / 2) log(2πe (P t / (P + t)))`. -/
theorem div_shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one {n : ℕ} {P t : ℝ}
    (hn : 0 < n) (hP : 0 < P) (ht : 0 < t) :
    (n : ℝ)⁻¹ *
        (shannonDiffEntropy (isotropicGaussianPDF P : EuclideanSpace ℝ (Fin n) → ℝ) -
          awgnMutualInfo
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
              (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
            t) =
      (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (P * t / (P + t))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shannonDiffEntropy_sub_awgnMutualInfo_multivariateGaussian_smul_one hP ht]
  field_simp [hn']

/-- **Random-variable Proposition 2 (mutual information)**: for independent `X ∼ N(0, P I_n)` and
`Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`),
`(mutualInfoRV X (X + Z) Prob).toReal = (n / 2) log(1 + P / t)`. -/
theorem mutualInfoRV_toReal_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (X + Z) Prob).toReal = (n : ℝ) / 2 * Real.log (1 + P / t) := by
  have hX2 : MemLp X 2 Prob := memLp_two_of_map_multivariateGaussian hX_meas hX_law
  have hZ_dens : Prob.map Z =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
    hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
  rw [← awgnMutualInfo_eq_mutualInfoRV_toReal hX_meas hZ_meas hIndep hX2 ht hZ_dens, hX_law,
    awgnMutualInfo_multivariateGaussian_smul_one hP ht]

/-- **Random-variable Proposition 2 (per-symbol mutual information)**: for `n > 0` and independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`),
`(1 / n) I(X; X + Z) = (1 / 2) log(1 + P / t)`. -/
theorem div_mutualInfoRV_toReal_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    (hn : 0 < n) {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (n : ℝ)⁻¹ * (mutualInfoRV X (X + Z) Prob).toReal = (1 / 2 : ℝ) * Real.log (1 + P / t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mutualInfoRV_toReal_multivariateGaussian_smul_one hX_meas hZ_meas hIndep hP ht hX_law hZ_law]
  field_simp [hn']

/-- **Random-variable Proposition 2 (conditional-expectation MMSE)**: for independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`),
`E[‖X - E[X | X + Z]‖²] = n * (P * t / (P + t))`. -/
theorem integral_sub_condExp_sq_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∫ ω, ‖X ω - Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (X + Z)] ω‖ ^ 2 ∂Prob =
      (n : ℝ) * (P * t / (P + t)) := by
  have hX2 : MemLp X 2 Prob := memLp_two_of_map_multivariateGaussian hX_meas hX_law
  have hZ_dens : Prob.map Z =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
    hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
  rw [← awgnMMSE_eq_integral_sub_condExp_sq hX_meas hZ_meas hIndep hX2 ht hZ_dens, hX_law,
    awgnMMSE_multivariateGaussian_smul_one hP ht]

/-- **Random-variable Proposition 2 (`mmseGiven` total form)**: for independent `X ∼ N(0, P I_n)`
and `Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`), `n * mmseGiven Prob X (X + Z) = n * (P * t / (P + t))`.
-/
theorem card_mul_mmseGiven_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (n : ℝ) * ProbabilityTheory.mmseGiven Prob X (X + Z) = (n : ℝ) * (P * t / (P + t)) := by
  have hX2 : MemLp X 2 Prob := memLp_two_of_map_multivariateGaussian hX_meas hX_law
  have hZ_dens : Prob.map Z =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
    hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
  rw [← awgnMMSE_eq_card_mul_mmseGiven hX_meas hZ_meas hIndep hX2 ht hZ_dens, hX_law,
    awgnMMSE_multivariateGaussian_smul_one hP ht]

/-- **Random-variable Proposition 2 (per-coordinate `mmseGiven`)**: for `n > 0` and independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`),
`mmseGiven Prob X (X + Z) = P * t / (P + t)`. -/
theorem mmseGiven_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    (hn : 0 < n) {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ProbabilityTheory.mmseGiven Prob X (X + Z) = P * t / (P + t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := card_mul_mmseGiven_multivariateGaussian_smul_one hX_meas hZ_meas hIndep hP ht hX_law
    hZ_law
  exact mul_left_cancel₀ hn' h

end Proposition2

/-! ### 2. Proposition 3 — Genuine Closed Forms for Linear Gaussian Channels `Y_t = A X + Z_t` -/

section Proposition3

/-- Output covariance matrix `Σ_Y = P • (A * Aᵀ) + t • I_n` of the linear Gaussian channel
`Y_t = A X + Z_t` with `X ∼ N(0, P I_n)` and `Z_t ∼ N(0, t I_n)`. -/
def linearGaussianOutputCov {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P • (A * A.transpose) + t • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem linearGaussianOutputCov_def {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    linearGaussianOutputCov P t A =
      P • (A * A.transpose) + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- `linearGaussianOutputCov P t A` is symmetric. -/
theorem isSymm_linearGaussianOutputCov {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianOutputCov P t A).IsSymm := by
  rw [linearGaussianOutputCov_def]
  exact ((Matrix.isSymm_mul_transpose_self A).smul P).add (Matrix.isSymm_one.smul t)

/-- `linearGaussianOutputCov P t A` is Hermitian. -/
theorem isHermitian_linearGaussianOutputCov {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianOutputCov P t A).IsHermitian :=
  isSymm_linearGaussianOutputCov P t A

/-- For `P ≥ 0` and `t > 0`, `linearGaussianOutputCov P t A` is positive definite for every
`n × n` matrix `A`. -/
theorem posDef_linearGaussianOutputCov {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianOutputCov P t A).PosDef := by
  rw [linearGaussianOutputCov_def, add_comm]
  have hAAt : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one :
        (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).mul_mul_conjTranspose_same A
  exact (Matrix.PosDef.one.smul ht).add_posSemidef (hAAt.smul hP)

/-- Posterior precision matrix `P⁻¹ • I_n + t⁻¹ • (Aᵀ * A)` of `X` given `Y_t = A X + Z_t` for
`X ∼ N(0, P I_n)` and `Z_t ∼ N(0, t I_n)`. -/
def linearGaussianPosteriorPrecision {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + t⁻¹ • (A.transpose * A)

theorem linearGaussianPosteriorPrecision_def {n : ℕ} (P t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    linearGaussianPosteriorPrecision P t A =
      P⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + t⁻¹ • (A.transpose * A) := by rfl

/-- `linearGaussianPosteriorPrecision P t A` is symmetric. -/
theorem isSymm_linearGaussianPosteriorPrecision {n : ℕ} (P t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianPosteriorPrecision P t A).IsSymm := by
  rw [linearGaussianPosteriorPrecision_def]
  exact (Matrix.isSymm_one.smul P⁻¹).add ((Matrix.isSymm_transpose_mul_self A).smul t⁻¹)

/-- `linearGaussianPosteriorPrecision P t A` is Hermitian. -/
theorem isHermitian_linearGaussianPosteriorPrecision {n : ℕ} (P t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianPosteriorPrecision P t A).IsHermitian :=
  isSymm_linearGaussianPosteriorPrecision P t A

/-- For `P > 0` and `t > 0`, `linearGaussianPosteriorPrecision P t A` is positive definite for
every `n × n` matrix `A`. -/
theorem posDef_linearGaussianPosteriorPrecision {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianPosteriorPrecision P t A).PosDef := by
  rw [linearGaussianPosteriorPrecision_def]
  have hAtA : (A.transpose * A).PosSemidef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one :
        (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).conjTranspose_mul_mul_same A
  exact (Matrix.PosDef.one.smul (inv_pos.mpr hP)).add_posSemidef
    (hAtA.smul (inv_nonneg.mpr ht.le))

/-- **Woodbury matrix inverse identity** for the linear Gaussian channel (`P > 0`, `t > 0`):
`(P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹ = P I_n - P² Aᵀ (P A Aᵀ + t I_n)⁻¹ A`. -/
theorem inv_linearGaussianPosteriorPrecision_eq {n : ℕ} {P t : ℝ} (hP : 0 < P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianPosteriorPrecision P t A)⁻¹ =
      P • (1 : Matrix (Fin n) (Fin n) ℝ) -
        P ^ 2 • (A.transpose * (linearGaussianOutputCov P t A)⁻¹ * A) := by
  set S := linearGaussianOutputCov P t A
  have hS : S.PosDef := posDef_linearGaussianOutputCov hP.le ht A
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  refine Matrix.inv_eq_right_inv ?_
  have h1 : linearGaussianPosteriorPrecision P t A * (P • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      1 + (t⁻¹ * P) • (A.transpose * A) := by
    rw [linearGaussianPosteriorPrecision_def, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hP.ne', one_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hpush : P ^ 2 • (linearGaussianPosteriorPrecision P t A * A.transpose) =
      (t⁻¹ * P) • (A.transpose * S) := by
    rw [linearGaussianPosteriorPrecision_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, smul_add, smul_smul, smul_smul]
    dsimp only [S]
    rw [linearGaussianOutputCov_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, ← Matrix.mul_assoc A.transpose A A.transpose, smul_add, smul_smul,
      smul_smul, add_comm]
    congr 1
    · congr 1; field_simp [ht.ne']
    · congr 1; field_simp [hP.ne', ht.ne']
  have h2 : linearGaussianPosteriorPrecision P t A * (P ^ 2 • (A.transpose * S⁻¹ * A)) =
      (t⁻¹ * P) • (A.transpose * A) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.smul_mul,
      ← Matrix.smul_mul, hpush, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc A.transpose S S⁻¹, hS_mul_inv, Matrix.mul_one]
  rw [Matrix.mul_sub, h1, h2, add_sub_cancel_right]

/-- Transformed posterior covariance identity for `W = A X` (`P > 0`, `t > 0`):
`A (P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹ Aᵀ = t I_n - t² (P A Aᵀ + t I_n)⁻¹`. -/
theorem mul_inv_linearGaussianPosteriorPrecision_mul_transpose_eq {n : ℕ} {P t : ℝ}
    (hP : 0 < P) (ht : 0 < t) (A : Matrix (Fin n) (Fin n) ℝ) :
    A * (linearGaussianPosteriorPrecision P t A)⁻¹ * A.transpose =
      t • (1 : Matrix (Fin n) (Fin n) ℝ) - t ^ 2 • (linearGaussianOutputCov P t A)⁻¹ := by
  set S := linearGaussianOutputCov P t A
  have hS : S.PosDef := posDef_linearGaussianOutputCov hP.le ht A
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hinv_mul_S : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  set Q := P • (A * A.transpose)
  have hQ : Q = S - t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [Q, S]
    rw [linearGaussianOutputCov_def, add_sub_cancel_right]
  have hrew : A * (P • (1 : Matrix (Fin n) (Fin n) ℝ) -
      P ^ 2 • (A.transpose * S⁻¹ * A)) * A.transpose = Q - Q * S⁻¹ * Q := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← sq]
    simp only [Matrix.mul_assoc]
  have hQ_prod : Q * S⁻¹ * Q =
      S - t • (1 : Matrix (Fin n) (Fin n) ℝ) -
        t • (1 : Matrix (Fin n) (Fin n) ℝ) + t ^ 2 • S⁻¹ := by
    rw [hQ, Matrix.sub_mul, hS_mul_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hinv_mul_S,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← sq]
    abel
  rw [inv_linearGaussianPosteriorPrecision_eq hP ht A, hrew, hQ_prod, hQ]
  abel

/-- Trace form of Brown's MMSE–Fisher identity for `W = A X` (`P > 0`, `t > 0`):
`tr(A (P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹ Aᵀ) = n t - t² tr((P A Aᵀ + t I_n)⁻¹)`. -/
theorem trace_mul_inv_linearGaussianPosteriorPrecision_mul_transpose {n : ℕ} {P t : ℝ}
    (hP : 0 < P) (ht : 0 < t) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * (linearGaussianPosteriorPrecision P t A)⁻¹ * A.transpose).trace =
      (n : ℝ) * t - t ^ 2 * (linearGaussianOutputCov P t A)⁻¹.trace := by
  rw [mul_inv_linearGaussianPosteriorPrecision_mul_transpose_eq hP ht A, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul, mul_comm t (n : ℝ)]

/-- For `P ≥ 0` and `t > 0`, `I_n + (P / t) • (A * Aᵀ)` is positive definite. -/
theorem posDef_one_add_div_smul_mul_transpose {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (A * A.transpose)).PosDef := by
  have hAAt : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one :
        (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).mul_mul_conjTranspose_same A
  exact Matrix.PosDef.one.add_posSemidef (hAAt.smul (div_nonneg hP ht.le))

/-- For `P ≥ 0` and `t > 0`, `det(I_n + (P / t) • (A * Aᵀ)) > 0`. -/
theorem det_one_add_div_smul_mul_transpose_pos {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    0 < ((1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (A * A.transpose)).det :=
  (posDef_one_add_div_smul_mul_transpose hP ht A).det_pos

/-- Factorization `linearGaussianOutputCov P t A = (t • I_n) * (I_n + (P / t) • (A * Aᵀ))` for
`t ≠ 0`. -/
theorem linearGaussianOutputCov_eq_smul_one_mul {n : ℕ} (P : ℝ) {t : ℝ} (ht : t ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    linearGaussianOutputCov P t A =
      (t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + (P / t) • (A * A.transpose)) := by
  rw [linearGaussianOutputCov_def, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, mul_div_cancel₀ P ht, add_comm]

/-- Determinant factorization `det(P A Aᵀ + t I_n) = t^n det(I_n + (P / t) A Aᵀ)` for `t ≠ 0`. -/
theorem det_linearGaussianOutputCov {n : ℕ} (P : ℝ) {t : ℝ} (ht : t ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearGaussianOutputCov P t A).det =
      t ^ n * (1 + (P / t) • (A * A.transpose)).det := by
  rw [linearGaussianOutputCov_eq_smul_one_mul P ht A, Matrix.det_mul, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one]

/-- Measure-level output law of the linear Gaussian channel `Y_t = A X + Z_t`: for `P ≥ 0` and
`t ≥ 0`, the convolution of `(N(0, P I_n)).map A.toEuclideanLin` with `N(0, t I_n)` equals
`N(0, linearGaussianOutputCov P t A)`. -/
theorem linearGaussianOutputMeasure {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 ≤ t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) ∗
        multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      multivariateGaussian 0 (linearGaussianOutputCov P t A) := by
  have hP1 : (P • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hP
  have ht1 : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul ht
  have hAAt : (P • (A * A.transpose)).PosSemidef := by
    have h1 : (A * A.transpose).PosSemidef := by
      simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosSemidef.one :
          (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).mul_mul_conjTranspose_same A
    exact h1.smul hP
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) hP1 A 0
  simp only [add_zero, map_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hmap
  rw [hmap, multivariateGaussian_conv_multivariateGaussian 0 0 hAAt ht1, add_zero,
    linearGaussianOutputCov_def]

/-- Exact AWGN output measure for the linearly transformed Gaussian input
`W = A X ∼ (N(0, P I_n)).map A.toEuclideanLin` (`P ≥ 0`, `t > 0`). -/
theorem awgnOutputMeasure_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    awgnOutputMeasure
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      multivariateGaussian 0 (linearGaussianOutputCov P t A) := by
  have hprob : IsProbabilityMeasure
      ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) :=
    (Measure.isProbabilityMeasure_map_iff
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  rw [awgnOutputMeasure_eq_conv _ ht, linearGaussianOutputMeasure hP ht.le A]

/-- Continuity of `multivariateGaussianPDFReal 0 S` for any `n × n` covariance matrix `S`. -/
private lemma continuous_multivariateGaussianPDFReal_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S) := by
  rw [multivariateGaussianPDFReal_def]
  have hlin : Continuous (S⁻¹.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  have hquad : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      -⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ / 2) :=
    (((continuous_id.sub continuous_const).inner
      (hlin.comp (continuous_id.sub continuous_const))).neg).div_const 2
  exact continuous_const.mul (Real.continuous_exp.comp hquad)

/-- Exact AWGN marginal density of the linear Gaussian channel (`P ≥ 0`, `t > 0`):
`awgnMarginalPDF ((N(0, P I_n)).map A.toEuclideanLin) t = multivariateGaussianPDFReal 0 Σ_Y`. -/
theorem awgnMarginalPDF_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    awgnMarginalPDF
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      multivariateGaussianPDFReal 0 (linearGaussianOutputCov P t A) := by
  have hprob : IsProbabilityMeasure
      ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) :=
    (Measure.isProbabilityMeasure_map_iff
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  refine awgnMarginalPDF_eq_of_awgnOutputMeasure_eq _
    (continuous_multivariateGaussianPDFReal_zero (linearGaussianOutputCov P t A))
    (multivariateGaussianPDFReal_nonneg 0 (linearGaussianOutputCov P t A)) ?_
  rw [awgnOutputMeasure_linearGaussian hP ht A,
    multivariateGaussian_eq_withDensity (posDef_linearGaussianOutputCov hP ht A) 0,
    multivariateGaussianPDF_def]

theorem awgnMarginalPDF_linearGaussian_apply {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t y =
      multivariateGaussianPDFReal 0 (linearGaussianOutputCov P t A) y :=
  congrFun (awgnMarginalPDF_linearGaussian hP ht A) y

/-- Fréchet derivative of the centered multivariate Gaussian density
`multivariateGaussianPDFReal 0 S` for a positive-definite covariance matrix `S`:
`D(p_S)(y) v = p_S(y) * ⟪-(S⁻¹ y), v⟫`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (multivariateGaussianPDFReal 0 S)
      ((multivariateGaussianPDFReal 0 S y) • innerSL ℝ (-(S⁻¹.toEuclideanLin y))) y := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL_symm : S⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hquad_raw : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪u, L u⟫)
      ((2 : ℝ) • innerSL ℝ (L y)) y := by
    refine ((hasFDerivAt_id y).inner ℝ L.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, FunLike.coe_smul,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
    rw [← hL_symm y v, real_inner_comm v (S⁻¹.toEuclideanLin y)]
    ring
  have hexp_arg : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ -⟪u - 0, S⁻¹.toEuclideanLin (u - 0)⟫ / 2)
      (innerSL ℝ (-(S⁻¹.toEuclideanLin y))) y := by
    have hrew : (fun u : EuclideanSpace ℝ (Fin n) ↦ -⟪u - 0, S⁻¹.toEuclideanLin (u - 0)⟫ / 2) =
        fun u ↦ (-(1 / 2 : ℝ)) * ⟪u, L u⟫ := by
      funext u
      simp only [sub_zero, L, LinearMap.coe_toContinuousLinearMap']
      ring
    rw [hrew]
    refine (hquad_raw.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_neg_left,
      smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
    ring
  have hpdf_eq : multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S =
      fun u ↦ ((2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-⟪u - 0, S⁻¹.toEuclideanLin (u - 0)⟫ / 2) :=
    multivariateGaussianPDFReal_def 0 S
  rw [hpdf_eq]
  refine (hexp_arg.exp.const_mul
      ((2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Genuine score vector field of a centered nondegenerate multivariate Gaussian density (`S > 0`):
`densityScoreVec (multivariateGaussianPDFReal 0 S) y = -(S⁻¹ y)`. -/
theorem densityScoreVec_multivariateGaussianPDFReal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    densityScoreVec (multivariateGaussianPDFReal 0 S) y = -(S⁻¹.toEuclideanLin y) := by
  have hpos : 0 < multivariateGaussianPDFReal 0 S y :=
    multivariateGaussianPDFReal_pos hS.det_pos 0 y
  have hlog : HasFDerivAt (fun u ↦ Real.log (multivariateGaussianPDFReal 0 S u))
      (innerSL ℝ (-(S⁻¹.toEuclideanLin y))) y := by
    refine ((hasFDerivAt_multivariateGaussianPDFReal hS y).log hpos.ne').congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hpos.ne']
  rw [densityScoreVec_apply, hlog.fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply
    (-(S⁻¹.toEuclideanLin y))

/-- Genuine channel score vector field of the linear Gaussian channel `Y_t = A X + Z_t`
(`P ≥ 0`, `t > 0`): `s_{Y_t}(y) = -(P A Aᵀ + t I_n)⁻¹ y`. -/
theorem awgnScoreVec_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    awgnScoreVec
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t y =
      -((linearGaussianOutputCov P t A)⁻¹.toEuclideanLin y) := by
  rw [awgnScoreVec_def, awgnMarginalPDF_linearGaussian hP ht A,
    densityScoreVec_multivariateGaussianPDFReal (posDef_linearGaussianOutputCov hP ht A) y]

/-- **Proposition 3 (Fisher information, Eq. `eq:fisher-linear`)**: for `P ≥ 0` and `t > 0`, the
genuine output Fisher information of `Y_t = A X + Z_t` equals `tr((P A Aᵀ + t I_n)⁻¹)`. -/
theorem awgnFisherInfo_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    awgnFisherInfo
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      (linearGaussianOutputCov P t A)⁻¹.trace := by
  set μW := (multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin
  have hprob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  set S := linearGaussianOutputCov P t A
  have hS : S.PosDef := posDef_linearGaussianOutputCov hP ht A
  have hS_inv_symm : S⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hB : (S⁻¹ * S⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.inv.isHermitian.eq]
  have hinv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hfisher_eq : awgnFisherInfo μW t =
      ∫ y, ‖awgnScoreVec μW t y‖ ^ 2 ∂(awgnOutputMeasure μW t) := by
    rw [integral_awgnOutputMeasure]
    simp_rw [smul_eq_mul]
    exact (awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq μW t).symm
  have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖awgnScoreVec μW t y‖ ^ 2) =
      fun y ↦ ⟪y - 0, (S⁻¹ * S⁻¹).toEuclideanLin (y - 0)⟫ := by
    funext y
    rw [awgnScoreVec_linearGaussian hP ht A y, norm_neg, ← real_inner_self_eq_norm_sq,
      hS_inv_symm y (S⁻¹.toEuclideanLin y), ← toEuclideanLin_mul_apply, sub_zero]
  rw [hfisher_eq, awgnOutputMeasure_linearGaussian hP ht A, hpt,
    integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hB 0,
    integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
    covMatrix_multivariateGaussian 0 hS.posSemidef, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]

/-- Exact differential entropy of a centered nondegenerate multivariate Gaussian density (`S > 0`):
`h(N(0, S)) = (n / 2) log(2πe) + (1 / 2) log det(S)`. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    shannonDiffEntropy (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S) =
      (n : ℝ) / 2 * Real.log (2 * π * Real.exp 1) + (1 / 2 : ℝ) * Real.log S.det := by
  have hinv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hint_log : ∫ y, multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S y *
      Real.log (multivariateGaussianPDFReal 0 S y) =
      ∫ y, Real.log (multivariateGaussianPDFReal 0 S y) ∂(multivariateGaussian 0 S) := by
    rw [multivariateGaussian_eq_withDensity hS 0, multivariateGaussianPDF_def,
      integral_withDensity_eq_integral_toReal_smul
        ((continuous_multivariateGaussianPDFReal_zero S).measurable.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    funext y
    rw [ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg 0 S y), smul_eq_mul]
  have hlog_pt : (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.log (multivariateGaussianPDFReal 0 S y)) =
      fun y ↦ ((-(n : ℝ) / 2) * Real.log (2 * π) - (1 / 2 : ℝ) * Real.log S.det) -
        (1 / 2 : ℝ) * ⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ := by
    funext y
    have hdet_rpow : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
    have hpi_rpow : 0 < (2 * π) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
    dsimp only
    rw [Real.log_mul (mul_pos hpi_rpow hdet_rpow).ne' (Real.exp_pos _).ne',
      Real.log_mul hpi_rpow.ne' hdet_rpow.ne',
      Real.log_rpow (by positivity), Real.log_rpow hS.det_pos, Real.log_exp]
    ring
  have hint_quad : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫) (multivariateGaussian 0 S) :=
    (integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ 0).const_mul _
  have hquad_val : ∫ y, ⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ ∂(multivariateGaussian 0 S) =
      (n : ℝ) := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.inv.isHermitian 0,
      integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian 0 hS.posSemidef, hinv_mul, Matrix.trace_one, Fintype.card_fin]
  rw [shannonDiffEntropy_def, hint_log, hlog_pt,
    integral_sub (integrable_const _) hint_quad, integral_const, probReal_univ, one_smul,
    integral_const_mul, hquad_val, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- **Proposition 3 (analytic mutual information, Eq. `eq:I-linear`)**: for `P ≥ 0` and `t > 0`,
`awgnMutualInfo ((N(0, P I_n)).map A.toEuclideanLin) t = (1 / 2) log det(I_n + (P / t) A Aᵀ)`. -/
theorem awgnMutualInfo_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    awgnMutualInfo
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      (1 / 2 : ℝ) *
        Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (A * A.transpose)).det := by
  have hdet_pos := det_one_add_div_smul_mul_transpose_pos hP ht A
  have htn : 0 < t ^ n := pow_pos ht n
  rw [awgnMutualInfo_apply, awgnDiffEntropy_apply, awgnMarginalPDF_linearGaussian hP ht A,
    shannonDiffEntropy_multivariateGaussianPDFReal (posDef_linearGaussianOutputCov hP ht A),
    shannonDiffEntropy_awgnNoisePDF ht,
    det_linearGaussianOutputCov P ht.ne' A, Real.log_mul htn.ne' hdet_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) ht.ne']
  ring

/-- **Proposition 3 (random-variable mutual information, Eq. `eq:I-linear`)**: for independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P ≥ 0`, `t > 0`) and nonsingular `A` (`A.det ≠ 0`),
`(mutualInfoRV X (A X + Z) Prob).toReal = (1 / 2) log det(I_n + (P / t) A Aᵀ)`. -/
theorem mutualInfoRV_toReal_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) Prob).toReal =
      (1 / 2 : ℝ) *
        Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (A * A.transpose)).det := by
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hAinv_meas : Measurable (A⁻¹.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
  set W : Ω → EuclideanSpace ℝ (Fin n) := A.toEuclideanLin ∘ X
  have hW_meas : Measurable W := hA_meas.comp hX_meas
  have hY_meas : Measurable (W + Z) := hW_meas.add hZ_meas
  have hAinvW : A⁻¹.toEuclideanLin ∘ W = X := by
    funext ω
    change A⁻¹.toEuclideanLin (A.toEuclideanLin (X ω)) = X ω
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      toEuclideanLin_one_apply]
  have hMI_eq : mutualInfoRV X (W + Z) Prob = mutualInfoRV W (W + Z) Prob := by
    refine le_antisymm ?_ ?_
    · rw [← hAinvW]
      simpa using mutualInfoRV_comp_le (P := Prob) (X := W) (Y := W + Z)
        hW_meas.aemeasurable hY_meas.aemeasurable hAinv_meas measurable_id
    · simpa [W] using mutualInfoRV_comp_le (P := Prob) (X := X) (Y := W + Z)
        hX_meas.aemeasurable hY_meas.aemeasurable hA_meas measurable_id
  have hW_indep : W ⟂ᵢ[Prob] Z := hIndep.comp hA_meas measurable_id
  have hW_law : Prob.map W =
      (multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin := by
    rw [← Measure.map_map hA_meas hX_meas, hX_law]
  have hW_gauss : Prob.map W = multivariateGaussian 0 (P • (A * A.transpose)) := by
    have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Matrix.PosSemidef.one.smul hP) A 0
    simp only [add_zero, map_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hmap
    exact hW_law.trans hmap
  have hW2 : MemLp W 2 Prob := memLp_two_of_map_multivariateGaussian hW_meas hW_gauss
  have hZ_dens : Prob.map Z =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
    hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
  change (mutualInfoRV X (W + Z) Prob).toReal = _
  rw [hMI_eq, ← awgnMutualInfo_eq_mutualInfoRV_toReal hW_meas hZ_meas hW_indep hW2 ht hZ_dens,
    hW_law, awgnMutualInfo_linearGaussian hP ht A]

/-- Tweedie posterior mean for `W = A X` given `Y_t = A X + Z_t` (`P ≥ 0`, `t > 0`):
`E[A X | Y_t = y] = (P • (A * Aᵀ * Σ_Y⁻¹)) y`. -/
theorem awgnPosteriorMean_linearGaussian {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    awgnPosteriorMean
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t y =
      (P • (A * A.transpose * (linearGaussianOutputCov P t A)⁻¹)).toEuclideanLin y := by
  set μW := (multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin
  have hprob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff
      A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance
  set S := linearGaussianOutputCov P t A
  have hS : S.PosDef := posDef_linearGaussianOutputCov hP ht A
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) - t • S⁻¹ = P • (A * A.transpose * S⁻¹) := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - t • S⁻¹
        = (S - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * S⁻¹ := by
            rw [Matrix.sub_mul, hS_mul_inv, Matrix.smul_mul, Matrix.one_mul]
      _ = (P • (A * A.transpose)) * S⁻¹ := by
            dsimp only [S]
            rw [linearGaussianOutputCov_def, add_sub_cancel_right]
      _ = P • (A * A.transpose * S⁻¹) := Matrix.smul_mul _ _ _
  rw [awgnPosteriorMean_eq_add_smul_awgnScoreVec μW ht y, awgnScoreVec_linearGaussian hP ht A y,
    ← hmat, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, smul_neg, sub_eq_add_neg]

/-- **Genuine conditional expectation for the linear Gaussian channel**: for independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P ≥ 0`, `t > 0`) and nonsingular `A` (`A.det ≠ 0`),
`E[X | A X + Z] = P Aᵀ (P A Aᵀ + t I_n)⁻¹ (A X + Z)` almost surely. -/
theorem condExp_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (fun ω ↦ A.toEuclideanLin (X ω) + Z ω)] =ᵐ[Prob]
      fun ω ↦ (P • (A.transpose * (linearGaussianOutputCov P t A)⁻¹)).toEuclideanLin
        (A.toEuclideanLin (X ω) + Z ω) := by
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  set W : Ω → EuclideanSpace ℝ (Fin n) := A.toEuclideanLin ∘ X
  have hW_meas : Measurable W := hA_meas.comp hX_meas
  have hW_indep : W ⟂ᵢ[Prob] Z := hIndep.comp hA_meas measurable_id
  have hW_law : Prob.map W =
      (multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin := by
    rw [← Measure.map_map hA_meas hX_meas, hX_law]
  have hW_gauss : Prob.map W = multivariateGaussian 0 (P • (A * A.transpose)) := by
    have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Matrix.PosSemidef.one.smul hP) A 0
    simp only [add_zero, map_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hmap
    exact hW_law.trans hmap
  have hW2 : MemLp W 2 Prob := memLp_two_of_map_multivariateGaussian hW_meas hW_gauss
  have hZ_dens : Prob.map Z =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
    hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
  have hcondW := awgnPosteriorMean_comp_eq_condExp hW_meas hZ_meas hW_indep hW2 ht hZ_dens
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A⁻¹.toEuclideanLin.toContinuousLinearMap
  have hTW : (⇑T ∘ W) = X := by
    funext ω
    change A⁻¹.toEuclideanLin (A.toEuclideanLin (X ω)) = X ω
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      toEuclideanLin_one_apply]
  have hcomm := T.comp_condExp_comm
    (m := (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap (W + Z))
    (hW2.integrable one_le_two)
  rw [hTW] at hcomm
  filter_upwards [hcomm.symm, hcondW] with ω hω1 hω2
  change Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap (W + Z)] ω = _
  rw [hω1, Function.comp_apply, ← hω2, hW_law, awgnPosteriorMean_linearGaussian hP ht A]
  change A⁻¹.toEuclideanLin
      ((P • (A * A.transpose * (linearGaussianOutputCov P t A)⁻¹)).toEuclideanLin
        ((W + Z) ω)) = _
  rw [← toEuclideanLin_mul_apply, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mul]
  rfl

/-- **Proposition 3 (random-variable MMSE, Eq. `eq:mmse-linear`)**: for independent
`X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)` (`P > 0`, `t > 0`) and nonsingular `A` (`A.det ≠ 0`),
`E[‖X - E[X | A X + Z]‖²] = tr((P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹)`. -/
theorem integral_sub_condExp_sq_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∫ ω, ‖X ω - Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (fun ω ↦ A.toEuclideanLin (X ω) + Z ω)] ω‖ ^ 2 ∂Prob =
      (linearGaussianPosteriorPrecision P t A)⁻¹.trace := by
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  set W : Ω → EuclideanSpace ℝ (Fin n) := A.toEuclideanLin ∘ X
  set Y : Ω → EuclideanSpace ℝ (Fin n) := W + Z
  have hW_meas : Measurable W := hA_meas.comp hX_meas
  have hY_meas : Measurable Y := hW_meas.add hZ_meas
  have hX2 : MemLp X 2 Prob := memLp_two_of_map_multivariateGaussian hX_meas hX_law
  set S := linearGaussianOutputCov P t A
  have hS : S.PosDef := posDef_linearGaussianOutputCov hP.le ht A
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  set K := P • (A.transpose * S⁻¹)
  have hK_symm : (K.transpose * K).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hY_law : Prob.map Y = multivariateGaussian 0 S := by
    have hW_indep : W ⟂ᵢ[Prob] Z := hIndep.comp hA_meas measurable_id
    have hW_law : Prob.map W =
        (multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin := by
      rw [← Measure.map_map hA_meas hX_meas, hX_law]
    have hZ_dens : Prob.map Z =
        volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) :=
      hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht)
    rw [map_add_eq_awgnOutputMeasure hW_meas hZ_meas hW_indep hZ_dens, hW_law,
      awgnOutputMeasure_linearGaussian hP.le ht A]
  have hnormX : ∫ ω, ‖X ω‖ ^ 2 ∂Prob = (P • (1 : Matrix (Fin n) (Fin n) ℝ)).trace := by
    have hcontN : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) :=
      continuous_norm.pow 2
    rw [← integral_map hX_meas.aemeasurable hcontN.aestronglyMeasurable, hX_law]
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
        fun x ↦ ⟪x - 0, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (x - 0)⟫ := by
      funext x
      rw [sub_zero, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    rw [hpt,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        Matrix.isHermitian_one 0,
      integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hP.le), Matrix.one_mul]
  have hcond := condExp_linearGaussian hX_meas hZ_meas hIndep hP.le ht hA hX_law hZ_law
  have hnorm_cond :
      ∫ ω, ‖Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Y] ω‖ ^ 2
        ∂Prob = P ^ 2 * (A.transpose * S⁻¹ * A).trace := by
    have hcongr :
        ∫ ω, ‖Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Y] ω‖ ^ 2
          ∂Prob = ∫ ω, ‖K.toEuclideanLin (Y ω)‖ ^ 2 ∂Prob := by
      refine integral_congr_ae ?_
      filter_upwards [hcond] with ω hω
      change ‖Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
          (fun ω ↦ A.toEuclideanLin (X ω) + Z ω)] ω‖ ^ 2 = _
      rw [hω]
      rfl
    have hcontK : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖K.toEuclideanLin y‖ ^ 2) :=
      (K.toEuclideanLin.continuous_of_finiteDimensional.norm).pow 2
    have hptK : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖K.toEuclideanLin y‖ ^ 2) =
        fun y ↦ ⟪y - 0, (K.transpose * K).toEuclideanLin (y - 0)⟫ := by
      funext y
      rw [sub_zero, inner_toEuclideanLin_self_eq]
    have hK_trans : K.transpose = P • (S⁻¹ * A) := by
      dsimp only [K]
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        show S⁻¹.transpose = S⁻¹ from hS.inv.isHermitian]
    have htraceK : (K.transpose * K * S).trace = P ^ 2 * (A.transpose * S⁻¹ * A).trace := by
      rw [hK_trans]
      dsimp only [K]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← sq,
        Matrix.mul_assoc S⁻¹ A (A.transpose * S⁻¹),
        Matrix.mul_assoc S⁻¹ (A * (A.transpose * S⁻¹)) S,
        Matrix.mul_assoc A (A.transpose * S⁻¹) S, Matrix.mul_assoc A.transpose S⁻¹ S, hS_inv_mul,
        Matrix.mul_one, ← Matrix.mul_assoc S⁻¹ A A.transpose, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (S⁻¹ * A) A.transpose, Matrix.mul_assoc]
    rw [hcongr, ← integral_map hY_meas.aemeasurable hcontK.aestronglyMeasurable, hY_law, hptK,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hK_symm 0,
      integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_right, add_zero,
      covMatrix_multivariateGaussian 0 hS.posSemidef, htraceK]
  change ∫ ω, ‖X ω - Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap Y]
    ω‖ ^ 2 ∂Prob = _
  rw [ProbabilityTheory.integral_norm_sub_condExp_sq hY_meas.comap_le hX2, hnormX, hnorm_cond,
    inv_linearGaussianPosteriorPrecision_eq hP ht A]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, S]

/-- **Proposition 3 (`mmseGiven` form)**: for independent `X ∼ N(0, P I_n)` and `Z ∼ N(0, t I_n)`
(`P > 0`, `t > 0`) and nonsingular `A` (`A.det ≠ 0`),
`n * mmseGiven Prob X (A X + Z) = tr((P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹)`. -/
theorem card_mul_mmseGiven_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (n : ℝ) * ProbabilityTheory.mmseGiven Prob X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) =
      (linearGaussianPosteriorPrecision P t A)⁻¹.trace := by
  cases n with
  | zero =>
    simp [Matrix.trace]
  | succ k =>
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [ProbabilityTheory.mmseGiven_def, ProbabilityTheory.mmse_def,
      integral_sub_condExp_sq_linearGaussian hX_meas hZ_meas hIndep hP ht hA hX_law hZ_law]
    field_simp [hne]

end Proposition3

/-! ### 3. Orthogonal Matrix Specialization (`A * Aᵀ = I_n`) -/

section OrthogonalSpecialization

private lemma det_ne_zero_of_mul_transpose_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAt : A * A.transpose = 1) : A.det ≠ 0 := by
  intro h0
  have h1 : (A * A.transpose).det = 1 := by rw [hAAt, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma transpose_mul_eq_one_of_mul_transpose_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAt : A * A.transpose = 1) : A.transpose * A = 1 := by
  have hdet : A.det ≠ 0 := det_ne_zero_of_mul_transpose_eq_one hAAt
  have hinv : A⁻¹ = A.transpose := Matrix.inv_eq_right_inv hAAt
  rw [← hinv]
  exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)

/-- When `A * Aᵀ = I_n`, the output covariance matrix simplifies to
`linearGaussianOutputCov P t A = (P + t) • I_n`. -/
theorem linearGaussianOutputCov_of_orthogonal {n : ℕ} (P t : ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAAt : A * A.transpose = 1) :
    linearGaussianOutputCov P t A = (P + t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [linearGaussianOutputCov_def, hAAt, add_smul]

/-- When `A * Aᵀ = I_n`, `P ≥ 0`, and `t > 0`, the linear Gaussian mutual information reduces to
`(n / 2) log(1 + P / t)`. -/
theorem awgnMutualInfo_linearGaussian_of_orthogonal {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAAt : A * A.transpose = 1) :
    awgnMutualInfo
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      (n : ℝ) / 2 * Real.log (1 + P / t) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 + P / t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_smul, one_smul]
  rw [awgnMutualInfo_linearGaussian hP ht A, hAAt, h1, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, Real.log_pow]
  ring

/-- When `A * Aᵀ = I_n`, `P ≥ 0`, and `t > 0`, the linear Gaussian Fisher information reduces to
`n / (P + t)`. -/
theorem awgnFisherInfo_linearGaussian_of_orthogonal {n : ℕ} {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAAt : A * A.transpose = 1) :
    awgnFisherInfo
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      (n : ℝ) / (P + t) := by
  have hPt : P + t ≠ 0 := (add_pos_of_nonneg_of_pos hP ht).ne'
  rw [awgnFisherInfo_linearGaussian hP ht A, linearGaussianOutputCov_of_orthogonal P t hAAt,
    inv_smul_one_matrix hPt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, inv_mul_eq_div]

/-- When `A * Aᵀ = I_n`, `P > 0`, and `t > 0`, the posterior covariance trace reduces to
`tr((P⁻¹ I_n + t⁻¹ Aᵀ A)⁻¹) = n * (P * t / (P + t))`. -/
theorem trace_inv_linearGaussianPosteriorPrecision_of_orthogonal {n : ℕ} {P t : ℝ}
    (hP : 0 < P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hAAt : A * A.transpose = 1) :
    (linearGaussianPosteriorPrecision P t A)⁻¹.trace = (n : ℝ) * (P * t / (P + t)) := by
  have hAtA : A.transpose * A = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one hAAt
  have hPt : P + t ≠ 0 := (add_pos hP ht).ne'
  have hsum : P⁻¹ + t⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hP) (inv_pos.mpr ht)).ne'
  have hprec : linearGaussianPosteriorPrecision P t A =
      (P⁻¹ + t⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [linearGaussianPosteriorPrecision_def, hAtA, add_smul]
  rw [hprec, inv_smul_one_matrix hsum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  field_simp [hP.ne', ht.ne', hPt]
  ring

/-- Random-variable mutual information specialization for orthogonal linear Gaussian channels
(`A * Aᵀ = I_n`, `P ≥ 0`, `t > 0`). -/
theorem mutualInfoRV_toReal_linearGaussian_of_orthogonal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 ≤ P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAt : A * A.transpose = 1)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) Prob).toReal =
      (n : ℝ) / 2 * Real.log (1 + P / t) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 + P / t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_smul, one_smul]
  rw [mutualInfoRV_toReal_linearGaussian hX_meas hZ_meas hIndep hP ht
    (det_ne_zero_of_mul_transpose_eq_one hAAt) hX_law hZ_law, hAAt, h1, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one, Real.log_pow]
  ring

/-- Random-variable conditional-expectation MMSE specialization for orthogonal linear Gaussian
channels (`A * Aᵀ = I_n`, `P > 0`, `t > 0`). -/
theorem integral_sub_condExp_sq_linearGaussian_of_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {X Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z) (hIndep : X ⟂ᵢ[Prob] Z)
    {P t : ℝ} (hP : 0 < P) (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAAt : A * A.transpose = 1)
    (hX_law : Prob.map X = multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hZ_law : Prob.map Z = multivariateGaussian 0 (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∫ ω, ‖X ω - Prob[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (fun ω ↦ A.toEuclideanLin (X ω) + Z ω)] ω‖ ^ 2 ∂Prob =
      (n : ℝ) * (P * t / (P + t)) := by
  rw [integral_sub_condExp_sq_linearGaussian hX_meas hZ_meas hIndep hP ht
    (det_ne_zero_of_mul_transpose_eq_one hAAt) hX_law hZ_law,
    trace_inv_linearGaussianPosteriorPrecision_of_orthogonal hP ht hAAt]

end OrthogonalSpecialization

/-! ### 4. Formalization Notes: Typo Counterexamples and Corrected Forms (`main.tex:568`,
`main.tex:1095`) -/

section FormalizationNotes

/-- Sharp per-symbol mutual information formula for linear Gaussian channels (repairing the
missing `1 / n` factor in Section VI-C, `main.tex:1095`): for `n > 0`, `P ≥ 0`, and `t > 0`,
`I(X; A X + Z_t) / n = (1 / (2 n)) log det(I_n + (P / t) A Aᵀ)`. -/
theorem div_awgnMutualInfo_linearGaussian {n : ℕ} {P t : ℝ} (hn : 0 < n) (hP : 0 ≤ P)
    (ht : 0 < t) (A : Matrix (Fin n) (Fin n) ℝ) :
    (n : ℝ)⁻¹ * awgnMutualInfo
        ((multivariateGaussian 0 (P • (1 : Matrix (Fin n) (Fin n) ℝ))).map A.toEuclideanLin) t =
      (1 / (2 * (n : ℝ))) *
        Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) + (P / t) • (A * A.transpose)).det := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [awgnMutualInfo_linearGaussian hP ht A]
  field_simp [hn_ne]

/-- Counterexample to the unnormalized per-symbol formula printed in Section VI-C (`main.tex:1095`):
at `n = 4`, `P = 1`, `t = 1`, and orthogonal `A = I_4`,
`I(X; A X + Z_1) / 4 = (1 / 2) log 2 ≠ 2 log 2 = (1 / 2) log det(I_4 + (1 / 1) I_4 I_4ᵀ)`. -/
theorem perSymbol_awgnMutualInfo_linearGaussian_ne_unnormalized :
    (4 : ℝ)⁻¹ * awgnMutualInfo
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
            ((1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))).map
          (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin) 1 ≠
      (1 / 2 : ℝ) * Real.log
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) +
          (1 / 1 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) *
            (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose)).det := by
  have hAAt : (1 : Matrix (Fin 4) (Fin 4) ℝ) * (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose = 1 := by
    simp
  rw [awgnMutualInfo_linearGaussian_of_orthogonal (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num) hAAt]
  have hdet : ((1 : Matrix (Fin 4) (Fin 4) ℝ) +
      (1 / 1 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose)).det = (2 : ℝ) ^ 4 := by
    rw [hAAt, div_one, one_smul, show (1 : Matrix (Fin 4) (Fin 4) ℝ) + 1 =
      (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) by rw [two_smul],
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  rw [hdet, Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  linarith

/-- Counterexample to the proof-sketch identity `h(X | Y_t) = h(Y_t) - I(X; Y_t)` printed in
Proposition 2 (`main.tex:568`): at `n = 1`, `P = 1`, `t = 2`,
`h(Y_2) - I(X; Y_2) = (1 / 2) log(4 π e) ≠ (1 / 2) log(4 π e / 3) = h(X | Y_2)`. -/
theorem awgnDiffEntropy_sub_awgnMutualInfo_ne_condEntropy :
    awgnDiffEntropy
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 2 -
      awgnMutualInfo
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 2 ≠
      (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (1 * 2 / (1 + 2))) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  rw [awgnMutualInfo_apply, sub_sub_cancel, shannonDiffEntropy_awgnNoisePDF ht]
  intro h
  have hlog : Real.log (2 * π * Real.exp 1 * 2) =
      Real.log (2 * π * Real.exp 1 * (1 * 2 / (1 + 2))) := by
    have h' : (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * 2) =
        (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * (1 * 2 / (1 + 2))) := by
      simpa using h
    linarith
  have harg := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) hlog
  have hpi : 0 < 2 * π * Real.exp 1 := by positivity
  nlinarith

end FormalizationNotes

end Papers.arxiv_2510_05496
end
