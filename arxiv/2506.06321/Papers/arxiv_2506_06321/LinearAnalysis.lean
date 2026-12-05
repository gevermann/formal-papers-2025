module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anju Anand, Emrah Akyol, "On the Interplay
   of Privacy, Persuasion and Quantization", arXiv:2506.06321 (v1),
   https://arxiv.org/abs/2506.06321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06321.LinearNoQuantization

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Asymptotics, Monotonicity, and Benchmark Analysis for Linear Strategic Signaling

This module analyzes the unquantized optimal linear strategic encoder of Anju Anand and Emrah
Akyol, *"On the Interplay of Privacy, Persuasion and Quantization"* (`arXiv:2506.06321v1`),
under standard Lean axioms.

## Main declarations

* **Strong-privacy asymptotic regime (`λ → ∞`)**: `optimalAlpha_eq_div_add_sqrt`,
  `covThetaMsg_neg_rho_div_r`, `optimalNu_neg_rho_div_r`,
  `covariance_sourceTheta_transmittedMessage_neg_rho_div_r`,
  `indepFun_sourceTheta_transmittedMessage_neg_rho_div_r`, `tendsto_optimalAlpha_atTop`,
  `tendsto_optimalNu_atTop`, `tendsto_optimalKappa_atTop`,
  `tendsto_linearEavesdropperDistortion_atTop`, `tendsto_linearDecoderDistortion_atTop`,
  `tendsto_linearEncoderMSE_atTop`, and the uncorrelated specializations `*_rho_zero_atTop`.
* **Uncorrelated Gaussian case (`ρ = 0`)**: `optimalAlpha_rho_zero`, `optimalAlpha_rho_zero_pos`,
  `decoderGainRhoZero`, `optimalAlpha_rho_zero_strictAnti`,
  `optimalKappa_comp_optimalAlpha_rho_zero_strictMono`, `appendixB_termT_eq_zero`,
  `linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti`,
  `decoderDistortion_centeredBivariateGaussian_optimalAlpha_strictAnti`, and
  `linearDecoderDistortion_optimalAlpha_lt_at_zero`.
* **General-`ρ` strict monotonicity and `𝒩(0, I₂)` benchmarks**: `optimalAlpha_ne_of_ne`,
  `linearEavesdropperDistortion_comp_optimalAlpha_strictMono`,
  `linearEncoderMSE_comp_optimalAlpha_strictMonoOn`, measure-theoretic wrappers, and exact
  evaluations at `σ_X = 1, r = 1, ρ = 0` for `λ = 0, 1`.

## Source correspondence

* Section III-A (`186–205`): strong-privacy limit `α*(λ) → -ρ / r` and asymptotic independence.
* Section III-A, Theorem 3 (`thm:Ddec`, `196–204`) & Appendix B (`615–637`): strict decrease of
  decoder distortion for `ρ = 0`, and general-`ρ` strict monotonicity of `D_θ(α*(λ))` and `D_E`.
* Section III-A (`194–200`): `𝒩(0, I₂)` benchmark evaluations at `λ = 0` and `λ = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_06321

/-! ### Strong-Privacy Asymptotic Regime (`λ → ∞`) -/

section AsymptoticRegime

/-- Rationalized representation `α*(λ) = 2 (1 - λ ρ r) / ((1 + λ r²) + √Δ)` for `0 < 1 + λ r²`. -/
theorem optimalAlpha_eq_div_add_sqrt {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0)
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (hA : 0 < 1 + lam * r ^ 2) :
    optimalAlpha r ρ lam =
      2 * (1 - lam * ρ * r) / ((1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) :=
  (optimalAlphaRational_eq_optimalAlpha hr hrρ hρ₁ hρ₂ hA).symm.trans
    (optimalAlphaRational_def r ρ lam)

/-- At `α = -ρ / r`, the cross-covariance polynomial `c_s(-ρ / r)` vanishes. -/
theorem covThetaMsg_neg_rho_div_r {σ_X r ρ : ℝ} (hr : r ≠ 0) :
    covThetaMsg σ_X (σ_X * r) ρ (-ρ / r) = 0 := by
  rw [covThetaMsg_def, show (-ρ / r) * (σ_X * r) ^ 2 = (-ρ / r * r) * (σ_X ^ 2 * r) by ring,
    div_mul_cancel₀ _ hr]; ring

/-- At `α = -ρ / r`, the eavesdropper's MMSE gain vanishes: `ν*(-ρ / r) = 0`. -/
theorem optimalNu_neg_rho_div_r {σ_X r ρ : ℝ} (hr : r ≠ 0) :
    optimalNu σ_X (σ_X * r) ρ (-ρ / r) = 0 := by
  rw [optimalNu_def, covThetaMsg_neg_rho_div_r hr, zero_div]

/-- At `α = -ρ / r`, the covariance between `sourceTheta` and `Y = X - (ρ / r) θ` is zero. -/
theorem covariance_sourceTheta_transmittedMessage_neg_rho_div_r {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (hr : r ≠ 0) :
    cov[sourceTheta, transmittedMessage (linearEncoder (-ρ / r)) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = 0 := by
  rw [covariance_sourceTheta_transmittedMessage_linearEncoder hρ₁ hρ₂,
    covThetaMsg_neg_rho_div_r hr]

/-- At `α = -ρ / r`, `sourceTheta` and the transmitted message `Y = X - (ρ / r) θ` are
stochastically independent under `centeredBivariateGaussianMeasure σ_X r ρ`. -/
theorem indepFun_sourceTheta_transmittedMessage_neg_rho_div_r {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (hr : r ≠ 0) :
    IndepFun sourceTheta (transmittedMessage (linearEncoder (-ρ / r)) sourceX sourceTheta)
      (centeredBivariateGaussianMeasure σ_X r ρ) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-ρ / r) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hEq : (fun ω ↦ (sourceTheta ω,
      transmittedMessage (linearEncoder (-ρ / r)) sourceX sourceTheta ω)) = L := by
    ext ω <;> simp only [L, sourceTheta_apply, transmittedMessage_apply, linearEncoder_apply,
      sourceX_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
  have hG : HasGaussianLaw (fun ω ↦ (sourceTheta ω,
      transmittedMessage (linearEncoder (-ρ / r)) sourceX sourceTheta ω))
      (centeredBivariateGaussianMeasure σ_X r ρ) := by
    rw [hEq]; exact IsGaussian.hasGaussianLaw_id.map_fun L
  exact hG.indepFun_of_covariance_eq_zero
    (covariance_sourceTheta_transmittedMessage_neg_rho_div_r hρ₁ hρ₂ hr)

/-- As `λ → ∞`, `optimalAlpha r ρ lam` converges to `-ρ / r`. -/
theorem tendsto_optimalAlpha_atTop {r ρ : ℝ} (hr : 0 < r) (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    (hrρ : ρ + r ≠ 0) :
    Tendsto (optimalAlpha r ρ) atTop (nhds (-ρ / r)) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun lam : ℝ ↦ 2 * (lam⁻¹ - ρ * r)) atTop (nhds (2 * (0 - ρ * r))) :=
    tendsto_const_nhds.mul (hinv.sub tendsto_const_nhds)
  have hA : Tendsto (fun lam : ℝ ↦ lam⁻¹ + r ^ 2) atTop (nhds (0 + r ^ 2)) :=
    hinv.add tendsto_const_nhds
  have hB : Tendsto
      (fun lam : ℝ ↦ (lam⁻¹ + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * lam⁻¹ - (lam⁻¹) ^ 2))
      atTop (nhds ((0 + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * 0 - 0 ^ 2))) :=
    (hA.pow 2).sub (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinv).sub (hinv.pow 2)))
  have hB_sqrt : Tendsto
      (fun lam : ℝ ↦ √((lam⁻¹ + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * lam⁻¹ - (lam⁻¹) ^ 2)))
      atTop (nhds (r ^ 2)) := by
    have hlim : √((0 + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * 0 - 0 ^ 2)) = r ^ 2 := by
      rw [show (0 + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * 0 - 0 ^ 2) = (r ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg r)]
    simpa only [hlim] using hB.sqrt
  have hden : Tendsto (fun lam : ℝ ↦ (lam⁻¹ + r ^ 2) +
        √((lam⁻¹ + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * lam⁻¹ - (lam⁻¹) ^ 2)))
      atTop (nhds (2 * r ^ 2)) := by
    have hsum := hA.add hB_sqrt
    rwa [show (0 : ℝ) + r ^ 2 + r ^ 2 = 2 * r ^ 2 by ring] at hsum
  have hquot : Tendsto (fun lam : ℝ ↦ (2 * (lam⁻¹ - ρ * r)) / ((lam⁻¹ + r ^ 2) +
        √((lam⁻¹ + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * lam⁻¹ - (lam⁻¹) ^ 2))))
      atTop (nhds (-ρ / r)) := by
    have hdiv := hnum.div hden (by positivity : 2 * r ^ 2 ≠ 0)
    rwa [show 2 * (0 - ρ * r) / (2 * r ^ 2) = -ρ / r by field_simp [hr_ne]; ring] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  rw [optimalAlpha_eq_div_add_sqrt hr_ne hrρ hρ₁ hρ₂ (by positivity)]
  have hdisc : (lam⁻¹ + r ^ 2) ^ 2 - 4 * r * (ρ + r) * (ρ * r * lam⁻¹ - (lam⁻¹) ^ 2) =
      (lam⁻¹) ^ 2 * alphaDiscriminant r ρ lam := by
    rw [alphaDiscriminant_def]; field_simp [hlam_ne]
  rw [hdisc, Real.sqrt_mul (sq_nonneg lam⁻¹), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hlam)),
    show 2 * (lam⁻¹ - ρ * r) = lam⁻¹ * (2 * (1 - lam * ρ * r)) by field_simp [hlam_ne],
    show lam⁻¹ + r ^ 2 + lam⁻¹ * √(alphaDiscriminant r ρ lam) =
      lam⁻¹ * ((1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) by field_simp [hlam_ne],
    mul_div_mul_left _ _ (inv_ne_zero hlam_ne)]

private lemma varianceMsg_neg_rho_div_r {σ_X r ρ : ℝ} (hr : r ≠ 0) :
    varianceMsg σ_X (σ_X * r) ρ (-ρ / r) = σ_X ^ 2 * (1 - ρ ^ 2) := by
  rw [varianceMsg_scale, show 1 + 2 * ρ * r * (-ρ / r) + r ^ 2 * (-ρ / r) ^ 2 =
      1 - ρ ^ 2 by field_simp [hr]; ring]

private lemma continuousAt_varianceMsg (σ_X σ_θ ρ α : ℝ) :
    ContinuousAt (varianceMsg σ_X σ_θ ρ) α := by
  rw [show varianceMsg σ_X σ_θ ρ =
      fun x ↦ σ_X ^ 2 + 2 * x * ρ * σ_X * σ_θ + x ^ 2 * σ_θ ^ 2 by ext x; rw [varianceMsg_def]]
  exact ((continuousAt_const.add ((((continuousAt_const.mul continuousAt_id).mul
    continuousAt_const).mul continuousAt_const).mul continuousAt_const)).add
    ((continuousAt_id.pow 2).mul continuousAt_const))

private lemma continuousAt_covXMsg (σ_X σ_θ ρ α : ℝ) : ContinuousAt (covXMsg σ_X σ_θ ρ) α := by
  rw [show covXMsg σ_X σ_θ ρ = fun x ↦ σ_X ^ 2 + x * ρ * σ_X * σ_θ by ext x; rw [covXMsg_def]]
  exact continuousAt_const.add
    (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const)

private lemma continuousAt_covThetaMsg (σ_X σ_θ ρ α : ℝ) :
    ContinuousAt (covThetaMsg σ_X σ_θ ρ) α := by
  rw [show covThetaMsg σ_X σ_θ ρ =
      fun x ↦ ρ * σ_X * σ_θ + x * σ_θ ^ 2 by ext x; rw [covThetaMsg_def]]
  exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)

private lemma continuousAt_covSumMsg (σ_X σ_θ ρ α : ℝ) :
    ContinuousAt (covSumMsg σ_X σ_θ ρ) α := by
  rw [show covSumMsg σ_X σ_θ ρ = fun x ↦ covXMsg σ_X σ_θ ρ x + covThetaMsg σ_X σ_θ ρ x by
    ext x; exact covSumMsg_eq_add σ_X σ_θ ρ x]
  exact (continuousAt_covXMsg σ_X σ_θ ρ α).add (continuousAt_covThetaMsg σ_X σ_θ ρ α)

/-- As `λ → ∞`, the optimal eavesdropper gain `ν*(α*(λ))` converges to `0`. -/
theorem tendsto_optimalNu_atTop {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    Tendsto (fun lam ↦ optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) atTop (nhds 0) := by
  have hα := tendsto_optimalAlpha_atTop hr (le_of_lt hρ₁) (le_of_lt hρ₂) hrρ
  have hcont : ContinuousAt (optimalNu σ_X (σ_X * r) ρ) (-ρ / r) := by
    rw [show optimalNu σ_X (σ_X * r) ρ = fun x ↦
        covThetaMsg σ_X (σ_X * r) ρ x / varianceMsg σ_X (σ_X * r) ρ x by
      ext x; rw [optimalNu_def]]
    exact (continuousAt_covThetaMsg σ_X (σ_X * r) ρ (-ρ / r)).div
      (continuousAt_varianceMsg σ_X (σ_X * r) ρ (-ρ / r))
      (varianceMsg_ne_zero hσ hρ₁ hρ₂ (-ρ / r))
  have hres := hcont.tendsto.comp hα
  rwa [optimalNu_neg_rho_div_r (ne_of_gt hr)] at hres

/-- As `λ → ∞`, the optimal decoder gain `κ*(α*(λ))` converges to `1`. -/
theorem tendsto_optimalKappa_atTop {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    Tendsto (fun lam ↦ optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) atTop (nhds 1) := by
  have hα := tendsto_optimalAlpha_atTop hr (le_of_lt hρ₁) (le_of_lt hρ₂) hrρ
  have hcont : ContinuousAt (optimalKappa σ_X (σ_X * r) ρ) (-ρ / r) := by
    rw [show optimalKappa σ_X (σ_X * r) ρ = fun x ↦
        covXMsg σ_X (σ_X * r) ρ x / varianceMsg σ_X (σ_X * r) ρ x by
      ext x; rw [optimalKappa_def]]
    exact (continuousAt_covXMsg σ_X (σ_X * r) ρ (-ρ / r)).div
      (continuousAt_varianceMsg σ_X (σ_X * r) ρ (-ρ / r))
      (varianceMsg_ne_zero hσ hρ₁ hρ₂ (-ρ / r))
  have hκ1 : optimalKappa σ_X (σ_X * r) ρ (-ρ / r) = 1 := by
    have hv := varianceMsg_ne_zero (σ_θ := σ_X * r) hσ hρ₁ hρ₂ (-ρ / r)
    have hsum := optimalKappa_add_mul_optimalNu hv
    rw [optimalNu_neg_rho_div_r (ne_of_gt hr), mul_zero, add_zero] at hsum; exact hsum
  have hres := hcont.tendsto.comp hα
  rwa [hκ1] at hres

/-- As `λ → ∞`, the equilibrium eavesdropper distortion `D_θ(α*(λ))` converges to `(σ_X r)²`. -/
theorem tendsto_linearEavesdropperDistortion_atTop {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    Tendsto (fun lam ↦ linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds ((σ_X * r) ^ 2)) := by
  have hα := tendsto_optimalAlpha_atTop hr (le_of_lt hρ₁) (le_of_lt hρ₂) hrρ
  have hν := tendsto_optimalNu_atTop hσ hr hρ₁ hρ₂ hrρ
  have hcov : Tendsto (fun lam ↦ covThetaMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds 0) := by
    have hres := (continuousAt_covThetaMsg σ_X (σ_X * r) ρ (-ρ / r)).tendsto.comp hα
    rwa [covThetaMsg_neg_rho_div_r (ne_of_gt hr)] at hres
  have hvar : Tendsto (fun lam ↦ varianceMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds (σ_X ^ 2 * (1 - ρ ^ 2))) := by
    have hres := (continuousAt_varianceMsg σ_X (σ_X * r) ρ (-ρ / r)).tendsto.comp hα
    rwa [varianceMsg_neg_rho_div_r (ne_of_gt hr)] at hres
  have htot : Tendsto
      (fun lam ↦ linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds ((σ_X * r) ^ 2 - 2 * 0 * 0 + 0 ^ 2 * (σ_X ^ 2 * (1 - ρ ^ 2)))) := by
    rw [show (fun lam ↦ linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) =
        fun lam ↦ (σ_X * r) ^ 2 - 2 * optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) *
          covThetaMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) +
          (optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) ^ 2 *
          varianceMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) by
      ext lam; rw [linearEavesdropperDistortion_def, linearEavesdropperDistortionGain_def]]
    exact (tendsto_const_nhds.sub ((hν.const_mul 2).mul hcov)).add ((hν.pow 2).mul hvar)
  simpa only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] using htot

/-- As `λ → ∞`, the equilibrium decoder distortion `D_D(α*(λ))` converges to `ρ² σ_X²`. -/
theorem tendsto_linearDecoderDistortion_atTop {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    Tendsto (fun lam ↦ linearDecoderDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds (ρ ^ 2 * σ_X ^ 2)) := by
  have hα := tendsto_optimalAlpha_atTop hr (le_of_lt hρ₁) (le_of_lt hρ₂) hrρ
  have hcont : ContinuousAt (fun x ↦ (1 - ρ ^ 2) * σ_X ^ 2 * x ^ 2 * (σ_X * r) ^ 2 /
      varianceMsg σ_X (σ_X * r) ρ x) (-ρ / r) :=
    (((continuousAt_const.mul (continuousAt_id.pow 2)).mul continuousAt_const)).div
      (continuousAt_varianceMsg σ_X (σ_X * r) ρ (-ρ / r))
      (varianceMsg_ne_zero hσ hρ₁ hρ₂ (-ρ / r))
  have hlim : (1 - ρ ^ 2) * σ_X ^ 2 * (-ρ / r) ^ 2 * (σ_X * r) ^ 2 /
      varianceMsg σ_X (σ_X * r) ρ (-ρ / r) = ρ ^ 2 * σ_X ^ 2 := by
    rw [varianceMsg_neg_rho_div_r (ne_of_gt hr)]
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hσ_ne : σ_X ≠ 0 := ne_of_gt hσ
    have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
    field_simp [hr_ne, hσ_ne, h1]
  have hres := hcont.tendsto.comp hα
  rw [hlim] at hres
  exact hres.congr fun lam ↦
    (linearDecoderDistortion_eq_div (varianceMsg_ne_zero hσ hρ₁ hρ₂ _)).symm

/-- As `λ → ∞`, the equilibrium encoder MSE `D_E(α*(λ))` converges to `(σ_X (r + ρ))²`. -/
theorem tendsto_linearEncoderMSE_atTop {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    Tendsto (fun lam ↦ linearEncoderMSE σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds ((σ_X * (r + ρ)) ^ 2)) := by
  have hα := tendsto_optimalAlpha_atTop hr (le_of_lt hρ₁) (le_of_lt hρ₂) hrρ
  have hκ := tendsto_optimalKappa_atTop hσ hr hρ₁ hρ₂ hrρ
  have hcov_lim : covSumMsg σ_X (σ_X * r) ρ (-ρ / r) = σ_X ^ 2 * (1 - ρ ^ 2) := by
    rw [covSumMsg_eq_add, covThetaMsg_neg_rho_div_r (ne_of_gt hr), add_zero]
    rw [← varianceMsg_neg_rho_div_r (σ_X := σ_X) (ne_of_gt hr), ← covXMsg_add_mul_covThetaMsg,
      covThetaMsg_neg_rho_div_r (ne_of_gt hr), mul_zero, add_zero]
  have hcov : Tendsto (fun lam ↦ covSumMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds (σ_X ^ 2 * (1 - ρ ^ 2))) := by
    have hres := (continuousAt_covSumMsg σ_X (σ_X * r) ρ (-ρ / r)).tendsto.comp hα
    rwa [hcov_lim] at hres
  have hvar : Tendsto (fun lam ↦ varianceMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds (σ_X ^ 2 * (1 - ρ ^ 2))) := by
    have hres := (continuousAt_varianceMsg σ_X (σ_X * r) ρ (-ρ / r)).tendsto.comp hα
    rwa [varianceMsg_neg_rho_div_r (ne_of_gt hr)] at hres
  have htot : Tendsto (fun lam ↦ linearEncoderMSE σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      atTop (nhds (σ_X ^ 2 + 2 * ρ * σ_X * (σ_X * r) + (σ_X * r) ^ 2 -
        2 * 1 * (σ_X ^ 2 * (1 - ρ ^ 2)) + 1 ^ 2 * (σ_X ^ 2 * (1 - ρ ^ 2)))) := by
    rw [show (fun lam ↦ linearEncoderMSE σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) =
        fun lam ↦ σ_X ^ 2 + 2 * ρ * σ_X * (σ_X * r) + (σ_X * r) ^ 2 -
          2 * optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) *
            covSumMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) +
          (optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) ^ 2 *
            varianceMsg σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) by
      ext lam; rw [linearEncoderMSE_def, linearEncoderMSEGain_def]]
    exact (tendsto_const_nhds.sub ((hκ.const_mul 2).mul hcov)).add ((hκ.pow 2).mul hvar)
  have hring : σ_X ^ 2 + 2 * ρ * σ_X * (σ_X * r) + (σ_X * r) ^ 2 -
      2 * 1 * (σ_X ^ 2 * (1 - ρ ^ 2)) + 1 ^ 2 * (σ_X ^ 2 * (1 - ρ ^ 2)) =
      (σ_X * (r + ρ)) ^ 2 := by ring
  rwa [hring] at htot

/-- For `ρ = 0` and `r > 0`, `optimalAlpha r 0 lam → 0` as `λ → ∞`. -/
theorem tendsto_optimalAlpha_rho_zero_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (optimalAlpha r 0) atTop (nhds 0) := by
  simpa using tendsto_optimalAlpha_atTop (r := r) (ρ := 0) hr (by norm_num) (by norm_num)
    (by linarith)

/-- For `ρ = 0`, `σ_X > 0`, and `r > 0`, the decoder gain `κ*(α*(λ)) → 1` as `λ → ∞`. -/
theorem tendsto_optimalKappa_rho_zero_atTop {σ_X r : ℝ} (hσ : 0 < σ_X) (hr : 0 < r) :
    Tendsto (fun lam ↦ optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)) atTop (nhds 1) :=
  tendsto_optimalKappa_atTop hσ hr (by norm_num) (by norm_num) (by linarith)

/-- For `ρ = 0`, `σ_X > 0`, and `r > 0`, the equilibrium decoder distortion `D_D(α*(λ)) → 0`. -/
theorem tendsto_linearDecoderDistortion_rho_zero_atTop {σ_X r : ℝ} (hσ : 0 < σ_X) (hr : 0 < r) :
    Tendsto (fun lam ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 lam))
      atTop (nhds 0) := by
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
    tendsto_linearDecoderDistortion_atTop (ρ := 0) hσ hr (by norm_num) (by norm_num) (by linarith)

/-- For `ρ = 0`, `σ_X > 0`, and `r > 0`, the equilibrium encoder MSE `D_E(α*(λ)) → (σ_X r)²`. -/
theorem tendsto_linearEncoderMSE_rho_zero_atTop {σ_X r : ℝ} (hσ : 0 < σ_X) (hr : 0 < r) :
    Tendsto (fun lam ↦ linearEncoderMSE σ_X (σ_X * r) 0 (optimalAlpha r 0 lam))
      atTop (nhds ((σ_X * r) ^ 2)) := by
  simpa only [add_zero] using
    tendsto_linearEncoderMSE_atTop (ρ := 0) hσ hr (by norm_num) (by norm_num) (by linarith)

end AsymptoticRegime

/-! ### Uncorrelated Gaussian Case (`ρ = 0`): Strict Decrease of Decoder Distortion with `λ` -/

section UncorrelatedDecoderDistortion

/-- Closed-form `α*(λ) = (-(1 + λ r²) + √((1 + λ r²)² + 4 r²)) / (2 r²)` at `ρ = 0`. -/
theorem optimalAlpha_rho_zero (r lam : ℝ) :
    optimalAlpha r 0 lam =
      (-(1 + lam * r ^ 2) + √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2)) / (2 * r ^ 2) := by
  rw [optimalAlpha_def, alphaDiscriminant_rho_zero]; ring_nf

/-- For `ρ = 0` and `r > 0`, `optimalAlpha r 0 lam > 0` for every `λ ∈ ℝ`. -/
theorem optimalAlpha_rho_zero_pos {r : ℝ} (hr : 0 < r) (lam : ℝ) : 0 < optimalAlpha r 0 lam := by
  rw [optimalAlpha_rho_zero]
  have hlt : (1 + lam * r ^ 2) ^ 2 < (1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2 := by
    have : 0 < 4 * r ^ 2 := by positivity
    linarith
  have hsqrt : 1 + lam * r ^ 2 < √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) := by
    calc 1 + lam * r ^ 2 ≤ |1 + lam * r ^ 2| := le_abs_self _
      _ = √((1 + lam * r ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  exact div_pos (by linarith) (by positivity)

/-- For `ρ = 0` and `r > 0`, `0 ≤ optimalAlpha r 0 lam` for every `λ ∈ ℝ`. -/
theorem optimalAlpha_rho_zero_nonneg {r : ℝ} (hr : 0 < r) (lam : ℝ) : 0 ≤ optimalAlpha r 0 lam :=
  le_of_lt (optimalAlpha_rho_zero_pos hr lam)

/-- For `ρ = 0` and `r > 0`, `linearEncoder (optimalAlpha r 0 lam)` is partially revealing. -/
theorem isPartiallyRevealing_linearEncoder_optimalAlpha_rho_zero {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    IsPartiallyRevealing (linearEncoder (optimalAlpha r 0 lam)) id := by
  rw [isPartiallyRevealing_linearEncoder_id_iff]
  exact ne_of_gt (optimalAlpha_rho_zero_pos hr lam)

/-- Helper function `f(α) = σ_X² / (σ_X² + α² σ_θ²)` for the MMSE decoder gain at `ρ = 0`. -/
noncomputable def decoderGainRhoZero (σ_X σ_θ α : ℝ) : ℝ :=
  σ_X ^ 2 / (σ_X ^ 2 + α ^ 2 * σ_θ ^ 2)

theorem decoderGainRhoZero_def (σ_X σ_θ α : ℝ) :
    decoderGainRhoZero σ_X σ_θ α = σ_X ^ 2 / (σ_X ^ 2 + α ^ 2 * σ_θ ^ 2) := by rfl

/-- When `ρ = 0`, `optimalKappa σ_X σ_θ 0 α = decoderGainRhoZero σ_X σ_θ α`. -/
theorem optimalKappa_rho_zero (σ_X σ_θ α : ℝ) :
    optimalKappa σ_X σ_θ 0 α = decoderGainRhoZero σ_X σ_θ α := by
  rw [optimalKappa_def, covXMsg_rho_zero, varianceMsg_rho_zero, decoderGainRhoZero_def]

/-- For `σ_X > 0`, `decoderGainRhoZero σ_X σ_θ α` is strictly positive. -/
theorem decoderGainRhoZero_pos {σ_X σ_θ : ℝ} (hσX : 0 < σ_X) (α : ℝ) :
    0 < decoderGainRhoZero σ_X σ_θ α := by
  rw [decoderGainRhoZero_def]
  have hnum : 0 < σ_X ^ 2 := sq_pos_of_pos hσX
  exact div_pos hnum (add_pos_of_pos_of_nonneg hnum (by positivity))

/-- Exact derivative `f'(α) = -2 α σ_X² σ_θ² / (σ_X² + α² σ_θ²)²`. -/
theorem hasDerivAt_decoderGainRhoZero {σ_X σ_θ : ℝ} (hσX : 0 < σ_X) (α : ℝ) :
    HasDerivAt (decoderGainRhoZero σ_X σ_θ)
      (-2 * α * σ_X ^ 2 * σ_θ ^ 2 / (σ_X ^ 2 + α ^ 2 * σ_θ ^ 2) ^ 2) α := by
  rw [show decoderGainRhoZero σ_X σ_θ = fun x ↦ σ_X ^ 2 / (σ_X ^ 2 + x ^ 2 * σ_θ ^ 2) by
    ext x; rw [decoderGainRhoZero_def]]
  have hden_pos : 0 < σ_X ^ 2 + α ^ 2 * σ_θ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσX) (by positivity)
  have hden_deriv : HasDerivAt (fun x ↦ σ_X ^ 2 + x ^ 2 * σ_θ ^ 2) (2 * α * σ_θ ^ 2) α := by
    convert (hasDerivAt_const α (σ_X ^ 2)).fun_add
      ((hasDerivAt_pow 2 α).mul_const (σ_θ ^ 2)) using 1; ring
  convert (hasDerivAt_const α (σ_X ^ 2)).fun_div hden_deriv (ne_of_gt hden_pos) using 1; ring

/-- For `σ_X > 0` and `α ≥ 0`, `∂κ / ∂α = f'(α) ≤ 0`. -/
theorem deriv_decoderGainRhoZero_nonpos {σ_X σ_θ α : ℝ} (hσX : 0 < σ_X) (hα : 0 ≤ α) :
    deriv (decoderGainRhoZero σ_X σ_θ) α ≤ 0 := by
  rw [(hasDerivAt_decoderGainRhoZero hσX α).deriv]
  have hnum : -2 * α * σ_X ^ 2 * σ_θ ^ 2 ≤ 0 := by
    have : 0 ≤ 2 * α * σ_X ^ 2 * σ_θ ^ 2 := by positivity
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

/-- For `σ_X > 0`, `σ_θ > 0`, and `α > 0`, `∂κ / ∂α = f'(α) < 0`. -/
theorem deriv_decoderGainRhoZero_neg {σ_X σ_θ α : ℝ} (hσX : 0 < σ_X) (hσθ : 0 < σ_θ)
    (hα : 0 < α) : deriv (decoderGainRhoZero σ_X σ_θ) α < 0 := by
  rw [(hasDerivAt_decoderGainRhoZero hσX α).deriv]
  have hnum : -2 * α * σ_X ^ 2 * σ_θ ^ 2 < 0 := by
    have : 0 < 2 * α * σ_X ^ 2 * σ_θ ^ 2 := by positivity
    linarith
  have hden_pos : 0 < σ_X ^ 2 + α ^ 2 * σ_θ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσX) (by positivity)
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden_pos)

/-- For `σ_X > 0` and `σ_θ > 0`, `decoderGainRhoZero σ_X σ_θ` is strictly antitone on `[0, ∞)`. -/
theorem decoderGainRhoZero_strictAntiOn {σ_X σ_θ : ℝ} (hσX : 0 < σ_X) (hσθ : 0 < σ_θ) :
    StrictAntiOn (decoderGainRhoZero σ_X σ_θ) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_decoderGainRhoZero hσX x).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ici] at hx; exact deriv_decoderGainRhoZero_neg hσX hσθ hx

/-- Exact derivative
`∂α* / ∂λ = -1 / 2 + (1 / 2) (1 + λ r²) / √((1 + λ r²)² + 4 r²)` at `ρ = 0`. -/
theorem hasDerivAt_optimalAlpha_rho_zero {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    HasDerivAt (optimalAlpha r 0)
      (-1 / 2 + (1 / 2) * ((1 + lam * r ^ 2) / √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2))) lam := by
  have hfn : optimalAlpha r 0 =
      fun x ↦ (-(1 + x * r ^ 2) + √((1 + x * r ^ 2) ^ 2 + 4 * r ^ 2)) / (2 * r ^ 2) := by
    ext x; exact optimalAlpha_rho_zero r x
  rw [hfn]
  have hA : HasDerivAt (fun x ↦ 1 + x * r ^ 2) (r ^ 2) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).fun_add ((hasDerivAt_id' lam).mul_const (r ^ 2))
      using 1
    ring
  have hB : HasDerivAt (fun x ↦ (1 + x * r ^ 2) ^ 2 + 4 * r ^ 2)
      (2 * (1 + lam * r ^ 2) * r ^ 2) lam := by
    convert (hA.fun_pow 2).fun_add (hasDerivAt_const lam (4 * r ^ 2)) using 1; ring
  have hB_pos : 0 < (1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hdiv := (hA.neg.fun_add (hB.sqrt (ne_of_gt hB_pos))).div_const (2 * r ^ 2)
  convert hdiv using 1
  have hr2 : r ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hr)
  have hsqrt_ne : √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
  field_simp [hr2, hsqrt_ne]

/-- For `r > 0`, the derivative `∂α* / ∂λ` is strictly negative for every `λ ∈ ℝ`. -/
theorem deriv_optimalAlpha_rho_zero_neg {r : ℝ} (hr : 0 < r) (lam : ℝ) :
    deriv (optimalAlpha r 0) lam < 0 := by
  rw [(hasDerivAt_optimalAlpha_rho_zero hr lam).deriv]
  have hlt : (1 + lam * r ^ 2) ^ 2 < (1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2 := by
    have : 0 < 4 * r ^ 2 := by positivity
    linarith
  have hB_pos : 0 < (1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hsqrt : 1 + lam * r ^ 2 < √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) := by
    calc 1 + lam * r ^ 2 ≤ |1 + lam * r ^ 2| := le_abs_self _
      _ = √((1 + lam * r ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hdiv_lt : (1 + lam * r ^ 2) / √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr hB_pos)).mpr hsqrt
  linarith

/-- For `r > 0`, `optimalAlpha r 0` is strictly decreasing (`StrictAnti`) in `λ`. -/
theorem optimalAlpha_rho_zero_strictAnti {r : ℝ} (hr : 0 < r) :
    StrictAnti (optimalAlpha r 0) :=
  strictAnti_of_deriv_neg (deriv_optimalAlpha_rho_zero_neg hr)

/-- For `σ_X > 0` and `r > 0`, `κ*(α*(λ))` is strictly increasing (`StrictMono`) in `λ`. -/
theorem optimalKappa_comp_optimalAlpha_rho_zero_strictMono {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) :
    StrictMono (fun lam ↦ optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)) := by
  intro lam₁ lam₂ hlt; simp only [optimalKappa_rho_zero]
  exact decoderGainRhoZero_strictAntiOn hσX (mul_pos hσX hr)
    (optimalAlpha_rho_zero_nonneg hr lam₂) (optimalAlpha_rho_zero_nonneg hr lam₁)
    (optimalAlpha_rho_zero_strictAnti hr hlt)

/-- At `ρ = 0`, `D_D(α) = (1 - f(α))² σ_X² + f(α)² α² σ_θ²`. -/
theorem linearDecoderDistortion_rho_zero_eq (σ_X σ_θ α : ℝ) :
    linearDecoderDistortion σ_X σ_θ 0 α =
      (1 - decoderGainRhoZero σ_X σ_θ α) ^ 2 * σ_X ^ 2 +
        (decoderGainRhoZero σ_X σ_θ α) ^ 2 * α ^ 2 * σ_θ ^ 2 := by
  rw [linearDecoderDistortion_def, optimalKappa_rho_zero, linearDecoderDistortionGain_rho_zero]

/-- Cancellation `T = -2 (1 - f(α)) f'(α) σ_X² + 2 f(α) f'(α) α² σ_θ² = 0` in `∂D_D / ∂α`. -/
theorem appendixB_termT_eq_zero (σ_X σ_θ α f' : ℝ) :
    -2 * (1 - decoderGainRhoZero σ_X σ_θ α) * f' * σ_X ^ 2 +
      2 * decoderGainRhoZero σ_X σ_θ α * f' * α ^ 2 * σ_θ ^ 2 = 0 := by
  rw [decoderGainRhoZero_def]
  by_cases hden : σ_X ^ 2 + α ^ 2 * σ_θ ^ 2 = 0
  · have hσX2 : σ_X ^ 2 = 0 := by nlinarith [sq_nonneg σ_X, sq_nonneg (α * σ_θ)]
    simp [hσX2]
  · field_simp [hden]; ring

/-- Exact derivative `∂D_D / ∂α = 2 f(α)² α σ_θ²` for uncorrelated sources (`ρ = 0`). -/
theorem hasDerivAt_linearDecoderDistortion_rho_zero {σ_X σ_θ : ℝ} (hσX : 0 < σ_X) (α : ℝ) :
    HasDerivAt (linearDecoderDistortion σ_X σ_θ 0)
      (2 * (decoderGainRhoZero σ_X σ_θ α) ^ 2 * α * σ_θ ^ 2) α := by
  have hfn : linearDecoderDistortion σ_X σ_θ 0 =
      fun x ↦ (1 - decoderGainRhoZero σ_X σ_θ x) ^ 2 * σ_X ^ 2 +
        (decoderGainRhoZero σ_X σ_θ x) ^ 2 * x ^ 2 * σ_θ ^ 2 := by
    ext x; exact linearDecoderDistortion_rho_zero_eq σ_X σ_θ x
  rw [hfn]
  set f' := -2 * α * σ_X ^ 2 * σ_θ ^ 2 / (σ_X ^ 2 + α ^ 2 * σ_θ ^ 2) ^ 2
  have hf : HasDerivAt (decoderGainRhoZero σ_X σ_θ) f' α := hasDerivAt_decoderGainRhoZero hσX α
  have hterm1 : HasDerivAt
      (fun x ↦ (1 - decoderGainRhoZero σ_X σ_θ x) ^ 2 * σ_X ^ 2)
      (-2 * (1 - decoderGainRhoZero σ_X σ_θ α) * f' * σ_X ^ 2) α := by
    convert (((hasDerivAt_const α (1 : ℝ)).fun_sub hf).fun_pow 2).mul_const (σ_X ^ 2) using 1
    ring
  have hterm2 : HasDerivAt
      (fun x ↦ (decoderGainRhoZero σ_X σ_θ x) ^ 2 * x ^ 2 * σ_θ ^ 2)
      (2 * decoderGainRhoZero σ_X σ_θ α * f' * α ^ 2 * σ_θ ^ 2 +
        2 * (decoderGainRhoZero σ_X σ_θ α) ^ 2 * α * σ_θ ^ 2) α := by
    convert (((hf.fun_pow 2).fun_mul (hasDerivAt_pow 2 α)).mul_const (σ_θ ^ 2)) using 1; ring
  convert hterm1.fun_add hterm2 using 1
  linarith [appendixB_termT_eq_zero σ_X σ_θ α f']

/-- For `σ_X > 0`, `σ_θ > 0`, and `α > 0`, `∂D_D / ∂α > 0`. -/
theorem deriv_linearDecoderDistortion_rho_zero_pos {σ_X σ_θ α : ℝ}
    (hσX : 0 < σ_X) (hσθ : 0 < σ_θ) (hα : 0 < α) :
    0 < deriv (linearDecoderDistortion σ_X σ_θ 0) α := by
  rw [(hasDerivAt_linearDecoderDistortion_rho_zero hσX α).deriv]
  have hf_pos : 0 < decoderGainRhoZero σ_X σ_θ α := decoderGainRhoZero_pos hσX α
  positivity

/-- Chain-rule derivative `∂D_D / ∂λ = (∂D_D / ∂α) (∂α* / ∂λ)` for `ρ = 0`. -/
theorem hasDerivAt_linearDecoderDistortion_comp_optimalAlpha_rho_zero {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) (lam : ℝ) :
    HasDerivAt (fun x ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 x))
      ((2 * (decoderGainRhoZero σ_X (σ_X * r) (optimalAlpha r 0 lam)) ^ 2 *
          optimalAlpha r 0 lam * (σ_X * r) ^ 2) *
        (-1 / 2 + (1 / 2) * ((1 + lam * r ^ 2) / √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2)))) lam :=
  HasDerivAt.comp lam
    (hasDerivAt_linearDecoderDistortion_rho_zero hσX (optimalAlpha r 0 lam))
    (hasDerivAt_optimalAlpha_rho_zero hr lam)

/-- For a centered jointly Gaussian source with `ρ = 0`, `σ_X > 0`, and `r > 0`,
`∂D_D / ∂λ < 0`. -/
theorem deriv_linearDecoderDistortion_comp_optimalAlpha_rho_zero_neg {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) (lam : ℝ) :
    deriv (fun x ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 x)) lam < 0 := by
  rw [(hasDerivAt_linearDecoderDistortion_comp_optimalAlpha_rho_zero hσX hr lam).deriv]
  have hσθ : 0 < σ_X * r := mul_pos hσX hr
  have hα : 0 < optimalAlpha r 0 lam := optimalAlpha_rho_zero_pos hr lam
  have hf : 0 < decoderGainRhoZero σ_X (σ_X * r) (optimalAlpha r 0 lam) :=
    decoderGainRhoZero_pos hσX (optimalAlpha r 0 lam)
  have h1 : 0 < 2 * (decoderGainRhoZero σ_X (σ_X * r) (optimalAlpha r 0 lam)) ^ 2 *
      optimalAlpha r 0 lam * (σ_X * r) ^ 2 := by positivity
  have h2 :
      -1 / 2 + (1 / 2) * ((1 + lam * r ^ 2) / √((1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2)) < 0 := by
    rw [← (hasDerivAt_optimalAlpha_rho_zero hr lam).deriv]
    exact deriv_optimalAlpha_rho_zero_neg hr lam
  exact mul_neg_of_pos_of_neg h1 h2

/-- For a zero-mean jointly Gaussian source with `ρ = 0`, `σ_X > 0`, and `r > 0`, the equilibrium
decoder distortion `D_D(α*(λ))` strictly decreases (`StrictAnti`) with respect to `λ`. -/
theorem linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) :
    StrictAnti (fun lam ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)) :=
  strictAnti_of_deriv_neg (deriv_linearDecoderDistortion_comp_optimalAlpha_rho_zero_neg hσX hr)

/-- For a zero-mean jointly Gaussian source with `ρ = 0`, `σ_X > 0`, and `r > 0`, the equilibrium
decoder distortion `D_D(α*(λ))` is antitone with respect to `λ`. -/
theorem linearDecoderDistortion_comp_optimalAlpha_rho_zero_antitone {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) :
    Antitone (fun lam ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)) :=
  (linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti hσX hr).antitone

/-- Measure-theoretic statement that on `centeredBivariateGaussianMeasure σ_X r 0` with `σ_X > 0`
and `r > 0`, the equilibrium `decoderDistortion` strictly decreases with respect to `λ`. -/
theorem decoderDistortion_centeredBivariateGaussian_optimalAlpha_strictAnti {σ_X r : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) :
    StrictAnti (fun lam ↦
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r 0) sourceX
        (decoderAction (linearEncoder (optimalAlpha r 0 lam))
          (linearDecoder (optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)))
          sourceX sourceTheta)) := by
  have hEq : (fun lam ↦
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r 0) sourceX
        (decoderAction (linearEncoder (optimalAlpha r 0 lam))
          (linearDecoder (optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)))
          sourceX sourceTheta)) =
      fun lam ↦ linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 lam) := by
    ext lam
    exact decoderDistortion_centeredBivariateGaussian_eq_linearDecoderDistortion
      (by norm_num) (by norm_num) (optimalAlpha r 0 lam)
  rw [hEq]; exact linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti hσX hr

/-- Strategic benefit of an eavesdropper to the decoder: for any `λ > 0`, the equilibrium decoder
distortion is strictly smaller than in the adversary-free benchmark `λ = 0`. -/
theorem linearDecoderDistortion_optimalAlpha_lt_at_zero {σ_X r lam : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) (hlam : 0 < lam) :
    linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 lam) <
      linearDecoderDistortion σ_X (σ_X * r) 0 (optimalAlpha r 0 0) :=
  linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti hσX hr hlam

/-- Measure-theoretic statement of the strategic benefit of an eavesdropper to the decoder on
`centeredBivariateGaussianMeasure σ_X r 0` for `λ > 0`. -/
theorem decoderDistortion_centeredBivariateGaussian_optimalAlpha_lt_at_zero {σ_X r lam : ℝ}
    (hσX : 0 < σ_X) (hr : 0 < r) (hlam : 0 < lam) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r 0) sourceX
      (decoderAction (linearEncoder (optimalAlpha r 0 lam))
        (linearDecoder (optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 lam)))
        sourceX sourceTheta) <
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r 0) sourceX
      (decoderAction (linearEncoder (optimalAlpha r 0 0))
        (linearDecoder (optimalKappa σ_X (σ_X * r) 0 (optimalAlpha r 0 0)))
        sourceX sourceTheta) :=
  decoderDistortion_centeredBivariateGaussian_optimalAlpha_strictAnti hσX hr hlam

/-- On `(X, θ) ~ 𝒩(0, I₂)` (`σ_X = 1, r = 1, ρ = 0`) at `λ = 0`, `α* = (√5 - 1) / 2`. -/
theorem optimalAlpha_benchmark_lam_zero : optimalAlpha 1 0 0 = (√5 - 1) / 2 := by
  rw [optimalAlpha_rho_zero]; norm_num; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` (`σ_X = 1, r = 1, ρ = 0`) at `λ = 1`, `α* = √2 - 1`. -/
theorem optimalAlpha_benchmark_lam_one : optimalAlpha 1 0 1 = √2 - 1 := by
  rw [optimalAlpha_rho_zero]
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num; rw [h8]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)`, privacy weight `λ = 1` reduces decoder distortion versus `λ = 0`. -/
theorem linearDecoderDistortion_benchmark_lam_one_lt_zero :
    linearDecoderDistortion 1 1 0 (optimalAlpha 1 0 1) <
      linearDecoderDistortion 1 1 0 (optimalAlpha 1 0 0) := by
  simpa only [mul_one] using
    (linearDecoderDistortion_optimalAlpha_lt_at_zero (σ_X := 1) (r := 1) (lam := 1)
      zero_lt_one zero_lt_one zero_lt_one)

end UncorrelatedDecoderDistortion

/-! ### General-`ρ` Strict Monotonicity and `𝒩(0, I₂)` Benchmark Evaluations -/

section GeneralMonotonicity

/-- Distinct privacy weights `λ₁ ≠ λ₂` induce distinct optimal linear gains `α*(λ₁) ≠ α*(λ₂)`. -/
theorem optimalAlpha_ne_of_ne {r ρ lam₁ lam₂ : ℝ} (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hrρ : ρ + r ≠ 0) (hne : lam₁ ≠ lam₂) :
    optimalAlpha r ρ lam₁ ≠ optimalAlpha r ρ lam₂ := by
  intro hEq
  set α := optimalAlpha r ρ lam₁
  have hΔ₁ := alphaDiscriminant_nonneg (r := r) (le_of_lt hρ₁) (le_of_lt hρ₂) lam₁
  have hΔ₂ := alphaDiscriminant_nonneg (r := r) (le_of_lt hρ₁) (le_of_lt hρ₂) lam₂
  have hq₁ := alphaQuadratic_optimalAlpha (ne_of_gt hr) hrρ hΔ₁
  have hq₂ : alphaQuadratic r ρ lam₂ α = 0 :=
    hEq ▸ alphaQuadratic_optimalAlpha (ne_of_gt hr) hrρ hΔ₂
  have hsub : (lam₁ - lam₂) * r * (r * α + ρ) = 0 := by
    have := sub_eq_zero.mpr (hq₁.trans hq₂.symm)
    rw [alphaQuadratic_def, alphaQuadratic_def] at this
    linear_combination this
  have hlin : r * α + ρ = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne) (ne_of_gt hr))
  have hrα : r * α = -ρ := by linarith
  have hzero : (ρ + r) * (1 - ρ ^ 2) = 0 := by
    have hrq : r * alphaQuadratic r ρ lam₁ α = 0 := by rw [hq₁, mul_zero]
    rw [alphaQuadratic_def] at hrq
    have h1 : (ρ + r) * (r * α) ^ 2 + (1 + lam₁ * r ^ 2) * (r * α) +
        r * (lam₁ * ρ * r - 1) = 0 := by linear_combination hrq
    rw [hrα] at h1
    linear_combination -h1
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  exact (mul_ne_zero hrρ (ne_of_gt h1)) hzero

/-- Strict monotonicity of the equilibrium eavesdropper distortion `D_θ(α*(λ))` in `λ` for any
correlation `ρ ∈ (-1, 1)` with `ρ + r ≠ 0`. -/
theorem linearEavesdropperDistortion_comp_optimalAlpha_strictMono {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    StrictMono
      (fun lam ↦ linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)) := by
  intro lam₁ lam₂ hlt
  have hne := optimalAlpha_ne_of_ne hr hρ₁ hρ₂ hrρ (ne_of_lt hlt)
  have h1 : objectiveJ σ_X (σ_X * r) ρ lam₁ (optimalAlpha r ρ lam₁) <
      objectiveJ σ_X (σ_X * r) ρ lam₁ (optimalAlpha r ρ lam₂) :=
    lt_of_le_of_ne (objectiveJ_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam₁ (optimalAlpha r ρ lam₂))
      fun hEq ↦ hne ((objectiveJ_eq_objectiveJ_optimalAlpha_iff hσ hr hρ₁ hρ₂ hrρ lam₁
        (optimalAlpha r ρ lam₂)).mp hEq.symm).symm
  have h2 : objectiveJ σ_X (σ_X * r) ρ lam₂ (optimalAlpha r ρ lam₂) <
      objectiveJ σ_X (σ_X * r) ρ lam₂ (optimalAlpha r ρ lam₁) :=
    lt_of_le_of_ne (objectiveJ_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam₂ (optimalAlpha r ρ lam₁))
      fun hEq ↦ hne ((objectiveJ_eq_objectiveJ_optimalAlpha_iff hσ hr hρ₁ hρ₂ hrρ lam₂
        (optimalAlpha r ρ lam₁)).mp hEq.symm)
  rw [objectiveJ_def, objectiveJ_def] at h1 h2
  have hprod : 0 < (lam₂ - lam₁) *
      (linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₂) -
        linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₁)) := by
    linarith
  have hdiff : 0 < linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₂) -
      linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₁) :=
    pos_of_mul_pos_right hprod (le_of_lt (sub_pos.mpr hlt))
  linarith

/-- Strict monotonicity of the equilibrium encoder MSE `D_E(α*(λ))` on `λ ∈ [0, ∞)` for any
correlation `ρ ∈ (-1, 1)` with `ρ + r ≠ 0`. -/
theorem linearEncoderMSE_comp_optimalAlpha_strictMonoOn {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    StrictMonoOn (fun lam ↦ linearEncoderMSE σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hlt
  have hne := optimalAlpha_ne_of_ne hr hρ₁ hρ₂ hrρ (ne_of_lt hlt)
  have h1 : objectiveJ σ_X (σ_X * r) ρ lam₁ (optimalAlpha r ρ lam₁) <
      objectiveJ σ_X (σ_X * r) ρ lam₁ (optimalAlpha r ρ lam₂) :=
    lt_of_le_of_ne (objectiveJ_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam₁ (optimalAlpha r ρ lam₂))
      fun hEq ↦ hne ((objectiveJ_eq_objectiveJ_optimalAlpha_iff hσ hr hρ₁ hρ₂ hrρ lam₁
        (optimalAlpha r ρ lam₂)).mp hEq.symm).symm
  rw [objectiveJ_def, objectiveJ_def] at h1
  have hθ := linearEavesdropperDistortion_comp_optimalAlpha_strictMono hσ hr hρ₁ hρ₂ hrρ hlt
  have hlam₁' : 0 ≤ lam₁ := hlam₁
  have hnonneg : 0 ≤ lam₁ *
      (linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₂) -
        linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam₁)) :=
    mul_nonneg hlam₁' (sub_nonneg.mpr (le_of_lt hθ))
  linarith

/-- Measure-theoretic statement that on `centeredBivariateGaussianMeasure σ_X r ρ`, the
equilibrium `eavesdropperDistortion` is strictly increasing (`StrictMono`) in `λ`. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_optimalAlpha_strictMono {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    StrictMono (fun lam ↦
      eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
        (eavesdropperEstimate (linearEncoder (optimalAlpha r ρ lam))
          (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)))
          sourceX sourceTheta)) := by
  have hEq : (fun lam ↦
      eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
        (eavesdropperEstimate (linearEncoder (optimalAlpha r ρ lam))
          (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)))
          sourceX sourceTheta)) =
      fun lam ↦ linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) := by
    ext lam
    exact eavesdropperDistortion_centeredBivariateGaussian_eq_linearEavesdropperDistortion
      (le_of_lt hρ₁) (le_of_lt hρ₂) (optimalAlpha r ρ lam)
  rw [hEq]
  exact linearEavesdropperDistortion_comp_optimalAlpha_strictMono hσ hr hρ₁ hρ₂ hrρ

/-- Measure-theoretic statement that on `centeredBivariateGaussianMeasure σ_X r ρ`, the
equilibrium `encoderMSE` is strictly increasing (`StrictMonoOn`) on `λ ∈ [0, ∞)`. -/
theorem encoderMSE_centeredBivariateGaussian_optimalAlpha_strictMonoOn {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    StrictMonoOn (fun lam ↦
      encoderMSE (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
        (decoderAction (linearEncoder (optimalAlpha r ρ lam))
          (linearDecoder (optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)))
          sourceX sourceTheta)) (Set.Ici 0) := by
  have hEq : (fun lam ↦
      encoderMSE (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
        (decoderAction (linearEncoder (optimalAlpha r ρ lam))
          (linearDecoder (optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)))
          sourceX sourceTheta)) =
      fun lam ↦ linearEncoderMSE σ_X (σ_X * r) ρ (optimalAlpha r ρ lam) := by
    ext lam
    exact encoderMSE_centeredBivariateGaussian_eq_linearEncoderMSE
      (le_of_lt hρ₁) (le_of_lt hρ₂) (optimalAlpha r ρ lam)
  rw [hEq]
  exact linearEncoderMSE_comp_optimalAlpha_strictMonoOn hσ hr hρ₁ hρ₂ hrρ

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 0`, `κ* = (5 + √5) / 10`. -/
theorem optimalKappa_benchmark_lam_zero :
    optimalKappa 1 1 0 (optimalAlpha 1 0 0) = (5 + √5) / 10 := by
  rw [optimalAlpha_benchmark_lam_zero, optimalKappa_def, covXMsg_rho_zero, varianceMsg_rho_zero]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) ^ 2 + ((√5 - 1) / 2) ^ 2 * 1 ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]; ring_nf
  rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, hsq5]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 1`, `κ* = (2 + √2) / 4`. -/
theorem optimalKappa_benchmark_lam_one :
    optimalKappa 1 1 0 (optimalAlpha 1 0 1) = (2 + √2) / 4 := by
  rw [optimalAlpha_benchmark_lam_one, optimalKappa_def, covXMsg_rho_zero, varianceMsg_rho_zero]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) ^ 2 + (√2 - 1) ^ 2 * 1 ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]; ring_nf
  rw [show √2 ^ 3 = √2 ^ 2 * √2 by ring, hsq2]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 0`, `D_D = (5 - √5) / 10`. -/
theorem linearDecoderDistortion_benchmark_lam_zero :
    linearDecoderDistortion 1 1 0 (optimalAlpha 1 0 0) = (5 - √5) / 10 := by
  rw [linearDecoderDistortion_def, linearDecoderDistortionGain_rho_zero,
    optimalKappa_benchmark_lam_zero, optimalAlpha_benchmark_lam_zero]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, show √5 ^ 3 = √5 ^ 2 * √5 by ring, hsq5]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 1`, `D_D = (2 - √2) / 4`. -/
theorem linearDecoderDistortion_benchmark_lam_one :
    linearDecoderDistortion 1 1 0 (optimalAlpha 1 0 1) = (2 - √2) / 4 := by
  rw [linearDecoderDistortion_def, linearDecoderDistortionGain_rho_zero,
    optimalKappa_benchmark_lam_one, optimalAlpha_benchmark_lam_one]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, show √2 ^ 3 = √2 ^ 2 * √2 by ring, hsq2]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 0`, `D_θ = (5 + √5) / 10`. -/
theorem linearEavesdropperDistortion_benchmark_lam_zero :
    linearEavesdropperDistortion 1 1 0 (optimalAlpha 1 0 0) = (5 + √5) / 10 := by
  rw [linearEavesdropperDistortion_eq_div (varianceMsg_ne_zero zero_lt_one (by norm_num)
    (by norm_num) _), optimalAlpha_benchmark_lam_zero, varianceMsg_rho_zero]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) ^ 2 + ((√5 - 1) / 2) ^ 2 * 1 ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]; ring_nf
  rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, hsq5]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 1`, `D_θ = (2 + √2) / 4`. -/
theorem linearEavesdropperDistortion_benchmark_lam_one :
    linearEavesdropperDistortion 1 1 0 (optimalAlpha 1 0 1) = (2 + √2) / 4 := by
  rw [linearEavesdropperDistortion_eq_div (varianceMsg_ne_zero zero_lt_one (by norm_num)
    (by norm_num) _), optimalAlpha_benchmark_lam_one, varianceMsg_rho_zero]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) ^ 2 + (√2 - 1) ^ 2 * 1 ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]; ring_nf
  rw [show √2 ^ 3 = √2 ^ 2 * √2 by ring, hsq2]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 0`, `D_E = (3 - √5) / 2`. -/
theorem linearEncoderMSE_benchmark_lam_zero :
    linearEncoderMSE 1 1 0 (optimalAlpha 1 0 0) = (3 - √5) / 2 := by
  rw [linearEncoderMSE_def, linearEncoderMSEGain_def, optimalKappa_benchmark_lam_zero,
    optimalAlpha_benchmark_lam_zero, covSumMsg_rho_zero, varianceMsg_rho_zero]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, show √5 ^ 3 = √5 ^ 2 * √5 by ring, hsq5]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)` at `λ = 1`, `D_E = (6 - 3 * √2) / 4`. -/
theorem linearEncoderMSE_benchmark_lam_one :
    linearEncoderMSE 1 1 0 (optimalAlpha 1 0 1) = (6 - 3 * √2) / 4 := by
  rw [linearEncoderMSE_def, linearEncoderMSEGain_def, optimalKappa_benchmark_lam_one,
    optimalAlpha_benchmark_lam_one, covSumMsg_rho_zero, varianceMsg_rho_zero]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, show √2 ^ 3 = √2 ^ 2 * √2 by ring, hsq2]; ring

/-- On `(X, θ) ~ 𝒩(0, I₂)`, privacy weight `λ = 1` strictly increases eavesdropper distortion
versus `λ = 0`. -/
theorem linearEavesdropperDistortion_benchmark_lam_zero_lt_one :
    linearEavesdropperDistortion 1 1 0 (optimalAlpha 1 0 0) <
      linearEavesdropperDistortion 1 1 0 (optimalAlpha 1 0 1) := by
  simpa only [mul_one] using
    linearEavesdropperDistortion_comp_optimalAlpha_strictMono (σ_X := 1) (r := 1) (ρ := 0)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (zero_lt_one)

/-- On `(X, θ) ~ 𝒩(0, I₂)`, privacy weight `λ = 1` strictly increases encoder MSE versus
`λ = 0`. -/
theorem linearEncoderMSE_benchmark_lam_zero_lt_one :
    linearEncoderMSE 1 1 0 (optimalAlpha 1 0 0) <
      linearEncoderMSE 1 1 0 (optimalAlpha 1 0 1) := by
  simpa only [mul_one] using
    linearEncoderMSE_comp_optimalAlpha_strictMonoOn (σ_X := 1) (r := 1) (ρ := 0)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      le_rfl zero_le_one zero_lt_one

end GeneralMonotonicity

end Papers.arxiv_2506_06321
