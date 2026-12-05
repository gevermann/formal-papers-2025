module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.TimeDomainIntegrals

import Papers.arxiv_2509_07537.SpectralParams
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticProcess.FractionalBrownian
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import TauCeti.Probability.Moments.Covariance

/-!
# Time-Domain Covariance Structure, Marginals, and Remarks 1–4

Formalizes Theorem 1 (`thm:vfbm-cov`), marginal 1D fBm normalizations and variances, and
Remarks 1–4 (well-balanced simplification, `H₁ = H₂` finite-dimensional and `C(ℝ, ℝ × ℝ)`
path-space law equality across `H ∈ (0, 1)`, unit-time cross-correlation, causal asymmetry vs
well-balanced symmetry, and `ρ₁₂² ≤ ρ²`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma sin_pi_hurst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (H * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hH.1 Real.pi_pos) (by nlinarith [Real.pi_pos, hH.2])

private lemma gamma_mul_causalConst_prod {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ =
      Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) := by
  have h1 : 0 < Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith [hH₁.1])) (sin_pi_hurst_pos hH₁)
  calc
    Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂
        = (Real.Gamma (H₁ + 1 / 2) * causalConst H₁) *
            (Real.Gamma (H₂ + 1 / 2) * causalConst H₂) := by ring
    _ = Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi)) *
          Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (H₂ * Real.pi)) := by
        rw [gamma_mul_causalConst hH₁, gamma_mul_causalConst hH₂]
    _ = _ := by rw [← Real.sqrt_mul h1.le]; congr 1; ring

private lemma cos_mul_gamma_mul_wbConst_prod {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ =
      Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) / 4 := by
  have h1 : 0 < Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith [hH₁.1])) (sin_pi_hurst_pos hH₁)
  calc
    Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂
        = (Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₁) *
            (Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₂) := by
          ring
    _ = (Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi)) / 2) *
          (Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (H₂ * Real.pi)) / 2) := by
        rw [cos_mul_gamma_mul_wbConst hH₁, cos_mul_gamma_mul_wbConst hH₂]
    _ = _ := by
        rw [div_mul_div_comm, ← Real.sqrt_mul h1.le, show (2 : ℝ) * 2 = 4 by norm_num]
        congr 2; ring

private lemma covariance_eq_inner_of_integral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Lp ℝ 2 P}
    (hU : ∫ ω, U ω ∂P = 0) (hV : ∫ ω, V ω ∂P = 0) : cov[U, V; P] = ⟪U, V⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp U) (Lp.memLp V), hU, hV, mul_zero, sub_zero, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [RCLike.inner_apply, mul_comm])

/-! ### Theorem 1, Marginals, and Remarks 1–4 -/

section Theorem1AndRemarks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)

/-- Continuous causal 2D fBm modification is jointly Gaussian and centered. -/
theorem causal2DFbmCont_isGaussian_and_mean
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) :
    IsGaussianProcess (Function.uncurry Z) P ∧ ∀ j t, ∫ ω, Z j t ω ∂P = 0 := by
  have := hB₁.isProbabilityMeasure
  refine ⟨(isGaussianProcess_causal2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ).congr
    fun p ↦ (hmod p.1 p.2).symm, fun j t ↦ ?_⟩
  rw [integral_congr_ae (hmod j t), integral_causal2DFbmL2_eq_zero]

/-- Continuous well-balanced 2D fBm modification is jointly Gaussian and centered. -/
theorem wb2DFbmCont_isGaussian_and_mean
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) :
    IsGaussianProcess (Function.uncurry Z) P ∧ ∀ j t, ∫ ω, Z j t ω ∂P = 0 := by
  have := hB₁.isProbabilityMeasure
  refine ⟨(isGaussianProcess_wb2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ).congr
    fun p ↦ (hmod p.1 p.2).symm, fun j t ↦ ?_⟩
  rw [integral_congr_ae (hmod j t), integral_wb2DFbmL2_eq_zero]

private lemma causal_cross_formula {Ha Hb : ℝ}
    (hHa : Ha ∈ Ioo (0 : ℝ) 1) (hHb : Hb ∈ Ioo (0 : ℝ) 1) (σa σb ρ t s : ℝ) :
    (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
        ⟪fPlusLp (Ha - 1 / 2) (abs_sub_half_lt_half hHa) t,
          fPlusLp (Hb - 1 / 2) (abs_sub_half_lt_half hHb) s⟫_ℝ =
      (σa * σb / 2) *
        (wParam (rho12Causal Ha Hb ρ) (eta12Causal Ha Hb ρ) (Ha + Hb) t * |t| ^ (Ha + Hb) +
         wParam (rho12Causal Ha Hb ρ) (eta12Causal Ha Hb ρ) (Ha + Hb) (-s) * |s| ^ (Ha + Hb) -
         wParam (rho12Causal Ha Hb ρ) (eta12Causal Ha Hb ρ) (Ha + Hb) (t - s) *
           |t - s| ^ (Ha + Hb)) := by
  rw [inner_fPlusLp_eq hHa hHb t s]
  dsimp only
  set α := Ha + Hb
  set K := Real.sqrt (Real.Gamma (2 * Ha + 1) * Real.Gamma (2 * Hb + 1) *
    Real.sin (Ha * Real.pi) * Real.sin (Hb * Real.pi))
  have hprod : Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2) * causalConst Ha * causalConst Hb =
      K := gamma_mul_causalConst_prod hHa hHb
  have hcos_part : (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
      ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
        ((|t| ^ α + |s| ^ α - |t - s| ^ α) * Real.cos ((Hb - Ha) * Real.pi / 2) /
          (Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2)))) =
      (σa * σb / 2) * (rho12Causal Ha Hb ρ * (|t| ^ α + |s| ^ α - |t - s| ^ α)) := by
    rw [rho12Causal_def, show Real.pi * α / 2 = α / 2 * Real.pi by ring]
    calc
      (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
          ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
            ((|t| ^ α + |s| ^ α - |t - s| ^ α) * Real.cos ((Hb - Ha) * Real.pi / 2) /
              (Real.Gamma (α + 1) * Real.sin (α / 2 * Real.pi))))
          = (σa * σb / 2) * (ρ * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2) *
              causalConst Ha * causalConst Hb) / (Real.Gamma (α + 1) * Real.sin (α / 2 * Real.pi)) *
              Real.cos ((Hb - Ha) * Real.pi / 2) * (|t| ^ α + |s| ^ α - |t - s| ^ α)) := by ring
      _ = _ := by rw [hprod]
  have hsin_neg : Real.sin ((Hb - Ha) * Real.pi / 2) = -Real.sin ((Ha - Hb) * Real.pi / 2) := by
    rw [show (Hb - Ha) * Real.pi / 2 = -((Ha - Hb) * Real.pi / 2) by ring, Real.sin_neg]
  by_cases hsum : α = 1
  · have hsin_part : (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
        ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
          (-(Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
              Real.sign (t - s) * |t - s| * Real.log |t - s|) *
            Real.sin ((Hb - Ha) * Real.pi / 2) / (Real.Gamma (α + 1) * (Real.pi / 2)))) =
        -(σa * σb / 2) * eta12Causal Ha Hb ρ *
          (Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
            Real.sign (t - s) * |t - s| * Real.log |t - s|) := by
      rw [eta12Causal_def, ite_eq_right_iff.mpr fun h ↦ absurd hsum h]
      calc
        (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
            ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
              (-(Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
                  Real.sign (t - s) * |t - s| * Real.log |t - s|) *
                Real.sin ((Hb - Ha) * Real.pi / 2) / (Real.Gamma (α + 1) * (Real.pi / 2))))
            = -(σa * σb / 2) * (ρ * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2) *
                causalConst Ha * causalConst Hb) / (Real.Gamma (α + 1) * (Real.pi / 2)) *
                Real.sin ((Hb - Ha) * Real.pi / 2)) *
                (Real.sign t * |t| * Real.log |t| + Real.sign (-s) * |s| * Real.log |s| -
                  Real.sign (t - s) * |t - s| * Real.log |t - s|) := by ring
        _ = _ := by rw [hprod]
    simp only [hsum, ne_eq, not_true_eq_false, ↓reduceIte, Real.rpow_one] at hcos_part hsin_part ⊢
    rw [wParam_def, wParam_def, wParam_def]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, abs_neg]
    rw [mul_add, mul_add, hcos_part, hsin_part]
    ring
  · have hsin_part : (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
        ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
          ((Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
              Real.sign (t - s) * |t - s| ^ α) *
            Real.sin ((Hb - Ha) * Real.pi / 2) /
              (Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2)))) =
        -(σa * σb / 2) * eta12Causal Ha Hb ρ *
          (Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
            Real.sign (t - s) * |t - s| ^ α) := by
      rw [eta12Causal_def, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
        show Real.pi * α / 2 = α / 2 * Real.pi by ring, hsin_neg]
      calc
        (σa * causalConst Ha) * (σb * causalConst Hb) * ρ *
            ((1 / 2 : ℝ) * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2)) *
              ((Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
                  Real.sign (t - s) * |t - s| ^ α) *
                -Real.sin ((Ha - Hb) * Real.pi / 2) /
                (Real.Gamma (α + 1) * Real.cos (α / 2 * Real.pi))))
            = -(σa * σb / 2) * (ρ * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2) *
                causalConst Ha * causalConst Hb) /
                (Real.Gamma (α + 1) * Real.cos (α / 2 * Real.pi)) *
                Real.sin ((Ha - Hb) * Real.pi / 2)) *
                (Real.sign t * |t| ^ α + Real.sign (-s) * |s| ^ α -
                  Real.sign (t - s) * |t - s| ^ α) := by ring
        _ = _ := by rw [hprod]
    simp only [hsum, ne_eq, not_false_eq_true, ↓reduceIte] at hcos_part hsin_part ⊢
    rw [wParam_def, wParam_def, wParam_def]
    simp only [hsum, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mul_add, mul_add, hcos_part, hsin_part]
    ring

/-- **Theorem 1 (`thm:vfbm-cov`, causal `L²` case)**: exact auto- and cross-covariance of
`causal2DFbmL2` across all `t, s : ℝ` and `H₁, H₂ ∈ (0, 1)` (including `H₁ + H₂ = 1`). -/
theorem covariance_causal2DFbmL2_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (t s : ℝ) :
    cov[causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      let ρjk := rhoCausalMat H₁ H₂ ρ j k
      let ηjk := etaCausalMat H₁ H₂ ρ j k
      (σj * σk / 2) *
        (wParam ρjk ηjk (Hj + Hk) t * |t| ^ (Hj + Hk) +
         wParam ρjk ηjk (Hj + Hk) (-s) * |s| ^ (Hj + Hk) -
         wParam ρjk ηjk (Hj + Hk) (t - s) * |t - s| ^ (Hj + Hk)) := by
  rw [covariance_causal2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · simp only [↓reduceIte, rhoCausalMat_diag, etaCausalMat_diag, wParam_zero_eta]
    have hdiag := causal_cross_formula hH₁ hH₁ σ₁ σ₁ 1 t s
    rw [rho12Causal_self hH₁ 1, eta12Causal_self, wParam_zero_eta, wParam_zero_eta,
      wParam_zero_eta] at hdiag
    simpa [mul_one, mul_assoc] using hdiag
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_offdiag _ _ _ zero_ne_one,
      etaCausalMat_zero_one]
    exact causal_cross_formula hH₁ hH₂ σ₁ σ₂ ρ t s
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_offdiag _ _ _ one_ne_zero,
      etaCausalMat_one_zero]
    rw [rho12Causal_comm H₁ H₂ ρ, ← eta12Causal_comm H₂ H₁ ρ]
    exact causal_cross_formula hH₂ hH₁ σ₂ σ₁ ρ t s
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_diag, etaCausalMat_diag, wParam_zero_eta]
    have hdiag := causal_cross_formula hH₂ hH₂ σ₂ σ₂ 1 t s
    rw [rho12Causal_self hH₂ 1, eta12Causal_self, wParam_zero_eta, wParam_zero_eta,
      wParam_zero_eta] at hdiag
    simpa [mul_one, mul_assoc] using hdiag

/-- **Theorem 1 (`thm:vfbm-cov`, causal continuous modification)**: exact covariance formula for
any continuous modification `Z` of `causal2DFbmL2`. -/
theorem covariance_causal2DFbmCont_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j k : Fin 2) (t s : ℝ) :
    cov[Z j t, Z k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      let ρjk := rhoCausalMat H₁ H₂ ρ j k
      let ηjk := etaCausalMat H₁ H₂ ρ j k
      (σj * σk / 2) *
        (wParam ρjk ηjk (Hj + Hk) t * |t| ^ (Hj + Hk) +
         wParam ρjk ηjk (Hj + Hk) (-s) * |s| ^ (Hj + Hk) -
         wParam ρjk ηjk (Hj + Hk) (t - s) * |t - s| ^ (Hj + Hk)) := by
  rw [TauCeti.covariance_congr_ae (hmod j t) (hmod k s)]
  exact covariance_causal2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s

private lemma wb_cross_formula {Ha Hb : ℝ}
    (hHa : Ha ∈ Ioo (0 : ℝ) 1) (hHb : Hb ∈ Ioo (0 : ℝ) 1) (σa σb ρ t s : ℝ) :
    (σa * wbConst Ha) * (σb * wbConst Hb) * ρ *
        ⟪wbDiffKernelLp (Ha - 1 / 2) (abs_sub_half_lt_half hHa) t,
          wbDiffKernelLp (Hb - 1 / 2) (abs_sub_half_lt_half hHb) s⟫_ℝ =
      (σa * σb * rho12WB Ha Hb ρ / 2) *
        (|t| ^ (Ha + Hb) + |s| ^ (Ha + Hb) - |t - s| ^ (Ha + Hb)) := by
  rw [inner_wbDiffKernelLp_eq hHa hHb t s, rho12WB_def]
  have hprod := cos_mul_gamma_mul_wbConst_prod hHa hHb
  have hcos_a : Real.cos (Real.pi * (Ha - 1 / 2) / 2) = Real.cos ((Ha - 1 / 2) * Real.pi / 2) := by
    congr 1; ring
  have hcos_b : Real.cos (Real.pi * (Hb - 1 / 2) / 2) = Real.cos ((Hb - 1 / 2) * Real.pi / 2) := by
    congr 1; ring
  have hsin_ab : Real.sin (Real.pi * (Ha + Hb) / 2) = Real.sin ((Ha + Hb) / 2 * Real.pi) := by
    congr 1; ring
  rw [hcos_a, hcos_b, hsin_ab]
  calc
    (σa * wbConst Ha) * (σb * wbConst Hb) * ρ *
        (2 * (Real.Gamma (Ha + 1 / 2) * Real.Gamma (Hb + 1 / 2) *
          Real.cos ((Ha - 1 / 2) * Real.pi / 2) * Real.cos ((Hb - 1 / 2) * Real.pi / 2)) /
          (Real.Gamma (Ha + Hb + 1) * Real.sin ((Ha + Hb) / 2 * Real.pi)) *
          (|t| ^ (Ha + Hb) + |s| ^ (Ha + Hb) - |t - s| ^ (Ha + Hb)))
        = 2 * σa * σb * ρ * (Real.cos ((Ha - 1 / 2) * Real.pi / 2) *
            Real.cos ((Hb - 1 / 2) * Real.pi / 2) * Real.Gamma (Ha + 1 / 2) *
            Real.Gamma (Hb + 1 / 2) * wbConst Ha * wbConst Hb) /
            (Real.Gamma (Ha + Hb + 1) * Real.sin ((Ha + Hb) / 2 * Real.pi)) *
            (|t| ^ (Ha + Hb) + |s| ^ (Ha + Hb) - |t - s| ^ (Ha + Hb)) := by ring
    _ = _ := by rw [hprod]; ring

/-- **Theorem 1 & Remark 1 (`thm:vfbm-cov`, well-balanced `L²` case)**: exact covariance of
`wb2DFbmL2` across all `t, s : ℝ` and `H₁, H₂ ∈ (0, 1)`. -/
theorem covariance_wb2DFbmL2_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (t s : ℝ) :
    cov[wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      (σj * σk * rhoWBMat H₁ H₂ ρ j k / 2) *
        (|t| ^ (Hj + Hk) + |s| ^ (Hj + Hk) - |t - s| ^ (Hj + Hk)) := by
  rw [covariance_wb2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · simp only [↓reduceIte, rhoWBMat_diag]
    have hdiag := wb_cross_formula hH₁ hH₁ σ₁ σ₁ 1 t s
    rw [rho12WB_self hH₁ 1] at hdiag
    simpa [mul_one, mul_assoc] using hdiag
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_offdiag _ _ _ zero_ne_one]
    exact wb_cross_formula hH₁ hH₂ σ₁ σ₂ ρ t s
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_offdiag _ _ _ one_ne_zero]
    rw [rho12WB_comm H₁ H₂ ρ]
    exact wb_cross_formula hH₂ hH₁ σ₂ σ₁ ρ t s
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_diag]
    have hdiag := wb_cross_formula hH₂ hH₂ σ₂ σ₂ 1 t s
    rw [rho12WB_self hH₂ 1] at hdiag
    simpa [mul_one, mul_assoc] using hdiag

/-- **Theorem 1 & Remark 1 (well-balanced continuous modification)**: exact covariance formula for
any continuous modification `Z` of `wb2DFbmL2`. -/
theorem covariance_wb2DFbmCont_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j k : Fin 2) (t s : ℝ) :
    cov[Z j t, Z k s; P] =
      let Hj := if j = 0 then H₁ else H₂
      let Hk := if k = 0 then H₁ else H₂
      let σj := if j = 0 then σ₁ else σ₂
      let σk := if k = 0 then σ₁ else σ₂
      (σj * σk * rhoWBMat H₁ H₂ ρ j k / 2) *
        (|t| ^ (Hj + Hk) + |s| ^ (Hj + Hk) - |t - s| ^ (Hj + Hk)) := by
  rw [TauCeti.covariance_congr_ae (hmod j t) (hmod k s)]
  exact covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ j k t s

/-- **Definitions 1–2 & Marginal Covariance**: each diagonal component `j = k` of causal 2D fBm
has covariance `σ_j^2 * twoSidedFbmCov H_j t s`. -/
theorem covariance_causal2DFbmCont_diag
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j : Fin 2) (t s : ℝ) :
    cov[Z j t, Z j s; P] =
      (if j = 0 then σ₁ else σ₂) ^ 2 * twoSidedFbmCov (if j = 0 then H₁ else H₂) t s := by
  rw [covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j j t s]
  simp only [rhoCausalMat_diag, etaCausalMat_diag, wParam_zero_eta, one_mul, twoSidedFbmCov_apply,
    abs_sub_comm s t]
  rcases fin_two_cases j with rfl | rfl <;>
    (simp only [↓reduceIte, one_ne_zero, show H₁ + H₁ = 2 * H₁ by ring,
      show H₂ + H₂ = 2 * H₂ by ring]; ring)

/-- **Definitions 1–2 & Marginal Covariance**: each diagonal component `j = k` of well-balanced
2D fBm has covariance `σ_j^2 * twoSidedFbmCov H_j t s`. -/
theorem covariance_wb2DFbmCont_diag
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j : Fin 2) (t s : ℝ) :
    cov[Z j t, Z j s; P] =
      (if j = 0 then σ₁ else σ₂) ^ 2 * twoSidedFbmCov (if j = 0 then H₁ else H₂) t s := by
  rw [covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j j t s]
  simp only [rhoWBMat_diag, mul_one, twoSidedFbmCov_apply, abs_sub_comm s t]
  rcases fin_two_cases j with rfl | rfl <;>
    (simp only [↓reduceIte, one_ne_zero, show H₁ + H₁ = 2 * H₁ by ring,
      show H₂ + H₂ = 2 * H₂ by ring]; ring)

/-- Variance `Var[X_j(t)] = σ_j^2 * |t| ^ (2 * H_j)` and `Var[X_j(1)] = σ_j^2` for causal 2D
fBm (`eq:c_fbm`). -/
theorem variance_causal2DFbmCont
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j : Fin 2) (t : ℝ) :
    Var[Z j t; P] = (if j = 0 then σ₁ else σ₂) ^ 2 * |t| ^ (2 * if j = 0 then H₁ else H₂) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp, _⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ hmod
  have hae : AEMeasurable (Z j t) P := (hgp.hasGaussianLaw_eval (j, t)).aemeasurable
  rw [← covariance_self hae,
    covariance_causal2DFbmCont_diag hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j t t]
  rcases fin_two_cases j with rfl | rfl <;>
    simp [twoSidedFbmCov_self hH₁.1.ne', twoSidedFbmCov_self hH₂.1.ne']

/-- Variance `Var[X^*_j(t)] = σ_j^2 * |t| ^ (2 * H_j)` and `Var[X^*_j(1)] = σ_j^2` for
well-balanced 2D fBm (`eq:wb_fbm`). -/
theorem variance_wb2DFbmCont
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j : Fin 2) (t : ℝ) :
    Var[Z j t; P] = (if j = 0 then σ₁ else σ₂) ^ 2 * |t| ^ (2 * if j = 0 then H₁ else H₂) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp, _⟩ := wb2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ hmod
  have hae : AEMeasurable (Z j t) P := (hgp.hasGaussianLaw_eval (j, t)).aemeasurable
  rw [← covariance_self hae,
    covariance_wb2DFbmCont_diag hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j t t]
  rcases fin_two_cases j with rfl | rfl <;>
    simp [twoSidedFbmCov_self hH₁.1.ne', twoSidedFbmCov_self hH₂.1.ne']

/-- Normalized marginal `σ_j⁻¹ * Z j` of a continuous causal or well-balanced 2D fBm is a
1D `IsTwoSidedFBM H_j` whenever `σ_j ≠ 0`. -/
theorem isTwoSidedFBM_normalized_marginal
    {Z : Fin 2 → ℝ → Ω → ℝ} (hcont : ∀ j ω, Continuous (Z j · ω))
    (hgp : IsGaussianProcess (Function.uncurry Z) P) (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0)
    {σ : ℝ} (hσ : σ ≠ 0) {H : ℝ} (j : Fin 2)
    (hcov : ∀ t s : ℝ, cov[Z j t, Z j s; P] = σ ^ 2 * twoSidedFbmCov H t s) :
    IsTwoSidedFBM H (fun t ω ↦ σ⁻¹ * Z j t ω) P :=
  { isGaussianProcess := (hgp.comp_right (j, ·)).smul (fun _ ↦ σ⁻¹)
    integral_eval := fun t ↦ by rw [integral_const_mul, hmean j t, mul_zero]
    covariance_eval := fun t s ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov t s]
      field_simp [hσ]
    ae_continuous := .of_forall fun ω ↦ continuous_const.mul (hcont j ω) }

/-- **Remark 2 (`remark:3`)**: when `H₁ = H₂ = H`, causal and well-balanced 2D fBm have
identical covariance functions, finite-dimensional laws on `Fin 2 × ℝ`, and Borel path-space
laws on `C(ℝ, ℝ × ℝ)` across all `H ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem causal2DFbmCont_law_eq_wb2DFbmCont_of_hurst_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {Zc Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hc_cont : ∀ j ω, Continuous (Zc j · ω)) (hwb_cont : ∀ j ω, Continuous (Zwb j · ω))
    (hc_mod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH σ₁ σ₂ ρ j t)
    (hwb_mod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH hH σ₁ σ₂ ρ j t) :
    (∀ j k t s, cov[Zc j t, Zc k s; P] = cov[Zwb j t, Zwb k s; P]) ∧
    (∀ I : Finset (Fin 2 × ℝ),
      P.map (fun ω ↦ I.restrict (fun p ↦ Zc p.1 p.2 ω)) =
        P.map (fun ω ↦ I.restrict (fun p ↦ Zwb p.1 p.2 ω))) ∧
    P.map (fun ω ↦ (⟨fun t ↦ (Zc 0 t ω, Zc 1 t ω),
        (hc_cont 0 ω).prodMk (hc_cont 1 ω)⟩ : C(ℝ, ℝ × ℝ))) =
      P.map (fun ω ↦ (⟨fun t ↦ (Zwb 0 t ω, Zwb 1 t ω),
        (hwb_cont 0 ω).prodMk (hwb_cont 1 ω)⟩ : C(ℝ, ℝ × ℝ))) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp_c, hm_c⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH hH σ₁ σ₂ ρ hc_mod
  obtain ⟨hgp_wb, hm_wb⟩ := wb2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH hH σ₁ σ₂ ρ hwb_mod
  have hcov_eq (j k : Fin 2) (t s : ℝ) : cov[Zc j t, Zc k s; P] = cov[Zwb j t, Zwb k s; P] := by
    rw [covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH hH σ₁ σ₂ hρ hc_mod j k t s,
      covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH hH σ₁ σ₂ hρ hwb_mod j k t s]
    rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl <;>
      simp [etaCausalMat_diag, etaCausalMat_zero_one, etaCausalMat_one_zero, eta12Causal_self,
        wParam_zero_eta, rho12Causal_self hH, rho12WB_self hH] <;> ring
  let K : (Fin 2 × ℝ) → (Fin 2 × ℝ) → ℝ := fun p q ↦ cov[Zwb p.1 p.2, Zwb q.1 q.2; P]
  have law_eq (U : Fin 2 → ℝ → Ω → ℝ) (hgp : IsGaussianProcess (Function.uncurry U) P)
      (hm : ∀ j t, ∫ ω, U j t ω ∂P = 0) (hc : ∀ p q, cov[U p.1 p.2, U q.1 q.2; P] = K p q)
      (I : Finset (Fin 2 × ℝ)) :
      P.map (fun ω ↦ I.restrict (fun p ↦ U p.1 p.2 ω)) =
        gaussianProjectiveFamily (fun _ ↦ (0 : ℝ)) K I := by
    let U' : (Fin 2 × ℝ) → Ω → ℝ := fun p ↦ (hgp.aemeasurable p).mk (fun ω ↦ U p.1 p.2 ω)
    have hU'_meas : ∀ p, Measurable (U' p) := fun p ↦ (hgp.aemeasurable p).measurable_mk
    have hmod : IsModification P (fun p ω ↦ U p.1 p.2 ω) U' :=
      fun p ↦ (hgp.aemeasurable p).ae_eq_mk
    have hm' : ∀ p, ∫ ω, U' p ω ∂P = 0 := fun p ↦ by
      rw [← integral_congr_ae (hmod p), hm p.1 p.2]
    have hc' : ∀ p q, cov[U' p, U' q; P] = K p q := fun p q ↦ by
      rw [← TauCeti.covariance_congr_ae (hmod p) (hmod q), hc p q]
    obtain ⟨_, hmap⟩ :=
      map_eq_gaussianProcessLaw_of_isGaussianProcess hU'_meas (hgp.congr hmod) hm' hc'
    rw [hmod.map_restrict_eq I, show (fun ω ↦ I.restrict (U' · ω)) =
        I.restrict ∘ fun ω p ↦ U' p ω from rfl,
      ← Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hU'_meas),
      hmap, map_restrict_gaussianProcessLaw]
  have hfin (I : Finset (Fin 2 × ℝ)) :
      P.map (fun ω ↦ I.restrict (fun p ↦ Zc p.1 p.2 ω)) =
        P.map (fun ω ↦ I.restrict (fun p ↦ Zwb p.1 p.2 ω)) :=
    (law_eq Zc hgp_c hm_c (fun p q ↦ hcov_eq p.1 q.1 p.2 q.2) I).trans
      (law_eq Zwb hgp_wb hm_wb (fun _ _ ↦ rfl) I).symm
  refine ⟨hcov_eq, hfin, ?_⟩
  let Φc : Ω → C(ℝ, ℝ × ℝ) := fun ω ↦
    ⟨fun t ↦ (Zc 0 t ω, Zc 1 t ω), (hc_cont 0 ω).prodMk (hc_cont 1 ω)⟩
  let Φwb : Ω → C(ℝ, ℝ × ℝ) := fun ω ↦
    ⟨fun t ↦ (Zwb 0 t ω, Zwb 1 t ω), (hwb_cont 0 ω).prodMk (hwb_cont 1 ω)⟩
  have hΦc_ae : AEMeasurable Φc P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (hgp_c.aemeasurable (0, t)).prodMk (hgp_c.aemeasurable (1, t))
  have hΦwb_ae : AEMeasurable Φwb P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (hgp_wb.aemeasurable (0, t)).prodMk (hgp_wb.aemeasurable (1, t))
  have : IsFiniteMeasure (P.map Φc) := Measure.isFiniteMeasure_map P Φc
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]; intro I
  rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hΦc_ae,
    AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hΦwb_ae]
  let J : Finset (Fin 2 × ℝ) := (Finset.univ : Finset (Fin 2)) ×ˢ I
  let ψ : (J → ℝ) → (I → ℝ × ℝ) := fun x i ↦
    (x ⟨(0, i.1), Finset.mem_product.mpr ⟨Finset.mem_univ 0, i.2⟩⟩,
      x ⟨(1, i.1), Finset.mem_product.mpr ⟨Finset.mem_univ 1, i.2⟩⟩)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun _ ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmc : AEMeasurable (fun ω ↦ J.restrict (fun p ↦ Zc p.1 p.2 ω)) P :=
    (hgp_c.hasGaussianLaw J).aemeasurable
  have hmwb : AEMeasurable (fun ω ↦ J.restrict (fun p ↦ Zwb p.1 p.2 ω)) P :=
    (hgp_wb.hasGaussianLaw J).aemeasurable
  have hJc : ContinuousMap.evalFinset I ∘ Φc = ψ ∘ fun ω ↦ J.restrict (fun p ↦ Zc p.1 p.2 ω) := by
    ext ω i <;> simp [Φc, ψ, ContinuousMap.evalFinset_apply]
  have hJwb : ContinuousMap.evalFinset I ∘ Φwb =
      ψ ∘ fun ω ↦ J.restrict (fun p ↦ Zwb p.1 p.2 ω) := by
    ext ω i <;> simp [Φwb, ψ, ContinuousMap.evalFinset_apply]
  rw [hJc, hJwb, ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hmc,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hmwb, hfin J]

/-- **Remark 3 (unit-time cross-correlation)**: `ρ_{12}` equals
`cov[Z₀(1), Z₁(1)] / √(Var[Z₀(1)] Var[Z₁(1)])` for `σ₁, σ₂ > 0`. -/
theorem unit_time_correlation_eq
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {Zc Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hc_mod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (hwb_mod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) :
    cov[Zc 0 1, Zc 1 1; P] / Real.sqrt (Var[Zc 0 1; P] * Var[Zc 1 1; P]) =
        rho12Causal H₁ H₂ ρ ∧
      cov[Zwb 0 1, Zwb 1 1; P] / Real.sqrt (Var[Zwb 0 1; P] * Var[Zwb 1 1; P]) =
        rho12WB H₁ H₂ ρ := by
  have hc01 : cov[Zc 0 1, Zc 1 1; P] = σ₁ * σ₂ * rho12Causal H₁ H₂ ρ := by
    rw [covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod 0 1 1 1]
    simp only [↓reduceIte, one_ne_zero, rhoCausalMat_offdiag _ _ _ zero_ne_one,
      etaCausalMat_zero_one, sub_self, abs_zero,
      Real.zero_rpow (by linarith [hH₁.1, hH₂.1] : H₁ + H₂ ≠ 0), mul_zero, sub_zero,
      abs_one, Real.one_rpow, mul_one]
    rw [wParam_neg]; simp only [wParam_def, Real.sign_one, abs_one, Real.log_one]
    split_ifs <;> ring
  have hwb01 : cov[Zwb 0 1, Zwb 1 1; P] = σ₁ * σ₂ * rho12WB H₁ H₂ ρ := by
    rw [covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod 0 1 1 1]
    simp only [↓reduceIte, one_ne_zero, rhoWBMat_offdiag _ _ _ zero_ne_one, sub_self, abs_zero,
      Real.zero_rpow (by linarith [hH₁.1, hH₂.1] : H₁ + H₂ ≠ 0), abs_one, Real.one_rpow]
    ring
  have hvc0 : Var[Zc 0 1; P] = σ₁ ^ 2 := by
    simpa using variance_causal2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod 0 1
  have hvc1 : Var[Zc 1 1; P] = σ₂ ^ 2 := by
    simpa using variance_causal2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod 1 1
  have hvw0 : Var[Zwb 0 1; P] = σ₁ ^ 2 := by
    simpa using variance_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod 0 1
  have hvw1 : Var[Zwb 1 1; P] = σ₂ ^ 2 := by
    simpa using variance_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod 1 1
  have hsqrt : Real.sqrt (σ₁ ^ 2 * σ₂ ^ 2) = σ₁ * σ₂ := by
    rw [← mul_pow, Real.sqrt_sq (mul_pos hσ₁ hσ₂).le]
  have hσ_ne : σ₁ * σ₂ ≠ 0 := (mul_pos hσ₁ hσ₂).ne'
  refine ⟨?_, ?_⟩
  · rw [hc01, hvc0, hvc1, hsqrt, mul_div_cancel_left₀ _ hσ_ne]
  · rw [hwb01, hvw0, hvw1, hsqrt, mul_div_cancel_left₀ _ hσ_ne]

private lemma mul_div_mul_ne_zero_iff {a b c d : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b / c * d ≠ 0 ↔ a ≠ 0 ∧ d ≠ 0 := by
  rw [mul_ne_zero_iff, div_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun ⟨⟨⟨ha, _⟩, _⟩, hd⟩ ↦ ⟨ha, hd⟩, fun ⟨ha, hd⟩ ↦ ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩⟩

/-- **Remark 4 (`η₁₂ ≠ 0 ↔ ρ ≠ 0 ∧ H₁ ≠ H₂`)**: nonvanishing characterization of the causal
asymmetry parameter on `H₁, H₂ ∈ (0, 1)`. -/
theorem eta12Causal_ne_zero_iff {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) : eta12Causal H₁ H₂ ρ ≠ 0 ↔ ρ ≠ 0 ∧ H₁ ≠ H₂ := by
  have hrad_pos : 0 < Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi) :=
    mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [hH₁.1]))
      (Real.Gamma_pos_of_pos (by linarith [hH₂.1]))) (sin_pi_hurst_pos hH₁))
      (sin_pi_hurst_pos hH₂)
  have hsqrt_ne : Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hG_ne : Real.Gamma (H₁ + H₂ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hH₁.1, hH₂.1])).ne'
  have hsin_eq_zero : Real.sin ((H₁ - H₂) * Real.pi / 2) = 0 ↔ H₁ = H₂ := by
    have hlt : -(Real.pi / 2) < (H₁ - H₂) * Real.pi / 2 := by nlinarith [Real.pi_pos, hH₁.1, hH₂.2]
    have hgt : (H₁ - H₂) * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos, hH₁.2, hH₂.1]
    constructor
    · intro hs
      have hinj := Real.strictMonoOn_sin.injOn ⟨hlt.le, hgt.le⟩
        ⟨neg_nonpos.mpr (div_nonneg Real.pi_pos.le zero_le_two),
          div_nonneg Real.pi_pos.le zero_le_two⟩
        (by simpa using hs)
      have harg0 : (H₁ - H₂) * Real.pi / 2 = 0 := hinj
      nlinarith [Real.pi_pos]
    · intro h; simp [h]
  have hsin_ne : Real.sin ((H₁ - H₂) * Real.pi / 2) ≠ 0 ↔ H₁ ≠ H₂ := not_congr hsin_eq_zero
  rw [eta12Causal_def]
  by_cases hsum : H₁ + H₂ = 1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hsum h]
    have hden : Real.Gamma (H₁ + H₂ + 1) * (Real.pi / 2) ≠ 0 :=
      mul_ne_zero hG_ne (div_ne_zero Real.pi_ne_zero two_ne_zero)
    have hsin_neg_ne : Real.sin ((H₂ - H₁) * Real.pi / 2) ≠ 0 ↔ H₁ ≠ H₂ := by
      rw [show (H₂ - H₁) * Real.pi / 2 = -((H₁ - H₂) * Real.pi / 2) by ring, Real.sin_neg,
        neg_ne_zero]
      exact hsin_ne
    exact (mul_div_mul_ne_zero_iff hsqrt_ne hden).trans (and_congr_right fun _ ↦ hsin_neg_ne)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
    have hcos_ne : Real.cos ((H₁ + H₂) / 2 * Real.pi) ≠ 0 := by
      rcases lt_or_gt_of_ne hsum with h | h
      · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hH₁.1, hH₂.1],
          by nlinarith [Real.pi_pos]⟩).ne'
      · have hp : 0 < Real.cos (Real.pi - (H₁ + H₂) / 2 * Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hH₁.2, hH₂.2],
            by nlinarith [Real.pi_pos]⟩
        rw [Real.cos_pi_sub] at hp; linarith
    have hden : Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi) ≠ 0 :=
      mul_ne_zero hG_ne hcos_ne
    exact (mul_div_mul_ne_zero_iff hsqrt_ne hden).trans (and_congr_right fun _ ↦ hsin_ne)

/-- **Remark 4 (causal asymmetry vs well-balanced symmetry)**: causal cross-covariance at `(1, 2)`
and `(2, 1)` differs whenever `ρ ≠ 0`, `H₁ ≠ H₂`, and `σ₁, σ₂ ≠ 0` (covering both `α ≠ 1` and
`α = 1`), whereas well-balanced cross-covariance is symmetric for all parameters and times. -/
theorem crossCov_asymm_and_wb_symm
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {Zc Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hc_mod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (hwb_mod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) :
    (∀ t s, cov[Zwb 0 t, Zwb 1 s; P] = cov[Zwb 0 s, Zwb 1 t; P]) ∧
    (ρ ≠ 0 → H₁ ≠ H₂ → σ₁ ≠ 0 → σ₂ ≠ 0 →
      cov[Zc 0 1, Zc 1 2; P] ≠ cov[Zc 0 2, Zc 1 1; P]) := by
  refine ⟨fun t s ↦ ?_, fun hρ0 hne hσ₁ hσ₂ heq ↦ ?_⟩
  · rw [covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod 0 1 t s,
      covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hwb_mod 0 1 s t]
    simp only [↓reduceIte, one_ne_zero, abs_sub_comm s t]; ring
  · have heta := (eta12Causal_ne_zero_iff hH₁ hH₂ ρ).mpr ⟨hρ0, hne⟩
    rw [covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod 0 1 1 2,
      covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hc_mod 0 1 2 1] at heq
    simp only [↓reduceIte, one_ne_zero, rhoCausalMat_offdiag _ _ _ zero_ne_one,
      etaCausalMat_zero_one] at heq
    set α := H₁ + H₂
    let ρc := rho12Causal H₁ H₂ ρ
    let ηc := eta12Causal H₁ H₂ ρ
    have hsub : (σ₁ * σ₂ / 2) * (wParam ρc ηc α 1 * |(1 : ℝ)| ^ α +
          wParam ρc ηc α (-2) * |(2 : ℝ)| ^ α - wParam ρc ηc α (-1) * |(-1 : ℝ)| ^ α) -
        (σ₁ * σ₂ / 2) * (wParam ρc ηc α 2 * |(2 : ℝ)| ^ α +
          wParam ρc ηc α (-1) * |(1 : ℝ)| ^ α - wParam ρc ηc α 1 * |(1 : ℝ)| ^ α) = 0 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at heq
      exact sub_eq_zero.mpr heq
    by_cases hsum : α = 1
    · have hcalc : (σ₁ * σ₂ / 2) * (wParam ρc ηc α 1 * |(1 : ℝ)| ^ α +
            wParam ρc ηc α (-2) * |(2 : ℝ)| ^ α - wParam ρc ηc α (-1) * |(-1 : ℝ)| ^ α) -
          (σ₁ * σ₂ / 2) * (wParam ρc ηc α 2 * |(2 : ℝ)| ^ α +
            wParam ρc ηc α (-1) * |(1 : ℝ)| ^ α - wParam ρc ηc α 1 * |(1 : ℝ)| ^ α) =
          2 * σ₁ * σ₂ * ηc * Real.log 2 := by
        simp only [wParam_def, hsum, ne_eq, not_true_eq_false, ↓reduceIte, Real.rpow_one,
          abs_neg, abs_one, Real.log_one, mul_zero, sub_zero,
          abs_of_pos (by positivity : (0 : ℝ) < 2),
          Real.sign_of_pos (by positivity : (0 : ℝ) < 1),
          Real.sign_of_pos (by positivity : (0 : ℝ) < 2),
          Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
          Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
        ring
      rw [hcalc] at hsub
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      exact absurd hsub (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hσ₁) hσ₂)
        heta) hlog)
    · have hcalc : (σ₁ * σ₂ / 2) * (wParam ρc ηc α 1 * |(1 : ℝ)| ^ α +
            wParam ρc ηc α (-2) * |(2 : ℝ)| ^ α - wParam ρc ηc α (-1) * |(-1 : ℝ)| ^ α) -
          (σ₁ * σ₂ / 2) * (wParam ρc ηc α 2 * |(2 : ℝ)| ^ α +
            wParam ρc ηc α (-1) * |(1 : ℝ)| ^ α - wParam ρc ηc α 1 * |(1 : ℝ)| ^ α) =
          σ₁ * σ₂ * ηc * ((2 : ℝ) ^ α - 2) := by
        simp only [wParam_def, hsum, ne_eq, not_false_eq_true, ↓reduceIte,
          abs_neg, abs_one, Real.one_rpow, abs_of_pos (by positivity : (0 : ℝ) < 2),
          Real.sign_of_pos (by positivity : (0 : ℝ) < 1),
          Real.sign_of_pos (by positivity : (0 : ℝ) < 2),
          Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
          Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
        ring
      rw [hcalc] at hsub
      have hpow : (2 : ℝ) ^ α - 2 ≠ 0 := by
        intro h
        have h1 : (2 : ℝ) ^ α = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        exact hsum ((Real.rpow_right_inj zero_lt_two (by norm_num)).mp h1)
      exact absurd hsub (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ₁ hσ₂) heta) hpow)

/-- **Remark 4 (`ρ₁₂² ≤ ρ²`)**: unit-time correlation bounds `(rho12WB H₁ H₂ ρ)^2 ≤ ρ^2` and
`(rho12Causal H₁ H₂ ρ)^2 ≤ ρ^2` for all `H₁, H₂ ∈ (0, 1)` and `ρ : ℝ`. -/
theorem rho12_sq_le_sq {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (ρ : ℝ) :
    (rho12WB H₁ H₂ ρ) ^ 2 ≤ ρ ^ 2 ∧ (rho12Causal H₁ H₂ ρ) ^ 2 ≤ ρ ^ 2 ∧
      (|ρ| ≤ 1 → (rho12WB H₁ H₂ ρ) ^ 2 ≤ (rho12WB H₁ H₂ 1) ^ 2) := by
  have h1sq : (rho12WB H₁ H₂ 1) ^ 2 ≤ 1 := by
    obtain ⟨Ω, _, P, _, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
    have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let U := wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 0 1
    let V := wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 1 1
    have hcov : cov[U, V; P] = rho12WB H₁ H₂ 1 := by
      rw [covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 0 1 1 1]
      simp only [↓reduceIte, one_ne_zero, rhoWBMat_offdiag _ _ _ zero_ne_one, sub_self, abs_zero,
        Real.zero_rpow (by linarith [hH₁.1, hH₂.1] : H₁ + H₂ ≠ 0), abs_one, Real.one_rpow]
      ring
    have hu_var : cov[U, U; P] = 1 := by
      rw [covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 0 0 1 1]
      simp [abs_one, Real.zero_rpow (by linarith [hH₁.1] : H₁ + H₁ ≠ 0)]; norm_num
    have hv_var : cov[V, V; P] = 1 := by
      rw [covariance_wb2DFbmL2_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 1 1 1 1]
      simp [abs_one, Real.zero_rpow (by linarith [hH₂.1] : H₂ + H₂ ≠ 0)]; norm_num
    have hcs : |cov[U, V; P]| ≤ ‖U‖ * ‖V‖ := by
      rw [covariance_eq_inner_of_integral_eq_zero (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)
        (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)]
      exact abs_real_inner_le_norm U V
    have hnu : ‖U‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        ← covariance_eq_inner_of_integral_eq_zero
          (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)
          (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)]
      exact hu_var
    have hnv : ‖V‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        ← covariance_eq_inner_of_integral_eq_zero
          (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)
          (integral_wb2DFbmL2_eq_zero hB₁ hB₂ _ _ _ _ _ _ _)]
      exact hv_var
    have hcs2 : (cov[U, V; P]) ^ 2 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
      calc (cov[U, V; P]) ^ 2 = |cov[U, V; P]| ^ 2 := (sq_abs _).symm
        _ ≤ (‖U‖ * ‖V‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖U‖ ^ 2 * ‖V‖ ^ 2 := mul_pow _ _ 2
    rw [hcov, hnu, hnv, mul_one] at hcs2
    exact hcs2
  have hwb_scale : rho12WB H₁ H₂ ρ = ρ * rho12WB H₁ H₂ 1 := by
    rw [rho12WB_def, rho12WB_def]; ring
  have hwb_le : (rho12WB H₁ H₂ ρ) ^ 2 ≤ ρ ^ 2 := by
    rw [hwb_scale, mul_pow]
    nlinarith [sq_nonneg ρ]
  have hcos_le : (Real.cos ((H₂ - H₁) * Real.pi / 2)) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
  have hc_le : (rho12Causal H₁ H₂ ρ) ^ 2 ≤ ρ ^ 2 := by
    rw [rho12Causal_eq_rho12WB_mul_cos, mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hcos_le).trans hwb_le
  refine ⟨hwb_le, hc_le, fun hρ ↦ ?_⟩
  rw [hwb_scale, mul_pow]
  have hρ2 : ρ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hρ 2
  exact mul_le_of_le_one_left (sq_nonneg _) hρ2

end Theorem1AndRemarks

end Papers.arxiv_2509_07537
