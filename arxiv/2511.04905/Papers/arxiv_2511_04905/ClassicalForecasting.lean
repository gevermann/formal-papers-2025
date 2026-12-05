module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.ForecastingFunctionals

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hilbert Space Projection Method of Forecasting: Theorem 3.1

Formalizes the infinite-horizon Hilbert-space projection theorem of Section 3.1 of Luz and
Moklyachuk (`arXiv:2511.04905`, lines 734--952): strict positivity and injectivity of the
block-Toeplitz operator $\mathbf{P}_{\overline{\mu}}$, spectral orthogonality and past-mode
characterization of $\vec{h}_{\overline{\mu}}(\lambda)$, spectral-domain MSE optimality, the
two-integral and operator quadratic-form MSE identities, and **Theorem 3.1**
(`thm_classicalForecast_inf`).

## Source correspondence & errata

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`):
Sec. 3.1 (L734--952). Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Strict Positivity and Injectivity of $\mathbf{P}_{\overline{\mu}}$ -/

section ClassicalForecastingTheorem31
variable {r T : ℕ}

/-- **Quadratic form of $\mathbf{P}_{\overline{\mu}}$**: equals the weighted spectral integral
$\frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{|\beta|^2}{|\chi|^2}
\vec{C}(e^{i\lambda})^\top p(\lambda)^{-1} \overline{\vec{C}(e^{i\lambda})}\,d\lambda$. -/
theorem fourierP_quad_eq_integral {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖) :
    ∑' j : ℕ, (∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) ⬝ᵥ star (c j) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
          (fourierSeriesVec c lam ⬝ᵥ
            ((combinedSpectralDensity d s f g lam)⁻¹ *ᵥ star (fourierSeriesVec c lam))) := by
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹
  have h := tsum_matrixFourierCoeff_quad (M := M) (integrableOn_fourierP_symbol hmin
    (aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int)) hc
  have hP : ∀ j k, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k =
      matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k := fun j k ↦ by
    rw [fourierP_def]; rfl
  simp_rw [hP]; rw [h]; congr 1; exact intervalIntegral.integral_congr fun lam _ ↦ by
    simp only [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Strict positivity of $\mathbf{P}_{\overline{\mu}}$ (Remark, L854--857)**: under the
minimality condition, $\mathrm{Re}\langle \mathbf{P}_{\overline{\mu}}\mathbf{c}, \mathbf{c}
\rangle \ge 0$ and equals $0$ iff $\mathbf{c} = 0$. -/
theorem fourierP_quad_pos_definite {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {c : ℕ → Fin T → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖) :
    0 ≤ (∑' j : ℕ, (∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) ⬝ᵥ
          star (c j)).re ∧
    ((∑' j : ℕ, (∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) ⬝ᵥ
          star (c j)).re = 0 ↔ c = 0) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [fourierP_quad_eq_integral hpos hμ hf_int hg_int hmin hc, intervalIntegral.integral_of_le hpi,
    show ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  let M : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹
  let F : ℝ → ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
      (fourierSeriesVec c lam ⬝ᵥ
        ((combinedSpectralDensity d s f g lam)⁻¹ *ᵥ star (fourierSeriesVec c lam)))
  have hF_int : Integrable F (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (integrableOn_fourier_quad (M := M) (integrableOn_fourierP_symbol hmin
      (aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int)) hc).congr
        (Eventually.of_forall fun lam ↦ by
          dsimp only [M, F]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])
  have hre_int : (∫ x in Set.Ioc (-Real.pi) Real.pi, F x).re =
      ∫ x in Set.Ioc (-Real.pi) Real.pi, (F x).re :=
    (Complex.reCLM.integral_comp_comm hF_int).symm
  change 0 ≤ (2 * Real.pi)⁻¹ * (∫ x in Set.Ioc (-Real.pi) Real.pi, F x).re ∧
    ((2 * Real.pi)⁻¹ * (∫ x in Set.Ioc (-Real.pi) Real.pi, F x).re = 0 ↔ c = 0)
  rw [hre_int]
  obtain ⟨hpd, _⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have hnn : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ (F lam).re := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hpd] with lam hlam
    dsimp only [F]; rw [Complex.re_ofReal_mul]
    have hq := hlam.inv.posSemidef.dotProduct_mulVec_nonneg (star (fourierSeriesVec c lam))
    rw [star_star] at hq
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Complex.nonneg_iff.mp hq).1
  refine ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae hnn), ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · have hae0 : (fun lam ↦ (F lam).re) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] 0 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (integral_eq_zero_iff_of_nonneg_ae hnn (Complex.reCLM.integrable_comp hF_int)).mp
        ((mul_eq_zero.mp h0).resolve_left (by positivity))
    have hC0_ae : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        fourierSeriesVec c lam = 0 := by
      filter_upwards [hae0, hpd, gmBeta_ne_zero_ae d s, gmFreqChar_ne_zero_ae hpos hμ]
        with lam h0l hlam hβ hχ
      dsimp only [F, Pi.zero_apply] at h0l; rw [Complex.re_ofReal_mul] at h0l
      have hwt_pos : 0 < ‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 :=
        div_pos (sq_pos_of_pos (norm_pos_iff.mpr hβ)) (sq_pos_of_pos (norm_pos_iff.mpr hχ))
      have hq0 := (mul_eq_zero.mp h0l).resolve_left hwt_pos.ne'
      by_contra hne
      have hpos_q := hlam.inv.dotProduct_mulVec_pos (show star (fourierSeriesVec c lam) ≠ 0 from
        fun hs ↦ hne (by simpa using congrArg star hs))
      rw [star_star] at hpos_q
      have hlt : 0 < (fourierSeriesVec c lam ⬝ᵥ
          ((combinedSpectralDensity d s f g lam)⁻¹ *ᵥ star (fourierSeriesVec c lam))).re := by
        simpa only [Complex.zero_re] using (Complex.lt_def.mp hpos_q).1
      linarith
    ext k p
    rw [fourierSeriesVec_coeff_eq hc k p, intervalIntegral.integral_of_le hpi,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_congr_ae (hC0_ae.mono fun lam hlam ↦ by
        rw [congrFun hlam p, Pi.zero_apply, mul_zero]), integral_zero, mul_zero]; rfl
  · subst h0
    have h0f : ∀ lam, fourierSeriesVec (0 : ℕ → Fin T → ℂ) lam = 0 := fun lam ↦ by
      ext q; simp [fourierSeriesVec_apply]
    have hF0 : ∀ lam, (F lam).re = 0 := fun lam ↦ by simp [F, h0f]
    simp [hF0]

/-- **Injectivity / uniqueness of $\mathbf{P}_{\overline{\mu}}$ (Remark, L854--857)**: under the
minimality condition, $\mathbf{P}_{\overline{\mu}}\mathbf{c}_1 =
\mathbf{P}_{\overline{\mu}}\mathbf{c}_2$ implies $\mathbf{c}_1 = \mathbf{c}_2$. -/
theorem fourierP_injective {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {c₁ c₂ : ℕ → Fin T → ℂ} (hc₁ : Summable fun k : ℕ ↦ ‖c₁ k‖)
    (hc₂ : Summable fun k : ℕ ↦ ‖c₂ k‖)
    (heq : ∀ j : ℕ, ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c₁ k =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c₂ k) : c₁ = c₂ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hdiff : Summable fun k : ℕ ↦ ‖(c₁ - c₂) k‖ :=
    (hc₁.add hc₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le (c₁ k) (c₂ k)
  let Mp : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹
  have hM : ∀ a b : Fin T, IntegrableOn (fun lam ↦ Mp lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_fourierP_symbol hmin (aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int)
  have hP_sub : ∀ j : ℕ, ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ (c₁ - c₂) k = 0 :=
    fun j ↦ by
      ext p
      have hP : ∀ a b, fourierP d s (fun i ↦ (μ i : ℤ)) f g a b =
          matrixFourierCoeff (fun lam ↦ (Mp lam)ᵀ) a b := fun a b ↦ by
        rw [fourierP_def]; rfl
      have heq_p := congrFun (heq j) p; simp_rw [hP] at heq_p ⊢
      rw [tsum_matrixFourierCoeff_mulVec hM hdiff j p]
      rw [tsum_matrixFourierCoeff_mulVec hM hc₁ j p,
        tsum_matrixFourierCoeff_mulVec hM hc₂ j p] at heq_p
      have hsub_f : ∀ lam, fourierSeriesVec (c₁ - c₂) lam =
          fourierSeriesVec c₁ lam - fourierSeriesVec c₂ lam := fun lam ↦ by
        ext q; simp only [fourierSeriesVec_apply, Pi.sub_apply, sub_mul]
        exact ((summable_norm_coord_of_summable_norm hc₁ q).of_norm_bounded fun k ↦ by
          rw [norm_mul, norm_exp_I_nat, mul_one]).tsum_sub
          ((summable_norm_coord_of_summable_norm hc₂ q).of_norm_bounded fun k ↦ by
            rw [norm_mul, norm_exp_I_nat, mul_one])
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
        (integrableOn_exp_mulVec hM hc₁ j p)
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
        (integrableOn_exp_mulVec hM hc₂ j p)
      have hsub_int : ∫ lam in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((Mp lam)ᵀ *ᵥ fourierSeriesVec (c₁ - c₂) lam) p =
        (∫ lam in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((Mp lam)ᵀ *ᵥ fourierSeriesVec c₁ lam) p) -
        (∫ lam in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((Mp lam)ᵀ *ᵥ fourierSeriesVec c₂ lam) p) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun lam _ ↦ by
          rw [hsub_f, Matrix.mulVec_sub, Pi.sub_apply, mul_sub]
      rw [hsub_int, mul_sub, heq_p, sub_self]; rfl
  exact sub_eq_zero.mp ((fourierP_quad_pos_definite hpos hμ hf_int hg_int hmin hdiff).2.mp (by
    simp_rw [hP_sub]; simp))

/-! ### Section 2: Spectral Orthogonality, Past-Mode Condition, and MSE Optimality -/

private lemma optSpectralChar_orth_integrand_ae {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f g lam).PosDef)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) (k : ℤ) (l : Fin T) :
    (fun lam : ℝ ↦
      (((combinedSpectralDensity d s f g lam)ᵀ *ᵥ
          (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
            optSpectralChar d s μ f g a c lam) -
        star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) l) *
        (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
        Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))) =ᵐ[
      volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fun lam : ℝ ↦ fourierSeriesVec c lam l * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by
  filter_upwards [hp_pd, gmBeta_ne_zero_ae d s, gmFreqChar_ne_zero_ae hpos hμ] with lam hpd hβ hχ
  set p := combinedSpectralDensity d s f g lam
  have hpU : IsUnit p.det := hpd.isUnit.map Matrix.detMonoidHom
  have hβs : star (gmBeta d s lam) ≠ 0 := star_ne_zero.mpr hβ
  have hχs : star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) ≠ 0 := star_ne_zero.mpr hχ
  have hpmul : pᵀ *ᵥ (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
      optSpectralChar d s μ f g a c lam) =
      (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) •
        ((g lam)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam + fourierSeriesVec c lam) := by
    rw [show gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
        optSpectralChar d s μ f g a c lam =
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) •
          ((g lam * p⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
            p⁻¹ᵀ *ᵥ fourierSeriesVec c lam) by simp only [optSpectralChar_def, p, sub_sub_cancel],
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul p hpU, mul_one, Matrix.transpose_one, Matrix.one_mulVec]
  rw [hpmul, fourierSeriesVec_gmFilteredCoeff d s μ ha lam, Matrix.mulVec_smul, smul_add,
    smul_smul, div_mul_cancel₀ _ hχs, add_sub_cancel_left]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcancel : (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) *
      (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) = 1 := by
    rw [div_mul_div_cancel₀ hχs, div_self hβs]
  linear_combination fourierSeriesVec c lam l *
    Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) * hcancel

/-- **Stage (iii), Condition 2 (Spectral Orthogonality, L734--750)**: `optSpectralChar` is
orthogonal in the spectral $(f, g)$ inner product to every past observation basis function
$e^{i k \lambda} (\chi/\beta)\vec{\delta}_l$ for $k \le -1$. -/
theorem optSpectralChar_orthogonality {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f g lam).PosDef)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    {k : ℤ} (hk : k ≤ -1) (l : Fin T) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      (((combinedSpectralDensity d s f g lam)ᵀ *ᵥ
          (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
            optSpectralChar d s μ f g a c lam) -
        star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) l) *
        (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
        Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) = 0 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    integral_congr_ae (optSpectralChar_orth_integrand_ae hpos hμ hp_pd ha k l),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsum_int : ∫ lam in Set.Ioc (-Real.pi) Real.pi,
      fourierSeriesVec c lam l * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) =
      ∑' m : ℕ, ∫ lam in Set.Ioc (-Real.pi) Real.pi,
        c m l * Complex.exp (Complex.I * (((m : ℤ) - k : ℤ) : ℂ) * (lam : ℂ)) := by
    rw [← MeasureTheory.integral_tsum (fun m : ℕ ↦ Continuous.aestronglyMeasurable (by fun_prop))]
    · refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      rw [fourierSeriesVec_apply, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · simp_rw [show ∀ (m : ℕ) (lam : ℝ),
          ‖c m l * Complex.exp (Complex.I * (((m : ℤ) - k : ℤ) : ℂ) * (lam : ℂ))‖ₑ =
            ENNReal.ofReal ‖c m l‖ from fun m lam ↦ by
          rw [← ofReal_norm, norm_mul, norm_exp_I_int, mul_one],
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (summable_norm_coord_of_summable_norm hc l)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [hsum_int, ← tsum_mul_left]
  rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun m ↦ by
    rw [← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_const_mul, mul_left_comm,
      integral_exp_int_two_pi ((m : ℤ) - k)]
    simp only [show (m : ℤ) - k ≠ 0 by omega, ↓reduceIte, mul_zero], tsum_zero]

/-- **Stage (iii), Condition 1 (`eq_C`, L786--798)**: vanishing of the $j \ge 0$ Fourier modes of
$h_{\overline{\mu}}(\lambda) \cdot (\beta/\chi)$ is equivalent to `IsSpectralOperatorSolution`. -/
theorem optSpectralChar_past_condition_iff {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (hT_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
        (g lam * (combinedSpectralDensity d s f g lam)⁻¹) a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    {a c : ℕ → Fin T → ℂ} (hb : Summable fun k : ℕ ↦ ‖gmCoeffTransform d s μ a k‖)
    (haμ : Summable fun k : ℕ ↦ ‖gmFilteredCoeff d s μ a k‖)
    (hc : Summable fun k : ℕ ↦ ‖c k‖) :
    (∀ (j : ℕ) (p : Fin T), ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
        (fourierSeriesVec (gmCoeffTransform d s μ a) lam p -
          ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
            ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
              fourierSeriesVec (gmFilteredCoeff d s μ a) lam) p -
          ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
            ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) p) = 0) ↔
    IsSpectralOperatorSolution d s μ f g a c := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let Mp : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹
  let Mt : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (g lam * (combinedSpectralDensity d s f g lam)⁻¹)
  have hMp : ∀ a b : Fin T, IntegrableOn (fun lam ↦ Mp lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_fourierP_symbol hmin (aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int)
  have hMt : ∀ a b : Fin T, IntegrableOn (fun lam ↦ Mt lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume := fun a b ↦ by
    simpa only [Mt, Matrix.smul_apply, smul_eq_mul] using hT_int a b
  have hsplit : ∀ (j : ℕ) (p : Fin T),
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          (fourierSeriesVec (gmCoeffTransform d s μ a) lam p -
            ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
              ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
                fourierSeriesVec (gmFilteredCoeff d s μ a) lam) p -
            ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
              ((combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) p) =
      gmCoeffTransform d s μ a j p -
        (∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m) p -
        (∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k) p := fun j p ↦ by
    have hT_eq : ∀ m, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m =
        matrixFourierCoeff (fun lam ↦ (Mt lam)ᵀ) j m := fun m ↦ by
      rw [fourierT_def]; rfl
    have hP_eq : ∀ k, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k =
        matrixFourierCoeff (fun lam ↦ (Mp lam)ᵀ) j k := fun k ↦ by
      rw [fourierP_def]; rfl
    simp_rw [hT_eq, hP_eq]
    rw [fourierSeriesVec_coeff_eq hb j p, tsum_matrixFourierCoeff_mulVec hMt haμ j p,
      tsum_matrixFourierCoeff_mulVec hMp hc j p]
    have hint_b : IntervalIntegrable (fun lam ↦ Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
        fourierSeriesVec (gmCoeffTransform d s μ a) lam p) volume (-Real.pi) Real.pi :=
      ((by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ))).mul
        ((continuous_apply p).comp (continuous_fourierSeriesVec hb))).intervalIntegrable _ _
    have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
      (integrableOn_exp_mulVec hMt haμ j p)
    have hint_p := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
      (integrableOn_exp_mulVec hMp hc j p)
    rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub hint_b hint_t,
      ← intervalIntegral.integral_sub (hint_b.sub hint_t) hint_p]
    congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    simp only [Mt, Mp, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hsplit, isSpectralOperatorSolution_iff]
  exact ⟨fun h j ↦ funext fun p ↦ sub_eq_zero.mp (h j p),
    fun h j p ↦ sub_eq_zero.mpr (congrFun (h j) p)⟩

private lemma posSemidef_quad_cross_le {M : Matrix (Fin T) (Fin T) ℂ} (hM : M.PosSemidef)
    (x y : Fin T → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ≤ (1 / 2 : ℝ) * ((star x ⬝ᵥ (M *ᵥ x)).re + (star y ⬝ᵥ (M *ᵥ y)).re) := by
  set z := star x ⬝ᵥ (M *ᵥ y)
  have hnn : ∀ u : ℂ, ‖u‖ = 1 →
      2 * (star u * z).re ≤ (star x ⬝ᵥ (M *ᵥ x)).re + (star y ⬝ᵥ (M *ᵥ y)).re := fun u hu ↦ by
    have hq := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (u • x - y))).1
    have hsym : star y ⬝ᵥ (M *ᵥ x) = star z := by
      simp only [z, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show star (M i j) = M j i by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.1.eq j) i]; ring
    have hu2 : star u * u = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    have hexp : star (u • x - y) ⬝ᵥ (M *ᵥ (u • x - y)) =
        star x ⬝ᵥ (M *ᵥ x) + star y ⬝ᵥ (M *ᵥ y) - star u * z - u * star z := by
      simp only [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
      linear_combination (star x ⬝ᵥ (M *ᵥ x)) * hu2
    rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re,
      show (u * star z).re = (star u * z).re by
        rw [← Complex.conj_re, map_mul, ← RCLike.star_def, star_star]] at hq
    linarith
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    linarith [(Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1,
      (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg y)).1]
  · have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hre : (star (z / (‖z‖ : ℂ)) * z).re = ‖z‖ := by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
        Complex.ofReal_re]
    linarith [hnn (z / (‖z‖ : ℂ)) hu]

private lemma integrableOn_optMse_pair {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) (hc : Summable fun k : ℕ ↦ ‖c k‖) :
    let p := combinedSpectralDensity d s f g
    let Aμ := fourierSeriesVec (gmFilteredCoeff d s μ a)
    let C := fourierSeriesVec c
    let u₁ : ℝ → Fin T → ℂ := fun lam ↦ (g lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam + (p lam)⁻¹ᵀ *ᵥ C lam
    let u₂ : ℝ → Fin T → ℂ := fun lam ↦ (f lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam -
      ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • ((p lam)⁻¹ᵀ *ᵥ C lam)
    IntegrableOn (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
        (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))) (Set.Icc (-Real.pi) Real.pi) volume ∧
    IntegrableOn (fun lam ↦
      (((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam)))) (Set.Icc (-Real.pi) Real.pi) volume := by
  intro p Aμ C u₁ u₂
  obtain ⟨hp_pd, _⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have hf_m := aestronglyMeasurable_of_gmWeight_int hpos hμ hf_int
  have hp_m := aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int
  have hQ_int := integrableOn_fourierQ_symbol hf_psd hg_psd hg_int hp_pd hf_m hp_m
  let Mp : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) • (p lam)⁻¹
  have hP_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ Mp lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume := integrableOn_fourierP_symbol hmin hp_m
  have hC_int : IntegrableOn (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
        (C lam ⬝ᵥ ((p lam)⁻¹ *ᵥ star (C lam)))) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_fourier_quad hP_int hc).congr (Eventually.of_forall fun lam ↦ by
      dsimp only [Mp, C]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])
  have hA_int := integrableOn_fourier_quad hQ_int ha
  have hdom : IntegrableOn (fun lam ↦
      (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
        (C lam ⬝ᵥ ((p lam)⁻¹ *ᵥ star (C lam))) +
        fourierSeriesVec a lam ⬝ᵥ ((f lam * (p lam)⁻¹ * g lam) *ᵥ
          star (fourierSeriesVec a lam))).re) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.reCLM.integrable_comp (hC_int.add hA_int)
  have hAμ_c : Continuous Aμ := by
    refine continuous_fourierSeriesVec ?_
    let L := gmLagDegree d s μ
    have hL : ∀ j ∈ Finset.range (L + 1), Summable fun m : ℕ ↦
        if j ≤ m then ‖(gmCoeff d s μ j : ℂ)‖ * ‖a (m - j)‖ else 0 := fun j _ ↦ by
      rw [← summable_nat_add_iff j]
      refine (ha.mul_left ‖(gmCoeff d s μ j : ℂ)‖).congr fun l ↦ by
        simp only [Nat.le_add_left j l, ↓reduceIte, Nat.add_sub_cancel]
    refine (summable_sum hL).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)]
    intro q; rw [gmFilteredCoeff_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have hre : ∑ l ∈ Finset.range (m + 1), ‖(gmCoeff d s μ (m - l) : ℂ) * a l q‖ =
        ∑ j ∈ Finset.range (m + 1), ‖(gmCoeff d s μ j : ℂ) * a (m - j) q‖ :=
      Finset.sum_bij (fun l _ ↦ m - l) (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_range] at hl₁ hl₂; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨m - j, Finset.mem_range.mpr (by omega),
          by omega⟩) (fun l hl ↦ by rw [Finset.mem_range] at hl; rw [show m - (m - l) = l by omega])
    rw [hre]
    have hrhs : ∑ j ∈ Finset.range (L + 1),
        (if j ≤ m then ‖(gmCoeff d s μ j : ℂ)‖ * ‖a (m - j)‖ else 0) =
        ∑ j ∈ Finset.range (min L m + 1),
          (if j ≤ m then ‖(gmCoeff d s μ j : ℂ)‖ * ‖a (m - j)‖ else 0) :=
      (Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
        (fun j hj hnot ↦ by rw [Finset.mem_range] at hj hnot; simp [show ¬ j ≤ m by omega])).symm
    calc ∑ j ∈ Finset.range (m + 1), ‖(gmCoeff d s μ j : ℂ) * a (m - j) q‖
        = ∑ j ∈ Finset.range (min L m + 1), ‖(gmCoeff d s μ j : ℂ) * a (m - j) q‖ :=
          (Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega) fun j hj hnot ↦
            by rw [Finset.mem_range] at hj hnot; rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp
            ).symm
      _ ≤ ∑ j ∈ Finset.range (L + 1), if j ≤ m then ‖(gmCoeff d s μ j : ℂ)‖ * ‖a (m - j)‖ else 0 :=
          by
            rw [hrhs]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj; simp only [show j ≤ m by omega, ↓reduceIte, norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ q) (norm_nonneg _)
  have hu₁_m : ∀ q : Fin T, AEStronglyMeasurable (fun lam ↦ u₁ lam q)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun q ↦ by
    simp only [u₁, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.mul_apply]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
        (hg_int x y).aestronglyMeasurable.mul (hp_m y q)).mul
        ((continuous_apply x).comp hAμ_c).aestronglyMeasurable).add
      (Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦ (hp_m x q).mul
        ((continuous_apply x).comp (continuous_fourierSeriesVec hc)).aestronglyMeasurable)
  have hu₂_m : ∀ q : Fin T, AEStronglyMeasurable (fun lam ↦ u₂ lam q)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun q ↦ by
    simp only [u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.mul_apply]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦ (hf_m x y).mul (hp_m y q)).mul
        ((continuous_apply x).comp hAμ_c).aestronglyMeasurable).sub
      ((Complex.continuous_ofReal.comp
          ((continuous_gmBeta d s).norm.pow 2)).aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦ (hp_m x q).mul
          ((continuous_apply x).comp (continuous_fourierSeriesVec hc)).aestronglyMeasurable))
  have hq_m : ∀ (M : ℝ → Matrix (Fin T) (Fin T) ℂ) (u : ℝ → Fin T → ℂ),
      (∀ x y, AEStronglyMeasurable (fun lam ↦ M lam x y)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi))) →
      (∀ x, AEStronglyMeasurable (fun lam ↦ u lam x)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi))) →
      AEStronglyMeasurable (fun lam ↦ u lam ⬝ᵥ (M lam *ᵥ star (u lam)))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun M u hMm hum ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦ (hum x).mul
      (Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦ (hMm x y).mul
        (continuous_star.comp_aestronglyMeasurable (hum y)))
  have hw1_m : AEStronglyMeasurable (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (Complex.continuous_ofReal.measurable.comp (((continuous_gmBeta d s).norm.pow 2).measurable.div
      ((continuous_gmFreqChar d s _).norm.pow 2).measurable)).aestronglyMeasurable
  have hw2_m : AEStronglyMeasurable (fun lam ↦
      (((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      ((continuous_gmFreqChar d s _).norm.pow 2).measurable)).aestronglyMeasurable
  have hbd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      ‖((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
          (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))‖ ≤
        (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
          (C lam ⬝ᵥ ((p lam)⁻¹ *ᵥ star (C lam))) +
          fourierSeriesVec a lam ⬝ᵥ ((f lam * (p lam)⁻¹ * g lam) *ᵥ
            star (fourierSeriesVec a lam))).re ∧
      ‖(((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
          (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam)))‖ ≤
        (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
          (C lam ⬝ᵥ ((p lam)⁻¹ *ᵥ star (C lam))) +
          fourierSeriesVec a lam ⬝ᵥ ((f lam * (p lam)⁻¹ * g lam) *ᵥ
            star (fourierSeriesVec a lam))).re := by
    filter_upwards [hf_psd, hg_psd, hp_pd, gmFreqChar_ne_zero_ae hpos hμ] with lam hf hg hpd hχ
    have hq1 := hf.dotProduct_mulVec_nonneg (star (u₁ lam)); rw [star_star] at hq1
    have hq2 := hg.dotProduct_mulVec_nonneg (star (u₂ lam)); rw [star_star] at hq2
    obtain ⟨hr1, hi1⟩ := Complex.nonneg_iff.mp hq1; obtain ⟨hr2, hi2⟩ := Complex.nonneg_iff.mp hq2
    have hn1 : ‖u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam))‖ = (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam))).re := by
      conv_lhs => rw [show u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)) =
        ((u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam))).re : ℂ) from
        Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, ← hi1])]
      rw [Complex.norm_real, Real.norm_of_nonneg hr1]
    have hn2 : ‖u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))‖ = (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))).re := by
      conv_lhs => rw [show u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam)) =
        ((u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))).re : ℂ) from
        Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, ← hi2])]
      rw [Complex.norm_real, Real.norm_of_nonneg hr2]
    have hpd' : (f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam).PosDef := by
      simpa only [combinedSpectralDensity_apply] using hpd
    have hid := congrArg Complex.re (matrix_mse_quad_identity hf.1 hg.1 hχ
      (hpd'.isUnit.map Matrix.detMonoidHom) (fourierSeriesVec a lam) (C lam))
    rw [← fourierSeriesVec_gmFilteredCoeff d s μ ha lam] at hid
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (sq_nonneg _), hn1, hn2]
    simp only [p, u₁, u₂, Aμ, combinedSpectralDensity_apply, Complex.add_re, one_div] at hid ⊢
    have ht1 : (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) / ((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 :
        ℝ) : ℂ) * (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))).re =
        (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2) *
          (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam))).re := by
      rw [← Complex.ofReal_div, Complex.re_ofReal_mul]
    have ht2 : (((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam)))).re =
        (‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2)⁻¹ *
          (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hnn1 : 0 ≤ (‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2) *
        (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam))).re :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hr1
    have hnn2 : 0 ≤ (‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2)⁻¹ *
        (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))).re :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hr2
    simp only [p, u₁, u₂, Aμ, combinedSpectralDensity_apply] at ht1 ht2 hnn1 hnn2
    rw [ht1, ht2] at hid
    have hre_rhs : (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) :
        ℂ) * (C lam ⬝ᵥ ((f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam)⁻¹ *ᵥ star (C lam)))).re =
        ((((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) / ((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) :
          ℂ)) * (C lam ⬝ᵥ ((f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam)⁻¹ *ᵥ
            star (C lam)))).re := by rw [Complex.ofReal_div]
    rw [hre_rhs]; exact ⟨by linarith, by linarith⟩
  exact ⟨hdom.mono' (hw1_m.mul (hq_m f u₁ hf_m hu₁_m)) (hbd.mono fun _ h ↦ h.1),
    hdom.mono' (hw2_m.mul (hq_m g u₂ (fun x y ↦ (hg_int x y).aestronglyMeasurable) hu₂_m))
      (hbd.mono fun _ h ↦ h.2)⟩

/-- **Theorem 3.1, Part 1 (Two-integral MSE formula, L884--921)**: `spectralMSE` at
`optSpectralChar` equals the exact sum of the two weighted spectral integrals. -/
theorem spectralMSE_optSpectralChar_eq_two_integrals {d s μ : Fin r → ℕ}
    (hpos : IsPosGMOrders d s) (hμ : ∀ j : Fin r, 0 < μ j)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hp_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f g lam).PosDef)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) :
    let p := combinedSpectralDensity d s f g
    let Aμ := fourierSeriesVec (gmFilteredCoeff d s μ a)
    let C := fourierSeriesVec c
    let u₁ : ℝ → Fin T → ℂ := fun lam ↦ (g lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam + (p lam)⁻¹ᵀ *ᵥ C lam
    let u₂ : ℝ → Fin T → ℂ := fun lam ↦ (f lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam -
      ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • ((p lam)⁻¹ᵀ *ᵥ C lam)
    spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
          ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
            (u₁ lam ⬝ᵥ (f lam *ᵥ star (u₁ lam)))) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam in (-Real.pi)..Real.pi,
          (((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹) *
            (u₂ lam ⬝ᵥ (g lam *ᵥ star (u₂ lam))))).re := by
  intro p Aμ C u₁ u₂
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [spectralMSE_def, spectralSesq_def, spectralSesq_def,
    show (2 * Real.pi : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; rfl]
  refine congrArg Complex.re (congrArg₂ (· + ·) ?_ ?_)
  · congr 1; rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [show gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
        optSpectralChar d s μ f g a c lam =
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) • u₁ lam by
        simp only [optSpectralChar_def, u₁, Aμ, C, p, sub_sub_cancel]]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hratio : star (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) *
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) =
        ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_div₀, star_star, star_star, div_mul_div_comm, RCLike.star_def, Complex.mul_conj,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    linear_combination star (u₁ lam y) * f lam x y * u₁ lam x * hratio
  · congr 1; rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hp_pd, gmFreqChar_ne_zero_ae hpos hμ] with lam hpd hχ
    have hpU := hpd.isUnit.map Matrix.detMonoidHom
    have hχs : star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) ≠ 0 := star_ne_zero.mpr hχ
    have hug : gmBeta d s lam • (gmRatio d s μ lam •
          fourierSeriesVec (gmCoeffTransform d s μ a) lam - optSpectralChar d s μ f g a c lam) -
        fourierSeriesVec a lam = -(star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹ • u₂ lam := by
      have huf : gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
          optSpectralChar d s μ f g a c lam =
          (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) • u₁ lam := by
        simp only [optSpectralChar_def, u₁, Aμ, C, p, sub_sub_cancel]
      have hA_eq : fourierSeriesVec a lam =
          (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹ •
            ((f lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam +
              ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • ((g lam * (p lam)⁻¹)ᵀ *ᵥ Aμ lam)) := by
        have h1 : (f lam * (p lam)⁻¹)ᵀ +
            ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • (g lam * (p lam)⁻¹)ᵀ = 1 := by
          rw [← Matrix.transpose_smul, ← Matrix.transpose_add, ← Matrix.smul_mul, ← add_mul,
            ← combinedSpectralDensity_apply d s f g lam]
          rw [Matrix.mul_nonsing_inv (p lam) hpU, Matrix.transpose_one]
        rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, h1, Matrix.one_mulVec]
        dsimp only [Aμ]
        rw [fourierSeriesVec_gmFilteredCoeff d s μ ha lam, smul_smul, inv_mul_cancel₀ hχs, one_smul]
      rw [huf, hA_eq, smul_smul, mul_div_assoc', RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_inv_mul, ← RCLike.star_def, ← smul_smul]
      simp only [u₁, u₂, smul_add, smul_sub, neg_smul]; abel
    rw [hug]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_neg, star_inv₀, star_star, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hinv : (-(gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)⁻¹) *
        (-(star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹) =
        ((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [neg_mul_neg, ← mul_inv, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination star (u₂ lam y) * g lam x y * u₂ lam x * hinv

/-- **Spectral-domain MSE optimality**: for any spectral characteristic $h$ whose difference
$\delta = h_{\overline{\mu}} - h$ is a finite linear combination of past observation modes
$e^{i k \lambda} (\chi/\beta)\vec{\delta}_l$ ($k \le -1$), $\Delta(f, g; h) =
\Delta(f, g; h_{\overline{\mu}}) + \mathrm{Re}\,\langle \delta, \delta \rangle_p \ge
\Delta(f, g; h_{\overline{\mu}})$. -/
theorem optSpectralChar_minimizes_spectralMSE {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    {h : ℝ → Fin T → ℂ} {S : Finset (ℤ × Fin T)} {γ : ℤ × Fin T → ℂ}
    (hS : ∀ kp ∈ S, kp.1 ≤ -1)
    (hδ : ∀ lam, optSpectralChar d s μ f g a c lam - h lam =
      ∑ kp ∈ S, (γ kp * Complex.exp (Complex.I * (kp.1 : ℂ) * (lam : ℂ)) *
        gmRatio d s μ lam) • Pi.single kp.2 1) :
    let δ : ℝ → Fin T → ℂ := fun lam ↦ optSpectralChar d s μ f g a c lam - h lam
    spectralMSE d s μ f g a h =
      spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) +
        (spectralSesq (combinedSpectralDensity d s f g) δ δ).re ∧
    spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) ≤ spectralMSE d s μ f g a h := by
  intro δ
  obtain ⟨hp_pd, _⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let u_f : ℝ → Fin T → ℂ := fun lam ↦
    gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
      optSpectralChar d s μ f g a c lam
  let u_g : ℝ → Fin T → ℂ := fun lam ↦ gmBeta d s lam • u_f lam - fourierSeriesVec a lam
  let βδ : ℝ → Fin T → ℂ := fun lam ↦ gmBeta d s lam • δ lam
  have hfh := hf_psd.mono fun _ h ↦ h.1; have hgh := hg_psd.mono fun _ h ↦ h.1
  have hp_psd := hp_pd.mono fun _ h ↦ h.posSemidef
  have hf_m := aestronglyMeasurable_of_gmWeight_int hpos hμ hf_int
  have hp_m := aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int
  obtain ⟨hi1_on, hi2_on⟩ := integrableOn_optMse_pair hpos hμ hf_psd hg_psd hf_int hg_int hmin ha hc
  have huf_int_on : IntegrableOn (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (u_f lam q) * f lam p q * u_f lam p) (Set.Icc (-Real.pi) Real.pi) volume := by
    refine hi1_on.congr ?_
    filter_upwards with lam
    rw [show u_f lam = (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) •
      ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
        fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
        (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) by
      simp only [u_f, optSpectralChar_def, sub_sub_cancel]]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hrat : star (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) *
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) =
        ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_div₀, star_star, star_star, div_mul_div_comm, RCLike.star_def, Complex.mul_conj,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    linear_combination -(star ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
        fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
        (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) y * f lam x y *
      ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
        fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
        (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) x) * hrat
  have hug_int_on : IntegrableOn (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (u_g lam q) * g lam p q * u_g lam p) (Set.Icc (-Real.pi) Real.pi) volume := by
    refine hi2_on.congr ?_
    filter_upwards [hp_pd, gmFreqChar_ne_zero_ae hpos hμ] with lam hpd hχ
    have hpU := hpd.isUnit.map Matrix.detMonoidHom
    have hχs : star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) ≠ 0 := star_ne_zero.mpr hχ
    set p := combinedSpectralDensity d s f g lam
    set u₂ := (f lam * p⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam -
      ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • (p⁻¹ᵀ *ᵥ fourierSeriesVec c lam)
    have hug : u_g lam = -(star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹ • u₂ := by
      have h1 : (f lam * p⁻¹)ᵀ + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • (g lam * p⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_smul, ← Matrix.transpose_add, ← Matrix.smul_mul, ← add_mul,
          ← combinedSpectralDensity_apply d s f g lam]
        rw [Matrix.mul_nonsing_inv p hpU, Matrix.transpose_one]
      have hA : fourierSeriesVec a lam = (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹ •
          ((f lam * p⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
            ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) •
              ((g lam * p⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam)) := by
        rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, h1, Matrix.one_mulVec,
          fourierSeriesVec_gmFilteredCoeff d s μ ha lam, smul_smul, inv_mul_cancel₀ hχs, one_smul]
      have huf : u_f lam = (star (gmBeta d s lam) /
          star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) •
          ((g lam * p⁻¹)ᵀ *ᵥ fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
            p⁻¹ᵀ *ᵥ fourierSeriesVec c lam) := by
        simp only [u_f, optSpectralChar_def, p, sub_sub_cancel]
      rw [show u_g lam = gmBeta d s lam • u_f lam - fourierSeriesVec a lam from rfl, huf, hA,
        smul_smul, mul_div_assoc', RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        div_eq_inv_mul, ← RCLike.star_def, ← smul_smul]
      simp only [u₂, smul_add, smul_sub, neg_smul]; abel
    rw [hug]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_neg, star_inv₀, star_star, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hinv : (-(gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)⁻¹) *
        (-(star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam))⁻¹) =
        ((‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [neg_mul_neg, ← mul_inv, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination -(star (u₂ y) * g lam x y * u₂ x) * hinv
  let ψ : ℝ → Fin T → ℂ := fun lam ↦
    ∑ kp ∈ S, (γ kp * Complex.exp (Complex.I * (kp.1 : ℂ) * (lam : ℂ))) • Pi.single kp.2 1
  have hψ_cont : Continuous ψ := continuous_finsetSum S fun kp _ ↦
    ((continuous_const.mul (by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (Complex.I * (kp.1 : ℂ) * (lam : ℂ)))).smul continuous_const)
  have hδ_eq : ∀ lam, δ lam = gmRatio d s μ lam • ψ lam := fun lam ↦ by
    dsimp only [δ, ψ]; rw [hδ lam, Finset.smul_sum]
    exact Finset.sum_congr rfl fun kp _ ↦ by rw [smul_smul, mul_comm (gmRatio d s μ lam)]
  have hδ_cont : Continuous δ := by
    rw [show δ = fun lam ↦ gmRatio d s μ lam • ψ lam from funext hδ_eq]
    exact (continuous_gmRatio hpos μ).smul hψ_cont
  have hδf_int_on : IntegrableOn (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (δ lam q) * f lam p q * δ lam p) (Set.Icc (-Real.pi) Real.pi) volume := by
    refine integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_star.comp ((continuous_apply q).comp hψ_cont)).mul
        ((continuous_apply p).comp hψ_cont)).continuousOn
    refine ((hf_int p q).bdd_mul (c := C)
      ((continuous_star.comp ((continuous_apply q).comp hψ_cont)).mul
        ((continuous_apply p).comp hψ_cont)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hC)).congr ?_
    filter_upwards [gmBeta_ne_zero_ae d s] with lam hβ
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [hδ_eq lam, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
      gmRatio_eq_div hpos μ hβ, star_div₀]
    have hwt : star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) / star (gmBeta d s lam) *
        (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) =
        ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) := by
      rw [div_mul_div_comm, mul_comm (star _), mul_comm (star (gmBeta _ _ _)), RCLike.star_def,
        Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        gmSpectralWeight_def, Complex.ofReal_div]
    linear_combination -star (ψ lam q) * ψ lam p * f lam p q * hwt
  have hδg_int_on : IntegrableOn (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (βδ lam q) * g lam p q * βδ lam p) (Set.Icc (-Real.pi) Real.pi) volume := by
    refine integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦ ?_
    have hcont : Continuous fun lam ↦
        star (gmBeta d s lam * δ lam q) * (gmBeta d s lam * δ lam p) :=
      (continuous_star.comp ((continuous_gmBeta d s).mul ((continuous_apply q).comp hδ_cont))).mul
        ((continuous_gmBeta d s).mul ((continuous_apply p).comp hδ_cont))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ((hg_int p q).bdd_mul (c := C) hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hC)).congr (Eventually.of_forall fun lam ↦ ?_)
    simp only [βδ, Pi.smul_apply, smul_eq_mul]; ring
  have hcross_int : ∀ {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
      (_ : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (M lam).PosSemidef)
      (_ : ∀ x y, AEStronglyMeasurable (fun lam ↦ M lam x y)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
      {φ₁ φ₂ : ℝ → Fin T → ℂ}
      (_ : ∀ x, AEStronglyMeasurable (fun lam ↦ φ₁ lam x)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
      (_ : ∀ x, AEStronglyMeasurable (fun lam ↦ φ₂ lam x)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
      (_ : IntegrableOn (fun lam ↦ ∑ p, ∑ q, star (φ₁ lam q) * M lam p q * φ₁ lam p)
        (Set.Icc (-Real.pi) Real.pi) volume)
      (_ : IntegrableOn (fun lam ↦ ∑ p, ∑ q, star (φ₂ lam q) * M lam p q * φ₂ lam p)
        (Set.Icc (-Real.pi) Real.pi) volume),
      IntegrableOn (fun lam ↦ ∑ p, ∑ q, star (φ₁ lam q) * M lam p q * φ₂ lam p)
        (Set.Icc (-Real.pi) Real.pi) volume := fun {M} hM hMm {φ₁ φ₂} h1m h2m h1i h2i ↦ by
    have hdom := ((Complex.reCLM.integrable_comp h1i).add
      (Complex.reCLM.integrable_comp h2i)).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun q _ ↦
        ((continuous_star.comp_aestronglyMeasurable (h1m q)).mul (hMm p q)).mul (h2m p)) ?_
    filter_upwards [hM] with lam hMl
    have heq : ∀ x y : Fin T → ℂ, ∑ p, ∑ q, star (x q) * M lam p q * y p =
        star (star y) ⬝ᵥ (M lam *ᵥ star x) := fun x y ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Pi.add_apply, Complex.reCLM_apply]
    rw [heq (φ₁ lam) (φ₂ lam), heq (φ₁ lam) (φ₁ lam), heq (φ₂ lam) (φ₂ lam)]
    have hle := posSemidef_quad_cross_le hMl (star (φ₂ lam)) (star (φ₁ lam))
    linarith
  have huf_m : ∀ x, AEStronglyMeasurable (fun lam ↦ u_f lam x)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun x ↦ by
    have hAμ_c : Continuous (fourierSeriesVec (gmFilteredCoeff d s μ a)) := by
      rw [show fourierSeriesVec (gmFilteredCoeff d s μ a) = fun lam ↦
        star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) • fourierSeriesVec a lam from
        funext (fourierSeriesVec_gmFilteredCoeff d s μ ha)]
      exact (continuous_star.comp (continuous_gmFreqChar d s _)).smul
        (continuous_fourierSeriesVec ha)
    have huf_eq : (fun lam ↦ u_f lam x) = fun lam ↦
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam)) *
          ((∑ i : Fin T, (∑ j : Fin T, g lam i j * (combinedSpectralDensity d s f g lam)⁻¹ j x) *
              fourierSeriesVec (gmFilteredCoeff d s μ a) lam i) +
            ∑ i : Fin T, (combinedSpectralDensity d s f g lam)⁻¹ i x *
              fourierSeriesVec c lam i) := by
      ext lam; simp only [u_f, optSpectralChar_def, sub_sub_cancel, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    rw [huf_eq]
    refine ((continuous_star.comp (continuous_gmBeta d s)).measurable.div
      (continuous_star.comp (continuous_gmFreqChar d s _)).measurable).aestronglyMeasurable.mul
        ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (hg_int i j).aestronglyMeasurable.mul (hp_m j x)).mul
            ((continuous_apply i).comp hAμ_c).aestronglyMeasurable).add
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hp_m i x).mul
            ((continuous_apply i).comp (continuous_fourierSeriesVec hc)).aestronglyMeasurable))
  have hug_m : ∀ x, AEStronglyMeasurable (fun lam ↦ u_g lam x)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun x ↦
    ((continuous_gmBeta d s).aestronglyMeasurable.mul (huf_m x)).sub
      ((continuous_apply x).comp (continuous_fourierSeriesVec ha)).aestronglyMeasurable
  have hδ_m : ∀ x, AEStronglyMeasurable (fun lam ↦ δ lam x)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun x ↦
    ((continuous_apply x).comp hδ_cont).aestronglyMeasurable
  have hβδ_m : ∀ x, AEStronglyMeasurable (fun lam ↦ βδ lam x)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun x ↦
    (continuous_gmBeta d s).aestronglyMeasurable.mul (hδ_m x)
  have hint_f := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr huf_int_on
  have hint_g := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hug_int_on
  have hint_δf := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hδf_int_on
  have hint_δg := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hδg_int_on
  have hint_cf := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
    (hcross_int hf_psd hf_m hδ_m huf_m hδf_int_on huf_int_on)
  have hint_cg := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
    (hcross_int hg_psd (fun x y ↦ (hg_int x y).aestronglyMeasurable) hβδ_m hug_m hδg_int_on
      hug_int_on)
  have hcf' := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
    (hcross_int hf_psd hf_m huf_m hδ_m huf_int_on hδf_int_on)
  have hcg' := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
    (hcross_int hg_psd (fun x y ↦ (hg_int x y).aestronglyMeasurable) hug_m hβδ_m hug_int_on
      hδg_int_on)
  have hcross0 : spectralSesq f δ u_f + spectralSesq g βδ u_g = 0 := by
    rw [spectralSesq_def, spectralSesq_def, ← mul_add, ← intervalIntegral.integral_add hint_cf
      hint_cg, intervalIntegral.integral_of_le hpi, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hae : (fun lam ↦
        (∑ p : Fin T, ∑ q : Fin T, star (δ lam q) * f lam p q * u_f lam p) +
        (∑ p : Fin T, ∑ q : Fin T, star (βδ lam q) * g lam p q * u_g lam p)) =ᵐ[
        volume.restrict (Set.Icc (-Real.pi) Real.pi)]
        fun lam ↦ ∑ kp ∈ S, star (γ kp) *
          ((((combinedSpectralDensity d s f g lam)ᵀ *ᵥ u_f lam -
            star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) kp.2) *
            (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
            Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ))) := by
      filter_upwards [gmBeta_ne_zero_ae d s] with lam hβ
      have hcomb : (∑ p : Fin T, ∑ q : Fin T, star (δ lam q) * f lam p q * u_f lam p) +
          (∑ p : Fin T, ∑ q : Fin T, star (βδ lam q) * g lam p q * u_g lam p) =
          star (δ lam) ⬝ᵥ ((combinedSpectralDensity d s f g lam)ᵀ *ᵥ u_f lam -
            star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, βδ, u_g, combinedSpectralDensity_apply, Matrix.add_apply,
          Matrix.smul_apply]
        rw [Finset.sum_comm (f := fun p q ↦ star (δ lam q) * f lam p q * u_f lam p),
          Finset.sum_comm (f := fun p q ↦ star (gmBeta d s lam * δ lam q) * g lam p q *
            (gmBeta d s lam * u_f lam p - fourierSeriesVec a lam p)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_add_distrib, mul_sub]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hbn : star (gmBeta d s lam) * gmBeta d s lam = ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [star_mul']; linear_combination star (δ lam q) * g lam p q * u_f lam p * hbn
      rw [hcomb]; dsimp only [δ]; rw [hδ lam, star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun kp _ ↦ ?_
      rw [star_smul, smul_dotProduct, smul_eq_mul, star_mul', star_mul', gmRatio_eq_div hpos μ hβ,
        star_div₀, Complex.star_def, ← Complex.exp_conj,
        show (starRingEnd ℂ) (Complex.I * (kp.1 : ℂ) * (lam : ℂ)) =
          -Complex.I * (lam : ℂ) * (kp.1 : ℂ) by simp [Complex.conj_I]; ring]
      simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Complex.star_def]; ring
    rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hpi]
    have hterm_int : ∀ kp ∈ S, IntervalIntegrable (fun lam ↦ star (γ kp) *
        ((((combinedSpectralDensity d s f g lam)ᵀ *ᵥ u_f lam -
          star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) kp.2) *
          (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ)))) volume (-Real.pi) Real.pi := by
      intro kp _; rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi]
      have hcont_kp : Continuous fun lam : ℝ ↦ star (γ kp) *
          (fourierSeriesVec c lam kp.2 * Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ))) :=
        continuous_const.mul (((continuous_apply kp.2).comp (continuous_fourierSeriesVec hc)).mul
          (by fun_prop : Continuous fun lam : ℝ ↦
            Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ))))
      have hae_kp : (fun lam : ℝ ↦ star (γ kp) *
          (fourierSeriesVec c lam kp.2 * Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ)))) =ᵐ[
          volume.restrict (Set.Icc (-Real.pi) Real.pi)]
          fun lam : ℝ ↦ star (γ kp) *
            ((((combinedSpectralDensity d s f g lam)ᵀ *ᵥ u_f lam -
              star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) kp.2) *
              (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
              Complex.exp (-Complex.I * (lam : ℂ) * (kp.1 : ℂ))) := by
        filter_upwards [optSpectralChar_orth_integrand_ae hpos hμ hp_pd ha (c := c) kp.1 kp.2]
          with lam hlam
        exact congrArg (star (γ kp) * ·) hlam.symm
      exact hcont_kp.integrableOn_Icc.congr_fun_ae hae_kp
    rw [intervalIntegral.integral_finsetSum hterm_int, Finset.mul_sum]
    refine Finset.sum_eq_zero fun kp hkp ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      show (2 * Real.pi : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; rfl,
      optSpectralChar_orthogonality hpos hμ hp_pd ha hc (hS kp hkp) kp.2, mul_zero]
  have huf_h : (fun lam ↦ gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
      h lam) = u_f + δ := by ext lam p; simp [u_f, δ]
  have hug_h : (fun lam ↦ gmBeta d s lam • (gmRatio d s μ lam •
      fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam) - fourierSeriesVec a lam) =
      u_g + βδ := by ext lam p; simp [u_g, u_f, δ, βδ]; ring
  have hadd_int : ∀ {M : ℝ → Matrix (Fin T) (Fin T) ℂ} {φ ψ₁ ψ₂ : ℝ → Fin T → ℂ},
      IntervalIntegrable (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T, star (φ lam q) * M lam p q * ψ₁ lam p)
        volume (-Real.pi) Real.pi →
      IntervalIntegrable (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T, star (φ lam q) * M lam p q * ψ₂ lam p)
        volume (-Real.pi) Real.pi →
      IntervalIntegrable (fun lam ↦ ∑ p : Fin T, ∑ q : Fin T,
        star (φ lam q) * M lam p q * (ψ₁ + ψ₂) lam p) volume (-Real.pi) Real.pi :=
    fun h1 h2 ↦ (h1.add h2).congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Pi.add_apply, mul_add, Finset.sum_add_distrib])
  have hexp_f : spectralSesq f (u_f + δ) (u_f + δ) =
      spectralSesq f u_f u_f + spectralSesq f u_f δ + spectralSesq f δ u_f +
        spectralSesq f δ δ := by
    rw [spectralSesq_add_left f (hadd_int hint_f hcf') (hadd_int hint_cf hint_δf),
      spectralSesq_add_right f hint_f hcf', spectralSesq_add_right f hint_cf hint_δf]; ring
  have hexp_g : spectralSesq g (u_g + βδ) (u_g + βδ) =
      spectralSesq g u_g u_g + spectralSesq g u_g βδ + spectralSesq g βδ u_g +
        spectralSesq g βδ βδ := by
    rw [spectralSesq_add_left g (hadd_int hint_g hcg') (hadd_int hint_cg hint_δg),
      spectralSesq_add_right g hint_g hcg', spectralSesq_add_right g hint_cg hint_δg]; ring
  have hcross0' : spectralSesq f u_f δ + spectralSesq g u_g βδ = 0 := by
    rw [← spectralSesq_conj_symm hfh, ← spectralSesq_conj_symm hgh, ← star_add, hcross0, star_zero]
  have hδp : spectralSesq f δ δ + spectralSesq g βδ βδ =
      spectralSesq (combinedSpectralDensity d s f g) δ δ := by
    rw [spectralSesq_def, spectralSesq_def, spectralSesq_def, ← mul_add,
      ← intervalIntegral.integral_add hint_δf hint_δg]
    congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [βδ, Pi.smul_apply, smul_eq_mul, star_mul', combinedSpectralDensity_apply,
      Matrix.add_apply, Matrix.smul_apply]
    have hbn : star (gmBeta d s lam) * gmBeta d s lam = ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination star (δ lam q) * g lam p q * δ lam p * hbn
  have hmain : spectralMSE d s μ f g a h =
      spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) +
        (spectralSesq (combinedSpectralDensity d s f g) δ δ).re := by
    rw [spectralMSE_def, spectralMSE_def, huf_h, hug_h, hexp_f, hexp_g]
    have hsum_eq : (spectralSesq f u_f u_f + spectralSesq f u_f δ + spectralSesq f δ u_f +
          spectralSesq f δ δ) +
        (spectralSesq g u_g u_g + spectralSesq g u_g βδ + spectralSesq g βδ u_g +
          spectralSesq g βδ βδ) =
        (spectralSesq f u_f u_f + spectralSesq g u_g u_g) +
          spectralSesq (combinedSpectralDensity d s f g) δ δ := by
      rw [← hδp]; linear_combination hcross0 + hcross0'
    rw [hsum_eq, Complex.add_re]
  exact ⟨hmain, by linarith [spectralSesq_self_re_nonneg hp_psd δ]⟩

/-! ### Section 3: Operator MSE Formula and Theorem 3.1 -/

/-- **Theorem 3.1, Part 2 (Operator quadratic-form MSE formula, `pohybkaA`, L923--927)**:
$\Delta(f, g; h_{\overline{\mu}}) = \mathrm{Re}\bigl(\langle D^{\overline{\mu}}\mathbf{a} -
\mathbf{T}_{\overline{\mu}}\mathbf{a}_{\overline{\mu}}, \mathbf{c}_{\overline{\mu}} \rangle +
\langle \mathbf{Q}\mathbf{a}, \mathbf{a} \rangle\bigr)$. -/
theorem spectralMSE_optSpectralChar_eq_operator_form {d s μ : Fin r → ℕ}
    (hpos : IsPosGMOrders d s) (hμ : ∀ j : Fin r, 0 < μ j)
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {a c : ℕ → Fin T → ℂ} (ha : Summable fun k : ℕ ↦ ‖a k‖) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : IsSpectralOperatorSolution d s μ f g a c) :
    spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) =
      (∑' j : ℕ, (gmCoeffTransform d s μ a j -
          ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ
          star (c j) +
        ∑' j : ℕ, (∑' k : ℕ, fourierQ d s f g j k *ᵥ a k) ⬝ᵥ star (a j)).re := by
  obtain ⟨hp_pd, _⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [spectralMSE_optSpectralChar_eq_two_integrals hpos hμ hp_pd ha]
  have hf_m := aestronglyMeasurable_of_gmWeight_int hpos hμ hf_int
  have hp_m := aestronglyMeasurable_combined_inv hpos hμ hf_int hg_int
  have hQ_int := integrableOn_fourierQ_symbol hf_psd hg_psd hg_int hp_pd hf_m hp_m
  let Mp : ℝ → Matrix (Fin T) (Fin T) ℂ := fun lam ↦
    ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
      (combinedSpectralDensity d s f g lam)⁻¹
  have hP_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ Mp lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume := integrableOn_fourierP_symbol hmin hp_m
  obtain ⟨hi1_on, hi2_on⟩ := integrableOn_optMse_pair hpos hμ hf_psd hg_psd hf_int hg_int hmin ha hc
  have hint1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hi1_on
  have hint2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hi2_on
  have hQ_quad : ∑' j : ℕ, (∑' k : ℕ, fourierQ d s f g j k *ᵥ a k) ⬝ᵥ star (a j) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        fourierSeriesVec a lam ⬝ᵥ
          ((f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam) *ᵥ
            star (fourierSeriesVec a lam)) := by
    simpa only [fourierQ_def] using tsum_matrixFourierCoeff_quad hQ_int ha
  have hsol_rw : ∀ j, gmCoeffTransform d s μ a j -
      ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m =
      ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k :=
    isSpectralOperatorSolution_iff.mp hsol
  simp_rw [hsol_rw]; rw [fourierP_quad_eq_integral hpos hμ hf_int hg_int hmin hc, hQ_quad]
  have hC_int_on : IntegrableOn (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) *
        (fourierSeriesVec c lam ⬝ᵥ
          ((combinedSpectralDensity d s f g lam)⁻¹ *ᵥ star (fourierSeriesVec c lam))))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_fourier_quad hP_int hc).congr (Eventually.of_forall fun lam ↦ by
      dsimp only [Mp]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])
  have hC_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hC_int_on
  have hA_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr
    (integrableOn_fourier_quad hQ_int ha)
  congr 1; rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_add hC_int hA_int,
    intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hf_psd, hg_psd, hp_pd, gmFreqChar_ne_zero_ae hpos hμ] with lam hf hg hpd hχ
  have hpd' : (f lam + ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) • g lam).PosDef := by
    simpa only [combinedSpectralDensity_apply] using hpd
  have hid := matrix_mse_quad_identity hf.1 hg.1 hχ (hpd'.isUnit.map Matrix.detMonoidHom)
    (fourierSeriesVec a lam) (fourierSeriesVec c lam)
  rw [← fourierSeriesVec_gmFilteredCoeff d s μ ha lam] at hid
  simpa only [combinedSpectralDensity_apply, Complex.ofReal_div, one_div] using hid

/-- **Theorem 3.1 (`thm1_e_st.n_d`)**: optimal linear forecast of $A\vec{\xi}$ from noisy past
observations $\vec{\xi}(m)+\vec{\eta}(m)$ ($m \le -1$), combining spectral orthogonality,
uniqueness of $\mathbf{c}_{\overline{\mu}}$, and the operator MSE formula (`pohybkaA`). -/
theorem thm_classicalForecast_inf {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hf_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    {a c : ℕ → Fin T → ℂ} (ha : IsAdmissibleForecastCoeff a) (hc : Summable fun k : ℕ ↦ ‖c k‖)
    (hsol : IsSpectralOperatorSolution d s μ f g a c) :
    (∀ (k : ℤ), k ≤ -1 → ∀ l : Fin T,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (((combinedSpectralDensity d s f g lam)ᵀ *ᵥ
            (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
              optSpectralChar d s μ f g a c lam) -
          star (gmBeta d s lam) • ((g lam)ᵀ *ᵥ fourierSeriesVec a lam)) l) *
          (star (gmFreqChar d s (fun i ↦ (μ i : ℤ)) lam) / star (gmBeta d s lam)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) = 0) ∧
    (∀ c' : ℕ → Fin T → ℂ, Summable (fun k ↦ ‖c' k‖) →
      IsSpectralOperatorSolution d s μ f g a c' → c' = c) ∧
    spectralMSE d s μ f g a (optSpectralChar d s μ f g a c) =
      (∑' j : ℕ, (gmCoeffTransform d s μ a j -
          ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m) ⬝ᵥ
          star (c j) +
        ∑' j : ℕ, (∑' k : ℕ, fourierQ d s f g j k *ᵥ a k) ⬝ᵥ star (a j)).re := by
  obtain ⟨hp_pd, _⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have ha1 : Summable fun k : ℕ ↦ ‖a k‖ := (isAdmissibleForecastCoeff_iff.mp ha).1
  exact ⟨fun k hk l ↦ optSpectralChar_orthogonality hpos hμ hp_pd ha1 hc hk l,
    fun c' hc' hsol' ↦ fourierP_injective hpos hμ hf_int hg_int hmin hc' hc fun j ↦
      (isSpectralOperatorSolution_iff.mp hsol' j).symm.trans
        (isSpectralOperatorSolution_iff.mp hsol j),
    spectralMSE_optSpectralChar_eq_operator_form hpos hμ hf_psd hg_psd hf_int hg_int hmin ha1 hc
      hsol⟩

end ClassicalForecastingTheorem31

end Papers.arxiv_2511_04905
