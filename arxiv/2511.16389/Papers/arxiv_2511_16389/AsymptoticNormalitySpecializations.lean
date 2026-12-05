module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.AsymptoticNormality
public import Papers.arxiv_2511_16389.SingleBandwidthCorollaries
public import Papers.arxiv_2511_16389.UniformConcentration

/-!
# Specializations of Pointwise Asymptotic Normality (Theorem 3.9 / Appendix 3.8)

This module deduces the explicit pointwise asymptotic normality theorems for the bias-reduced
functional regression estimator $\widehat{r}_B(\chi)$, conditional CDF estimator
$\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$, and double-kernel conditional density estimator
$\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ from `tendstoInDistribution_biasReducedEst`
(compiled Theorem 3.9, `TheoAsymNorm`, referred to as Theorem 3.8 in Appendix A.3) of
Melanie Birke and Tim Greger, *Bias Reduction for nonparametric Estimators applied to functional
Data Analysis* (`arXiv:2511.16389v1`), in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedRegEst`: pointwise asymptotic
  normality of $\widehat{r}_B(\chi)$ (Section 3.3, regression specialization).
* `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedCdfEst`: pointwise asymptotic
  normality of $\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$ (Section 3.3, conditional CDF
  specialization).
* `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedDensEst`: pointwise asymptotic
  normality of $\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ (Section 3.3, conditional density
  specialization).

## Source correspondence

* `biasreduct_check.2_eingereicht.tex`, Section 3.3
  (lines 473--487).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Pointwise Asymptotic Normality for Functional Regression -/

section RegressionAsymNorm

/-- Pointwise asymptotic normality of the OLS bias-reduced functional regression estimator
$\widehat{r}_B(\chi) = \sum_{i=1}^B g_i \widehat{r}_{C_i h_0(n)}(\chi)$ (Section 3.3.1,
regression specialization of Theorem 3.9):
$$\frac{\sqrt{n L_\chi(h_0(n))}}{\sqrt{\sigma_\varepsilon^2(\chi)}}
  \Bigl(\widehat{r}_B(\chi) - r(\chi) - S_{\mathrm{reg}}(\chi) h_0(n)^2\Bigr)
  \xrightarrow{\mathcal{D}} \mathcal{N}(0, \Gamma).$$ -/
theorem tendstoInDistribution_biasReducedRegEst {B : ℕ} {E Ω Ω' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {Cmax : ℝ} (hCmax_pos : 0 < Cmax) (hCmax : ∀ i, C i ≤ Cmax)
    (hY₀_L4 : MemLp Y₀ 4 P) {r σsq : E → ℝ}
    (hcv : IsCondVarVersion P X₀ Y₀ r σsq)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hr_cont : ContinuousAt r χ)
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ r χ φ)
    {φ'₀ φ''₀ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hσ_pos : 0 < σsq χ) (hσ_cont : ContinuousAt σsq χ)
    (hh₀_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / σsq χ) * h₀ n ^ 4)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hlyap_loc : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * σsq χ ^ 2)⁻¹ *
        ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Y₀ ω| ^ 4 ∂P) atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨asymNormVarFactor K τ₀ C g,
      (oracle_kernel_second_moment_tendsto (Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum))
        hX₀ hK hC g hb hτ).2⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / σsq χ) *
        (biasReducedRegEst K C g (h₀ n) n X Y χ ω -
          r χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2))
      atTop Z (fun _ ↦ P) P' := by
  have hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ _ : ℕ in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |σsq x - σsq χ| ≤ ε * σsq χ := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hσ_cont (ε * σsq χ) (mul_pos hε hσ_pos)
    refine ⟨δ / 2, half_pos hδ, .of_forall fun _ x hx ↦ ?_⟩
    simpa [Real.dist_eq] using
      (hball (by rw [dist_eq_norm]; exact hx.trans_lt (half_lt_self hδ))).le
  have hmain := tendstoInDistribution_biasReducedEst
    (Φ := fun _ ↦ id) (mΦ := r) (R := fun _ _ ↦ 0) (D := fun _ x ↦ σsq x)
    hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum hg_orth hCmax_pos hCmax
    (fun _ ↦ measurable_id) (fun _ ↦ hY₀_L4)
    (fun _ ↦ by simpa using hcv) hb hτ hr_cont hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate
    ⟨σsq χ, hσ_pos, .of_forall fun _ ↦ le_rfl⟩ hD_cont
    (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
      simp only [sub_self, abs_zero]; positivity⟩)
    hh₀_rate
    ((Asymptotics.isBigO_zero _ _).congr' (.of_forall fun _ ↦ by simp) EventuallyEq.rfl)
    hlyap_loc hZ
  have heq : (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / σsq χ) *
        ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) id n X Y χ ω) -
          r χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - 0)) =
      (fun (n : ℕ) ω ↦
        Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / σsq χ) *
          (biasReducedRegEst K C g (h₀ n) n X Y χ ω -
            r χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2)) := by
    ext n ω
    simp only [biasReducedRegEst_apply, biasReducedFunctionalEst_apply, sub_zero]
  rwa [heq] at hmain

end RegressionAsymNorm

/-! ### 2. Pointwise Asymptotic Normality for Conditional CDF -/

section CdfAsymNorm

/-- Pointwise asymptotic normality of the OLS bias-reduced conditional CDF estimator
$\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y) = \sum_{i=1}^B g_i
\widehat{F}_{Y, C_i h_0(n)}^{\mathcal{X}}(\chi, y)$ (Section 3.3.1, conditional CDF
specialization of Theorem 3.9):
$$\frac{\sqrt{n L_\chi(h_0(n))}}{\sqrt{F_Y^{\mathcal{X}}(\chi, y)(1 - F_Y^{\mathcal{X}}(\chi, y))}}
  \Bigl(\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y) - F_Y^{\mathcal{X}}(\chi, y) -
    S_{\mathrm{cdf}}(\chi, y) h_0(n)^2\Bigr)
  \xrightarrow{\mathcal{D}} \mathcal{N}(0, \Gamma).$$ -/
theorem tendstoInDistribution_biasReducedCdfEst {B : ℕ} {E Ω Ω' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {y : ℝ} {F : E → ℝ}
    (hcv : IsCondVarVersion P X₀ ((Set.Iic y).indicator 1 ∘ Y₀) F (fun x ↦ F x * (1 - F x)))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hF_cont : ContinuousAt F χ)
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ F χ φ)
    {φ'₀ φ''₀ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hF_var_pos : 0 < F χ * (1 - F χ))
    (hh₀_rate : (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / (F χ * (1 - F χ))) * h₀ n ^ 4)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hτ_pos : ∀ i : Fin B, 0 < τ₀ (C i)⁻¹)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨asymNormVarFactor K τ₀ C g,
      (oracle_kernel_second_moment_tendsto (Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum))
        hX₀ hK hC g hb hτ).2⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / (F χ * (1 - F χ))) *
        (biasReducedCdfEst K C g (h₀ n) n X Y χ y ω -
          F χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2))
      atTop Z (fun _ ↦ P) P' := by
  have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum)
  let i₀ : Fin B := ⟨0, hB⟩
  obtain ⟨i_max, _, h_max_i⟩ := Finset.exists_max_image Finset.univ C ⟨i₀, Finset.mem_univ i₀⟩
  let Cmax : ℝ := C i_max
  have hCmax : ∀ i : Fin B, C i ≤ Cmax := fun i ↦ h_max_i i (Finset.mem_univ i)
  have h1_le_Cmax : 1 ≤ Cmax := hC i_max
  have hCmax_pos : 0 < Cmax := zero_lt_one.trans_le h1_le_Cmax
  have hτ_Cmax_pos : 0 < τ₀ Cmax⁻¹ := hτ_pos i_max
  let Φ₀ : ℝ → ℝ := (Set.Iic y).indicator 1
  have hΦ₀_meas : Measurable Φ₀ := measurable_const.indicator measurableSet_Iic
  have hΦ₀_L4 : MemLp (fun ω ↦ Φ₀ (Y₀ ω)) 4 P :=
    MemLp.of_bound (hΦ₀_meas.comp hY₀).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp only [Φ₀]
      by_cases hy : Y₀ ω ∈ Set.Iic y
      · rw [Set.indicator_of_mem hy, Pi.one_apply, norm_one]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact zero_le_one)
  let D₀ : E → ℝ := fun x ↦ F x * (1 - F x)
  have hD₀_cont : ContinuousAt D₀ χ := hF_cont.mul (continuousAt_const.sub hF_cont)
  have hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ _ : ℕ in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |D₀ x - D₀ χ| ≤ ε * D₀ χ := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hD₀_cont (ε * D₀ χ) (mul_pos hε hF_var_pos)
    refine ⟨δ / 2, half_pos hδ, .of_forall fun _ x hx ↦ ?_⟩
    simpa [Real.dist_eq] using
      (hball (by rw [dist_eq_norm]; exact hx.trans_lt (half_lt_self hδ))).le
  have hlyap_loc : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D₀ χ ^ 2)⁻¹ *
        ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ₀ (Y₀ ω)| ^ 4 ∂P) atTop (𝓝 0) := by
    have hinv_mem : Cmax⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hCmax_pos.le, inv_le_one_of_one_le₀ h1_le_Cmax⟩
    have hrat_Cmax : Tendsto (fun n ↦ smallBallRatio P X₀ χ (Cmax * h₀ n) Cmax⁻¹)
        atTop (𝓝 (τ₀ Cmax⁻¹)) := hτ i_max Cmax⁻¹ hinv_mem
    have haux : Tendsto (fun n ↦
        (D₀ χ ^ 2)⁻¹ * ((smallBallRatio P X₀ χ (Cmax * h₀ n) Cmax⁻¹)⁻¹ *
          ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹)) atTop (𝓝 0) := by
      have h1 := (hrat_Cmax.inv₀ hτ_Cmax_pos.ne').mul (tendsto_inv_atTop_zero.comp hb.2.2.2)
      simpa using h1.const_mul (D₀ χ ^ 2)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haux
      (.of_forall fun _ ↦ mul_nonneg (by positivity) (setIntegral_nonneg
        (isClosed_le (continuous_sub_right χ).norm continuous_const |>.measurableSet.preimage hX₀)
        fun _ _ ↦ by positivity)) ?_
    filter_upwards [hb.eventually_smallBallProb_pos,
      (tendsto_order.mp hrat_Cmax).1 (τ₀ Cmax⁻¹ / 2) (half_lt_self hτ_Cmax_pos)]
      with n ⟨hn1, hL⟩ hrat_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hh₀ : 0 < h₀ n := hb.1 n
    have hLC_pos : 0 < smallBallProb P X₀ χ (Cmax * h₀ n) :=
      hL.trans_le (smallBallProb_mono P X₀ χ (by nlinarith))
    have hmeas_set : MeasurableSet {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n} :=
      isClosed_le (continuous_sub_right χ).norm continuous_const |>.measurableSet.preimage hX₀
    have h4_int : Integrable (fun ω ↦ |Φ₀ (Y₀ ω)| ^ 4) P :=
      Integrable.of_bound
        ((continuous_abs.measurable.comp (hΦ₀_meas.comp hY₀)).pow_const 4).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 4)]; dsimp only [Φ₀]
          by_cases hy : Y₀ ω ∈ Set.Iic y <;> simp [hy])
    have hint_le : ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ₀ (Y₀ ω)| ^ 4 ∂P ≤
        smallBallProb P X₀ χ (Cmax * h₀ n) := by
      calc ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ₀ (Y₀ ω)| ^ 4 ∂P
          ≤ ∫ _ in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, (1 : ℝ) ∂P := by
            refine setIntegral_mono_on h4_int.integrableOn
              (integrableOn_const (hs := measure_ne_top P _)) hmeas_set fun ω _ ↦ ?_
            dsimp only [Φ₀]
            by_cases hy : Y₀ ω ∈ Set.Iic y
            · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one, one_pow]
            · rw [Set.indicator_of_notMem hy, abs_zero, zero_pow (by norm_num)]; exact zero_le_one
        _ = smallBallProb P X₀ χ (Cmax * h₀ n) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, smallBallProb_apply]
    have hLC_eq : smallBallProb P X₀ χ (Cmax * h₀ n) =
        smallBallProb P X₀ χ (h₀ n) * (smallBallRatio P X₀ χ (Cmax * h₀ n) Cmax⁻¹)⁻¹ := by
      rw [smallBallRatio_apply, mul_assoc, mul_comm (h₀ n), ← mul_assoc,
        mul_inv_cancel₀ hCmax_pos.ne', one_mul, inv_div,
        mul_div_cancel₀ _ hL.ne']
    calc ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D₀ χ ^ 2)⁻¹ *
          ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ₀ (Y₀ ω)| ^ 4 ∂P
        ≤ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D₀ χ ^ 2)⁻¹ *
            smallBallProb P X₀ χ (Cmax * h₀ n) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (D₀ χ ^ 2)⁻¹ * ((smallBallRatio P X₀ χ (Cmax * h₀ n) Cmax⁻¹)⁻¹ *
            ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) := by
          rw [hLC_eq]
          have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hD_ne : D₀ χ ≠ 0 := hF_var_pos.ne'
          have hr_ne : smallBallRatio P X₀ χ (Cmax * h₀ n) Cmax⁻¹ ≠ 0 :=
            (lt_trans (half_pos hτ_Cmax_pos) hrat_pos).ne'
          field_simp
  have hmain := tendstoInDistribution_biasReducedEst
    (Φ := fun _ ↦ Φ₀) (mΦ := F) (R := fun _ _ ↦ 0) (D := fun _ ↦ D₀)
    hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum hg_orth hCmax_pos hCmax
    (fun _ ↦ hΦ₀_meas) (fun _ ↦ hΦ₀_L4)
    (fun _ ↦ by simpa [Φ₀, D₀, Function.comp_def] using hcv) hb hτ hF_cont hrad hδ₁ hφ_diff
    hφ_deriv hφ_deriv2 hτ_rate ⟨D₀ χ, hF_var_pos, .of_forall fun _ ↦ le_rfl⟩ hD_cont
    (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
      simp only [sub_self, abs_zero]; positivity⟩)
    hh₀_rate
    ((Asymptotics.isBigO_zero _ _).congr' (.of_forall fun _ ↦ by simp) EventuallyEq.rfl)
    hlyap_loc hZ
  have heq : (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D₀ χ) *
        ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) Φ₀ n X Y χ ω) -
          F χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - 0)) =
      (fun (n : ℕ) ω ↦
        Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / (F χ * (1 - F χ))) *
          (biasReducedCdfEst K C g (h₀ n) n X Y χ y ω -
            F χ - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2)) := by
    ext n ω
    simp only [biasReducedCdfEst_apply, biasReducedFunctionalEst_apply, Φ₀, D₀, sub_zero]
  rwa [heq] at hmain

end CdfAsymNorm

/-! ### 3. Pointwise Asymptotic Normality for Conditional Density -/

section DensAsymNorm

/-- Pointwise asymptotic normality of the OLS bias-reduced double-kernel conditional density
estimator $\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y) = \sum_{i=1}^B g_i
\widehat{f}_{Y, C_i h_0(n), b_n}^{\mathcal{X}}(\chi, y)$ (Section 3.3.1, conditional density
specialization of Theorem 3.9):
$$\frac{\sqrt{n L_\chi(h_0(n))}}{\sqrt{D_{\mathrm{dens}, n}(\chi)}}
  \Bigl(\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y) - f_Y^{\mathcal{X}}(\chi, y) -
    S_{\mathrm{dens}}(\chi, y) h_0(n)^2 - R_n(\chi, y)\Bigr)
  \xrightarrow{\mathcal{D}} \mathcal{N}(0, \Gamma).$$ -/
theorem tendstoInDistribution_biasReducedDensEst {B : ℕ} {E Ω Ω' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {Cmax : ℝ} (hCmax_pos : 0 < Cmax) (hCmax : ∀ i, C i ≤ Cmax)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.ball y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y))
    (hf_cont : ContinuousAt (fun x ↦ f x y) χ)
    {h₀ b : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hb₀ : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0))
    {D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀
      (fun ω ↦ (b n)⁻¹ * K₀ ((y - Y₀ ω) / b n))
      (fun x ↦ ∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f x u) (D n))
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ (fun x ↦ f x y) χ φ)
    {φ'₀ φ''₀ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ₀ → |D n x - D n χ| ≤ ε * D n χ)
    (hh₀_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * h₀ n ^ 4)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hb_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * b n ^ 4)
      =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hb_le_h₀ : (fun n ↦ b n ^ 2) =O[atTop] (fun n ↦ h₀ n ^ 2))
    (hlyap_loc : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D n χ ^ 2)⁻¹ *
        ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n},
          |(b n)⁻¹ * K₀ ((y - Y₀ ω) / b n)| ^ 4 ∂P) atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨asymNormVarFactor K τ₀ C g,
      (oracle_kernel_second_moment_tendsto (Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum))
        hX₀ hK hC g hb hτ).2⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        (biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω -
          f χ y - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 -
          ((∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f χ u) - f χ y)))
      atTop Z (fun _ ↦ P) P' := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hf_smooth' : ∀ x ∈ Metric.closedBall χ (δ / 2),
      ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * (δ / 2))) := fun x hx ↦
    (hf_smooth x (Metric.closedBall_subset_closedBall (half_le_self hδ.le) hx)).mono
      (Metric.ball_subset_ball (by linarith))
  have hf_d2_bdd' : ∀ x ∈ Metric.closedBall χ (δ / 2),
      ∀ u ∈ Metric.closedBall y (δ / 2), |iteratedDeriv 2 (f x) u| ≤ M := fun x hx u hu ↦
    hf_d2_bdd x (Metric.closedBall_subset_closedBall (half_le_self hδ.le) hx) u
      (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (half_lt_self hδ)))
  obtain ⟨R, rem₂, hΦ_meas, _, _, hRχ, hrem₂_o, hR_loc', hR_def⟩ :=
    condDensity_secondOrder_setup (P := P) (X₀ := X₀) hY₀ hK₀ hf_meas hcd hδ2 hM
      hf_smooth' hf_d2_bdd' hf_d2_cont hb₀ hb_lim
  obtain ⟨MK₀, _, hK₀_le⟩ := hK₀.exists_le
  have hK₀_bdd : ∀ t : ℝ, |K₀ t| ≤ MK₀ := fun t ↦ by
    rw [abs_of_nonneg (hK₀.2.1 t)]; exact hK₀_le t
  let Φ : ℕ → ℝ → ℝ := fun n u ↦ (b n)⁻¹ * K₀ ((y - u) / b n)
  have hΦ_L4 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 4 P := fun n ↦
    MemLp.of_bound ((hΦ_meas (b n) (hb₀ n)).comp hY₀).aestronglyMeasurable ((b n)⁻¹ * MK₀)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [Φ]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hb₀ n))]
        exact mul_le_mul_of_nonneg_left (hK₀_bdd _) (inv_nonneg.mpr (hb₀ n).le))
  have hcv' : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω))
      (fun x ↦ f x y + R (b n) x) (D n) := by
    intro n
    have hm_eq : (fun x ↦ f x y + R (b n) x) =
        fun x ↦ ∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f x u := by
      ext x; rw [hR_def (b n) x]; ring
    rw [hm_eq]; exact hcv n
  have hR_local : ∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ₀ → |R (b n) x - R (b n) χ| ≤ ε * h₀ n ^ 2 := by
    intro ε hε
    obtain ⟨Cb, hCb_bound⟩ := hb_le_h₀.bound
    let Cb' : ℝ := max Cb 0 + 1
    have hCb'_pos : 0 < Cb' := by dsimp [Cb']; linarith [le_max_right Cb 0]
    obtain ⟨δ₀, hδ₀, hloc_b⟩ := hR_loc' (ε / Cb') (div_pos hε hCb'_pos)
    refine ⟨δ₀, hδ₀, ?_⟩
    filter_upwards [hloc_b, hCb_bound] with n hn_loc hn_cb x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)] at hn_cb
    have hcb' : b n ^ 2 ≤ Cb' * h₀ n ^ 2 := by
      have h1 : Cb ≤ Cb' := by dsimp [Cb']; linarith [le_max_left Cb 0]
      nlinarith [sq_nonneg (h₀ n)]
    calc |R (b n) x - R (b n) χ| ≤ (ε / Cb') * b n ^ 2 := hn_loc x hx
      _ ≤ (ε / Cb') * (Cb' * h₀ n ^ 2) :=
          mul_le_mul_of_nonneg_left hcb' (div_nonneg hε.le hCb'_pos.le)
      _ = ε * h₀ n ^ 2 := by field_simp
  have hR_O_b2 : (fun n ↦ R (b n) χ) =O[atTop] (fun n ↦ b n ^ 2) := by
    let c₂ : ℝ := (1 / 2) * iteratedDeriv 2 (f χ) y * ∫ v, v ^ 2 * K₀ v
    have hc₂_O : (fun n ↦ c₂ * b n ^ 2) =O[atTop] (fun n ↦ b n ^ 2) :=
      (Asymptotics.isBigO_refl (fun n ↦ b n ^ 2) atTop).const_mul_left c₂
    have hsum_O := hrem₂_o.isBigO.add hc₂_O
    refine hsum_O.congr' (.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.add_apply, c₂]; rw [hRχ (b n)]; ring
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  have hR_rate : (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * R (b n) χ ^ 2)
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    obtain ⟨CR, hCR⟩ := hR_O_b2.bound
    obtain ⟨CB, hCB⟩ := hb_rate.bound
    refine Asymptotics.IsBigO.of_bound (CR ^ 2 * |CB|) ?_
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hCR, hCB] with n ⟨_, hL⟩ hDn_pos hr hb4
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    have hα_nn : 0 ≤ (n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (b n))] at hr
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul, abs_of_nonneg hα_nn,
      abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul, abs_of_nonneg hα_nn,
      abs_of_nonneg (pow_nonneg (hb₀ n).le 4)] at hb4
    have hCR_nn : 0 ≤ CR :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hr) (sq_pos_of_pos (hb₀ n))
    have hR4 : R (b n) χ ^ 2 ≤ CR ^ 2 * b n ^ 4 := by
      have h1 : |R (b n) χ| ^ 2 ≤ (CR * b n ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at h1
      linarith [show (CR * b n ^ 2) ^ 2 = CR ^ 2 * b n ^ 4 by ring]
    calc ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * R (b n) χ ^ 2
        ≤ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * (CR ^ 2 * b n ^ 4) :=
          mul_le_mul_of_nonneg_left hR4 hα_nn
      _ = CR ^ 2 * (((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * b n ^ 4) := by ring
      _ ≤ CR ^ 2 * |CB| := mul_le_mul_of_nonneg_left (hb4.trans (le_abs_self CB)) (sq_nonneg CR)
  have hmain := tendstoInDistribution_biasReducedEst
    (Φ := Φ) (mΦ := fun x ↦ f x y) (R := fun n ↦ R (b n)) (D := D)
    hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum hg_orth hCmax_pos hCmax
    (fun n ↦ hΦ_meas (b n) (hb₀ n)) hΦ_L4
    hcv' hb hτ hf_cont hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate
    ⟨cD, hcD_pos, hD_ev⟩ hD_cont hR_local hh₀_rate hR_rate hlyap_loc hZ
  have heq : (fun (n : ℕ) ω ↦
      Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ((∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) -
          f χ y - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 - R (b n) χ)) =
      (fun (n : ℕ) ω ↦
        Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
          (biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω -
            f χ y - asymNormBiasCoeff K τ₀ C g φ''₀ * h₀ n ^ 2 -
            ((∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f χ u) - f χ y))) := by
    ext n ω
    simp only [biasReducedDensEst_apply, biasReducedFunctionalEst_apply, Φ, hR_def (b n) χ]
  rwa [heq] at hmain

end DensAsymNorm

end Papers.arxiv_2511_16389
