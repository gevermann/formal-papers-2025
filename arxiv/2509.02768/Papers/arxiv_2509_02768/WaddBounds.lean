module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02768.ArlBounds
public import Papers.arxiv_2509_02768.PrivacyGuarantees
public import Papers.arxiv_2509_02768.WaddReduction
public import Papers.arxiv_2509_02768.WaddSubgaussian

/-!
# WADD Upper Bounds and First-Order Asymptotic Optimality (`arXiv:2509.02768`)

Nonasymptotic worst-case average detection delay (WADD) upper bounds and calibrated first-order
asymptotic optimality for DP-CUSUM (bounded LLR), warm-start relaxed DP-CUSUM (`n > n₀`), and
unbounded-LLR $\delta$-DP-CUSUM in Liyan Xie and Ruizhi Zhang, *Sequential Change Detection with
Differential Privacy* (`TIT_final.tex`, `arXiv:2509.02768`).

## Main declarations

- **Bounded-LLR DP-CUSUM WADD**:
  `Papers.arxiv_2509_02768.dpCusum_postChangeArl_le`,
  `Papers.arxiv_2509_02768.dpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.dpCusum_wadd_le_of_pdf`.
- **Calibrated DP-CUSUM WADD and asymptotic optimality**:
  `Papers.arxiv_2509_02768.dpCusum_wadd_calibrated_le`,
  `Papers.arxiv_2509_02768.limsup_dpCusum_wadd_calibrated_div_le`,
  `Papers.arxiv_2509_02768.limsup_dpCusum_wadd_calibrated_div_le_of_weak_privacy`.
- **Warm-start relaxed DP-CUSUM WADD and asymptotics ($n > n_0$)**:
  `Papers.arxiv_2509_02768.relaxedDpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.limsup_relaxedDpCusum_wadd_calibrated_div_le`.
- **Unbounded-LLR $\delta$-DP-CUSUM WADD**:
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_le_of_pdf`.
- **Calibrated $\delta$-DP-CUSUM WADD and asymptotic optimality**:
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_calibrated_le`,
  `Papers.arxiv_2509_02768.limsup_deltaDpCusum_wadd_calibrated_div_le`,
  `Papers.arxiv_2509_02768.limsup_deltaDpCusum_wadd_calibrated_div_le_of_weak_privacy`.

## Source correspondence

From `TIT_final.tex`:

- `\label{thm:edd}` and `\label{eq:wadd}`:
  `Papers.arxiv_2509_02768.dpCusum_postChangeArl_le`,
  `Papers.arxiv_2509_02768.dpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.dpCusum_wadd_le_of_pdf`.
- `\label{eq:bd}`:
  `Papers.arxiv_2509_02768.dpCusum_wadd_calibrated_le`,
  `Papers.arxiv_2509_02768.limsup_dpCusum_wadd_calibrated_div_le`,
  `Papers.arxiv_2509_02768.limsup_dpCusum_wadd_calibrated_div_le_of_weak_privacy`.
- Remark 1 (warm-start relaxed DP for $n > n_0$, L351–352):
  `Papers.arxiv_2509_02768.relaxedDpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.limsup_relaxedDpCusum_wadd_calibrated_div_le`.
- `\label{thm:edd2}` and `\label{eq:wadd2}`:
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_le`,
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_le_of_pdf`.
- `\label{eq:wadd-asym2}`:
  `Papers.arxiv_2509_02768.deltaDpCusum_wadd_calibrated_le`,
  `Papers.arxiv_2509_02768.limsup_deltaDpCusum_wadd_calibrated_div_le`,
  `Papers.arxiv_2509_02768.limsup_deltaDpCusum_wadd_calibrated_div_le_of_weak_privacy`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_02768

section AsymptoticHelpers

private lemma privacyFactor_eq_one_of_two_mul_le {ε param : ℝ} (hparam : 0 ≤ param)
    (hopt : 2 * param ≤ ε) :
    privacyFactor ε param = 1 := by
  rcases hparam.eq_or_lt with rfl | hpos
  · exact privacyFactor_of_nonpos ε le_rfl
  · rw [privacyFactor_of_pos ε hpos]
    exact min_eq_right ((one_le_div (mul_pos two_pos hpos)).mpr hopt)

private lemma limsup_calibrated_wadd_div_le {E : Type*} [MeasurableSpace E]
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε param : ℝ} (hε : 0 < ε) (hparam : 0 ≤ param) (m₀ : ℕ) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * param / ε))
          (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀
            (calibratedThreshold (privacyFactor ε param) γ) (x, ωₙ))).toReal /
          (Real.log γ / (privacyFactor ε param * ∫ y, ℓ y ∂μ₁)))
      atTop ≤ 1 := by
  let I₀ := ∫ y, ℓ y ∂μ₁
  let h := privacyFactor ε param
  let b : ℝ → ℝ := calibratedThreshold h
  let α : ℝ := 4 * param / ((I₀ * Real.sqrt I₀) * ε)
  have hh : 0 < h := privacyFactor_pos hε param
  have hh1 : h ≤ 1 := privacyFactor_le_one ε param
  have hα_nn : 0 ≤ α := by positivity
  obtain ⟨C, hC_nn, hC⟩ :=
    relaxedDpCusum_postChangeArl_le_of_subgaussian hℓ hsubG₁ hI₀ hε hparam
  let ratio : ℝ → ℝ := fun γ ↦
    (wadd μ₀ μ₁ (dpNoiseLaw (2 * param / ε))
      (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ (b γ) (x, ωₙ))).toReal /
      (Real.log γ / (h * I₀))
  let rhs : ℝ → ℝ := fun γ ↦
    (b γ / (Real.log γ / h)) +
      (α * h * I₀) * Real.sqrt ((b γ / (Real.log γ / h)) / (h * Real.log γ)) +
      (C * h * I₀) / Real.log γ
  have hb_lim : Tendsto (fun γ ↦ b γ / (Real.log γ / h)) atTop (𝓝 1) :=
    tendsto_calibratedThreshold_div_log_div hh hh1
  have h_denom_atTop : Tendsto (fun γ : ℝ ↦ h * Real.log γ) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hh
  have h_inside_lim : Tendsto (fun γ : ℝ ↦ (b γ / (Real.log γ / h)) / (h * Real.log γ))
      atTop (𝓝 0) :=
    hb_lim.div_atTop h_denom_atTop
  have h_sqrt_lim : Tendsto (fun γ : ℝ ↦
      Real.sqrt ((b γ / (Real.log γ / h)) / (h * Real.log γ))) atTop (𝓝 0) := by
    have h0 : Tendsto (Real.sqrt ∘ fun γ : ℝ ↦
        (b γ / (Real.log γ / h)) / (h * Real.log γ)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h_inside_lim
    simpa only [Function.comp_def, Real.sqrt_zero] using h0
  have h_rhs_lim : Tendsto rhs atTop (𝓝 1) := by
    have h1 : Tendsto (fun γ : ℝ ↦ (α * h * I₀) *
        Real.sqrt ((b γ / (Real.log γ / h)) / (h * Real.log γ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h_sqrt_lim
    have h2 : Tendsto (fun γ : ℝ ↦ (C * h * I₀) / Real.log γ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa only [add_zero] using (hb_lim.add h1).add h2
  have hev_le : ratio ≤ᶠ[atTop] rhs := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    have hb2 : 2 < b γ := calibratedThreshold_gt_two hh hh1 hγ
    have hb0 : 0 < b γ := by linarith
    have hlog0 : 0 < Real.log γ := Real.log_pos hγ
    have hwadd_le : wadd μ₀ μ₁ (dpNoiseLaw (2 * param / ε))
        (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ (b γ) (x, ωₙ)) ≤
        ENNReal.ofReal (b γ / I₀ + α * Real.sqrt (b γ) + C) :=
      (wadd_relaxedDpCusumStop_le μ₀ μ₁ hℓ m₀ (b γ) (2 * param / ε)).trans
        (iSup_le fun k ↦ hC k hb0)
    have htoReal : (wadd μ₀ μ₁ (dpNoiseLaw (2 * param / ε))
        (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ (b γ) (x, ωₙ))).toReal ≤
        b γ / I₀ + α * Real.sqrt (b γ) + C := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwadd_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    have hsqrt_id : Real.sqrt ((b γ / (Real.log γ / h)) / (h * Real.log γ)) =
        Real.sqrt (b γ) / Real.log γ := by
      have hdiv_eq : (b γ / (Real.log γ / h)) / (h * Real.log γ) = b γ / Real.log γ ^ 2 := by
        have hh_ne : h ≠ 0 := hh.ne'
        have hlog_ne : Real.log γ ≠ 0 := hlog0.ne'
        field_simp
      rw [hdiv_eq, Real.sqrt_div hb0.le, Real.sqrt_sq hlog0.le]
    dsimp [ratio, rhs]
    rw [hsqrt_id]
    refine (div_le_div_of_nonneg_right htoReal (by positivity)).trans_eq ?_
    have hh_ne : h ≠ 0 := hh.ne'
    have hI₀_ne : I₀ ≠ 0 := hI₀.ne'
    have hlog_ne : Real.log γ ≠ 0 := hlog0.ne'
    field_simp
  have h_bdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop ratio :=
    ⟨0, (eventually_gt_atTop (1 : ℝ)).mono fun γ hγ ↦
      div_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Real.log_nonneg hγ.le) (mul_nonneg hh.le hI₀.le))⟩
  exact (Filter.limsup_le_limsup hev_le h_bdd_below.isCoboundedUnder_le
    h_rhs_lim.isBoundedUnder_le).trans_eq h_rhs_lim.limsup_eq

end AsymptoticHelpers

/-! ### Bounded-LLR DP-CUSUM WADD upper bound and asymptotics
-/

section BoundedLlrWadd

/-- Post-change ARL upper bound in Theorem 3: for bounded
LLR sensitivity $\Delta = \mathrm{llrSensitivity}\,\ell < \infty$, positive post-change KL drift
$I_0 = \mathbf{E}_0[\ell(X)] > 0$, and $\epsilon > 0$, there exists $C \ge 0$ independent of $b$
such that for all $b > 0$,
$\mathbf{E}_0[\tilde{T}(b)] \le \frac{b}{I_0} + \frac{4\Delta}{I_0^{3/2}\epsilon}\sqrt{b} + C$. -/
theorem dpCusum_postChangeArl_le {E : Type*} [MeasurableSpace E]
    (μ₁ : Measure E) [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
      arl μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
        ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
          (4 * llrSensitivity ℓ /
            (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) * Real.sqrt b + C) := by
  obtain ⟨C, hC_nn, hC⟩ := relaxedDpCusum_postChangeArl_le_of_subgaussian hℓ
    (hasSubgaussianMGF_llr_of_bddAbove hℓ hbdd) hI₀ hε (llrSensitivity_nonneg ℓ)
  refine ⟨C, hC_nn, fun {b} hb ↦ ?_⟩
  simpa only [dpCusumStop_def] using hC 0 hb

/-- Theorem 3: for bounded LLR sensitivity
$\Delta = \mathrm{llrSensitivity}\,\ell < \infty$, positive post-change KL drift
$I_0 = \mathbf{E}_0[\ell(X)] > 0$, and $\epsilon > 0$, there exists $C \ge 0$ independent of $b$
such that for all $b > 0$,
$\mathrm{WADD}(\tilde{T}(b)) \le \frac{b}{I_0} + \frac{4\Delta}{I_0^{3/2}\epsilon}\sqrt{b} + C$. -/
theorem dpCusum_wadd_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
      wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
        ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
          (4 * llrSensitivity ℓ /
            (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) * Real.sqrt b + C) := by
  obtain ⟨C, hC_nn, hC⟩ := dpCusum_postChangeArl_le μ₁ hℓ hbdd hI₀ hε
  refine ⟨C, hC_nn, fun {b} hb ↦ ?_⟩
  rw [wadd_dpCusumStop_eq μ₀ μ₁ hℓ b (2 * llrSensitivity ℓ / ε)]
  exact hC hb

/-- PDF specialization of Theorem 3. -/
theorem dpCusum_wadd_le_of_pdf {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    (hne : (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≠
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (hℓ_int : Integrable ℓ (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
      wadd (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
        ENNReal.ofReal (b /
          (∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) +
          (4 * llrSensitivity ℓ /
            (((∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) *
              Real.sqrt (∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))) * ε)) *
            Real.sqrt b + C) := by
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₁_int
  exact dpCusum_wadd_le (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) (measurable_llr_of_pdf hf₀ hf₁ hℓ) hbdd
    (integral_llr_pos_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn
      (fun x ↦ (hsupp x).mp) hf₀_int hf₁_int hℓ hne hℓ_int) hε

/-- Calibrated DP-CUSUM ARL and WADD bounds: choosing
$b_\gamma = \mathrm{calibratedThreshold}\,(h(\epsilon, \Delta))\,\gamma$ for $\gamma > 1$ ensures
both $\mathbf{E}_\infty[\tilde{T}(b_\gamma)] \ge \gamma$ and the nonasymptotic WADD upper bound. -/
theorem dpCusum_wadd_calibrated_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ}, 1 < γ →
      ENNReal.ofReal γ ≤
        arl μ₀ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) (x, ωₙ)) ∧
      wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ
          (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) (x, ωₙ)) ≤
        ENNReal.ofReal (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ /
            (∫ y, ℓ y ∂μ₁) +
          (4 * llrSensitivity ℓ /
            (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) *
            Real.sqrt (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) + C) := by
  obtain ⟨C, hC_nn, hC⟩ := dpCusum_wadd_le μ₀ μ₁ hℓ hbdd hI₀ hε
  refine ⟨C, hC_nn, fun {γ} hγ ↦ ?_⟩
  have hb0 : 0 < calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ := by
    linarith [calibratedThreshold_gt_two (privacyFactor_pos hε (llrSensitivity ℓ))
      (privacyFactor_le_one ε (llrSensitivity ℓ)) hγ]
  exact ⟨dpCusum_arl_calibrated_ge hℓ h_int h_le hε hγ, hC hb0⟩

/-- Asymptotic WADD scaling: as $\gamma \to \infty$,
$\limsup_{\gamma \to \infty} \mathrm{WADD}(\tilde{T}(b_\gamma)) /
(\log \gamma / (h(\epsilon, \Delta) I_0)) \le 1$. -/
theorem limsup_dpCusum_wadd_calibrated_div_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) (x, ωₙ))).toReal /
          (Real.log γ / (privacyFactor ε (llrSensitivity ℓ) * ∫ y, ℓ y ∂μ₁)))
      atTop ≤ 1 := by
  simpa only [dpCusumStop_def] using
    limsup_calibrated_wadd_div_le hℓ (hasSubgaussianMGF_llr_of_bddAbove hℓ hbdd)
      hI₀ hε (llrSensitivity_nonneg ℓ) 0

/-- First-order asymptotic optimality of DP-CUSUM under weak privacy ($\epsilon \ge 2\Delta$):
when $2\,\mathrm{llrSensitivity}\,\ell \le \epsilon$, $h(\epsilon, \Delta) = 1$ and
$\limsup_{\gamma \to \infty} \mathrm{WADD}(\tilde{T}(b_\gamma)) / (\log \gamma / I_0) \le 1$,
matching the classical CUSUM asymptotic detection delay. -/
theorem limsup_dpCusum_wadd_calibrated_div_le_of_weak_privacy {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε)
    (hopt : 2 * llrSensitivity ℓ ≤ ε) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) (x, ωₙ))).toReal /
          (Real.log γ / ∫ y, ℓ y ∂μ₁))
      atTop ≤ 1 := by
  have hpf : privacyFactor ε (llrSensitivity ℓ) = 1 :=
    privacyFactor_eq_one_of_two_mul_le (llrSensitivity_nonneg ℓ) hopt
  simpa only [hpf, one_mul] using limsup_dpCusum_wadd_calibrated_div_le μ₀ μ₁ hℓ hbdd hI₀ hε

end BoundedLlrWadd

/-! ### Warm-start relaxed DP-CUSUM WADD and asymptotics ($n > n_0$, Remark 1) -/

section WarmStartWadd

/-- Remark 1 (warm-start relaxed DP for $n > n_0$, L351–352): for any fixed warm-start horizon
$n_0 \in \mathbb{N}$ and bounded LLR sensitivity $\Delta$, there exists $C \ge 0$ independent of
$b$ (and $n_0$) such that for all $b > 0$,
$\mathrm{WADD}(\tilde{T}_{n_0}(b)) \le \frac{b}{I_0} +
\frac{4\Delta}{I_0^{3/2}\epsilon}\sqrt{b} + C$. -/
theorem relaxedDpCusum_wadd_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
      wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
        (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) ≤
        ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
          (4 * llrSensitivity ℓ /
            (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) * Real.sqrt b + C) := by
  obtain ⟨C, hC_nn, hC⟩ := relaxedDpCusum_postChangeArl_le_of_subgaussian hℓ
    (hasSubgaussianMGF_llr_of_bddAbove hℓ hbdd) hI₀ hε (llrSensitivity_nonneg ℓ)
  refine ⟨C, hC_nn, fun {b} hb ↦ ?_⟩
  exact (wadd_relaxedDpCusumStop_le μ₀ μ₁ hℓ n₀ b (2 * llrSensitivity ℓ / ε)).trans
    (iSup_le fun k ↦ hC k hb)

/-- Remark 1 asymptotic invariance: for any fixed warm-start horizon $n_0 \in \mathbb{N}$
independent of $\gamma$, $\limsup_{\gamma \to \infty} \mathrm{WADD}(\tilde{T}_{n_0}(b_\gamma)) /
(\log \gamma / (h(\epsilon, \Delta) I_0)) \le 1$. -/
theorem limsup_relaxedDpCusum_wadd_calibrated_div_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
          (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀
            (calibratedThreshold (privacyFactor ε (llrSensitivity ℓ)) γ) (x, ωₙ))).toReal /
          (Real.log γ / (privacyFactor ε (llrSensitivity ℓ) * ∫ y, ℓ y ∂μ₁)))
      atTop ≤ 1 :=
  limsup_calibrated_wadd_div_le hℓ (hasSubgaussianMGF_llr_of_bddAbove hℓ hbdd)
    hI₀ hε (llrSensitivity_nonneg ℓ) n₀

end WarmStartWadd

/-! ### Unbounded-LLR $\delta$-DP-CUSUM WADD -/

section UnboundedLlrWadd

/-- Corollary 2: when $\ell(X)$ is $\sigma^2$-sub-Gaussian
under both $\mu_0$ and $\mu_1$ with positive post-change KL drift $I_0 = \mathbf{E}_0[\ell(X)] > 0$,
for any $\epsilon > 0$, $\delta \in (0, 1)$, and $A_\delta = \mathrm{tailQuantileLevel}\,\mu_0\,
\mu_1\,\ell\,\delta$, both tail probabilities are at most $\delta/2$ and there exists $C \ge 0$
independent of $b$ such that for all $b > 0$,
$\mathrm{WADD}(\tilde{T}(b)) \le \frac{b}{I_0} +
\frac{4 A_\delta}{I_0^{3/2}\epsilon}\sqrt{b} + C$. -/
theorem deltaDpCusum_wadd_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : ∀ μ ∈ ({μ₀, μ₁} : Set (Measure E)),
      HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ) c μ)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1) :
    μ₀ {x | tailQuantileLevel μ₀ μ₁ ℓ δ < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
      μ₁ {x | tailQuantileLevel μ₀ μ₁ ℓ δ < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
        wadd μ₀ μ₁ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
          ENNReal.ofReal (b / (∫ y, ℓ y ∂μ₁) +
            (4 * tailQuantileLevel μ₀ μ₁ ℓ δ /
              (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) * Real.sqrt b + C) := by
  let A := tailQuantileLevel μ₀ μ₁ ℓ δ
  have hsubG₁ := hsubG μ₁ (by simp)
  obtain ⟨C, hC_nn, hC⟩ := relaxedDpCusum_postChangeArl_le_of_subgaussian hℓ hsubG₁ hI₀ hε
    (tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ)
  refine ⟨(measure_two_mul_abs_gt_tailQuantileLevel_le μ₀ μ₁ hℓ hδ.1).1,
    (measure_two_mul_abs_gt_tailQuantileLevel_le μ₀ μ₁ hℓ hδ.1).2, C, hC_nn, fun {b} hb ↦ ?_⟩
  rw [wadd_dpCusumStop_eq μ₀ μ₁ hℓ b (2 * A / ε)]
  simpa only [dpCusumStop_def] using hC 0 hb

/-- PDF specialization of Corollary 2. -/
theorem deltaDpCusum_wadd_le_of_pdf {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    (hne : (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≠
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    {c : ℝ≥0}
    (hsubG : ∀ μ ∈ ({ν.withDensity fun z ↦ ENNReal.ofReal (f₀ z),
        ν.withDensity fun z ↦ ENNReal.ofReal (f₁ z)} : Set (Measure E)),
      HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ) c μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1) :
    (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        {x | tailQuantileLevel (ν.withDensity fun z ↦ ENNReal.ofReal (f₀ z))
          (ν.withDensity fun z ↦ ENNReal.ofReal (f₁ z)) ℓ δ < 2 * |ℓ x|} ≤
        ENNReal.ofReal (δ / 2) ∧
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        {x | tailQuantileLevel (ν.withDensity fun z ↦ ENNReal.ofReal (f₀ z))
          (ν.withDensity fun z ↦ ENNReal.ofReal (f₁ z)) ℓ δ < 2 * |ℓ x|} ≤
        ENNReal.ofReal (δ / 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b →
        wadd (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
          (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
          (dpNoiseLaw (2 * tailQuantileLevel
            (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
            (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
          ENNReal.ofReal (b /
            (∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) +
            (4 * tailQuantileLevel
                (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
                (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ℓ δ /
              (((∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) *
                Real.sqrt (∫ y, ℓ y ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))) * ε)) *
              Real.sqrt b + C) := by
  let μ₀ := ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  let μ₁ := ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₁_int
  exact deltaDpCusum_wadd_le μ₀ μ₁ (measurable_llr_of_pdf hf₀ hf₁ hℓ) hsubG
    (integral_llr_pos_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn
      (fun x ↦ (hsupp x).mp) hf₀_int hf₁_int hℓ hne
      (integrable_llr_of_hasSubgaussianMGF (hsubG μ₁ (Or.inr rfl)))) hε hδ

/-- Calibrated $\delta$-DP-CUSUM ARL and WADD bounds: choosing
$b_\gamma = \mathrm{calibratedThreshold}\,(h(\epsilon, A_\delta))\,\gamma$ for $\gamma > 1$ ensures
both $\mathbf{E}_\infty[\tilde{T}(b_\gamma)] \ge \gamma$ and the nonasymptotic WADD upper bound. -/
theorem deltaDpCusum_wadd_calibrated_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {c : ℝ≥0}
    (hsubG : ∀ μ ∈ ({μ₀, μ₁} : Set (Measure E)),
      HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ) c μ)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ}, 1 < γ →
      ENNReal.ofReal γ ≤
        arl μ₀ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ) (x, ωₙ)) ∧
      wadd μ₀ μ₁ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
        (fun x ωₙ ↦ dpCusumStop ℓ
          (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ) (x, ωₙ)) ≤
        ENNReal.ofReal (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ /
            (∫ y, ℓ y ∂μ₁) +
          (4 * tailQuantileLevel μ₀ μ₁ ℓ δ /
            (((∫ y, ℓ y ∂μ₁) * Real.sqrt (∫ y, ℓ y ∂μ₁)) * ε)) *
            Real.sqrt (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ) +
          C) := by
  let A := tailQuantileLevel μ₀ μ₁ ℓ δ
  obtain ⟨_, _, C, hC_nn, hC⟩ := deltaDpCusum_wadd_le μ₀ μ₁ hℓ hsubG hI₀ hε hδ
  refine ⟨C, hC_nn, fun {γ} hγ ↦ ?_⟩
  have hb0 : 0 < calibratedThreshold (privacyFactor ε A) γ := by
    linarith [calibratedThreshold_gt_two (privacyFactor_pos hε A)
      (privacyFactor_le_one ε A) hγ]
  exact ⟨deltaDpCusum_arl_calibrated_ge μ₁ hℓ h_int h_le hε hγ, hC hb0⟩

/-- Asymptotic WADD scaling of $\delta$-DP-CUSUM: as $\gamma \to \infty$,
$\limsup_{\gamma \to \infty} \mathrm{WADD}(\tilde{T}(b_\gamma)) /
(\log \gamma / (h(\epsilon, A_\delta) I_0)) \le 1$. -/
theorem limsup_deltaDpCusum_wadd_calibrated_div_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ)
            (x, ωₙ))).toReal /
          (Real.log γ / (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ) * ∫ y, ℓ y ∂μ₁)))
      atTop ≤ 1 := by
  simpa only [dpCusumStop_def] using
    limsup_calibrated_wadd_div_le hℓ hsubG₁ hI₀ hε (tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ) 0

/-- First-order asymptotic optimality of $\delta$-DP-CUSUM under weak privacy
($\epsilon \ge 2 A_\delta$): when $2\,\mathrm{tailQuantileLevel}\,\mu_0\,\mu_1\,\ell\,\delta \le
\epsilon$, $h(\epsilon, A_\delta) = 1$ and
$\limsup_{\gamma \to \infty} \mathrm{WADD}(\tilde{T}(b_\gamma)) / (\log \gamma / I_0) \le 1$,
matching the classical CUSUM asymptotic detection delay. -/
theorem limsup_deltaDpCusum_wadd_calibrated_div_le_of_weak_privacy {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG₁ : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {ε δ : ℝ} (hε : 0 < ε)
    (hopt : 2 * tailQuantileLevel μ₀ μ₁ ℓ δ ≤ ε) :
    Filter.limsup (fun γ : ℝ ↦
        (wadd μ₀ μ₁ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
          (fun x ωₙ ↦ dpCusumStop ℓ
            (calibratedThreshold (privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ)) γ)
            (x, ωₙ))).toReal /
          (Real.log γ / ∫ y, ℓ y ∂μ₁))
      atTop ≤ 1 := by
  have hpf : privacyFactor ε (tailQuantileLevel μ₀ μ₁ ℓ δ) = 1 :=
    privacyFactor_eq_one_of_two_mul_le (tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ) hopt
  simpa only [hpf, one_mul] using
    limsup_deltaDpCusum_wadd_calibrated_div_le μ₀ μ₁ hℓ hsubG₁ hI₀ hε δ

end UnboundedLlrWadd

end Papers.arxiv_2509_02768
