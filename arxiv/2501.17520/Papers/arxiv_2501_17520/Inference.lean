module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.AsymptoticEfficiency
public import Papers.arxiv_2501_17520.InfluenceVariance
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Statistical Inference: Type-I Error, Power, and Variance Scaling (`arXiv:2501.17520`)

Formalization of additive-inflation confidence interval validity (via Chebyshev's and Markov's
inequalities), asymptotic test power consistency (both on fixed spaces and via Theorem
`\label{th:asymp_eff}` asymptotic linearity), sample-mean variance scaling, counterexamples to
literal statement discrepancies, and Gaussian witnesses from Angel Reyero-Lobo, Pierre Neuvial, and
Bertrand Thirion, *Conditional Feature Importance revisited: Double Robustness, Efficiency and
Inference* (`aistat_sobol-CPI.tex`, `arXiv:2501.17520`).

## Main declarations

- **Chebyshev & Markov type-I error control and counterexamples**:
  `measureReal_ge_le_variance_div_sub_sq`, `measureReal_ge_le_variance_div_sq`,
  `tendsto_typeI_error_chebyshev`, `tendsto_typeI_error_chebyshev_of_rpow`,
  `exists_typeI_error_chebyshev_counterexample_of_pos_mean`,
  `not_tendsto_typeI_error_chebyshev_gaussianReal_of_pos_bias`,
  `measureReal_ge_le_integral_div`, `measureReal_ge_le_integral_abs_div`,
  `tendsto_typeI_error_markov_of_rpow`, `tendsto_typeI_error_markov_abs_of_rpow`,
  `tendsto_zero_of_neg_rpow_threshold`, `not_tendsto_power_one_of_neg_rpow_threshold`,
  `not_measureReal_ge_le_integral_div_of_neg_val`.
- **Asymptotic test power, Sobol-CPI power bridge, and variance scaling**:
  `tendsto_power_one_of_ae_tendsto`, `tendsto_power_one_of_ae_tendsto_se`,
  `tendsto_power_one_sqrt_threshold`, `tendsto_power_one_rpow_threshold`,
  `tendsto_power_one_of_tendsto_prob`, `tendsto_power_one_sqrt_threshold_of_tendsto_prob`,
  `tendsto_power_one_rpow_threshold_of_tendsto_prob`, `tendsto_prob_psiHat_of_asymptotic_linearity`,
  `sobolCpi_test_power_consistency`, `sobolCpi_test_power_consistency_of_lipschitzWith`,
  `variance_empiricalMean_eq_inv_mul`, `variance_scpi_empiricalMean_eq`,
  `gaussianReal_inference_witness`, `gaussianReal_empiricalMean_variance_witness`.

## Source correspondence & errata

- Section 4.3 (`\label{subsec:inference}`, lines 577–585) & Appendix F (`\label{app:inf_lin}`,
  lines 1301–1328): Chebyshev bound (lines 1304–1307), Markov $c / n^\gamma$ bound (lines 584,
  1309–1315), test power consistency from Theorem `\label{th:asymp_eff}` (lines 584, 1317–1322),
  sample-mean variance (lines 1324–1327).
- Appendix F errata notes (documented in `README.md#formalization-notes`):
  (1) line 1306 omits centering by $\mathbb{E}[\widehat{\psi}]$ (requiring
  $\sqrt{n}\,\max(\mathbb{E}[\widehat{\psi}_n], 0) \to 0$);
  (2) line 1315 writes $c/n^{-\gamma}$ instead of $c/n^\gamma$ (line 584);
  (3) line 1312 applies Markov's inequality without $\widehat{\psi} \ge 0$ a.s. (repaired via
  $|\widehat{\psi}|$).
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Chebyshev and Markov type-I error bounds -/

private lemma tendsto_natCast_rpow_neg_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop

section InferenceBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_mono_ae_of_finite [IsFiniteMeasure P] {s t : Set Ω}
    (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

/-- Centered finite-sample Chebyshev bound for one-sided rejection regions
`{ω | zAlpha * se ω + t ≤ ψ ω}` when `∫ ω, ψ ω ∂P < t`: the rejection probability is bounded by
`variance ψ P / (t - ∫ ω, ψ ω ∂P) ^ 2`. -/
theorem measureReal_ge_le_variance_div_sub_sq [IsProbabilityMeasure P] {ψ se : Ω → ℝ}
    {zAlpha t : ℝ} (hψ : MemLp ψ 2 P) (hz : 0 ≤ zAlpha) (hse : ∀ᵐ ω ∂P, 0 ≤ se ω)
    (hmean : ∫ ω, ψ ω ∂P < t) :
    P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ variance ψ P / (t - ∫ ω, ψ ω ∂P) ^ 2 := by
  have hsub : {ω | zAlpha * se ω + t ≤ ψ ω} ≤ᵐ[P]
      {ω | t - ∫ ω', ψ ω' ∂P ≤ |ψ ω - ∫ ω', ψ ω' ∂P|} := by
    filter_upwards [hse] with ω hω hrej
    have ht : t ≤ ψ ω := le_trans (le_add_of_nonneg_left (mul_nonneg hz hω)) hrej
    exact le_trans (sub_le_sub_right ht _) (le_abs_self _)
  have hchebReal :
      P.real {ω | t - ∫ ω', ψ ω' ∂P ≤ |ψ ω - ∫ ω', ψ ω' ∂P|} ≤
        variance ψ P / (t - ∫ ω', ψ ω' ∂P) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hψ (sub_pos.mpr hmean))
  exact (measureReal_mono_ae_of_finite hsub).trans hchebReal

/-- Uncentered finite-sample Chebyshev bound for `{ω | zAlpha * se ω + t ≤ ψ ω}` under a
nonpositive mean `∫ ω, ψ ω ∂P ≤ 0` and positive threshold `0 < t`. -/
theorem measureReal_ge_le_variance_div_sq [IsProbabilityMeasure P] {ψ se : Ω → ℝ}
    {zAlpha t : ℝ} (hψ : MemLp ψ 2 P) (hmean : ∫ ω, ψ ω ∂P ≤ 0) (hz : 0 ≤ zAlpha)
    (hse : ∀ᵐ ω ∂P, 0 ≤ se ω) (ht : 0 < t) :
    P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ variance ψ P / t ^ 2 := by
  refine (measureReal_ge_le_variance_div_sub_sq hψ hz hse (lt_of_le_of_lt hmean ht)).trans ?_
  have ht_le : t ≤ t - ∫ ω, ψ ω ∂P := by linarith
  have hvar : 0 ≤ variance ψ P := variance_nonneg _ _
  gcongr

/-- Asymptotic Chebyshev type-I error control: if `0 ≤ zAlpha`, `0 < c`, `se n ≥ 0` a.s.,
`ψ n ∈ L²(P)`, `n * variance (ψ n) P → 0`, and `√n * max (∫ ψ n) 0 → 0`, then
`P.real {ω | zAlpha * se n ω + c / √n ≤ ψ n ω} → 0`. -/
theorem tendsto_typeI_error_chebyshev [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c : ℝ} (hz : 0 ≤ zAlpha) (hc : 0 < c)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hψ : ∀ n, MemLp (ψ n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (ψ n) P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * max (∫ ω, ψ n ω ∂P) 0) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω})
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * max (∫ ω, ψ n ω ∂P) 0) / c)
      atTop (𝓝 0) := by
    simpa only [zero_div] using hmean.div_const c
  have hhalf : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (n : ℝ) * max (∫ ω, ψ n ω ∂P) 0) / c ≤ (1 / 2 : ℝ) :=
    hdiv.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ n in atTop,
      P.real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω} ≤
        (4 / c ^ 2) * ((n : ℝ) * variance (ψ n) P) := by
    filter_upwards [eventually_ge_atTop 1, hhalf] with n hn hmax
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have ht : 0 < c / Real.sqrt (n : ℝ) := div_pos hc hsq
    have hm_le : max (∫ ω, ψ n ω ∂P) 0 ≤ (c / Real.sqrt (n : ℝ)) / 2 := by
      have h1 : Real.sqrt (n : ℝ) * max (∫ ω, ψ n ω ∂P) 0 ≤ c / 2 := by
        have h2 := mul_le_mul_of_nonneg_right hmax hc.le
        rw [div_mul_cancel₀ _ hc.ne'] at h2
        linarith
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hsq]
      linarith
    have hmean_lt : ∫ ω, ψ n ω ∂P < c / Real.sqrt (n : ℝ) :=
      (le_max_left _ 0).trans_lt (hm_le.trans_lt (half_lt_self ht))
    have hden_le : (c / Real.sqrt (n : ℝ)) / 2 ≤ c / Real.sqrt (n : ℝ) - ∫ ω, ψ n ω ∂P := by
      linarith [le_max_left (∫ ω, ψ n ω ∂P) 0]
    have hcheb := measureReal_ge_le_variance_div_sub_sq (hψ n) hz (hse n) hmean_lt
    have hsq_pos : 0 < ((c / Real.sqrt (n : ℝ)) / 2) ^ 2 := sq_pos_of_pos (half_pos ht)
    have hvar_nn : 0 ≤ variance (ψ n) P := variance_nonneg _ _
    have hmono : variance (ψ n) P / (c / Real.sqrt (n : ℝ) - ∫ ω, ψ n ω ∂P) ^ 2 ≤
        variance (ψ n) P / ((c / Real.sqrt (n : ℝ)) / 2) ^ 2 := by gcongr
    have hid : variance (ψ n) P / ((c / Real.sqrt (n : ℝ)) / 2) ^ 2 =
        (4 / c ^ 2) * ((n : ℝ) * variance (ψ n) P) := by
      have hsq2 : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hn0.le
      field_simp
      rw [hsq2]
      ring
    exact hcheb.trans (hmono.trans_eq hid)
  have hlim : Tendsto (fun n : ℕ ↦ (4 / c ^ 2) * ((n : ℝ) * variance (ψ n) P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvar.const_mul (4 / c ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Polynomial variance decay `variance (ψ n) P ≤ C / n ^ γ` with `γ > 1` (together with
`√n * max (∫ ψ n) 0 → 0`) implies asymptotic Chebyshev type-I error vanishing. -/
theorem tendsto_typeI_error_chebyshev_of_rpow [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c γ : ℝ} (hz : 0 ≤ zAlpha) (hc : 0 < c) (hγ : 1 < γ)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hψ : ∀ n, MemLp (ψ n) 2 P)
    (hvar : ∃ C ≥ 0, ∀ᶠ n in atTop, variance (ψ n) P ≤ C / (n : ℝ) ^ γ)
    (hmean : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * max (∫ ω, ψ n ω ∂P) 0) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω})
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hvar
  have hvar0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (ψ n) P) atTop (𝓝 0) := by
    have hupper : ∀ᶠ n : ℕ in atTop, (n : ℝ) * variance (ψ n) P ≤ C * (n : ℝ) ^ (-(γ - 1)) := by
      filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ) * variance (ψ n) P
          ≤ (n : ℝ) * (C / (n : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left hCn (Nat.cast_nonneg n)
        _ = C * ((n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ γ)⁻¹) := by
            rw [Real.rpow_one, div_eq_mul_inv]
            ring
        _ = C * (n : ℝ) ^ (-(γ - 1)) := by
            rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
            congr 2
            ring
    have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(γ - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)) hupper
  exact tendsto_typeI_error_chebyshev hz hc hse hψ hvar0 hmean

/-- Counterexample showing that the uncentered Chebyshev bound fails when the mean is positive:
taking `ψ n _ = 2 * c / √n` yields `variance (ψ n) P = 0` for all `n`, yet the rejection
probability equals `1` for all `n ≥ 1`. -/
theorem exists_typeI_error_chebyshev_counterexample_of_pos_mean [IsProbabilityMeasure P]
    {zAlpha c : ℝ} (hc : 0 < c) :
    ∃ ψ se : ℕ → Ω → ℝ,
      (∀ n, MemLp (ψ n) 2 P) ∧ (∀ n, variance (ψ n) P = 0) ∧
      (∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) ∧
      (∀ n ≥ 1, P.real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω} = 1) := by
  refine ⟨fun n _ ↦ 2 * c / Real.sqrt (n : ℝ), fun _ _ ↦ 0,
    fun _ ↦ memLp_const _, fun n ↦ ?_, fun _ ↦ ae_of_all P (fun _ ↦ le_rfl), fun n hn ↦ ?_⟩
  · have h0 := variance_const_add (μ := P) (X := (0 : Ω → ℝ)) aestronglyMeasurable_const
      (2 * c / Real.sqrt (n : ℝ))
    simpa only [Pi.zero_apply, add_zero, variance_zero] using h0
  · have hpos : 0 < c / Real.sqrt (n : ℝ) := div_pos hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    have hset : {ω : Ω | zAlpha * (0 : ℝ) + c / Real.sqrt (n : ℝ) ≤ 2 * c / Real.sqrt (n : ℝ)} =
        Set.univ := by
      ext ω
      simp only [mul_zero, zero_add, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [show 2 * c / Real.sqrt (n : ℝ) = 2 * (c / Real.sqrt (n : ℝ)) by ring]
    rw [hset, probReal_univ]

private lemma measure_abs_reject_lt_top {ψ se : Ω → ℝ} {zAlpha t : ℝ} (hInt : Integrable ψ P)
    (hz : 0 ≤ zAlpha) (hse : ∀ᵐ ω ∂P, 0 ≤ se ω) (ht : 0 < t) :
    P {ω | zAlpha * se ω + t ≤ |ψ ω|} ≠ ⊤ := by
  have hsub : {ω | zAlpha * se ω + t ≤ |ψ ω|} ⊆
      {ω | ENNReal.ofReal t ≤ ‖|ψ ω|‖ₑ} ∪ {ω | ¬ 0 ≤ se ω} := by
    intro ω hω
    by_cases h0 : 0 ≤ se ω
    · left
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [Real.eNorm_eq_ofReal_abs, abs_abs]
      exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left (mul_nonneg hz h0)).trans hω)
    · exact Or.inr h0
  have hlt : P {ω | ENNReal.ofReal t ≤ ‖|ψ ω|‖ₑ} < ⊤ :=
    lt_of_le_of_lt (meas_ge_le_lintegral_div hInt.abs.aestronglyMeasurable.eNorm
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top)
      (ENNReal.div_lt_top hInt.abs.2.ne (ENNReal.ofReal_pos.mpr ht).ne')
  have hzero : P {ω | ¬ 0 ≤ se ω} = 0 := ae_iff.mp hse
  exact ((measure_mono hsub).trans_lt
    ((measure_union_le _ _).trans_lt (by rw [hzero, add_zero]; exact hlt))).ne

/-- Finite-sample Markov bound for nonnegative `ψ`: if `0 ≤ᵐ[P] ψ`, `Integrable ψ P`,
`0 ≤ zAlpha`, `0 ≤ᵐ[P] se`, and `0 < t`, then
`P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ (∫ ω, ψ ω ∂P) / t`. -/
theorem measureReal_ge_le_integral_div {ψ se : Ω → ℝ} {zAlpha t : ℝ} (hnn : 0 ≤ᵐ[P] ψ)
    (hInt : Integrable ψ P) (hz : 0 ≤ zAlpha) (hse : ∀ᵐ ω ∂P, 0 ≤ se ω)
    (ht : 0 < t) :
    P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ (∫ ω, ψ ω ∂P) / t := by
  have hlt_top : P {ω | t ≤ ψ ω} ≠ ⊤ := by
    have hsub : {ω | t ≤ ψ ω} ⊆ {ω | ENNReal.ofReal t ≤ ‖ψ ω‖ₑ} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
    exact (lt_of_le_of_lt ((measure_mono hsub).trans (meas_ge_le_lintegral_div
      hInt.aestronglyMeasurable.eNorm (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top))
      (ENNReal.div_lt_top hInt.2.ne (ENNReal.ofReal_pos.mpr ht).ne')).ne
  have hae : {ω | zAlpha * se ω + t ≤ ψ ω} ≤ᵐ[P] {ω | t ≤ ψ ω} := by
    filter_upwards [hse] with ω hω hrej
    exact le_trans (le_add_of_nonneg_left (mul_nonneg hz hω)) hrej
  exact (ENNReal.toReal_mono hlt_top (measure_mono_ae hae)).trans
    ((le_div_iff₀' ht).mpr (mul_meas_ge_le_integral_of_nonneg hnn hInt t))

/-- Sign-free `L¹` Markov bound for `{ω | zAlpha * se ω + t ≤ ψ ω}`: without assuming `0 ≤ᵐ[P] ψ`,
`P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ (∫ ω, |ψ ω| ∂P) / t`. -/
theorem measureReal_ge_le_integral_abs_div {ψ se : Ω → ℝ} {zAlpha t : ℝ} (hInt : Integrable ψ P)
    (hz : 0 ≤ zAlpha) (hse : ∀ᵐ ω ∂P, 0 ≤ se ω) (ht : 0 < t) :
    P.real {ω | zAlpha * se ω + t ≤ ψ ω} ≤ (∫ ω, |ψ ω| ∂P) / t := by
  have hsub : {ω | zAlpha * se ω + t ≤ ψ ω} ⊆ {ω | zAlpha * se ω + t ≤ |ψ ω|} :=
    fun _ (hω : zAlpha * se _ + t ≤ ψ _) ↦ hω.trans (le_abs_self _)
  exact (measureReal_mono hsub (measure_abs_reject_lt_top hInt hz hse ht)).trans
    (measureReal_ge_le_integral_div (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hInt.abs hz hse ht)

/-- Asymptotic Markov type-I error vanishing with threshold `c / n ^ γ` when `γ < r` and
`0 ≤ᵐ[P] ψ n` satisfies `∫ ψ n ≤ C / n ^ r` eventually (e.g., `r = 2, γ < 2` for CPI or
`r = 1, γ < 1` for LOCO). -/
theorem tendsto_typeI_error_markov_of_rpow {ψ se : ℕ → Ω → ℝ} {zAlpha c r γ : ℝ}
    (hz : 0 ≤ zAlpha) (hc : 0 < c) (hγr : γ < r)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hnn : ∀ n, 0 ≤ᵐ[P] ψ n) (hInt : ∀ n, Integrable (ψ n) P)
    (hmean : ∃ C ≥ 0, ∀ᶠ n in atTop, ∫ ω, ψ n ω ∂P ≤ C / (n : ℝ) ^ r) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω})
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hmean
  have hbound : ∀ᶠ n in atTop,
      P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω} ≤
        (C / c) * (n : ℝ) ^ (-(r - γ)) := by
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht : 0 < c / (n : ℝ) ^ γ := div_pos hc (Real.rpow_pos_of_pos hn0 γ)
    calc P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω}
        ≤ (∫ ω, ψ n ω ∂P) / (c / (n : ℝ) ^ γ) :=
          measureReal_ge_le_integral_div (hnn n) (hInt n) hz (hse n) ht
      _ ≤ (C / (n : ℝ) ^ r) / (c / (n : ℝ) ^ γ) := by gcongr
      _ = (C / c) * ((n : ℝ) ^ γ * ((n : ℝ) ^ r)⁻¹) := by rw [div_div_div_eq]; ring_nf
      _ = (C / c) * (n : ℝ) ^ (-(r - γ)) := by
          rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
          congr 2
          ring
  have hlim : Tendsto (fun n : ℕ ↦ (C / c) * (n : ℝ) ^ (-(r - γ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop (sub_pos.mpr hγr)).const_mul (C / c)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Sign-free `L¹` version of `tendsto_typeI_error_markov_of_rpow`: assumes `∫ |ψ n| ≤ C / n ^ r`
eventually without requiring `0 ≤ᵐ[P] ψ n`. -/
theorem tendsto_typeI_error_markov_abs_of_rpow {ψ se : ℕ → Ω → ℝ} {zAlpha c r γ : ℝ}
    (hz : 0 ≤ zAlpha) (hc : 0 < c) (hγr : γ < r)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hInt : ∀ n, Integrable (ψ n) P)
    (habs : ∃ C ≥ 0, ∀ᶠ n in atTop, ∫ ω, |ψ n ω| ∂P ≤ C / (n : ℝ) ^ r) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω})
      atTop (𝓝 0) := by
  have hsub : ∀ n, {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω} ⊆
      {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ |ψ n ω|} :=
    fun _ _ (hω : _ ≤ _) ↦ hω.trans (le_abs_self _)
  have hmark : Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ |ψ n ω|})
      atTop (𝓝 0) :=
    tendsto_typeI_error_markov_of_rpow hz hc hγr hse
      (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
      (fun n ↦ (hInt n).abs) habs
  have hfin : ∀ᶠ n in atTop, P {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ |ψ n ω|} ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact measure_abs_reject_lt_top (hInt n) hz (hse n)
      (div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) γ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmark
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hfin.mono fun n hfin_n ↦ measureReal_mono (hsub n) hfin_n)

/-- Sign-typo diagnostic: if the additive threshold is `c / n ^ (-γ) = c * n ^ γ` with `c > 0`
and `γ > 0`, then for any a.e. converging sequence `ψ n → ψ₀` of measurable estimators and
`se n ≥ 0` a.s., the rejection probability converges to `0`. -/
theorem tendsto_zero_of_neg_rpow_threshold [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c γ ψ₀ : ℝ} (hz : 0 ≤ zAlpha) (hc : 0 < c) (hγ : 0 < γ)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hψm : ∀ n, AEMeasurable (ψ n) P)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ (-γ) ≤ ψ n ω})
      atTop (𝓝 0) := by
  have him : TendstoInMeasure P ψ atTop (fun _ ↦ ψ₀) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hψm n).aestronglyMeasurable) hψ
  have hprob : Tendsto (fun n ↦ P.real {ω | (1 : ℝ) ≤ |ψ n ω - ψ₀|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp him) 1 zero_lt_one
  have hdiv : Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ (-γ)) atTop atTop := by
    have heq : (fun n : ℕ ↦ c / (n : ℝ) ^ (-γ)) = fun n : ℕ ↦ c * (n : ℝ) ^ γ := by
      ext n
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_inv_eq_mul]
    rw [heq]
    exact ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hle : ∀ᶠ n in atTop,
      P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ (-γ) ≤ ψ n ω} ≤
        P.real {ω | (1 : ℝ) ≤ |ψ n ω - ψ₀|} := by
    filter_upwards [hdiv.eventually_ge_atTop (ψ₀ + 1)] with n hn
    refine measureReal_mono_ae_of_finite ?_
    filter_upwards [hse n] with ω hω hrej
    have h1 : ψ₀ + 1 ≤ ψ n ω :=
      hn.trans ((le_add_of_nonneg_left (mul_nonneg hz hω)).trans hrej)
    exact le_trans (by linarith) (le_abs_self (ψ n ω - ψ₀))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle

/-- Refutation of test power `1` under the literal sign `c / n ^ (-γ)` with `c, γ > 0`: for any
measurable sequence `ψ n → ψ₀` a.s. (including `ψ₀ > 0`), the rejection probability cannot
converge to `1`. -/
theorem not_tendsto_power_one_of_neg_rpow_threshold [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c γ ψ₀ : ℝ} (hz : 0 ≤ zAlpha) (hc : 0 < c) (hγ : 0 < γ)
    (hse : ∀ n, ∀ᵐ ω ∂P, 0 ≤ se n ω) (hψm : ∀ n, AEMeasurable (ψ n) P)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀)) :
    ¬ Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ (-γ) ≤ ψ n ω})
      atTop (𝓝 1) :=
  fun h1 ↦ zero_ne_one (tendsto_nhds_unique
    (tendsto_zero_of_neg_rpow_threshold hz hc hγ hse hψm hψ) h1)

end InferenceBounds

/-- Non-degenerate Gaussian counterexample on `gaussianReal 0 1` showing that polynomial variance
decay `variance (ψ n) P ≤ 1 / n ^ 2` (`γ = 2 > 1`) with strictly positive variance and positive
`se n` does not control type-I error when `ψ n` carries a positive `2 / √n` bias. -/
theorem not_tendsto_typeI_error_chebyshev_gaussianReal_of_pos_bias :
    let P : Measure ℝ := gaussianReal 0 1
    ∃ ψ se : ℕ → ℝ → ℝ,
      (∀ n, MemLp (ψ n) 2 P) ∧
      (∀ n, 0 < variance (ψ n) P) ∧
      (∀ n ≥ 1, variance (ψ n) P ≤ 1 / (n : ℝ) ^ (2 : ℝ)) ∧
      (∀ n, ∀ᵐ x ∂P, 0 ≤ se n x) ∧
      ¬ Tendsto (fun n ↦ P.real {x | (2 : ℝ) * se n x + 1 / Real.sqrt (n : ℝ) ≤ ψ n x})
          atTop (𝓝 0) := by
  intro P
  let ψ : ℕ → ℝ → ℝ := fun n x ↦ 2 / Real.sqrt (n : ℝ) + x / ((n : ℝ) + 1)
  let se : ℕ → ℝ → ℝ := fun n x ↦ |x| / ((n : ℝ) + 1)
  have hid2 : MemLp (id : ℝ → ℝ) 2 P := memLp_id_gaussianReal 2
  have hmem : ∀ n, MemLp (ψ n) 2 P := fun n ↦ by
    have hfun : ψ n = fun x ↦ (2 / Real.sqrt (n : ℝ)) + ((n : ℝ) + 1)⁻¹ * x := by
      ext x; simp [ψ, div_eq_inv_mul]
    rw [hfun]
    exact (memLp_const _).add (hid2.const_mul _)
  have hvar_eq : ∀ n, variance (ψ n) P = (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
    have hfun : ψ n = fun x ↦ ((n : ℝ) + 1)⁻¹ * x + (2 / Real.sqrt (n : ℝ)) := by
      ext x; simp [ψ, div_eq_inv_mul, add_comm]
    rw [hfun, variance_add_const (X := fun x : ℝ ↦ ((n : ℝ) + 1)⁻¹ * x) (by fun_prop),
      variance_const_mul, variance_fun_id_gaussianReal]
    simp [sq]
  have hvar_pos : ∀ n, 0 < variance (ψ n) P := fun n ↦ by rw [hvar_eq]; positivity
  have hvar_le : ∀ n ≥ 1, variance (ψ n) P ≤ 1 / (n : ℝ) ^ (2 : ℝ) := fun n hn ↦ by
    rw [hvar_eq, inv_eq_one_div, Real.rpow_two]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    gcongr
    linarith
  have hse_nn : ∀ n, ∀ᵐ x ∂P, 0 ≤ se n x := fun n ↦
    ae_of_all P fun x ↦ div_nonneg (abs_nonneg x) (by positivity)
  refine ⟨ψ, se, hmem, hvar_pos, hvar_le, hse_nn, ?_⟩
  intro h0
  let A : Set ℝ := {x : ℝ | |x| < 2}
  have hsub : ∀ n ≥ 36, A ⊆ {x : ℝ | (2 : ℝ) * se n x + 1 / Real.sqrt (n : ℝ) ≤ ψ n x} := by
    intro n hn x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_ge : 6 ≤ Real.sqrt (n : ℝ) := by
      have h6 : (6 : ℝ) = Real.sqrt 36 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h6]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hsq_lt : 6 * Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
      nlinarith [Real.sq_sqrt hn_pos.le]
    have hx_lo : -2 < x := neg_lt_of_abs_lt hx
    have hterm : (2 * |x| - x) / ((n : ℝ) + 1) ≤ 1 / Real.sqrt (n : ℝ) := by
      have hnum : 2 * |x| - x ≤ 6 := by linarith
      have h1 : (2 * |x| - x) / ((n : ℝ) + 1) ≤ 6 / ((n : ℝ) + 1) := by gcongr
      have h2 : 6 / ((n : ℝ) + 1) ≤ 1 / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]
        linarith
      exact h1.trans h2
    dsimp [ψ, se]
    have hsplit : 2 / Real.sqrt (n : ℝ) = 1 / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) := by ring
    have hcomb : (2 : ℝ) * (|x| / ((n : ℝ) + 1)) - x / ((n : ℝ) + 1) =
        (2 * |x| - x) / ((n : ℝ) + 1) := by ring
    linarith
  have hPA : (3 / 4 : ℝ) ≤ P.real A := by
    have hcheb := meas_ge_le_variance_div_sq (μ := P) hid2 (c := 2) (by norm_num)
    have hcheb' : P {ω : ℝ | 2 ≤ |ω|} ≤ ENNReal.ofReal (1 / 4) := by
      rw [show (1 / 4 : ℝ) = ((1 : ℝ≥0) : ℝ) / 2 ^ 2 by norm_num]
      simpa only [P, id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] using
        hcheb
    have hcompl_eq : Aᶜ = {x : ℝ | 2 ≤ |x|} := by
      ext x; simp [A]
    have hcompl_real : P.real Aᶜ ≤ 1 / 4 := by
      rw [measureReal_def, hcompl_eq]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hcheb'
    have hmeasA : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
    have hsum : P.real A + P.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hmeasA.compl, Set.union_compl_self,
        probReal_univ]
    linarith
  have hle : ∀ᶠ n in atTop,
      (3 / 4 : ℝ) ≤ P.real {x | (2 : ℝ) * se n x + 1 / Real.sqrt (n : ℝ) ≤ ψ n x} := by
    filter_upwards [eventually_ge_atTop 36] with n hn
    exact hPA.trans (measureReal_mono (hsub n hn))
  have hlt := h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn1, hn2⟩ := (hle.and hlt).exists
  linarith

/-- Counterexample showing that Markov's bound `P.real {zAlpha * se + t ≤ ψ} ≤ (∫ ψ) / t` fails
without the nonnegativity hypothesis `0 ≤ᵐ[P] ψ`: for the symmetric two-point empirical measure
on `{-2, 2}`, `ψ = id` has zero mean and `se = 0` is nonnegative, yet `P.real {1 ≤ id} = 1 / 2`. -/
theorem not_measureReal_ge_le_integral_div_of_neg_val :
    ∃ (P : Measure ℝ) (ψ se : ℝ → ℝ) (zAlpha t : ℝ),
      IsProbabilityMeasure P ∧ Integrable ψ P ∧ 0 ≤ zAlpha ∧ (∀ᵐ ω ∂P, 0 ≤ se ω) ∧ 0 < t ∧
        (∫ ω, ψ ω ∂P) / t < P.real {ω | zAlpha * se ω + t ≤ ψ ω} := by
  let z : Fin 2 → ℝ := ![(-2 : ℝ), 2]
  let P : Measure ℝ := (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ)
  have hP : IsProbabilityMeasure P := ⟨by
    rw [show P = (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ) from rfl,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    simp [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two]⟩
  have hInt : Integrable (id : ℝ → ℝ) P := by
    rw [show P = (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ) from rfl,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    exact integrable_finsetSum_measure.mpr fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  have hmean : ∫ ω, id ω ∂P = 0 := by
    rw [show P = (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ) from rfl,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
      Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
    norm_num [z]
  have hprob : P.real {ω | (0 : ℝ) * 0 + 1 ≤ id ω} = (1 / 2 : ℝ) := by
    rw [measureReal_def,
      show P = (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ) from rfl,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    simp only [Fintype.card_fin, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
    have h0 : Measure.dirac (z 0) {ω : ℝ | (0 : ℝ) * 0 + 1 ≤ id ω} = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem]; norm_num [z]
    have h1 : Measure.dirac (z 1) {ω : ℝ | (0 : ℝ) * 0 + 1 ≤ id ω} = 1 := by
      rw [Measure.dirac_apply_of_mem]; norm_num [z]
    rw [h0, h1, mul_zero, mul_one, zero_add, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  refine ⟨P, id, fun _ ↦ 0, 0, 1, hP, hInt, le_rfl, ae_of_all P (fun _ ↦ le_rfl), zero_lt_one, ?_⟩
  rw [hmean, zero_div, hprob]
  norm_num

/-! ### 2. Asymptotic test power consistency and sample-mean variance scaling -/

section PowerAndVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Asymptotic test power consistency under any positive alternative `0 < ψ₀`: if `ψ n → ψ₀`
a.s., `se n → 0` in probability, and `corr n → 0`, then
`P.real {ω | zAlpha * se n ω + corr n ≤ ψ n ω} → 1`. -/
theorem tendsto_power_one_of_ae_tendsto [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {corr : ℕ → ℝ} {zAlpha ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |se n ω|}) atTop (𝓝 0))
    (hcorr : Tendsto corr atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + corr n ≤ ψ n ω}) atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, {ω | ψ₀ / 2 ≤ ψ n ω}
  have hBmono : Monotone B := fun N M hNM ω hω ↦
    Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hω n (hNM.trans hn)
  have hBunion : P (⋃ N, B N) = 1 := by
    have hsub : {ω | Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀)} ⊆ ⋃ N, B N := by
      intro ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (le_mem_nhds (half_lt_self hψ₀)))
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr hN⟩
    have hcompl : P (⋃ N, B N)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hψ)
    refine le_antisymm prob_le_one ?_
    have h1 := measure_union_le (μ := P) (⋃ N, B N) (⋃ N, B N)ᶜ
    rw [Set.union_compl_self, measure_univ, hcompl, add_zero] at h1
    exact h1
  have hBtend : Tendsto (fun N ↦ P.real (B N)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hBmono
    rw [hBunion] at ht
    simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  have herr : Tendsto (fun n ↦ P.real {ω | ψ₀ / 2 < zAlpha * se n ω + corr n}) atTop (𝓝 0) := by
    have hcorr_le : ∀ᶠ n in atTop, corr n ≤ ψ₀ / 4 :=
      hcorr.eventually (ge_mem_nhds (by linarith))
    by_cases hz0 : zAlpha = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hcorr_le] with n hn
      have hempty : {ω : Ω | ψ₀ / 2 < zAlpha * se n ω + corr n} = ∅ := by
        ext ω
        simp only [hz0, zero_mul, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_lt]
        linarith
      rw [hempty, measureReal_empty]
    · have hza : 0 < |zAlpha| := abs_pos.mpr hz0
      have hse0 := hse (ψ₀ / (4 * |zAlpha|)) (by positivity)
      have hle : ∀ᶠ n in atTop,
          P.real {ω | ψ₀ / 2 < zAlpha * se n ω + corr n} ≤
            P.real {ω | ψ₀ / (4 * |zAlpha|) ≤ |se n ω|} := by
        filter_upwards [hcorr_le] with n hn
        refine measureReal_mono (fun ω hω ↦ ?_)
        rw [Set.mem_ofPred_eq] at hω ⊢
        have hmul : ψ₀ / 4 < |zAlpha| * |se n ω| := by
          have h1 : zAlpha * se n ω ≤ |zAlpha| * |se n ω| := by
            rw [← abs_mul]
            exact le_abs_self _
          linarith
        rw [← div_div, div_le_iff₀' hza]
        exact hmul.le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hse0
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hBtend.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (herr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  have hsub : B N ⊆
      {ω | zAlpha * se n ω + corr n ≤ ψ n ω} ∪ {ω | ψ₀ / 2 < zAlpha * se n ω + corr n} := by
    intro ω hω
    by_cases hlt : ψ₀ / 2 < zAlpha * se n ω + corr n
    · exact Or.inr hlt
    · exact Or.inl ((not_lt.mp hlt).trans (Set.mem_iInter₂.mp hω n hnN))
  have hle1 : P.real (B N) ≤
      P.real {ω | zAlpha * se n ω + corr n ≤ ψ n ω} +
        P.real {ω | ψ₀ / 2 < zAlpha * se n ω + corr n} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hle_one : P.real {ω | zAlpha * se n ω + corr n ≤ ψ n ω} ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (μ := P) (Set.subset_univ {ω | zAlpha * se n ω + corr n ≤ ψ n ω})
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hN N le_rfl, hM n hnM]

/-- Corollary of `tendsto_power_one_of_ae_tendsto` when `se n → 0` almost surely and each `se n`
is a.e. measurable. -/
theorem tendsto_power_one_of_ae_tendsto_se [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {corr : ℕ → ℝ} {zAlpha ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀))
    (hsem : ∀ n, AEMeasurable (se n) P)
    (hse : ∀ᵐ ω ∂P, Tendsto (fun n ↦ se n ω) atTop (𝓝 0))
    (hcorr : Tendsto corr atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + corr n ≤ ψ n ω}) atTop (𝓝 1) := by
  have him : TendstoInMeasure P se atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hsem n).aestronglyMeasurable) hse
  have hprob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |se n ω|}) atTop (𝓝 0) := fun ε hε ↦ by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp him) ε hε
  exact tendsto_power_one_of_ae_tendsto hψ₀ hψ hprob hcorr

/-- Test power consistency with the standard `c / √n` additive correction. -/
theorem tendsto_power_one_sqrt_threshold [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω})
      atTop (𝓝 1) := by
  have hcorr : Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) =
        fun n : ℕ ↦ c * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      ext n
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop (by norm_num)).const_mul c
  exact tendsto_power_one_of_ae_tendsto hψ₀ hψ hse hcorr

/-- Test power consistency with a polynomial additive correction `c / n ^ γ` (`γ > 0`). -/
theorem tendsto_power_one_rpow_threshold [IsProbabilityMeasure P] {ψ se : ℕ → Ω → ℝ}
    {zAlpha c γ ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) (hγ : 0 < γ)
    (hψ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ψ n ω) atTop (𝓝 ψ₀))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω})
      atTop (𝓝 1) := by
  have hcorr : Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ γ) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ c / (n : ℝ) ^ γ) = fun n : ℕ ↦ c * (n : ℝ) ^ (-γ) := by
      ext n
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hγ).const_mul c
  exact tendsto_power_one_of_ae_tendsto hψ₀ hψ hse hcorr

/-- Variance scaling of an empirical average of `n ≠ 0` pairwise independent, identically
distributed `L²` random variables: `variance (n⁻¹ ∑ i, Z i) P = n⁻¹ * variance (Z 0) P`. -/
theorem variance_empiricalMean_eq_inv_mul {n : ℕ} {Z : Fin n → Ω → ℝ} (hn : n ≠ 0)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i : Fin n, IdentDistrib (Z i) (Z ⟨0, Nat.pos_of_ne_zero hn⟩) P P)
    (hmem : MemLp (Z ⟨0, Nat.pos_of_ne_zero hn⟩) 2 P) :
    variance (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω) P =
      (n : ℝ)⁻¹ * variance (Z ⟨0, Nat.pos_of_ne_zero hn⟩) P := by
  have hmem_all : ∀ i : Fin n, MemLp (Z i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hmem
  have hsum : (fun ω ↦ ∑ i : Fin n, Z i ω) = ∑ i : Fin n, Z i := by ext ω; simp
  rw [variance_const_mul, hsum,
    IndepFun.variance_sum (fun i _ ↦ hmem_all i) (fun i _ j _ hij ↦ hindep hij)]
  have hvar : ∑ i : Fin n, variance (Z i) P =
      (n : ℝ) * variance (Z ⟨0, Nat.pos_of_ne_zero hn⟩) P := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hvar]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- Exact Sobol-CPI variance scaling with calibration-correction factor `nCal / (nCal + 1)` and
`nTest ≠ 0` pairwise independent, identically distributed test summands. -/
theorem variance_scpi_empiricalMean_eq {nCal nTest : ℕ} {Z : Fin nTest → Ω → ℝ} (hn : nTest ≠ 0)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i : Fin nTest, IdentDistrib (Z i) (Z ⟨0, Nat.pos_of_ne_zero hn⟩) P P)
    (hmem : MemLp (Z ⟨0, Nat.pos_of_ne_zero hn⟩) 2 P) :
    variance (fun ω ↦ ((nCal : ℝ) / ((nCal : ℝ) + 1)) *
        ((nTest : ℝ)⁻¹ * ∑ i : Fin nTest, Z i ω)) P =
      (nTest : ℝ)⁻¹ *
        variance (fun ω ↦
          ((nCal : ℝ) / ((nCal : ℝ) + 1)) * Z ⟨0, Nat.pos_of_ne_zero hn⟩ ω) P := by
  rw [variance_const_mul, variance_empiricalMean_eq_inv_mul hn hindep hident hmem,
    variance_const_mul]
  ring

end PowerAndVariance

/-! ### 3. Varying-space test power consistency from asymptotic linearity -/

section SobolCpiPower

/-- Asymptotic test power consistency along varying probability spaces `(Ω n, P n)` when
`ψ n → ψ₀ > 0` in probability, `se n → 0` in probability, and `corr n → 0`. -/
theorem tendsto_power_one_of_tendsto_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] {ψ se : ∀ n, Ω n → ℝ}
    {corr : ℕ → ℝ} {zAlpha ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |ψ n ω - ψ₀|}) atTop (𝓝 0))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |se n ω|}) atTop (𝓝 0))
    (hcorr : Tendsto corr atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | zAlpha * se n ω + corr n ≤ ψ n ω}) atTop (𝓝 1) := by
  have hcorr_le : ∀ᶠ n in atTop, corr n ≤ ψ₀ / 4 := hcorr.eventually (ge_mem_nhds (by linarith))
  have hmiss : Tendsto (fun n ↦ (P n).real {ω | ψ n ω < zAlpha * se n ω + corr n})
      atTop (𝓝 0) := by
    have hψ_tail := hψ (ψ₀ / 2) (half_pos hψ₀)
    by_cases hz0 : zAlpha = 0
    · have hle : ∀ᶠ n in atTop,
          (P n).real {ω | ψ n ω < zAlpha * se n ω + corr n} ≤
            (P n).real {ω | ψ₀ / 2 ≤ |ψ n ω - ψ₀|} := by
        filter_upwards [hcorr_le] with n hn
        refine measureReal_mono fun ω hω ↦ ?_
        change ψ n ω < zAlpha * se n ω + corr n at hω
        rw [hz0, zero_mul, zero_add] at hω
        change ψ₀ / 2 ≤ |ψ n ω - ψ₀|
        have hlt : ψ n ω < ψ₀ / 2 := hω.trans_le (hn.trans (by linarith))
        exact le_trans (by linarith) (neg_le_abs (ψ n ω - ψ₀))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψ_tail
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
    · have hza : 0 < |zAlpha| := abs_pos.mpr hz0
      have hsum : Tendsto (fun n ↦ (P n).real {ω | ψ₀ / 2 ≤ |ψ n ω - ψ₀|} +
          (P n).real {ω | ψ₀ / (4 * |zAlpha|) ≤ |se n ω|}) atTop (𝓝 0) := by
        simpa only [add_zero] using hψ_tail.add (hse (ψ₀ / (4 * |zAlpha|)) (by positivity))
      have hle : ∀ᶠ n in atTop,
          (P n).real {ω | ψ n ω < zAlpha * se n ω + corr n} ≤
            (P n).real {ω | ψ₀ / 2 ≤ |ψ n ω - ψ₀|} +
              (P n).real {ω | ψ₀ / (4 * |zAlpha|) ≤ |se n ω|} := by
        filter_upwards [hcorr_le] with n hn
        refine measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_
        change ψ n ω < zAlpha * se n ω + corr n at hω
        by_cases hlow : ψ n ω < ψ₀ / 2
        · exact Or.inl (le_trans (by linarith) (neg_le_abs (ψ n ω - ψ₀)))
        · right
          have h1 : ψ₀ / 4 < |zAlpha| * |se n ω| := by
            have h2 : zAlpha * se n ω ≤ |zAlpha| * |se n ω| := by
              rw [← abs_mul]; exact le_abs_self _
            linarith [not_lt.mp hlow]
          change ψ₀ / (4 * |zAlpha|) ≤ |se n ω|
          rw [← div_div, div_le_iff₀' hza]
          exact h1.le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hmiss) tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    have hu := measureReal_le_add_of_subset (P n) (s := Set.univ)
      (a := {ω | zAlpha * se n ω + corr n ≤ ψ n ω})
      (b := {ω | ψ n ω < zAlpha * se n ω + corr n})
      fun ω _ ↦ le_or_gt (zAlpha * se n ω + corr n) (ψ n ω)
    rw [probReal_univ] at hu
    linarith
  · filter_upwards with n
    simpa only [probReal_univ] using
      measureReal_mono (μ := P n) (Set.subset_univ {ω | zAlpha * se n ω + corr n ≤ ψ n ω})

/-- Test power consistency with `c / √n` additive correction along varying probability spaces. -/
theorem tendsto_power_one_sqrt_threshold_of_tendsto_prob {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {ψ se : ∀ n, Ω n → ℝ} {zAlpha c ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |ψ n ω - ψ₀|}) atTop (𝓝 0))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤ ψ n ω})
      atTop (𝓝 1) := by
  have hcorr : Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) =
        fun n : ℕ ↦ c * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      ext n
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop (by norm_num)).const_mul c
  exact tendsto_power_one_of_tendsto_prob P hψ₀ hψ hse hcorr

/-- Test power consistency with `c / n ^ γ` (`γ > 0`) additive correction along varying
probability spaces. -/
theorem tendsto_power_one_rpow_threshold_of_tendsto_prob {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {ψ se : ∀ n, Ω n → ℝ} {zAlpha c γ ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) (hγ : 0 < γ)
    (hψ : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |ψ n ω - ψ₀|}) atTop (𝓝 0))
    (hse : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | zAlpha * se n ω + c / (n : ℝ) ^ γ ≤ ψ n ω})
      atTop (𝓝 1) := by
  have hcorr : Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ γ) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ c / (n : ℝ) ^ γ) = fun n : ℕ ↦ c * (n : ℝ) ^ (-γ) := by
      ext n
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hγ).const_mul c
  exact tendsto_power_one_of_tendsto_prob P hψ₀ hψ hse hcorr

/-- Asymptotic linearity with mean-zero `L²(P₀)` influence function `φ` and i.i.d. observations
`Z n i` implies convergence in probability `psiHat n → ψ₀`. -/
theorem tendsto_prob_psiHat_of_asymptotic_linearity {Γ : Type*} [MeasurableSpace Γ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure Γ} [IsProbabilityMeasure P₀]
    {φ : Γ → ℝ} {ψ₀ : ℝ} {psiHat : ∀ n, Ω n → ℝ} {Z : ∀ n, Fin n → Ω n → Γ}
    (hφL2 : MemLp φ 2 P₀) (hφMean : ∫ z, φ z ∂P₀ = 0)
    (hZMeas : ∀ n i, Measurable (Z n i)) (hZLaw : ∀ n i, HasLaw (Z n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (Z n) (P n))
    (hLin : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
      |psiHat n ω - ψ₀ - (1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω)|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |psiHat n ω - ψ₀|}) atTop (𝓝 0) := by
  intro ε hε
  let φ' := hφL2.aestronglyMeasurable.mk φ
  have hφae : φ =ᵐ[P₀] φ' := hφL2.aestronglyMeasurable.ae_eq_mk
  have hφ'L2 : MemLp φ' 2 P₀ := hφL2.ae_eq hφae
  have hφ'Mean : ∫ z, φ' z ∂P₀ = 0 := (integral_congr_ae hφae.symm).trans hφMean
  have hS : Tendsto (fun n ↦ (P n).real {ω | ε / 2 ≤ |(1 / (n : ℝ)) *
      ∑ i : Fin n, φ (Z n i ω)|}) atTop (𝓝 0) := by
    have hLim : Tendsto (fun n : ℕ ↦ (∫ z, φ' z ^ 2 ∂P₀) / ((n : ℝ) * (ε / 2) ^ 2))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (∫ z, φ' z ^ 2 ∂P₀) / ((n : ℝ) * (ε / 2) ^ 2)) =
          fun n : ℕ ↦ ((∫ z, φ' z ^ 2 ∂P₀) / (ε / 2) ^ 2) * (n : ℝ)⁻¹ := by
        ext n; ring
      rw [heq]
      have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((∫ z, φ' z ^ 2 ∂P₀) / (ε / 2) ^ 2)
      rwa [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hMap : (P n).map (fun ω i ↦ Z n i ω) = Measure.pi fun _ : Fin n ↦ P₀ := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZMeas n i).aemeasurable).mp (hZIndep n)]
      congr 1; funext i; exact (hZLaw n i).map_eq
    have hae : ∀ᵐ ω ∂(P n), (1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω) =
        (1 / (n : ℝ)) * ∑ i : Fin n, φ' (Z n i ω) :=
      (ae_all_iff.mpr fun i ↦
        (⟨hZMeas n i, (hZLaw n i).map_eq⟩ : MeasurePreserving (Z n i) (P n) P₀
          ).quasiMeasurePreserving.ae hφae).mono
        fun ω hω ↦ by simp only [Finset.sum_congr rfl fun i _ ↦ hω i]
    have hSetEq : ({ω | ε / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω)|} : Set (Ω n)) =ᵐ[P n]
        {ω | ε / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ' (Z n i ω)|} :=
      hae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
    have hPiM : MeasurableSet {v : Fin n → Γ |
        ε / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ' (v i)|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          hφL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp (measurable_pi_apply i))))
    have hMeasEq : (P n) {ω | ε / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω)|} =
        (Measure.pi fun _ : Fin n ↦ P₀)
          {v | ε / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, φ' (v i)|} := by
      rw [measure_congr hSetEq, ← hMap,
        Measure.map_apply (measurable_pi_iff.2 (hZMeas n)) hPiM]
      rfl
    have hTail := meas_ge_avg_pi_le_div hn hφ'L2 hφ'Mean (half_pos hε)
    rw [measureReal_def, hMeasEq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hLin (ε / 2) (half_pos hε)).add hS)
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_le_add_of_subset (P n) fun ω hω ↦ ?_
  change ε ≤ |psiHat n ω - ψ₀| at hω
  let R : ℝ := psiHat n ω - ψ₀ - (1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω)
  let S : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, φ (Z n i ω)
  have hsplit : psiHat n ω - ψ₀ = R + S := by simp [R, S]
  rw [hsplit] at hω
  by_cases hSge : ε / 2 ≤ |S|
  · exact Or.inr hSge
  · left
    have hRge : ε / 2 ≤ |R| := by linarith [hω.trans (abs_add_le R S), not_le.mp hSge]
    have hsq1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    exact hRge.trans (le_mul_of_one_le_left (abs_nonneg R) hsq1)

/-- Test power consistency of the additive-inflation Sobol-CPI test under any alternative
`0 < totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus`, deduced from Theorem `\label{th:asymp_eff}`
(`sobolCpi_asymptotic_linearity`). -/
theorem sobolCpi_test_power_consistency {ι : Type*} [Fintype ι] {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {se : ∀ n, Ω n → ℝ}
    {zAlpha c : ℝ} {K : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m)
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmCpiL2 : ∀ n θ, MemLp (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
      mHatParam n θ (cpiSample j (νHatParam n θ) p.1.1 p.2) -
        m (cpiSample j (νHatParam n θ) p.1.1 p.2)) 2 (P₀.prod (P₀.map Prod.fst)))
    (hmCpiRate : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      √(∫ p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι,
        (mHatParam n (θHat n ω) (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2) -
          m (cpiSample j (νHatParam n (θHat n ω)) p.1.1 p.2)) ^ 2
        ∂(P₀.prod (P₀.map Prod.fst)))})
      atTop (𝓝 0))
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0))
    (hPhiL2 : MemLp (tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀) 2 P₀)
    (hAlt : 0 < totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus)
    (hse : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤
      sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
        (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2)})
      atTop (𝓝 1) := by
  have hLin := sobolCpi_asymptotic_linearity P j hnCal hInn hResL2 hmLip hmMinusMeas hmL2 hmMinusEq
    hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam hMeasLossFull hIntRed₀ hMeasRed₀ hIntRedParam
    hMeasLossRed hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep hθCalIndep hZMeas hZLaw hZIndep
    hCross hνDiffL2 hmCpiL2 hmCpiRate hA1Full hB1 hB2Full hA1Red hB2Red hB3 hnCalRate
  have hProb := tendsto_prob_psiHat_of_asymptotic_linearity P hPhiL2
    (integral_tsiInfluenceFunction_eq_zero ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀
      hIntRed₀ hIntFull₀)
    hZMeas hZLaw hZIndep hLin
  exact tendsto_power_one_sqrt_threshold_of_tendsto_prob P hAlt hProb hse

/-- Lipschitz `mHatParam` specialization of `sobolCpi_test_power_consistency`. -/
theorem sobolCpi_test_power_consistency_of_lipschitzWith {ι : Type*} [Fintype ι] {Ω Θ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure (EuclideanSpace ℝ ι × ℝ)}
    [IsProbabilityMeasure P₀] (j : ι) {ℓ : ℝ → ℝ → ℝ}
    {FFull FRed : Set (EuclideanSpace ℝ ι → ℝ)} {nCal : ℕ → ℕ} (hnCal : ∀ n, 1 ≤ nCal n)
    {θHat : ∀ n, Ω n → Θ n} {mHatParam : ∀ n, Θ n → EuclideanSpace ℝ ι → ℝ}
    {νHatParam : ∀ n, Θ n → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ ι}
    {ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ ι × ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    {mMinus ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {se : ∀ n, Ω n → ℝ}
    {zAlpha c : ℝ} {K K' : ℝ≥0}
    (hInn : HasAdditiveInnovation P₀ Prod.fst j ν)
    (hResL2 : MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j - ν (dropCoord j z.1)) 2 P₀)
    (hmLip : LipschitzWith K m) (hmHatLip : ∀ n θ, LipschitzWith K' (mHatParam n θ))
    (hmMinusMeas : Measurable mMinus) (hmL2 : MemLp (fun z ↦ m z.1) 2 P₀)
    (hmMinusEq : P₀[fun z ↦ m z.1 |
      MeasurableSpace.comap (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) inferInstance] =ᵐ[P₀]
      fun z ↦ mMinus (dropCoord j z.1))
    (hmF : ∀ n θ, mHatParam n θ ∈ FFull)
    (hRedF : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι),
      sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal ∈ FRed)
    (hIntFull₀ : Integrable (fun z ↦ ℓ (m z.1) z.2) P₀)
    (hMeasFull₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (m z.1) z.2))
    (hIntFullParam : ∀ n θ, Integrable (fun z ↦ ℓ (mHatParam n θ z.1) z.2) P₀)
    (hMeasLossFull : ∀ n, Measurable (fun q : Θ n × (EuclideanSpace ℝ ι × ℝ) ↦
      ℓ (mHatParam n q.1 q.2.1) q.2.2))
    (hIntRed₀ : Integrable (fun z ↦ ℓ (mMinus (dropCoord j z.1)) z.2) P₀)
    (hMeasRed₀ : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ ℓ (mMinus (dropCoord j z.1)) z.2))
    (hIntRedParam : ∀ n θ (xCal : Fin (nCal n) → EuclideanSpace ℝ ι), Integrable (fun z ↦
      ℓ (sobolCpiReducedPred j (mHatParam n θ) (νHatParam n θ) xCal z.1) z.2) P₀)
    (hMeasLossRed : ∀ n, Measurable (fun q : (Θ n × (Fin (nCal n) → EuclideanSpace ℝ ι)) ×
      (EuclideanSpace ℝ ι × ℝ) ↦
        ℓ (sobolCpiReducedPred j (mHatParam n q.1.1) (νHatParam n q.1.1) q.1.2 q.2.1) q.2.2))
    (hθ : ∀ n, Measurable (θHat n))
    (hMeas_mHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ ι ↦ mHatParam n q.1 q.2))
    (hMeas_νHat : ∀ n, Measurable (fun q : Θ n × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      νHatParam n q.1 q.2))
    (hCalMeas : ∀ n k, Measurable (XCal n k))
    (hCalLaw : ∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n))
    (hCalIndep : ∀ n, iIndepFun (XCal n) (P n))
    (hθCalIndep : ∀ n, IndepFun (θHat n) (fun ω k ↦ XCal n k ω) (P n))
    (hZMeas : ∀ n i, Measurable (ZTest n i)) (hZLaw : ∀ n i, HasLaw (ZTest n i) P₀ (P n))
    (hZIndep : ∀ n, iIndepFun (ZTest n) (P n))
    (hCross : ∀ n, IndepFun (fun ω ↦ (θHat n ω, fun k ↦ XCal n k ω)) (fun ω i ↦ ZTest n i ω) (P n))
    (hνDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦
      νHatParam n θ (dropCoord j z.1) - ν (dropCoord j z.1)) 2 P₀)
    (hmDiffL2 : ∀ n θ, MemLp (fun z : EuclideanSpace ℝ ι × ℝ ↦ mHatParam n θ z.1 - m z.1) 2 P₀)
    (hA1Full : HasSecondOrderLossOptimality ℓ FFull P₀ (fun d ↦ l2PredDist P₀ d 0) m)
    (hB1 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hB2Full : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ mHatParam n (θHat n ω)) m)
    (hA1Red : HasSecondOrderLossOptimality ℓ FRed P₀ (fun d ↦ l2PredDist P₀ d 0)
      (fun x ↦ mMinus (dropCoord j x)))
    (hB2Red : HasWeakInfluenceConsistency P ℓ P₀ (fun n ω ↦ sobolCpiReducedPred j
      (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω)) (fun k ↦ XCal n k ω))
      (fun x ↦ mMinus (dropCoord j x)))
    (hB3 : HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
      (fun n ω x ↦ νHatParam n (θHat n ω) (dropCoord j x)) (fun x ↦ ν (dropCoord j x)))
    (hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0))
    (hPhiL2 : MemLp (tsiInfluenceFunction ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀) 2 P₀)
    (hAlt : 0 < totalSobolIndex P₀ Prod.fst Prod.snd j ℓ m mMinus)
    (hse : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |se n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | zAlpha * se n ω + c / Real.sqrt (n : ℝ) ≤
      sobolCpiEstimator j ℓ (mHatParam n (θHat n ω)) (νHatParam n (θHat n ω))
        (fun i ↦ (ZTest n i ω).1) (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2)})
      atTop (𝓝 1) := by
  have hLin := sobolCpi_asymptotic_linearity_of_lipschitzWith P j hnCal hInn hResL2 hmLip hmHatLip
    hmMinusMeas hmL2 hmMinusEq hmF hRedF hIntFull₀ hMeasFull₀ hIntFullParam hMeasLossFull hIntRed₀
    hMeasRed₀ hIntRedParam hMeasLossRed hθ hMeas_mHat hMeas_νHat hCalMeas hCalLaw hCalIndep
    hθCalIndep hZMeas hZLaw hZIndep hCross hνDiffL2 hmDiffL2 hA1Full hB1 hB2Full hA1Red hB2Red hB3
    hnCalRate
  have hProb := tendsto_prob_psiHat_of_asymptotic_linearity P hPhiL2
    (integral_tsiInfluenceFunction_eq_zero ℓ m (fun x ↦ mMinus (dropCoord j x)) P₀
      hIntRed₀ hIntFull₀)
    hZMeas hZLaw hZIndep hLin
  exact tendsto_power_one_sqrt_threshold_of_tendsto_prob P hAlt hProb hse

end SobolCpiPower

/-! ### 4. Concrete intended-domain witnesses on Gaussian measures -/

section ConcreteWitness

/-- Non-degenerate Gaussian witness (`P := gaussianReal 0 1`, `zAlpha := 2`, `c := 1`) exhibiting
all four inference and MSE plug-in variance theorems simultaneously with positive `zAlpha`, positive
`c`, and strictly positive variances. -/
theorem gaussianReal_inference_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let zAlpha : ℝ := 2
    let c : ℝ := 1
    let fFull : ℝ → ℝ := fun x ↦ 2 * x
    let fRed : ℝ → ℝ := fun _ ↦ 0
    let z : Fin 3 → ℝ × ℝ := ![(-1, -2), (0, 1), (2, 4)]
    let ψNull : ℕ → ℝ → ℝ := fun n x ↦ x / ((n : ℝ) + 1)
    let ψPos : ℕ → ℝ → ℝ := fun n x ↦ x ^ 2 / ((n : ℝ) + 1) ^ 2
    let ψAlt : ℕ → ℝ → ℝ := fun n x ↦ 1 + x / ((n : ℝ) + 1)
    let se : ℕ → ℝ → ℝ := fun n x ↦ |x| / ((n : ℝ) + 1)
    0 < zAlpha ∧ 0 < c ∧
      pluginInfluenceVar (fun pred y ↦ (y - pred) ^ 2) fFull fRed z =
        ProbabilityTheory.sampleVariance
          (fun i ↦ ((z i).2 - fRed (z i).1) ^ 2 - ((z i).2 - fFull (z i).1) ^ 2) ∧
      0 < pluginInfluenceVar (fun pred y ↦ (y - pred) ^ 2) fFull fRed z ∧
      (∀ n, 0 < variance (ψNull n) P) ∧
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / Real.sqrt (n : ℝ) ≤ ψNull n x})
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ψPos n x})
        atTop (𝓝 0) ∧
      (∀ n, 0 < variance (ψAlt n) P) ∧
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / Real.sqrt (n : ℝ) ≤ ψAlt n x})
        atTop (𝓝 1) := by
  intro P zAlpha c fFull fRed z ψNull ψPos ψAlt se
  have hid2 : MemLp (id : ℝ → ℝ) 2 P := memLp_id_gaussianReal 2
  have hplug := pluginInfluenceVar_mse_eq_sampleVariance fFull fRed z
  have hplug_pos : 0 < pluginInfluenceVar (fun pred y ↦ (y - pred) ^ 2) fFull fRed z := by
    rw [hplug, ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
      ProbabilityTheory.sampleMean_def]
    dsimp only
    simp only [Fin.sum_univ_three, Fintype.card_fin]
    norm_num [z, fFull, fRed]
  have hnull_var : ∀ n, variance (ψNull n) P = ((n : ℝ) + 1) ^ (-2 : ℤ) := fun n ↦ by
    have hfun : ψNull n = fun x ↦ ((n : ℝ) + 1)⁻¹ * x := by
      ext x; simp [ψNull, div_eq_inv_mul]
    rw [hfun, variance_const_mul, variance_fun_id_gaussianReal]
    norm_num [zpow_neg]
  have hnull_pos : ∀ n, 0 < variance (ψNull n) P := fun n ↦ by rw [hnull_var]; positivity
  have hnull_mem : ∀ n, MemLp (ψNull n) 2 P := fun n ↦ by
    have hfun : ψNull n = fun x ↦ ((n : ℝ) + 1)⁻¹ * x := by
      ext x; simp [ψNull, div_eq_inv_mul]
    rw [hfun]
    exact hid2.const_mul _
  have hnull_cheb :
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / Real.sqrt (n : ℝ) ≤ ψNull n x})
        atTop (𝓝 0) := by
    refine tendsto_typeI_error_chebyshev_of_rpow (zAlpha := zAlpha) (c := c) (γ := 2)
      (by norm_num [zAlpha]) (by norm_num [c]) (by norm_num)
      (fun n ↦ ae_of_all P fun x ↦ div_nonneg (abs_nonneg x) (by positivity))
      hnull_mem ⟨1, zero_le_one, ?_⟩ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hnull_var, zpow_neg, zpow_two, ← sq, inv_eq_one_div]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle : (n : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_two]; gcongr; linarith
      gcongr
    · have hm0 : ∀ n, ∫ x, ψNull n x ∂P = 0 := fun n ↦ by
        have hfun : ψNull n = fun x ↦ ((n : ℝ) + 1)⁻¹ * x := by
          ext x; simp [ψNull, div_eq_inv_mul]
        rw [hfun, integral_const_mul, integral_id_gaussianReal, mul_zero]
      simp only [hm0, max_self, mul_zero]
      exact tendsto_const_nhds
  have hsq_exp : ∫ x : ℝ, x ^ 2 ∂P = 1 := by
    simpa [P] using (variance_eq_sub (μ := P) hid2).symm
  have hpos_markov :
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ψPos n x})
        atTop (𝓝 0) := by
    refine tendsto_typeI_error_markov_of_rpow (zAlpha := zAlpha) (c := c) (r := 2) (γ := 3 / 2)
      (by norm_num [zAlpha]) (by norm_num [c]) (by norm_num)
      (fun n ↦ ae_of_all P fun x ↦ div_nonneg (abs_nonneg x) (by positivity))
      (fun n ↦ ae_of_all P fun x ↦ div_nonneg (sq_nonneg x) (sq_nonneg _))
      (fun n ↦ by
        have hfun : ψPos n = fun x ↦ (((n : ℝ) + 1) ^ 2)⁻¹ * x ^ 2 := by
          ext x; simp [ψPos, div_eq_inv_mul]
        rw [hfun]
        exact hid2.integrable_sq.const_mul _)
      ⟨1, zero_le_one, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfun : ψPos n = fun x ↦ (((n : ℝ) + 1) ^ 2)⁻¹ * x ^ 2 := by
      ext x; simp [ψPos, div_eq_inv_mul]
    rw [hfun, integral_const_mul, hsq_exp, mul_one, inv_eq_one_div]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (n : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Real.rpow_two]; gcongr; linarith
    gcongr
  have halt_pos : ∀ n, 0 < variance (ψAlt n) P := fun n ↦ by
    have hfun : ψAlt n = fun x ↦ ψNull n x + 1 := by ext x; simp [ψAlt, ψNull, add_comm]
    rw [hfun, variance_add_const ((hnull_mem n).aestronglyMeasurable) 1]
    exact hnull_pos n
  have halt_pow :
      Tendsto (fun n ↦ P.real {x | zAlpha * se n x + c / Real.sqrt (n : ℝ) ≤ ψAlt n x})
        atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hψae : ∀ᵐ x ∂P, Tendsto (fun n ↦ ψAlt n x) atTop (𝓝 1) := ae_of_all P fun x ↦ by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + x * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + x * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul x)
      simpa [ψAlt, div_eq_mul_inv, mul_zero, add_zero] using h0
    have hseae : ∀ᵐ x ∂P, Tendsto (fun n ↦ se n x) atTop (𝓝 0) := ae_of_all P fun x ↦ by
      simpa [se, div_eq_mul_inv, mul_zero] using hinv.const_mul |x|
    have him := tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (by fun_prop : AEMeasurable (se n) P).aestronglyMeasurable) hseae
    have hse_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {x | ε ≤ |se n x|}) atTop (𝓝 0) :=
      fun ε hε ↦ by
        simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
          (tendstoInMeasure_iff_measureReal_norm.mp him) ε hε
    simpa only [c] using
      tendsto_power_one_sqrt_threshold (zAlpha := zAlpha) (c := 1) zero_lt_one hψae hse_prob
  exact ⟨by norm_num, by norm_num, hplug, hplug_pos, hnull_pos, hnull_cheb, hpos_markov,
    halt_pos, halt_pow⟩

/-- Non-degenerate product-Gaussian witness for `variance_empiricalMean_eq_inv_mul`: for `n = 3`
i.i.d. standard Gaussian coordinates on `Fin 3 → ℝ`, the sample mean has variance `1 / 3`. -/
theorem gaussianReal_empiricalMean_variance_witness :
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    let Z : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω i
    variance (fun ω ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3, Z i ω) P = 1 / 3 := by
  intro P Z
  have hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P := fun i j hij ↦
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij
  have hmp : ∀ i : Fin 3, MeasurePreserving (Z i) P (gaussianReal 0 1) :=
    fun i ↦ measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) i
  have hident : ∀ i : Fin 3, IdentDistrib (Z i) (Z ⟨0, by decide⟩) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply _).aemeasurable,
      by rw [(hmp i).map_eq, (hmp _).map_eq]⟩
  have hmem : MemLp (Z ⟨0, by decide⟩) 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp _)
  have hscale := variance_empiricalMean_eq_inv_mul (n := 3) (by decide) hindep hident hmem
  push_cast at hscale
  have hvar0 : variance (Z 0) P = 1 := by
    change variance (id ∘ Z 0) P = 1
    rw [← variance_map aemeasurable_id (measurable_pi_apply _).aemeasurable, (hmp _).map_eq,
      variance_id_gaussianReal]
    norm_num
  rw [hscale, hvar0]
  norm_num

end ConcreteWitness

end Papers.arxiv_2501_17520

end
