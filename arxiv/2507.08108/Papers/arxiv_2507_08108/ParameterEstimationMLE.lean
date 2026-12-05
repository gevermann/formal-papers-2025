module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.ParameterEstimationConsistency
public import «Papers».arxiv_2507_08108.ParameterEstimationNormality

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Score Estimator and Exact MLE Asymptotic Normality (`arXiv:2507.08108v1`)

This module establishes asymptotic normality for general Mallows score estimators and for the
exact maximum likelihood estimator (Section 2.2–2.3 and Appendix B.2 of `arXiv:2507.08108v1`) under
standard Lean axioms:

1. **Master Z-estimator / score asymptotic normality**:
   * `tendstoInDistribution_mallowsScoreEstimator_of_mem_prob`,
     `tendstoInDistribution_mallowsScoreEstimator`, and
     `tendstoInDistribution_mallowsScoreEstimator_knownSigma`: any consistent estimator
     sequence $\hat{\theta}_m$ satisfying $\sqrt{m}\, \Psi_m(\hat{\theta}_m; \hat{\sigma}_m)
     \xrightarrow{P} 0$ on a compact $\Theta \subseteq (0, \infty)^2$ with $\hat{\sigma}_m =
     \sigma_0$ eventually a.s. satisfies $\sqrt{m}\,(\hat{\theta}_m - \theta_0) \xrightarrow{d}
     \mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$.
2. **Exact MLE consistency and asymptotic normality (Theorem 2.4(2))**:
   * `tendstoInDistribution_mallowsMLE` and `tendstoInDistribution_mallowsMLE_knownSigma`: when
     $n \ge 3$, $\theta_0 = (\alpha_0, \beta_0) \in \mathrm{int}(\Theta)$ for compact
     $\Theta \subseteq (0, \infty)^2$, $\hat{\sigma}_m = \sigma_0$ eventually a.s., and
     $\hat{\theta}_m$ is eventually a.s. an empirical maximizer of `mallowsEmpiricalLogLik` on
     $\Theta$, $\hat{\theta}_m \to \theta_0$ a.s. and
     $\sqrt{m}\,(\hat{\theta}_m - \theta_0) \xrightarrow{d}
     \mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$.
3. **Reusable helper API for `ParameterEstimation.lean`**:
   * `padPermSeq'`, `mallowsEmpiricalLogLik_eq_prefix`, `mallowsEmpiricalScore_eq_prefix'`,
     `mleArgmax`, `mleArgmax_spec`, and `continuousOn_mallowsEmpiricalScore'`.

## Main declarations

* `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsScoreEstimator_of_mem_prob`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsScoreEstimator`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsScoreEstimator_knownSigma`.
* `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsMLE`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsMLE_knownSigma`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`, Section 2.3 (`text/mle.tex`, Theorem `\label{thm:main_mle}`
Part 2, lines 143–166) and Appendix B.2 (`text/appendix.tex`, lines 627–690).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Master Score Asymptotic Normality -/

private lemma mallowsEmpiricalNegGrad_norm_le {n m : ℕ} (t : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) {b_max : ℝ} (_ : 0 ≤ b_max) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ1 : |θ 1| ≤ b_max) :
    ‖mallowsEmpiricalNegGrad n m t σ θ‖ ≤
      (2 * max b_max 1) * ‖mallowsEmpiricalScore n m t σ θ‖ := by
  let v := mallowsEmpiricalScore n m t σ θ
  have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hnorm_sum : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ |w 0| + |w 1| := fun w ↦ by
    calc ‖w‖ = √(|w 0| ^ 2 + |w 1| ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ √((|w 0| + |w 1|) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)])
      _ = |w 0| + |w 1| := Real.sqrt_sq (by positivity)
  have h0 : |mallowsEmpiricalNegGrad n m t σ θ 0| ≤ max b_max 1 * ‖v‖ := by
    rw [mallowsEmpiricalNegGrad_zero, abs_mul, abs_neg]
    exact mul_le_mul (hθ1.trans (le_max_left b_max 1)) hv1 (abs_nonneg _)
      (le_max_of_le_right zero_le_one)
  have h1 : |mallowsEmpiricalNegGrad n m t σ θ 1| ≤ max b_max 1 * ‖v‖ := by
    rw [mallowsEmpiricalNegGrad_one, abs_neg]
    exact le_trans hv0 (le_mul_of_one_le_left (norm_nonneg _) (le_max_right b_max 1))
  calc ‖mallowsEmpiricalNegGrad n m t σ θ‖
      ≤ |mallowsEmpiricalNegGrad n m t σ θ 0| + |mallowsEmpiricalNegGrad n m t σ θ 1| :=
        hnorm_sum _
    _ ≤ max b_max 1 * ‖v‖ + max b_max 1 * ‖v‖ := add_le_add h0 h1
    _ = (2 * max b_max 1) * ‖v‖ := by ring

private lemma tendsto_measureReal_negGrad_of_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} {Θ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_hat m ω ∉ Θ}) atTop (𝓝 0))
    (hZ : ∀ c : ℝ, 0 < c → Tendsto (fun (m : ℕ) ↦
      P.real {ω | c ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun (m : ℕ) ↦
      P.real {ω | c ≤ ‖√(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0) := by
  obtain ⟨_, _, b_min, b_max, _, _, hb_min, hb_le, hΘ_B, _, _, _⟩ :=
    exists_compact_convex_box_superset hΘ hΘ_sub
  let C : ℝ := 2 * max b_max 1
  have hb_nn : 0 ≤ b_max := (hb_min.trans_le hb_le).le
  have hC_pos : 0 < C := by positivity
  have hc_div : 0 < c / C := div_pos hc hC_pos
  have hsub (m : ℕ) :
      {ω | c ≤ ‖√(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖} ⊆
      {ω | θ_hat m ω ∉ Θ} ∪
        {ω | c / C ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_hat m ω)‖} := by
    intro ω hω
    by_cases hmem : θ_hat m ω ∈ Θ
    · right
      have hθ1 : |θ_hat m ω 1| ≤ b_max :=
        abs_le.mpr ⟨by linarith [hb_min, (hΘ_B hmem).2.2.1], (hΘ_B hmem).2.2.2⟩
      have hbound := mallowsEmpiricalNegGrad_norm_le (m := m) (fun k ↦ πs k ω) (σ_hat m ω)
        hb_nn hθ1
      have hscaled : ‖√(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_hat m ω)‖ ≤
          C * ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω)‖ := by
        rw [norm_smul, norm_smul]
        calc ‖√(m : ℝ)‖ * ‖mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω)‖
            ≤ ‖√(m : ℝ)‖ * (C * ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
                (θ_hat m ω)‖) :=
              mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
          _ = C * (‖√(m : ℝ)‖ * ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
                (θ_hat m ω)‖) := by ring
      have hω' : c ≤ ‖√(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_hat m ω)‖ := hω
      exact (div_le_iff₀' hC_pos).mpr (hω'.trans hscaled)
    · exact Or.inl hmem
  have hsum : Tendsto (fun (m : ℕ) ↦ P.real {ω | θ_hat m ω ∉ Θ} +
      P.real {ω | c / C ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hmem_prob.add (hZ (c / C) hc_div)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
  exact (measureReal_mono (hsub m)).trans (measureReal_union_le _ _)

/-- **Master score asymptotic normality** (assuming asymptotic membership in probability in `Θ`):
for $n \ge 3$, compact $\Theta \subseteq (0, \infty)^2$ with $\theta_0 = (\alpha_0, \beta_0) \in
\Theta$, i.i.d. samples `πs`, central ranking estimators $\hat{\sigma}_m = \sigma_0$ eventually
a.s., and a consistent estimator sequence $\hat{\theta}_m$ with `P.real {ω | θ_hat m ω ∉ Θ} → 0`
and $\sqrt{m}\,\Psi_m(\hat{\theta}_m; \hat{\sigma}_m) \xrightarrow{P} 0$,
$\sqrt{m}\,(\hat{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$. -/
theorem tendstoInDistribution_mallowsScoreEstimator_of_mem_prob {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_hat m ω ∉ Θ}) atTop (𝓝 0))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hZ_score : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_information_equality_multivariateGaussian
    (posDef_mallowsFisherMatrix hn hα₀ hβ₀)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (mallowsPopNegGrad_self n α₀ β₀)
    (hasStrictFDerivAt_mallowsPopNegGrad_self n hα₀).hasFDerivAt
    hθ_meas hθ_cons
    (fun _ hc ↦ tendsto_measureReal_negGrad_of_score hΘ hΘ_sub hmem_prob hZ_score hc)
    (fun _ hε ↦ tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob hindep hident
      hπ_meas hσ hσ_meas hΘ hΘ_sub hθ₀ θ_hat hmem_prob hε)
    (tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad hindep hident hπ_meas hσ hσ_meas HasLaw.id)
    HasLaw.id hW

/-- **Master score asymptotic normality** when $\hat{\theta}_m \in \Theta$ eventually almost
surely. -/
theorem tendstoInDistribution_mallowsScoreEstimator {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, θ_hat m ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hZ_score : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_hat m ω ∉ Θ}) atTop (𝓝 0) := by
    have hmeas_not : ∀ m, NullMeasurableSet {ω | θ_hat m ω ∉ Θ} P := fun m ↦
      ((hθ_meas m).nullMeasurable hΘ.isClosed.measurableSet).compl
    let C : ℕ → Set Ω := fun m ↦ ⋃ k ≥ m, {ω | θ_hat k ω ∉ Θ}
    have hC_meas : ∀ m, NullMeasurableSet (C m) P := fun m ↦
      NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hmeas_not k
    have hC_anti : Antitone C := fun i j hij ω hω ↦ by
      obtain ⟨k, hk, hkne⟩ := Set.mem_iUnion₂.mp hω
      exact Set.mem_iUnion₂.mpr ⟨k, hij.trans hk, hkne⟩
    have hInter_zero : P (⋂ m : ℕ, C m) = 0 := by
      have hsub : (⋂ m : ℕ, C m) ⊆ {ω | ¬ ∀ᶠ m : ℕ in atTop, θ_hat m ω ∈ Θ} := by
        intro ω hω hev
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        obtain ⟨k, hkN, hkne⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
        exact hkne (hN k hkN)
      exact measure_mono_null hsub (ae_iff.mp hmem)
    have hC_lim : Tendsto (fun m ↦ P (C m)) atTop (𝓝 0) := by
      rw [← hInter_zero]
      exact tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P (C 0)⟩
    have hC_real : Tendsto (fun m ↦ P.real (C m)) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC_lim
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono ?_) hC_real
    intro ω hω
    exact Set.mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩
  exact tendstoInDistribution_mallowsScoreEstimator_of_mem_prob hn hα₀ hβ₀ hindep hident hπ_meas
    hσ hσ_meas hΘ hΘ_sub hθ₀ θ_hat hθ_meas hmem_prob hθ_cons hZ_score hW

/-- Known-$\sigma_0$ specialization of `tendstoInDistribution_mallowsScoreEstimator`. -/
theorem tendstoInDistribution_mallowsScoreEstimator_knownSigma {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, θ_hat m ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hZ_score : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) σ₀
        (θ_hat m ω)‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_mallowsScoreEstimator hn hα₀ hβ₀ hindep hident hπ_meas
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun _ ↦ measurable_const) hΘ hΘ_sub hθ₀ θ_hat hθ_meas hmem hθ_cons hZ_score hW

/-! ### 2. Prefix Helpers, Measurability, and Continuity for Exact MLEs -/

/-- Continuity of `mallowsEmpiricalLogLik n m t σ` on `mallowsParamSpace`. -/
theorem continuousOn_mallowsEmpiricalLogLik {n : ℕ} (m : ℕ) (t : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    ContinuousOn (mallowsEmpiricalLogLik n m t σ) mallowsParamSpace := fun _ hθ ↦
  (hasStrictFDerivAt_mallowsEmpiricalLogLik n m t σ hθ.1).continuousAt.continuousWithinAt

/-- Pad a length-`m` sample tuple `Fin m → Equiv.Perm (Fin n)` by `1` beyond index `m`. -/
def padPermSeq' {n : ℕ} (m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  if hk : k < m then t ⟨k, hk⟩ else 1

/-- Prefix agreement for `mallowsEmpiricalLogLik`. -/
theorem mallowsEmpiricalLogLik_eq_prefix {n : ℕ} (m : ℕ) (t₁ t₂ : ℕ → Equiv.Perm (Fin n))
    (hagree : ∀ k < m, t₁ k = t₂ k) (σ : Equiv.Perm (Fin n))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalLogLik n m t₁ σ θ = mallowsEmpiricalLogLik n m t₂ σ θ := by
  simp only [mallowsEmpiricalLogLik_def]
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]]

/-- Prefix agreement for `mallowsEmpiricalScore`. -/
theorem mallowsEmpiricalScore_eq_prefix' {n : ℕ} (m : ℕ) (t₁ t₂ : ℕ → Equiv.Perm (Fin n))
    (hagree : ∀ k < m, t₁ k = t₂ k) (σ : Equiv.Perm (Fin n))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalScore n m t₁ σ θ = mallowsEmpiricalScore n m t₂ σ θ := by
  have hd : ∑ k ∈ Finset.range m, mallowsDist (θ 0) (t₁ k) σ =
      ∑ k ∈ Finset.range m, mallowsDist (θ 0) (t₂ k) σ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]
  have hdd : ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (t₁ k) σ =
      ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (t₂ k) σ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]
  rw [mallowsEmpiricalScore_def, mallowsEmpiricalScore_def, hd, hdd]

/-- Deterministic maximizer of `mallowsEmpiricalLogLik n m (padPermSeq' m t) σ` on compact
`Θ ⊆ mallowsParamSpace`. -/
noncomputable def mleArgmax {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin 2))) (hΘ : IsCompact Θ)
    (hΘ_sub : Θ ⊆ mallowsParamSpace) (hΘ_ne : Θ.Nonempty) (m : ℕ)
    (t : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  (hΘ.exists_isMaxOn hΘ_ne
    ((continuousOn_mallowsEmpiricalLogLik m (padPermSeq' m t) σ).mono hΘ_sub)).choose

/-- Optimality specification of `mleArgmax`. -/
theorem mleArgmax_spec {n : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin 2))) (hΘ : IsCompact Θ)
    (hΘ_sub : Θ ⊆ mallowsParamSpace) (hΘ_ne : Θ.Nonempty) (m : ℕ)
    (t : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (padPermSeq' m t) σ)
      (mleArgmax Θ hΘ hΘ_sub hΘ_ne m t σ) :=
  (hΘ.exists_isMaxOn hΘ_ne
    ((continuousOn_mallowsEmpiricalLogLik m (padPermSeq' m t) σ).mono hΘ_sub)).choose_spec

/-- Continuity of `mallowsEmpiricalScore n m t σ` on `mallowsParamSpace`. -/
theorem continuousOn_mallowsEmpiricalScore' {n : ℕ} (m : ℕ) (t : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    ContinuousOn (mallowsEmpiricalScore n m t σ) mallowsParamSpace := by
  have hcont_d : ∀ π τ : Equiv.Perm (Fin n),
      ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDist (θ 0) π τ)
        mallowsParamSpace := fun π τ _ hθ ↦
    (hasStrictFDerivAt_comp_mallowsProj_zero
      (hasStrictDerivAt_mallowsDist hθ.1 π τ)).continuousAt.continuousWithinAt
  have hcont_dd : ∀ π τ : Equiv.Perm (Fin n),
      Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDerivDist (θ 0) π τ) := fun π τ ↦ by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    exact (hasStrictFDerivAt_comp_mallowsProj_zero
      (hasStrictDerivAt_mallowsDerivDist (θ 0) π τ)).continuousAt
  have hcont_w : ∀ π τ : Equiv.Perm (Fin n),
      ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsWeight (θ 0) (θ 1) π τ)
        mallowsParamSpace := fun π τ ↦
    Real.continuous_exp.comp_continuousOn
      ((mallowsProj 1).continuous.continuousOn.neg.mul (hcont_d π τ))
  have hcont_Z : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      mallowsPartition n (θ 0) (θ 1) 1) mallowsParamSpace := by
    simp_rw [mallowsPartition_def]
    exact continuousOn_finsetSum Finset.univ fun π _ ↦ hcont_w π 1
  have hcont0 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      mallowsEmpiricalScore n m t σ θ 0) mallowsParamSpace := by
    have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsEmpiricalScore n m t σ θ 0) =
        fun θ ↦ -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (t k) σ) +
          ∑ π : Equiv.Perm (Fin n),
            (mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
              mallowsDist (θ 0) π 1 := by
      ext θ
      rw [mallowsEmpiricalScore_zero, integral_mallowsDist_eq_one n (θ 0) (θ 0) (θ 1) σ,
        integral_mallowsMeasure]
    rw [hfn]
    refine (ContinuousOn.mul continuousOn_const
        (continuousOn_finsetSum (Finset.range m) fun k _ ↦ hcont_d (t k) σ)).neg.add
      (continuousOn_finsetSum Finset.univ fun π _ ↦
        ((hcont_w π 1).div hcont_Z fun θ _ ↦ mallowsPartition_ne_zero n (θ 0) (θ 1) 1).mul
          (hcont_d π 1))
  have hcont1 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      mallowsEmpiricalScore n m t σ θ 1) mallowsParamSpace := by
    have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsEmpiricalScore n m t σ θ 1) =
        fun θ ↦ -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (t k) σ) +
          ∑ π : Equiv.Perm (Fin n),
            (mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
              mallowsDerivDist (θ 0) π 1 := by
      ext θ
      rw [mallowsEmpiricalScore_one, integral_mallowsDerivDist_eq_one n (θ 0) (θ 0) (θ 1) σ,
        integral_mallowsMeasure]
    rw [hfn]
    refine (ContinuousOn.mul continuousOn_const
        (continuousOn_finsetSum (Finset.range m) fun k _ ↦
          (hcont_dd (t k) σ).continuousOn)).neg.add
      (continuousOn_finsetSum Finset.univ fun π _ ↦
        ((hcont_w π 1).div hcont_Z fun θ _ ↦ mallowsPartition_ne_zero n (θ 0) (θ 1) 1).mul
          (hcont_dd π 1).continuousOn)
  have hfn : mallowsEmpiricalScore n m t σ =
      fun θ ↦ mallowsEmpiricalScore n m t σ θ 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        mallowsEmpiricalScore n m t σ θ 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun θ ↦ (mallowsParam_eta (mallowsEmpiricalScore n m t σ θ)).symm.trans
      (mallowsParam_eq_smul_single _ _)
  rw [hfn]
  exact (hcont0.smul continuousOn_const).add (hcont1.smul continuousOn_const)

private lemma measurable_piecewise_of_continuousOn_closed {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → EuclideanSpace ℝ (Fin 2) → β} (hf : ∀ a, ContinuousOn (f a) K) (b₀ : β)
    [DecidablePred (· ∈ K)] :
    Measurable fun q : α × EuclideanSpace ℝ (Fin 2) ↦ if q.2 ∈ K then f q.1 q.2 else b₀ := by
  have h1 : ∀ a : α, Measurable fun θ : EuclideanSpace ℝ (Fin 2) ↦
      if θ ∈ K then f a θ else b₀ := fun a ↦ by
    have hrest : K.domRestrict (fun θ ↦ if θ ∈ K then f a θ else b₀) = K.domRestrict (f a) := by
      ext ⟨θ, hθ⟩
      simp [Set.domRestrict_apply, hθ]
    have hcrest : Kᶜ.domRestrict (fun θ ↦ if θ ∈ K then f a θ else b₀) = fun _ ↦ b₀ := by
      ext ⟨θ, hθ⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd h ((Set.mem_compl_iff K θ).mp hθ)
    refine measurable_of_restrict_of_restrict_compl hK.isClosed.measurableSet ?_ ?_
    · rw [hrest]
      exact (continuousOn_iff_continuous_domRestrict.mp (hf a)).measurable
    · rw [hcrest]
      exact measurable_const
  intro s hs
  have hpre : (fun q : α × EuclideanSpace ℝ (Fin 2) ↦ if q.2 ∈ K then f q.1 q.2 else b₀) ⁻¹' s =
      ⋃ a : α, ({a} : Set α) ×ˢ ((fun θ ↦ if θ ∈ K then f a θ else b₀) ⁻¹' s) := by
    ext ⟨a, θ⟩
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.of_discrete).prod (h1 a hs)

private lemma tendsto_measureReal_not_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hΘ_ne : Θ.Nonempty) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω)) :
    Tendsto (fun m ↦ P.real {ω |
      ¬ IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω)}) atTop (𝓝 0) := by
  classical
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin n)) := fun m ω k ↦ πs k.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun k ↦ hπ_meas k.val
  let supValFun : (m : ℕ) → (Fin m → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) → ℝ := fun m p ↦
    mallowsEmpiricalLogLik n m (padPermSeq' m p.1) p.2 (mleArgmax Θ hΘ hΘ_sub hΘ_ne m p.1 p.2)
  let supVal : ℕ → Ω → ℝ := fun m ω ↦ supValFun m (pack m ω, σ_hat m ω)
  let estVal : ℕ → Ω → ℝ := fun m ω ↦
    if θ_hat m ω ∈ Θ then
      mallowsEmpiricalLogLik n m (padPermSeq' m (pack m ω)) (σ_hat m ω) (θ_hat m ω)
    else 0
  have hsup_meas : ∀ m, AEMeasurable (supVal m) P := fun m ↦
    ((Measurable.of_discrete : Measurable (supValFun m)).comp
      ((hpack_meas m).prodMk (hσ_meas m))).aemeasurable
  have hest_meas : ∀ m, AEMeasurable (estVal m) P := fun m ↦
    (measurable_piecewise_of_continuousOn_closed hΘ
      (fun p : (Fin m → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) ↦
        (continuousOn_mallowsEmpiricalLogLik m (padPermSeq' m p.1) p.2).mono hΘ_sub)
      (0 : ℝ)).comp_aemeasurable
      (((hpack_meas m).prodMk (hσ_meas m)).aemeasurable.prodMk (hθ_meas m))
  have hmax_iff : ∀ m ω,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω) ↔ θ_hat m ω ∈ Θ ∧ supVal m ω ≤ estVal m ω := fun m ω ↦ by
    have heq : ∀ θ, mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω) θ =
        mallowsEmpiricalLogLik n m (padPermSeq' m (pack m ω)) (σ_hat m ω) θ := fun θ ↦
      mallowsEmpiricalLogLik_eq_prefix m _ _ (fun k hk ↦ by simp [padPermSeq', pack, hk]) _ θ
    constructor
    · rintro ⟨hmem, hle⟩
      refine ⟨hmem, ?_⟩
      have hest : estVal m ω =
          mallowsEmpiricalLogLik n m (padPermSeq' m (pack m ω)) (σ_hat m ω) (θ_hat m ω) :=
        ite_eq_left_of_eq_true _ _ (eq_true hmem)
      rw [hest, ← heq]
      dsimp only [supVal, supValFun]
      rw [← heq]
      exact hle _ (mleArgmax_spec Θ hΘ hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)).1
    · rintro ⟨hmem, hle⟩
      refine ⟨hmem, fun θ hθ ↦ ?_⟩
      have hest : estVal m ω =
          mallowsEmpiricalLogLik n m (padPermSeq' m (pack m ω)) (σ_hat m ω) (θ_hat m ω) :=
        ite_eq_left_of_eq_true _ _ (eq_true hmem)
      rw [hest] at hle
      rw [heq θ, heq (θ_hat m ω)]
      exact ((mleArgmax_spec Θ hΘ hΘ_sub hΘ_ne m (pack m ω) (σ_hat m ω)).2 θ hθ).trans hle
  have hmeas_bad : ∀ m, NullMeasurableSet {ω |
      ¬ IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω)} P := fun m ↦ by
    have hset : {ω | ¬ IsEmpiricalMaximizerOn Θ
        (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω)) (θ_hat m ω)} =
        ({ω | θ_hat m ω ∈ Θ} ∩ {ω | supVal m ω ≤ estVal m ω})ᶜ := by
      ext ω
      rw [Set.mem_ofPred_eq, hmax_iff m ω, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rfl
    rw [hset]
    have h1 : NullMeasurableSet {ω | θ_hat m ω ∈ Θ} P :=
      (hθ_meas m).nullMeasurable hΘ.isClosed.measurableSet
    have h2 : NullMeasurableSet {ω | supVal m ω ≤ estVal m ω} P := by
      have heq_set : {ω | supVal m ω ≤ estVal m ω} =
          (fun ω ↦ (supVal m ω, estVal m ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} := rfl
      rw [heq_set]
      exact ((hsup_meas m).prodMk (hest_meas m)).nullMeasurable
        (isClosed_le continuous_fst continuous_snd).measurableSet
    exact (h1.inter h2).compl
  let C : ℕ → Set Ω := fun m ↦ ⋃ k ≥ m, {ω |
    ¬ IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n k (fun j ↦ πs j ω) (σ_hat k ω))
      (θ_hat k ω)}
  have hC_meas : ∀ m, NullMeasurableSet (C m) P := fun m ↦
    NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hmeas_bad k
  have hC_anti : Antitone C := fun i j hij ω hω ↦ by
    obtain ⟨k, hk, hkbad⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨k, hij.trans hk, hkbad⟩
  have hInter_zero : P (⋂ m : ℕ, C m) = 0 := by
    have hsub : (⋂ m : ℕ, C m) ⊆ {ω | ¬ ∀ᶠ m : ℕ in atTop,
        IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
          (θ_hat m ω)} := by
      intro ω hω hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hkN, hkbad⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
      exact hkbad (hN k hkN)
    exact measure_mono_null hsub (ae_iff.mp hmax)
  have hC_lim : Tendsto (fun m ↦ P (C m)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P (C 0)⟩
  have hC_real : Tendsto (fun m ↦ P.real (C m)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC_lim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono ?_) hC_real
  intro ω hω
  exact Set.mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩

/-! ### 3. Asymptotic Normality of the Exact MLE (Theorem 2.4(2)) -/

/-- **Asymptotic Normality of the Exact MLE**: for $n \ge 3$, compact
$\Theta \subseteq (0, \infty)^2$ containing $\theta_0 = (\alpha_0, \beta_0)$ in its interior,
i.i.d. Mallows rankings `πs`, eventually-a.s. exact central ranking estimators `σ_hat`, and
eventually-a.s. empirical log-likelihood maximizers `θ_hat` on `Θ`,
$\sqrt{m}\, (\hat{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$. -/
theorem tendstoInDistribution_mallowsMLE {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀_int : mallowsParam α₀ β₀ ∈ interior Θ)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hθ₀ : mallowsParam α₀ β₀ ∈ Θ := interior_subset hθ₀_int
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθ₀_int)
  have hball_Θ : Metric.ball (mallowsParam α₀ β₀) r₀ ⊆ Θ := hr₀_ball.trans interior_subset
  have hmem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, θ_hat m ω ∈ Θ := hmax.mono fun _ h ↦ h.mono fun _ hm ↦ hm.1
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      simpa only [dist_eq_norm] using
        tendsto_measureReal_mallowsMLE hn hindep hident hσ hΘ hΘ_sub hθ₀ θ_hat hθ_meas hmax hε
  have hnot_max := tendsto_measureReal_not_isEmpiricalMaximizerOn hπ_meas hσ_meas hΘ hΘ_sub
    ⟨mallowsParam α₀ β₀, hθ₀⟩ θ_hat hθ_meas hmax
  have hZ_score : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_hat m ω)‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have hsub (m : ℕ) :
        {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_hat m ω)‖} ⊆
        {ω | r₀ ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖} ∪
          {ω | ¬ IsEmpiricalMaximizerOn Θ
            (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω)) (θ_hat m ω)} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
      obtain ⟨hball, hmaxim⟩ := hnot
      have hloc : IsLocalMax (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
          (θ_hat m ω) := by
        rw [IsLocalMax]
        filter_upwards [Metric.ball_mem_nhds (θ_hat m ω)
          (sub_pos.mpr (by simpa only [dist_eq_norm] using hball))] with y hy
        have hy_ball : y ∈ Metric.ball (mallowsParam α₀ β₀) r₀ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have hy_lt : ‖y - θ_hat m ω‖ < r₀ - ‖θ_hat m ω - mallowsParam α₀ β₀‖ := hy
          calc ‖y - mallowsParam α₀ β₀‖
              = ‖(y - θ_hat m ω) + (θ_hat m ω - mallowsParam α₀ β₀)‖ := by abel_nf
            _ ≤ ‖y - θ_hat m ω‖ + ‖θ_hat m ω - mallowsParam α₀ β₀‖ := norm_add_le _ _
            _ < (r₀ - ‖θ_hat m ω - mallowsParam α₀ β₀‖) + ‖θ_hat m ω - mallowsParam α₀ β₀‖ :=
                add_lt_add_left hy_lt _
            _ = r₀ := sub_add_cancel _ _
        exact hmaxim.2 y (hball_Θ hy_ball)
      have hf0 := hloc.fderiv_eq_zero
      have hsc0 : mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω) = 0 :=
        (fderiv_mallowsEmpiricalLogLik_eq_zero_iff n m (fun k ↦ πs k ω) (σ_hat m ω)
          (hΘ_sub hmaxim.1)).mp hf0
      have hω' : ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_hat m ω)‖ := hω
      rw [hsc0, smul_zero, norm_zero] at hω'
      exact not_lt_of_ge hω' hε
    have hsum : Tendsto (fun m ↦
        P.real {ω | r₀ ≤ ‖θ_hat m ω - mallowsParam α₀ β₀‖} +
        P.real {ω | ¬ IsEmpiricalMaximizerOn Θ
          (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω)) (θ_hat m ω)})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hθ_cons r₀ hr₀_pos).add hnot_max
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
    exact (measureReal_mono (hsub m)).trans (measureReal_union_le _ _)
  exact tendstoInDistribution_mallowsScoreEstimator hn hα₀ hβ₀ hindep hident hπ_meas hσ hσ_meas
    hΘ hΘ_sub hθ₀ θ_hat hθ_meas hmem hθ_cons hZ_score hW

/-- Known-$\sigma_0$ specialization of `tendstoInDistribution_mallowsMLE`. -/
theorem tendstoInDistribution_mallowsMLE_knownSigma {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀_int : mallowsParam α₀ β₀ ∈ interior Θ)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) σ₀) (θ_hat m ω))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_mallowsMLE hn hα₀ hβ₀ hindep hident hπ_meas
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun _ ↦ measurable_const) hΘ hΘ_sub hθ₀_int θ_hat hθ_meas hmax hW

end Papers.arxiv_2507_08108

end
