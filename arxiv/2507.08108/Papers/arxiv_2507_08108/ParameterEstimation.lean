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

public import «Papers».arxiv_2507_08108.ParameterEstimationMLE

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi

/-!
# Parameter Estimation Umbrella & Approximate Score Normality (`arXiv:2507.08108v1`)

This module is the main entry point for Section 2.2–2.3 and Appendix B.2–B.3 of
`arXiv:2507.08108v1` (Step 2 estimation of $(\alpha_0, \beta_0)$), re-exporting
`ParameterEstimationConsistency`, `ParameterEstimationNormality`, and `ParameterEstimationMLE`,
and proving Theorem 2.6 (asymptotic normality under approximate score evaluation) together with a
concrete joint intended-domain non-vacuity witness on $S_3$ under standard Lean axioms:

1. **Re-exported exact MLE consistency and asymptotic normality (Theorem 2.4(2))**:
   * `tendstoInDistribution_mallowsScoreEstimator`, `tendstoInDistribution_mallowsMLE`, and
     their `_knownSigma` specializations.
2. **Asymptotic normality under approximate score evaluation (Theorem 2.6)**:
   * `tendstoInDistribution_mallowsApproxMLE`,
     `tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt`,
     `tendstoInDistribution_mallowsApproxMLE_of_hasIdentifiableZero`,
     `tendstoInDistribution_mallowsApproxMLE_localBall`,
     `tendstoInDistribution_mallowsApproxMLE_three`, and
     `tendstoInDistribution_mallowsApproxMLE_knownSigma`: when $\widetilde{\Psi}_m = \Psi_m +
     \Delta_m$ with $\sqrt{m} \sup_{\theta \in \Theta} \|\Delta_m(\theta)\| \xrightarrow{P} 0$,
     approximate score roots retain $\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
     \mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ (unconditionally on every compact
     $\Theta \subseteq (0, \infty)^2$ when $n = 3$, and unconditionally on a local
     `HasIdentifiableZero` closed ball for all $n \ge 3$).
3. **Joint intended-domain non-vacuity witness**:
   * `exists_mallowsMLE_asymptotic_normality_witness`: constructs a concrete i.i.d. product
     probability space on `ℕ → Equiv.Perm (Fin 3)` at $(\alpha_0, \beta_0, \sigma_0) = (1, 1, 1)$
     and measurable exact MLEs on `closedBall (mallowsParam 1 1) (1 / 2)` satisfying both strong
     consistency and $\sqrt{m}$-asymptotic normality to
     $\mathcal{N}(0, \mathcal{I}_{1, 1}^{-1})$.

## Main declarations

* `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE_of_hasIdentifiableZero`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE_localBall`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE_three`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_mallowsApproxMLE_knownSigma`.
* `Papers.«arxiv-2507.08108».exists_mallowsMLE_asymptotic_normality_witness`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex`: Theorem `\label{thm:main_mle}` Part 2 (lines 143–166) and Theorem
  `\label{thm:approximate mle}` (lines 189–208).
* `text/appendix.tex`: Appendix B.2–B.3 (lines 627–728).

## Formalization notes

Exact identifiability and asymptotic normality require $n \ge 3$ (the $n = 2$ degeneracy is proved
in `IdentifiabilityFisher.lean`). Moreover, `thm:main_mle` and `thm:approximate mle` are stated
cleanly on compact subsets $\Theta \subseteq (0, \infty)^2$ with $(\alpha_0, \beta_0) \in
\mathrm{int}(\Theta)$ or inside local `HasIdentifiableZero` charts from
`exists_closedBall_hasIdentifiableZero_mallowsPopScore` (and on arbitrary compact
$\Theta \subseteq (0, \infty)^2$ for $n = 3$ via `hasIdentifiableZero_mallowsPopScore_three`);
off-diagonal singular Jacobian and non-properness boundary counterexamples are proved in
`Identifiability.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Asymptotic Normality under Approximate Score -/

/-- **Asymptotic Normality under Approximate Score**: if
$\widetilde{\Psi}_m(\theta; \hat{\sigma}_m) = \Psi_m(\theta; \hat{\sigma}_m) + \Delta_m(\theta)$
with $\sqrt{m} \sup_{\theta \in \Theta} \|\Delta_m(\theta)\| \xrightarrow{P} 0$, and consistent
estimators $\tilde{\theta}_m$ satisfy $\sqrt{m}\,\|\widetilde{\Psi}_m(\tilde{\theta}_m)\|
\xrightarrow{P} 0$ while remaining in $\Theta$ with probability tending to $1$, then
$\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$. -/
theorem tendstoInDistribution_mallowsApproxMLE {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_tilde m ω ∉ Θ}) atTop (𝓝 0))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_tilde m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0))
    (hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hZ_score : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω)‖}) atTop (𝓝 0) := by
    intro ε hε
    have hsub (m : ℕ) :
        {ω | ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_tilde m ω)‖} ⊆
        {ω | θ_tilde m ω ∉ Θ} ∪
          ({ω | ∃ θ ∈ Θ, ε / 2 ≤ √(m : ℝ) * ‖Δ m ω θ‖} ∪
           {ω | ε / 2 ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
             (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le,
        not_not] at hnot
      obtain ⟨hmem, hΔ_lt, hZ_lt⟩ := hnot
      have hΔ_bd : ‖√(m : ℝ) • Δ m ω (θ_tilde m ω)‖ < ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hΔ_lt (θ_tilde m ω) hmem
      have htri : ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_tilde m ω)‖ ≤
          ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
            Δ m ω (θ_tilde m ω))‖ +
          ‖√(m : ℝ) • Δ m ω (θ_tilde m ω)‖ := by
        have hid : √(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) =
            √(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
              Δ m ω (θ_tilde m ω)) - √(m : ℝ) • Δ m ω (θ_tilde m ω) := by
          rw [smul_add, add_sub_cancel_right]
        rw [hid]
        exact norm_sub_le _ _
      have hω' : ε ≤ ‖√(m : ℝ) • mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_tilde m ω)‖ := hω
      linarith
    have hsum : Tendsto (fun (m : ℕ) ↦
        P.real {ω | θ_tilde m ω ∉ Θ} +
          (P.real {ω | ∃ θ ∈ Θ, ε / 2 ≤ √(m : ℝ) * ‖Δ m ω θ‖} +
           P.real {ω | ε / 2 ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω)
             (σ_hat m ω) (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖})) atTop (𝓝 0) := by
      simpa only [add_zero] using
        hmem_prob.add ((hΔ (ε / 2) (half_pos hε)).add (hZ_tilde (ε / 2) (half_pos hε)))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
    exact (measureReal_mono (hsub m)).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  exact tendstoInDistribution_mallowsScoreEstimator_of_mem_prob hn hα₀ hβ₀ hindep hident hπ_meas
    hσ hσ_meas hΘ hΘ_sub hθ₀ θ_tilde hθ_meas hmem_prob hθ_cons hZ_score hW

/-- Specialization of `tendstoInDistribution_mallowsApproxMLE` with deterministic
$\sup_{\theta \in \Theta} \|\Delta_m(\theta)\| \le e_m = o(m^{-1/2})$ and exact
approximate-score roots $\widetilde{\Psi}_m(\tilde{\theta}_m; \hat{\sigma}_m) = 0$. -/
theorem tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (err : ℕ → ℝ) (herr_tend : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * err m) atTop (𝓝 0))
    (herr_bd : ∀ᶠ m in atTop, ∀ ω, ∀ θ ∈ Θ, ‖Δ m ω θ‖ ≤ err m)
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_tilde m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hroot : ∀ m ω, mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω) +
      Δ m ω (θ_tilde m ω) = 0)
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  have hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_tilde m ω ∉ Θ}) atTop (𝓝 0) := by
    have h0 (m : ℕ) : {ω | θ_tilde m ω ∉ Θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ h (hmem m ω)
    simp_rw [h0, measureReal_empty]
    exact tendsto_const_nhds
  have hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [herr_bd, herr_tend.eventually (gt_mem_nhds hε)] with m hm_bd hm_lt
    have hemp : {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨θ, hθ, hge⟩ ↦
        not_lt_of_ge (hge.trans (mul_le_mul_of_nonneg_left (hm_bd ω θ hθ) (Real.sqrt_nonneg _)))
          hm_lt
    change 0 = P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}
    rw [hemp, measureReal_empty]
  have hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0) := by
    intro ε hε
    have hemp (m : ℕ) : {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω)
        (σ_hat m ω) (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hge ↦ by
        have h' : ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω)
            (σ_hat m ω) (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖ := hge
        rw [hroot m ω, smul_zero, norm_zero] at h'
        exact not_lt_of_ge h' hε
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  exact tendstoInDistribution_mallowsApproxMLE hn hα₀ hβ₀ hindep hident hπ_meas hσ hσ_meas
    hΘ hΘ_sub hθ₀ Δ θ_tilde hθ_meas hmem_prob hθ_cons hΔ hZ_tilde hW

/-- **Approximate-score asymptotic normality with automatic consistency**: on any compact set
$K \subseteq (0, \infty)^2$ on which `mallowsPopScore n α₀ β₀` has an identifiable zero at
$\theta_0$, consistency of the approximate score estimators $\tilde{\theta}_m \in K$ is deduced
directly from uniform score convergence, yielding $\sqrt{m}$-asymptotic normality without
assuming consistency as a hypothesis. -/
theorem tendstoInDistribution_mallowsApproxMLE_of_hasIdentifiableZero {Ω Ω'' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ K)
    (hid : HasIdentifiableZero (K.domRestrict (mallowsPopScore n α₀ β₀))
      ⟨mallowsParam α₀ β₀, hθ₀⟩)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ_tilde : ℕ → Ω → K) (hθ_meas : ∀ m, AEMeasurable (fun ω ↦ (θ_tilde m ω).1) P)
    (hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ K, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0))
    (hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω).1 + Δ m ω (θ_tilde m ω).1)‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(m : ℝ) • ((θ_tilde m ω).1 - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' := by
  classical
  have hmem_prob : Tendsto (fun m ↦ P.real {ω | (θ_tilde m ω).1 ∉ K}) atTop (𝓝 0) := by
    have h0 (m : ℕ) : {ω | (θ_tilde m ω).1 ∉ K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ h (θ_tilde m ω).2
    simp_rw [h0, measureReal_empty]
    exact tendsto_const_nhds
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin n)) := fun m ω k ↦ πs k.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun k ↦ hπ_meas k.val
  have hΔ_unscaled : ∀ c : ℝ, 0 < c →
      Tendsto (fun m ↦ P.real {ω | ∃ θ ∈ K, c ≤ ‖Δ m ω θ‖}) atTop (𝓝 0) := fun c hc ↦ by
    have h1 : ∀ᶠ m : ℕ in atTop,
        {ω | ∃ θ ∈ K, c ≤ ‖Δ m ω θ‖} ⊆ {ω | ∃ θ ∈ K, c ≤ √(m : ℝ) * ‖Δ m ω θ‖} := by
      filter_upwards [eventually_ge_atTop 1] with m hm ω ⟨θ, hθK, hle⟩
      have h1_le : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
      exact ⟨θ, hθK, hle.trans (le_mul_of_one_le_left (norm_nonneg _) h1_le)⟩
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hΔ c hc)
    filter_upwards [h1] with m hm
    exact measureReal_mono hm
  have hZ_tilde_unscaled : ∀ c : ℝ, 0 < c → Tendsto (fun m ↦
      P.real {ω | c ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
        Δ m ω (θ_tilde m ω).1‖}) atTop (𝓝 0) := fun c hc ↦ by
    have h1 : ∀ᶠ m : ℕ in atTop,
        {ω | c ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
          Δ m ω (θ_tilde m ω).1‖} ⊆
        {ω | c ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
          (θ_tilde m ω).1 + Δ m ω (θ_tilde m ω).1)‖} := by
      filter_upwards [eventually_ge_atTop 1] with m hm ω hω
      have h1_le : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
      have hω' : c ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
          Δ m ω (θ_tilde m ω).1‖ := hω
      calc c ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
              Δ m ω (θ_tilde m ω).1‖ := hω'
        _ ≤ √(m : ℝ) * ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
              Δ m ω (θ_tilde m ω).1‖ := le_mul_of_one_le_left (norm_nonneg _) h1_le
        _ = ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
              Δ m ω (θ_tilde m ω).1)‖ := by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hZ_tilde c hc)
    filter_upwards [h1] with m hm
    exact measureReal_mono hm
  obtain ⟨_, hsep⟩ := hid
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖(θ_tilde m ω).1 - mallowsParam α₀ β₀‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
    have hunif := ae_uniform_tendsto_mallowsEmpiricalScore hindep hident hσ hK hK_sub
    have hK_ne : K.Nonempty := ⟨mallowsParam α₀ β₀, hθ₀⟩
    let envFun : (m : ℕ) → (Fin m → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) → ℝ := fun m p ↦
      let θ_sup := (hK.exists_isMaxOn hK_ne
        (continuousOn_mallowsEmpiricalScore' m (padPermSeq' m p.1) p.2 |>.mono hK_sub |>.sub
          ((continuousOn_mallowsPopScore n α₀ β₀).mono hK_sub) |>.norm)).choose
      ‖mallowsEmpiricalScore n m (padPermSeq' m p.1) p.2 θ_sup - mallowsPopScore n α₀ β₀ θ_sup‖
    let U : ℕ → Ω → ℝ := fun m ω ↦ envFun m (pack m ω, σ_hat m ω)
    have hU_meas : ∀ m, Measurable (U m) := fun m ↦
      (Measurable.of_discrete : Measurable (envFun m)).comp ((hpack_meas m).prodMk (hσ_meas m))
    have heq_emp (m : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin 2)) :
        mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ =
          mallowsEmpiricalScore n m (padPermSeq' m (pack m ω)) (σ_hat m ω) θ :=
      mallowsEmpiricalScore_eq_prefix' m _ _ (fun k hk ↦ by simp [padPermSeq', pack, hk]) _ _
    have hU_bd (m : ℕ) (ω : Ω) :
        ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 -
          mallowsPopScore n α₀ β₀ (θ_tilde m ω).1‖ ≤ U m ω := by
      have hspec := (hK.exists_isMaxOn hK_ne
        (continuousOn_mallowsEmpiricalScore' m (padPermSeq' m (pack m ω))
          (σ_hat m ω) |>.mono hK_sub |>.sub
          ((continuousOn_mallowsPopScore n α₀ β₀).mono hK_sub) |>.norm)).choose_spec
      rw [heq_emp]
      exact (isMaxOn_iff.mp hspec.2) (θ_tilde m ω).1 (θ_tilde m ω).2
    have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ U m ω) atTop (𝓝 0) := by
      filter_upwards [hunif] with ω hω_unif
      rw [Metric.tendsto_atTop]
      intro c hc
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hω_unif c hc)
      refine ⟨M₀, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hspec := (hK.exists_isMaxOn hK_ne
        (continuousOn_mallowsEmpiricalScore' m (padPermSeq' m (pack m ω))
          (σ_hat m ω) |>.mono hK_sub |>.sub
          ((continuousOn_mallowsPopScore n α₀ β₀).mono hK_sub) |>.norm)).choose_spec
      have herr_lt := hM₀ m hm _ hspec.1
      rwa [heq_emp] at herr_lt
    have hU_tend : Tendsto (fun m ↦ P.real {ω | δ / 3 ≤ U m ω}) atTop (𝓝 0) := by
      have hdist := tendsto_measureReal_dist_ge_of_tendsto_ae (fun m ↦ (hU_meas m).aemeasurable)
        hU_ae (by positivity : 0 < δ / 3)
      refine hdist.congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (norm_nonneg _)]
    have hsub (m : ℕ) :
        {ω | ε ≤ ‖(θ_tilde m ω).1 - mallowsParam α₀ β₀‖} ⊆
          {ω | δ / 3 ≤ U m ω} ∪
          ({ω | ∃ θ ∈ K, δ / 3 ≤ ‖Δ m ω θ‖} ∪
           {ω | δ / 3 ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
             (θ_tilde m ω).1 + Δ m ω (θ_tilde m ω).1‖}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
      obtain ⟨hU_lt, hΔ_lt, hZ_lt⟩ := hnot
      have hω' : ε ≤ ‖(θ_tilde m ω).1 - mallowsParam α₀ β₀‖ := hω
      have hδ_norm : δ ≤ ‖mallowsPopScore n α₀ β₀ (θ_tilde m ω).1‖ := by
        simpa only [Set.domRestrict_apply, Subtype.dist_eq, dist_eq_norm] using
          hδ (θ_tilde m ω) (by simpa only [Subtype.dist_eq, dist_eq_norm] using hω')
      have hΔ_bd := hΔ_lt (θ_tilde m ω).1 (θ_tilde m ω).2
      have htri : ‖mallowsPopScore n α₀ β₀ (θ_tilde m ω).1‖ ≤
          U m ω + ‖Δ m ω (θ_tilde m ω).1‖ +
          ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
            Δ m ω (θ_tilde m ω).1‖ := by
        let a := mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 +
          Δ m ω (θ_tilde m ω).1
        let b := mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_tilde m ω).1 -
          mallowsPopScore n α₀ β₀ (θ_tilde m ω).1
        let c := Δ m ω (θ_tilde m ω).1
        have hid : mallowsPopScore n α₀ β₀ (θ_tilde m ω).1 = (a - b) - c := by
          dsimp only [a, b, c]; abel
        have hstep1 : ‖(a - b) - c‖ ≤ ‖a - b‖ + ‖c‖ := norm_sub_le (a - b) c
        have hstep2 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        have hstep3 : ‖b‖ ≤ U m ω := hU_bd m ω
        rw [hid]
        linarith
      linarith
    have hsum : Tendsto (fun m ↦ P.real {ω | δ / 3 ≤ U m ω} +
        (P.real {ω | ∃ θ ∈ K, δ / 3 ≤ ‖Δ m ω θ‖} +
         P.real {ω | δ / 3 ≤ ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
           (θ_tilde m ω).1 + Δ m ω (θ_tilde m ω).1‖})) atTop (𝓝 0) := by
      simpa only [add_zero] using hU_tend.add
        ((hΔ_unscaled (δ / 3) (by positivity)).add (hZ_tilde_unscaled (δ / 3) (by positivity)))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
    exact (measureReal_mono (hsub m)).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  exact tendstoInDistribution_mallowsApproxMLE hn hα₀ hβ₀ hindep hident hπ_meas hσ hσ_meas
    hK hK_sub hθ₀ Δ (fun m ω ↦ (θ_tilde m ω).1) hθ_meas hmem_prob hθ_cons hΔ hZ_tilde hW

/-- **Unconditional local-ball approximate-score asymptotic normality**: for all $n \ge 3$ and
$(\alpha_0, \beta_0) \in (0, \infty)^2$, there exists a closed ball
$\Theta = \overline{B}((\alpha_0, \beta_0), r_0) \subseteq (0, \infty)^2$ on which every
approximate score estimator sequence $\tilde{\theta}_m \in \Theta$ with uniform $o(m^{-1/2})$
score perturbation $\Delta_m$ satisfies $\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ without assuming consistency in probability
or external identifiability hypotheses. -/
theorem tendstoInDistribution_mallowsApproxMLE_localBall {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀),
      let Θ := Metric.closedBall (mallowsParam α₀ β₀) r₀
      Θ ⊆ mallowsParamSpace ∧
      ∀ {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)},
        iIndepFun πs P →
        (∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P) →
        (∀ k, Measurable (πs k)) →
        ∀ {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)},
        (∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀) →
        (∀ m, Measurable (σ_hat m)) →
        ∀ (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        (∀ m, AEMeasurable (θ_tilde m) P) →
        (∀ m ω, θ_tilde m ω ∈ Θ) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0)) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
          P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω)
            (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0)) →
        ∀ {W : Ω'' → EuclideanSpace ℝ (Fin 2)},
        HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'' →
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
          atTop W (fun _ ↦ P) P'' := by
  obtain ⟨r₀, hr₀, hball_sub, hid⟩ :=
    exists_closedBall_hasIdentifiableZero_mallowsPopScore hn hα₀ hβ₀
  refine ⟨r₀, hr₀, hball_sub, ?_⟩
  intro Ω Ω'' _ P _ _ P'' _ σ₀ πs hindep hident hπ_meas σ_hat hσ hσ_meas Δ θ_tilde hθ_meas hmem
    hΔ hZ_tilde W hW
  exact tendstoInDistribution_mallowsApproxMLE_of_hasIdentifiableZero hn hα₀ hβ₀ hindep hident
    hπ_meas hσ hσ_meas (isCompact_closedBall _ r₀) hball_sub (Metric.mem_closedBall_self hr₀.le)
    hid Δ (fun m ω ↦ ⟨θ_tilde m ω, hmem m ω⟩) hθ_meas hΔ hZ_tilde hW

/-- **Unconditional $n = 3$ approximate-score asymptotic normality**: for $n = 3$, $\alpha_0 > 0$,
$\beta_0 > 0$, and **any** compact $\Theta \subseteq (0, \infty)^2$ containing $\theta_0$, every
approximate score estimator sequence $\tilde{\theta}_m \in \Theta$ under uniform $o(m^{-1/2})$
score perturbation satisfies $\sqrt{m}\,(\tilde{\theta}_m - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0}^{-1})$ unconditionally (deducing consistency
directly from `hasIdentifiableZero_mallowsPopScore_three`). -/
theorem tendstoInDistribution_mallowsApproxMLE_three {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin 3)} {πs : ℕ → Ω → Equiv.Perm (Fin 3)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure 3 α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin 3)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hΔ : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ∃ θ ∈ Θ, ε ≤ √(m : ℝ) * ‖Δ m ω θ‖}) atTop (𝓝 0))
    (hZ_tilde : ∀ ε : ℝ, 0 < ε → Tendsto (fun (m : ℕ) ↦
      P.real {ω | ε ≤ ‖√(m : ℝ) • (mallowsEmpiricalScore 3 m (fun k ↦ πs k ω) (σ_hat m ω)
        (θ_tilde m ω) + Δ m ω (θ_tilde m ω))‖}) atTop (𝓝 0))
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix 3 α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_mallowsApproxMLE_of_hasIdentifiableZero (le_refl 3) hα₀ hβ₀ hindep hident
    hπ_meas hσ hσ_meas hΘ hΘ_sub hθ₀
    (hasIdentifiableZero_mallowsPopScore_three hα₀ hβ₀ hΘ hΘ_sub hθ₀)
    Δ (fun m ω ↦ ⟨θ_tilde m ω, hmem m ω⟩) hθ_meas hΔ hZ_tilde hW

/-- Known-$\sigma_0$ specialization of `tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt`. -/
theorem tendstoInDistribution_mallowsApproxMLE_knownSigma {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (err : ℕ → ℝ) (herr_tend : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * err m) atTop (𝓝 0))
    (herr_bd : ∀ᶠ m in atTop, ∀ ω, ∀ θ ∈ Θ, ‖Δ m ω θ‖ ≤ err m)
    (θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hθ_meas : ∀ m, AEMeasurable (θ_tilde m) P)
    (hmem : ∀ m ω, θ_tilde m ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ ‖θ_tilde m ω - mallowsParam α₀ β₀‖}) atTop (𝓝 0))
    (hroot : ∀ m ω, mallowsEmpiricalScore n m (fun k ↦ πs k ω) σ₀ (θ_tilde m ω) +
      Δ m ω (θ_tilde m ω) = 0)
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)⁻¹) P'') :
    TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_tilde m ω - mallowsParam α₀ β₀))
      atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_mallowsApproxMLE_of_o_inv_sqrt hn hα₀ hβ₀ hindep hident hπ_meas
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun _ ↦ measurable_const) hΘ hΘ_sub hθ₀ Δ err herr_tend herr_bd θ_tilde hθ_meas hmem
    hθ_cons hroot hW

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness on $S_3$ -/

/-- **Joint intended-domain non-vacuity witness**: on the i.i.d. product space
`(ℕ → Equiv.Perm (Fin 3), Measure.infinitePi (fun _ ↦ mallowsMeasure 3 1 1 1))`, the coordinate
rankings `πs k ω = ω k` are genuinely i.i.d. from `mallowsMeasure 3 1 1 1`, and the measurable
empirical log-likelihood maximizers `θ_hat` on `Metric.closedBall (mallowsParam 1 1) (1 / 2)`
simultaneously satisfy strong consistency $\hat{\theta}_m \to (1, 1)$ a.s., consistency in
probability, and $\sqrt{m}$-asymptotic normality to $\mathcal{N}(0, \mathcal{I}_{1, 1}^{-1})$. -/
theorem exists_mallowsMLE_asymptotic_normality_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (πs : ℕ → Ω → Equiv.Perm (Fin 3)) (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      iIndepFun πs P ∧
        (∀ k, HasLaw (πs k) (mallowsMeasure 3 1 1 1) P) ∧
        IsCompact Θ ∧ Θ ⊆ mallowsParamSpace ∧ mallowsParam 1 1 ∈ interior Θ ∧
        (∀ m, AEMeasurable (θ_hat m) P) ∧
        (∀ m ω, IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) 1)
          (θ_hat m ω)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam 1 1))) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam 1 1)}) atTop (𝓝 0)) ∧
        TendstoInDistribution (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam 1 1))
          atTop id (fun _ ↦ P)
          (multivariateGaussian 0 (mallowsFisherMatrix 3 1 1)⁻¹) := by
  let Ω := ℕ → Equiv.Perm (Fin 3)
  let μ : Measure (Equiv.Perm (Fin 3)) := mallowsMeasure 3 1 1 1
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let πs : ℕ → Ω → Equiv.Perm (Fin 3) := fun k ω ↦ ω k
  have hπ_meas : ∀ k, Measurable (πs k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun πs P := iIndepFun_infinitePi (P := fun _ ↦ μ) (fun _ ↦ measurable_id)
  have hident : ∀ k, HasLaw (πs k) μ P := fun k ↦
    ⟨(hπ_meas k).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μ) k⟩
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (mallowsParam 1 1) (1 / 2)
  have hΘ_comp : IsCompact Θ := isCompact_closedBall _ _
  have hΘ_sub : Θ ⊆ mallowsParamSpace := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h0 : |θ 0 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 0
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_zero] using h.trans hθ
    have h1 : |θ 1 - 1| ≤ (1 / 2 : ℝ) := by
      have h := PiLp.norm_apply_le (θ - mallowsParam 1 1) 1
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, mallowsParam_one] using h.trans hθ
    exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
  have hθ₀_int : mallowsParam 1 1 ∈ interior Θ := by
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds _ (by norm_num)
  have hΘ_ne : Θ.Nonempty := ⟨mallowsParam 1 1, interior_subset hθ₀_int⟩
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin 3)) := fun m ω k ↦ πs k.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun k ↦ hπ_meas k.val
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    mleArgmax Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) 1
  have hθ_meas : ∀ m, AEMeasurable (θ_hat m) P := fun m ↦
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete :
        Measurable fun t : Fin m → Equiv.Perm (Fin 3) ↦
          (mleArgmax Θ hΘ_comp hΘ_sub hΘ_ne m t 1).ofLp)).comp
      (hpack_meas m)).aemeasurable
  have hmax : ∀ m ω, IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) 1)
      (θ_hat m ω) := fun m ω ↦ by
    have heq : mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) 1 =
        mallowsEmpiricalLogLik 3 m (padPermSeq' m (pack m ω)) 1 :=
      funext fun θ ↦ mallowsEmpiricalLogLik_eq_prefix m _ _
        (fun k hk ↦ by simp [padPermSeq', pack, hk]) 1 θ
    rw [heq]
    exact mleArgmax_spec Θ hΘ_comp hΘ_sub hΘ_ne m (pack m ω) 1
  have hmax_ae : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik 3 m (fun k ↦ πs k ω) 1) (θ_hat m ω) :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun m ↦ hmax m ω
  have hstrong := ae_tendsto_mallowsMLE_knownSigma (le_refl 3) hindep hident hΘ_comp hΘ_sub
    (interior_subset hθ₀_int) θ_hat hmax_ae
  have hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam 1 1)}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_mallowsMLE_knownSigma (le_refl 3) hindep hident hΘ_comp hΘ_sub
      (interior_subset hθ₀_int) θ_hat hθ_meas hmax_ae hε
  have hnorm : TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(m : ℝ) • (θ_hat m ω - mallowsParam 1 1))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (mallowsFisherMatrix 3 1 1)⁻¹) :=
    tendstoInDistribution_mallowsMLE_knownSigma (le_refl 3) zero_lt_one zero_lt_one hindep hident
      hπ_meas hΘ_comp hΘ_sub hθ₀_int θ_hat hθ_meas hmax_ae HasLaw.id
  exact ⟨Ω, inferInstance, P, hP_prob, πs, Θ, θ_hat, hindep, hident, hΘ_comp, hΘ_sub, hθ₀_int,
    hθ_meas, hmax, hstrong, hprob, hnorm⟩

end Papers.arxiv_2507_08108

end
