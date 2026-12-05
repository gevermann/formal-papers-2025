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

public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import «Papers».arxiv_2507_08108.Identifiability

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Laws of Large Numbers and Consistency of Parameter Estimators (`arXiv:2507.08108v1`)

This module develops the uniform strong laws of large numbers and consistency theory for Step 2
continuous parameter estimation $(\hat{\alpha}_m, \hat{\beta}_m)$ of the $L_\alpha$-Mallows model
under standard Lean axioms:

1. **Compact box enclosures and master i.i.d. Uniform SLLN on compact subsets**:
   * `exists_compact_convex_box_superset`: encloses any compact subset
     $\Theta \subseteq (0, \infty)^2$ inside a compact convex rectangle $B \subseteq (0, \infty)^2$.
   * `ae_uniform_tendsto_sampleAvg_mallowsDist`, `ae_uniform_tendsto_sampleAvg_mallowsDerivDist`,
     `ae_uniform_tendsto_sampleAvg_mallowsSecondDerivDist`: uniform almost-sure convergence of the
     empirical averages of $d_\alpha(\pi, \sigma_0)$, $\dot{d}_\alpha(\pi, \sigma_0)$, and
     $\ddot{d}_\alpha(\pi, \sigma_0)$ on compact $\Theta \subseteq (0, \infty)^2$.
   * `ae_uniform_tendsto_mallowsEmpiricalLogLik` (and `_knownSigma`),
     `ae_uniform_tendsto_mallowsEmpiricalScore` (and `_knownSigma`): uniform a.s. convergence on
     compact $\Theta$ with both plug-in $\hat{\sigma}_m \to \sigma_0$ a.s. and known $\sigma_0$.
2. **Strong and in-probability consistency of the MLE and score estimators (Theorem 2.4(2))**:
   * `ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn`,
     `ae_tendsto_mallowsMLE_of_approx_maximizer`, `ae_tendsto_mallowsMLE_knownSigma`: strong
     almost-sure consistency $\hat{\theta}_m \to (\alpha_0, \beta_0)$ on any compact
     $\Theta \subseteq (0, \infty)^2$ containing $\theta_0$ ($n \ge 3$).
   * `tendsto_measureReal_mallowsMLE`, `tendsto_measureReal_mallowsMLE_knownSigma`: convergence in
     probability `P.real {ω | ε ≤ dist (θ_hat m ω) θ₀} → 0`.
   * `tendsto_measureReal_mallowsApproxScore_of_hasIdentifiableZero`,
     `tendsto_measureReal_mallowsApproxScore_of_unique_zero`: consistency in probability of
     approximate score roots on compact subsets $K \subseteq (0, \infty)^2$ where $\theta_0$ is the
     unique zero of `mallowsPopScore` (in particular inside the local chart closed ball from
     `exists_closedBall_hasIdentifiableZero_mallowsPopScore`).

## Main declarations

* `Papers.arxiv_2507_08108.ae_uniform_tendsto_mallowsEmpiricalLogLik`,
  `Papers.arxiv_2507_08108.ae_uniform_tendsto_mallowsEmpiricalScore`.
* `Papers.arxiv_2507_08108.ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn`,
  `Papers.arxiv_2507_08108.tendsto_measureReal_mallowsMLE`.
* `Papers.arxiv_2507_08108.tendsto_measureReal_mallowsApproxScore_of_hasIdentifiableZero`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`, Section 2.2–2.3 (`text/mle.tex`, Theorem `\label{thm:main_mle}`
Part 2 and Theorem `\label{thm:approximate mle}`, lines 132–208) and Appendix B.2
(`text/appendix.tex`, lines 627–672).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Compact Convex Box Enclosures and Uniform SLLN on `mallowsParamSpace` -/

/-- Enclose any compact subset $\Theta \subseteq (0, \infty)^2$ in a compact convex rectangle
$B = \{(\alpha, \beta) : a_{\min} \le \alpha \le a_{\max},\; b_{\min} \le \beta \le b_{\max}\}
\subseteq (0, \infty)^2$. -/
theorem exists_compact_convex_box_superset {Θ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∃ (a_min a_max b_min b_max : ℝ), 0 < a_min ∧ a_min ≤ a_max ∧ 0 < b_min ∧ b_min ≤ b_max ∧
      let B : Set (EuclideanSpace ℝ (Fin 2)) :=
        {θ | a_min ≤ θ 0 ∧ θ 0 ≤ a_max ∧ b_min ≤ θ 1 ∧ θ 1 ≤ b_max}
      Θ ⊆ B ∧ B ⊆ mallowsParamSpace ∧ IsCompact B ∧ Convex ℝ B := by
  by_cases hne : Θ.Nonempty
  · have ha_cont : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) Θ :=
      (mallowsProj 0).continuous.continuousOn
    have hb_cont : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) Θ :=
      (mallowsProj 1).continuous.continuousOn
    obtain ⟨θa_min, hθa_min, ha_min_le⟩ := hΘ.exists_isMinOn hne ha_cont
    obtain ⟨θa_max, hθa_max, ha_max_ge⟩ := hΘ.exists_isMaxOn hne ha_cont
    obtain ⟨θb_min, hθb_min, hb_min_le⟩ := hΘ.exists_isMinOn hne hb_cont
    obtain ⟨θb_max, hθb_max, hb_max_ge⟩ := hΘ.exists_isMaxOn hne hb_cont
    refine ⟨θa_min 0, θa_max 0, θb_min 1, θb_max 1, (hΘ_sub hθa_min).1,
      ha_min_le hθa_max, (hΘ_sub hθb_min).2, hb_min_le hθb_max, ?_⟩
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {θ | θa_min 0 ≤ θ 0 ∧ θ 0 ≤ θa_max 0 ∧ θb_min 1 ≤ θ 1 ∧ θ 1 ≤ θb_max 1}
    refine ⟨fun θ hθ ↦ ⟨ha_min_le hθ, ha_max_ge hθ, hb_min_le hθ, hb_max_ge hθ⟩,
      fun θ hθ ↦ ⟨lt_of_lt_of_le (hΘ_sub hθa_min).1 hθ.1,
        lt_of_lt_of_le (hΘ_sub hθb_min).2 hθ.2.2.1⟩, ?_, ?_⟩
    · have hB_closed : IsClosed B := by
        have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) := (mallowsProj 0).continuous
        have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) := (mallowsProj 1).continuous
        rw [show B = ({θ | θa_min 0 ≤ θ 0} ∩ {θ | θ 0 ≤ θa_max 0}) ∩
            ({θ | θb_min 1 ≤ θ 1} ∩ {θ | θ 1 ≤ θb_max 1}) by ext θ; simp [B, and_assoc]]
        exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
          ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
      have hB_bdd : Bornology.IsBounded B := by
        let R : ℝ := θa_max 0 + θb_max 1 + 1
        refine isBounded_iff_forall_norm_le.mpr ⟨R, fun θ hθ ↦ ?_⟩
        have hpos0 : 0 < θ 0 := lt_of_lt_of_le (hΘ_sub hθa_min).1 hθ.1
        have hpos1 : 0 < θ 1 := lt_of_lt_of_le (hΘ_sub hθb_min).2 hθ.2.2.1
        calc ‖θ‖ = √(|θ 0| ^ 2 + |θ 1| ^ 2) := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ √((|θ 0| + |θ 1|) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1)])
          _ = |θ 0| + |θ 1| := Real.sqrt_sq (by positivity)
          _ = θ 0 + θ 1 := by rw [abs_of_pos hpos0, abs_of_pos hpos1]
          _ ≤ R := by linarith [hθ.2.1, hθ.2.2.2]
      exact Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd
    · intro x hx y hy a b ha hb hab
      have ha0 : a * θa_min 0 + b * θa_min 0 = θa_min 0 := by rw [← add_mul, hab, one_mul]
      have ha1 : a * θa_max 0 + b * θa_max 0 = θa_max 0 := by rw [← add_mul, hab, one_mul]
      have hb0 : a * θb_min 1 + b * θb_min 1 = θb_min 1 := by rw [← add_mul, hab, one_mul]
      have hb1 : a * θb_max 1 + b * θb_max 1 = θb_max 1 := by rw [← add_mul, hab, one_mul]
      have hax : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
      have hay : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
      · linarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
      · linarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha, mul_le_mul_of_nonneg_left hy.2.2.1 hb]
      · linarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.2 hb]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    have hsub : {θ : EuclideanSpace ℝ (Fin 2) | 1 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 1 ≤ θ 1 ∧ θ 1 ≤ 1} =
        {mallowsParam 1 1} := by
      ext θ; refine ⟨fun h ↦ ?_, fun h ↦ by simp [Set.mem_singleton_iff.mp h]⟩
      rw [← mallowsParam_eta θ]; congr 1 <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    refine ⟨1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl, Set.empty_subset _,
      fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2.2.1]⟩, ?_, ?_⟩ <;>
      [exact hsub ▸ isCompact_singleton; exact hsub ▸ convex_singleton _]

/-- Master i.i.d. Uniform SLLN on compact subsets of `mallowsParamSpace`: any observable family
`g : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin 2) → ℝ` with continuous Fréchet derivative `g'` on
`mallowsParamSpace` has uniformly almost-surely convergent sample averages on any compact
`Θ ⊆ mallowsParamSpace`. -/
private lemma ae_uniform_tendsto_sampleAvg_of_hasStrictFDerivAt_on_perm {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)}
    (hindep : iIndepFun πs P) (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (g : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (g' : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hg_deriv : ∀ π θ, θ ∈ mallowsParamSpace → HasFDerivAt (g π) (g' π θ) θ)
    (hg_cont : ∀ π, ContinuousOn (g' π) mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |sampleAvgCriterion (fun k ω p ↦ g (πs k ω) p) m ω θ -
        ∫ π, g π θ ∂mallowsMeasure n α₀ β₀ σ₀| < ε := by
  obtain ⟨a_min, a_max, b_min, b_max, _, _, _, _, hΘ_B, hB_sub, hB_comp, hB_conv⟩ :=
    exists_compact_convex_box_superset hΘ hΘ_sub
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | a_min ≤ θ 0 ∧ θ 0 ≤ a_max ∧ b_min ≤ θ 1 ∧ θ 1 ≤ b_max}
  change Θ ⊆ B at hΘ_B
  change B ⊆ mallowsParamSpace at hB_sub
  change IsCompact B at hB_comp
  change Convex ℝ B at hB_conv
  have hex_lip : ∀ π : Equiv.Perm (Fin n), ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ₁ ∈ B, ∀ θ₂ ∈ B, |g π θ₁ - g π θ₂| ≤ C * dist θ₁ θ₂ := by
    intro π
    by_cases hB_ne : B.Nonempty
    · obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn ((hg_cont π).mono hB_sub)
      have hC_nn : 0 ≤ C := by
        obtain ⟨θ, hθ⟩ := hB_ne
        exact (norm_nonneg (g' π θ)).trans (hC θ hθ)
      refine ⟨C, hC_nn, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
      simpa only [Real.norm_eq_abs, dist_eq_norm] using
        hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun θ hθ ↦ (hg_deriv π θ (hB_sub hθ)).hasFDerivWithinAt) hC hθ₂ hθ₁
    · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
      exact ⟨0, le_rfl, fun θ₁ hθ₁ ↦ by rw [hB_ne] at hθ₁; exact False.elim hθ₁⟩
  choose L hL_nn hL_lip using hex_lip
  let env : Equiv.Perm (Fin n) → ℝ := L
  have hident0 : ∀ k, IdentDistrib (πs k) (πs 0) P P := fun k ↦
    (hident k).identDistrib (hident 0)
  have hpair : Pairwise fun i j ↦ IndepFun (πs i) (πs j) P := fun i j hij ↦
    hindep.indepFun hij
  have hint_fn : ∀ (u : Equiv.Perm (Fin n) → ℝ),
      Integrable (fun ω ↦ u (πs 0 ω)) P := fun u ↦ by
    have hbd : ∀ π : Equiv.Perm (Fin n), ‖u π‖ ≤ ∑ τ : Equiv.Perm (Fin n), ‖u τ‖ := fun π ↦
      Finset.single_le_sum (fun τ _ ↦ norm_nonneg (u τ)) (Finset.mem_univ π)
    exact Integrable.of_bound
      ((Measurable.of_discrete.comp_aemeasurable (hident 0).aemeasurable).aestronglyMeasurable)
      (∑ τ : Equiv.Perm (Fin n), ‖u τ‖) (Eventually.of_forall fun ω ↦ hbd (πs 0 ω))
  have hunif := ae_uniform_tendsto_sampleAvgCriterion_of_iid (Z := πs) (f := g) (env := env)
    hΘ hpair hident0 hL_nn
    (fun e θ₁ hθ₁ θ₂ hθ₂ ↦ hL_lip e θ₁ (hΘ_B hθ₁) θ₂ (hΘ_B hθ₂))
    (fun _ _ ↦ Measurable.of_discrete) Measurable.of_discrete
    (fun θ _ ↦ hint_fn fun π ↦ g π θ) (hint_fn env)
  have hint_eq : ∀ θ : EuclideanSpace ℝ (Fin 2),
      ∫ ω', g (πs 0 ω') θ ∂P = ∫ π, g π θ ∂mallowsMeasure n α₀ β₀ σ₀ := fun θ ↦ by
    have hcomp := (hident 0).integral_comp
      (Measurable.of_discrete.aestronglyMeasurable : AEStronglyMeasurable (fun π ↦ g π θ)
        (mallowsMeasure n α₀ β₀ σ₀))
    simpa only [Function.comp_def] using hcomp
  simpa only [hint_eq] using hunif

private lemma continuous_rpow_const_proj_zero {a : ℝ} (ha : 0 < a) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ a ^ (θ 0)) := by
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ a ^ x) (a ^ (θ 0) * Real.log a) (θ 0) :=
    Real.hasStrictDerivAt_const_rpow ha (θ 0)
  exact ((hasStrictFDerivAt_comp_mallowsProj_zero h1).continuousAt)

/-- Uniform almost-sure convergence of the empirical average of `mallowsDist` to its population
expectation on any compact subset `Θ ⊆ mallowsParamSpace`. -/
theorem ae_uniform_tendsto_sampleAvg_mallowsDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀| < ε := by
  refine ae_uniform_tendsto_sampleAvg_of_hasStrictFDerivAt_on_perm hindep hident hΘ hΘ_sub
    (fun π θ ↦ mallowsDist (θ 0) π σ₀)
    (fun π θ ↦ mallowsDerivDist (θ 0) π σ₀ • mallowsProj 0)
    (fun π θ hθ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero
      (hasStrictDerivAt_mallowsDist hθ.1 π σ₀)).hasFDerivAt)
    fun π θ _ ↦ Continuous.continuousWithinAt ?_
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDerivDist (θ 0) π σ₀ • mallowsProj 0) =
      fun θ ↦ (∑ i : Fin n, mallowsDerivCoordDist (θ 0) (π i) (σ₀ i)) • mallowsProj 0 := by
    ext θ v
    simp [mallowsDerivDist_def]
  rw [hfn]
  have hsum_cont : Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin n, mallowsDerivCoordDist (θ 0) (π i) (σ₀ i) := by
    refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    by_cases hi : π i = σ₀ i
    · simp [hi, continuous_const]
    · have hpos : 0 < coordAbsDiff (π i) (σ₀ i) := (coordAbsDiff_pos_iff _ _).mpr hi
      simp_rw [mallowsDerivCoordDist_def]
      exact (continuous_rpow_const_proj_zero hpos).mul continuous_const
  exact hsum_cont.smul continuous_const

/-- Uniform almost-sure convergence of the empirical average of `mallowsDerivDist` to its
population expectation on any compact subset `Θ ⊆ mallowsParamSpace`. -/
theorem ae_uniform_tendsto_sampleAvg_mallowsDerivDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDerivDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀| < ε := by
  refine ae_uniform_tendsto_sampleAvg_of_hasStrictFDerivAt_on_perm hindep hident hΘ hΘ_sub
    (fun π θ ↦ mallowsDerivDist (θ 0) π σ₀)
    (fun π θ ↦ mallowsSecondDerivDist (θ 0) π σ₀ • mallowsProj 0)
    (fun π θ _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero
      (hasStrictDerivAt_mallowsDerivDist (θ 0) π σ₀)).hasFDerivAt)
    fun π θ _ ↦ Continuous.continuousWithinAt ?_
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      mallowsSecondDerivDist (θ 0) π σ₀ • mallowsProj 0) =
      fun θ ↦ (∑ i : Fin n, mallowsSecondDerivCoordDist (θ 0) (π i) (σ₀ i)) • mallowsProj 0 := by
    ext θ v
    simp [mallowsSecondDerivDist_def]
  rw [hfn]
  have hsum_cont : Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin n, mallowsSecondDerivCoordDist (θ 0) (π i) (σ₀ i) := by
    refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    by_cases hi : π i = σ₀ i
    · simp [hi, mallowsSecondDerivCoordDist_self, continuous_const]
    · have hpos : 0 < coordAbsDiff (π i) (σ₀ i) := (coordAbsDiff_pos_iff _ _).mpr hi
      simp_rw [mallowsSecondDerivCoordDist_def]
      exact (continuous_rpow_const_proj_zero hpos).mul continuous_const
  exact hsum_cont.smul continuous_const

/-- Uniform almost-sure convergence of the empirical average of `mallowsSecondDerivDist` to its
population expectation on any compact subset `Θ ⊆ mallowsParamSpace`. -/
theorem ae_uniform_tendsto_sampleAvg_mallowsSecondDerivDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsSecondDerivDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsSecondDerivDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀| < ε := by
  let third : ℝ → Equiv.Perm (Fin n) → ℝ := fun α π ↦ ∑ i : Fin n,
    mallowsSecondDerivCoordDist α (π i) (σ₀ i) * Real.log (coordAbsDiff (π i) (σ₀ i))
  have hderiv : ∀ π : Equiv.Perm (Fin n), ∀ α : ℝ,
      HasStrictDerivAt (fun x ↦ mallowsSecondDerivDist x π σ₀) (third α π) α := by
    intro π α
    simp only [mallowsSecondDerivDist_def, third]
    refine HasStrictDerivAt.fun_sum fun i _ ↦ ?_
    by_cases hi : π i = σ₀ i
    · rw [hi, coordAbsDiff_self, Real.log_zero, mul_zero]
      simpa only [mallowsSecondDerivCoordDist_self] using hasStrictDerivAt_const α (0 : ℝ)
    · have hpos : 0 < coordAbsDiff (π i) (σ₀ i) := (coordAbsDiff_pos_iff _ _).mpr hi
      have hpow := ((Real.hasStrictDerivAt_const_rpow hpos α).mul_const
        (Real.log (coordAbsDiff (π i) (σ₀ i)))).mul_const (Real.log (coordAbsDiff (π i) (σ₀ i)))
      simpa only [mallowsSecondDerivCoordDist_def, sq, mul_assoc] using hpow
  refine ae_uniform_tendsto_sampleAvg_of_hasStrictFDerivAt_on_perm hindep hident hΘ hΘ_sub
    (fun π θ ↦ mallowsSecondDerivDist (θ 0) π σ₀)
    (fun π θ ↦ third (θ 0) π • mallowsProj 0)
    (fun π θ _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero (hderiv π (θ 0))).hasFDerivAt)
    fun π θ _ ↦ Continuous.continuousWithinAt ?_
  have hsum_cont : Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦ third (θ 0) π := by
    refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    by_cases hi : π i = σ₀ i
    · simp [hi, mallowsSecondDerivCoordDist_self, continuous_const]
    · have hpos : 0 < coordAbsDiff (π i) (σ₀ i) := (coordAbsDiff_pos_iff _ _).mpr hi
      simp_rw [mallowsSecondDerivCoordDist_def, mul_assoc]
      exact (continuous_rpow_const_proj_zero hpos).mul continuous_const
  exact hsum_cont.smul continuous_const

/-- Uniform almost-sure convergence of `mallowsEmpiricalLogLik` to `mallowsPopLogLik` on any
compact subset `Θ ⊆ mallowsParamSpace` when `σ_hat m ω = σ₀` eventually almost surely. -/
theorem ae_uniform_tendsto_mallowsEmpiricalLogLik {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω) θ -
        mallowsPopLogLik n α₀ β₀ θ| < ε := by
  obtain ⟨_, _, b_min, b_max, _, _, hb_min_pos, _, hΘ_B, _, _, _⟩ :=
    exists_compact_convex_box_superset hΘ hΘ_sub
  have hB1 : ∀ θ ∈ Θ, |θ 1| ≤ b_max := fun θ hθ ↦
    abs_le.mpr ⟨by linarith [hb_min_pos, (hΘ_B hθ).2.2.1], (hΘ_B hθ).2.2.2⟩
  have hb_pos : 0 < b_max + 1 := by
    by_cases hne : Θ.Nonempty
    · obtain ⟨θ, hθ⟩ := hne
      linarith [(hΘ_B hθ).2.2.1, (hΘ_B hθ).2.2.2, hb_min_pos]
    · linarith
  have hdist := ae_uniform_tendsto_sampleAvg_mallowsDist hindep hident hΘ hΘ_sub
  filter_upwards [hσ, hdist] with ω hω_σ hω_dist ε hε
  filter_upwards [hω_σ, hω_dist (ε / (b_max + 1)) (div_pos hε hb_pos)] with m hmσ hm_dist θ hθ
  have hdiff : mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω) θ -
      mallowsPopLogLik n α₀ β₀ θ =
      -θ 1 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) := by
    rw [hmσ, mallowsEmpiricalLogLik_def, mallowsPopLogLik_def, mallowsPartition_eq_one,
      integral_mallowsDist_eq_one n (θ 0) _ _, integral_mallowsDist_eq_one n (θ 0) α₀ β₀ σ₀]
    ring
  rw [hdiff, abs_mul, abs_neg]
  calc
    |θ 1| * |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀|
      ≤ b_max * |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k ω) σ₀ -
          ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀| :=
        mul_le_mul_of_nonneg_right (hB1 θ hθ) (abs_nonneg _)
    _ < (b_max + 1) * (ε / (b_max + 1)) := by
        nlinarith [hm_dist θ hθ, abs_nonneg ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
          mallowsDist (θ 0) (πs k ω) σ₀ -
          ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀)]
    _ = ε := mul_div_cancel₀ ε hb_pos.ne'

/-- Known-$\sigma_0$ specialization of `ae_uniform_tendsto_mallowsEmpiricalLogLik`. -/
theorem ae_uniform_tendsto_mallowsEmpiricalLogLik_knownSigma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      |mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) σ₀ θ -
        mallowsPopLogLik n α₀ β₀ θ| < ε :=
  ae_uniform_tendsto_mallowsEmpiricalLogLik hindep hident
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hΘ hΘ_sub

/-- Uniform almost-sure convergence of `mallowsEmpiricalScore` to `mallowsPopScore` on any compact
subset `Θ ⊆ mallowsParamSpace` when `σ_hat m ω = σ₀` eventually almost surely. -/
theorem ae_uniform_tendsto_mallowsEmpiricalScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ -
        mallowsPopScore n α₀ β₀ θ‖ < ε := by
  have hd := ae_uniform_tendsto_sampleAvg_mallowsDist hindep hident hΘ hΘ_sub
  have hdd := ae_uniform_tendsto_sampleAvg_mallowsDerivDist hindep hident hΘ hΘ_sub
  filter_upwards [hσ, hd, hdd] with ω hω_σ hω_d hω_dd ε hε
  filter_upwards [hω_σ, hω_d (ε / 2) (half_pos hε), hω_dd (ε / 2) (half_pos hε)] with
    m hmσ hm_d hm_dd θ hθ
  have h0 : mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ 0 -
      mallowsPopScore n α₀ β₀ θ 0 =
      -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) := by
    rw [hmσ, mallowsEmpiricalScore_zero, mallowsPopScore_zero,
      integral_mallowsDist_eq_one n (θ 0) _ _, integral_mallowsDist_eq_one n (θ 0) α₀ β₀ σ₀]
    ring
  have h1 : mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ 1 -
      mallowsPopScore n α₀ β₀ θ 1 =
      -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k ω) σ₀ -
        ∫ π, mallowsDerivDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) := by
    rw [hmσ, mallowsEmpiricalScore_one, mallowsPopScore_one,
      integral_mallowsDerivDist_eq_one n (θ 0) _ _,
      integral_mallowsDerivDist_eq_one n (θ 0) α₀ β₀ σ₀]
    ring
  have hnorm_sum : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ |v 0| + |v 1| := fun v ↦ by
    calc
      ‖v‖ = √(|v 0| ^ 2 + |v 1| ^ 2) := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ √((|v 0| + |v 1|) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)])
      _ = |v 0| + |v 1| := Real.sqrt_sq (by positivity)
  calc
    ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ - mallowsPopScore n α₀ β₀ θ‖
      ≤ |(mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ -
          mallowsPopScore n α₀ β₀ θ) 0| +
        |(mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ -
          mallowsPopScore n α₀ β₀ θ) 1| := hnorm_sum _
    _ = |mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ 0 -
          mallowsPopScore n α₀ β₀ θ 0| +
        |mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ 1 -
          mallowsPopScore n α₀ β₀ θ 1| := rfl
    _ < ε / 2 + ε / 2 := by
        rw [h0, h1, abs_neg, abs_neg]
        exact add_lt_add (hm_d θ hθ) (hm_dd θ hθ)
    _ = ε := add_halves ε

/-- Known-$\sigma_0$ specialization of `ae_uniform_tendsto_mallowsEmpiricalScore`. -/
theorem ae_uniform_tendsto_mallowsEmpiricalScore_knownSigma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Θ,
      ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) σ₀ θ - mallowsPopScore n α₀ β₀ θ‖ < ε :=
  ae_uniform_tendsto_mallowsEmpiricalScore hindep hident
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hΘ hΘ_sub

/-! ### 2. Strong Consistency and Consistency in Probability of the MLE (Theorem 2.4(2)) -/

/-- **Strong consistency of the exact MLE on compact $\Theta \subseteq (0, \infty)^2$**: for
$n \ge 3$ and any estimator sequence $\hat{\theta}_m$ that is eventually a.s. an empirical
maximizer of `mallowsEmpiricalLogLik` on $\Theta$ with $\hat{\sigma}_m \to \sigma_0$ eventually
a.s., $\hat{\theta}_m \to (\alpha_0, \beta_0)$ almost surely. -/
theorem ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam α₀ β₀)) := by
  have hQ_cont : ContinuousOn (mallowsPopLogLik n α₀ β₀) Θ := by
    intro θ hθ
    have hder := hasStrictFDerivAt_mallowsPopLogLik n α₀ β₀ (hΘ_sub hθ).1
    exact hder.continuousAt.continuousWithinAt
  exact ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn hΘ hQ_cont
    (isKLIdentifiableOn_mallowsPopLogLik hn hΘ_sub hθ₀)
    (ae_uniform_tendsto_mallowsEmpiricalLogLik hindep hident hσ hΘ hΘ_sub) hmax

/-- **Strong consistency of $o(1)$-approximate MLEs on compact $\Theta \subseteq (0, \infty)^2$**.
-/
theorem ae_tendsto_mallowsMLE_of_approx_maximizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    {η : ℕ → Ω → ℝ}
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, θ_hat m ω ∈ Θ)
    (hη : ∀ᵐ ω ∂P, Tendsto (fun m ↦ η m ω) atTop (𝓝 0))
    (happrox : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀) - η m ω ≤
        mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam α₀ β₀)) := by
  have hQ_cont : ContinuousOn (mallowsPopLogLik n α₀ β₀) Θ := by
    intro θ hθ
    have hder := hasStrictFDerivAt_mallowsPopLogLik n α₀ β₀ (hΘ_sub hθ).1
    exact hder.continuousAt.continuousWithinAt
  exact ae_tendsto_of_ae_uniform_tendsto_of_approx_maximizer hΘ hQ_cont
    (isKLIdentifiableOn_mallowsPopLogLik hn hΘ_sub hθ₀)
    (ae_uniform_tendsto_mallowsEmpiricalLogLik hindep hident hσ hΘ hΘ_sub) hmem hη happrox

/-- Known-$\sigma_0$ specialization of `ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn`. -/
theorem ae_tendsto_mallowsMLE_knownSigma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) σ₀) (θ_hat m ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ θ_hat m ω) atTop (𝓝 (mallowsParam α₀ β₀)) :=
  ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn hn hindep hident
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hΘ hΘ_sub hθ₀ θ_hat hmax

/-- **Consistency in probability of the exact MLE**: under the hypotheses of
`ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn` and a.e. measurability of `θ_hat`,
`P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)} → 0` for every $\varepsilon > 0$. -/
theorem tendsto_measureReal_mallowsMLE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) (σ_hat m ω))
        (θ_hat m ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_tendsto_ae hθ_meas
    (ae_tendsto_mallowsMLE_of_isEmpiricalMaximizerOn hn hindep hident hσ hΘ hΘ_sub hθ₀ θ_hat hmax)
    hε

/-- Known-$\sigma_0$ specialization of `tendsto_measureReal_mallowsMLE`. -/
theorem tendsto_measureReal_mallowsMLE_knownSigma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      IsEmpiricalMaximizerOn Θ (mallowsEmpiricalLogLik n m (fun k ↦ πs k ω) σ₀) (θ_hat m ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_hat m ω) (mallowsParam α₀ β₀)}) atTop (𝓝 0) :=
  tendsto_measureReal_mallowsMLE hn hindep hident
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    hΘ hΘ_sub hθ₀ θ_hat hθ_meas hmax hε

/-! ### 3. Consistency of Exact and Approximate Score Estimators on Unique-Zero Compact Sets -/

private lemma continuousOn_mallowsDist_proj {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDist (θ 0) π σ)
      mallowsParamSpace := fun _ hθ ↦
  (hasStrictFDerivAt_comp_mallowsProj_zero
    (hasStrictDerivAt_mallowsDist hθ.1 π σ)).continuousAt.continuousWithinAt

private lemma continuous_mallowsDerivDist_proj {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDerivDist (θ 0) π σ) := by
  simp_rw [mallowsDerivDist_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hi : π i = σ i
  · simp [hi, continuous_const]
  · simp_rw [mallowsDerivCoordDist_def]
    exact (continuous_rpow_const_proj_zero ((coordAbsDiff_pos_iff _ _).mpr hi)).mul continuous_const

private lemma continuousOn_mallowsWeight_proj {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsWeight (θ 0) (θ 1) π σ)
      mallowsParamSpace :=
  Real.continuous_exp.comp_continuousOn
    ((mallowsProj 1).continuous.continuousOn.neg.mul (continuousOn_mallowsDist_proj π σ))

private lemma continuousOn_mallowsEmpiricalScore {n : ℕ} (m : ℕ) (t : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (α₀ β₀ : ℝ) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_sub : K ⊆ mallowsParamSpace) :
    ContinuousOn (fun θ ↦ ‖mallowsEmpiricalScore n m t σ θ - mallowsPopScore n α₀ β₀ θ‖) K := by
  have hcont_pop := (continuousOn_mallowsPopScore n α₀ β₀).mono hK_sub
  have hcont_d_avg : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (t k) σ) K :=
    ContinuousOn.mul continuousOn_const (continuousOn_finsetSum (Finset.range m) fun k _ ↦
      (continuousOn_mallowsDist_proj (t k) σ).mono hK_sub)
  have hcont_dd_avg : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (t k) σ) K :=
    ContinuousOn.mul continuousOn_const (continuousOn_finsetSum (Finset.range m) fun k _ ↦
      (continuous_mallowsDerivDist_proj (t k) σ).continuousOn)
  have hcont_Z : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      mallowsPartition n (θ 0) (θ 1) 1) K := by
    simp_rw [mallowsPartition_def]
    exact continuousOn_finsetSum Finset.univ fun π _ ↦
      (continuousOn_mallowsWeight_proj π 1).mono hK_sub
  have hcont_d_int : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) K := by
    have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) =
        fun θ ↦ ∑ π : Equiv.Perm (Fin n),
          (mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
            mallowsDist (θ 0) π 1 :=
      funext fun θ ↦ by
        rw [integral_mallowsDist_eq_one n (θ 0) (θ 0) (θ 1) σ, integral_mallowsMeasure]
    rw [hfn]
    exact continuousOn_finsetSum Finset.univ fun π _ ↦
      (((continuousOn_mallowsWeight_proj π 1).mono hK_sub).div hcont_Z fun θ _ ↦
        mallowsPartition_ne_zero n (θ 0) (θ 1) 1).mul
        ((continuousOn_mallowsDist_proj π 1).mono hK_sub)
  have hcont_dd_int : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) K := by
    have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) =
        fun θ ↦ ∑ π : Equiv.Perm (Fin n),
          (mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
            mallowsDerivDist (θ 0) π 1 :=
      funext fun θ ↦ by
        rw [integral_mallowsDerivDist_eq_one n (θ 0) (θ 0) (θ 1) σ, integral_mallowsMeasure]
    rw [hfn]
    exact continuousOn_finsetSum Finset.univ fun π _ ↦
      (((continuousOn_mallowsWeight_proj π 1).mono hK_sub).div hcont_Z fun θ _ ↦
        mallowsPartition_ne_zero n (θ 0) (θ 1) 1).mul
        (continuous_mallowsDerivDist_proj π 1).continuousOn
  have hcont_emp : ContinuousOn (mallowsEmpiricalScore n m t σ) K := by
    have hfn : mallowsEmpiricalScore n m t σ =
        fun θ ↦ mallowsEmpiricalScore n m t σ θ 0 •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          mallowsEmpiricalScore n m t σ θ 1 •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun θ ↦ (mallowsParam_eta (mallowsEmpiricalScore n m t σ θ)).symm.trans
        (mallowsParam_eq_smul_single _ _)
    rw [hfn]
    exact ((hcont_d_avg.neg.add hcont_d_int).smul continuousOn_const).add
      ((hcont_dd_avg.neg.add hcont_dd_int).smul continuousOn_const)
  exact (hcont_emp.sub hcont_pop).norm

private lemma mallowsEmpiricalScore_eq_prefix {n : ℕ} (m : ℕ) (t₁ t₂ : ℕ → Equiv.Perm (Fin n))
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

private def padSample {n : ℕ} (m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  if hk : k < m then t ⟨k, hk⟩ else 1

private noncomputable def scoreSupEnv {n : ℕ} (α₀ β₀ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hK_ne : K.Nonempty) (m : ℕ) (t : Fin m → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  (hK.exists_isMaxOn hK_ne
    (continuousOn_mallowsEmpiricalScore m (padSample m t) σ α₀ β₀ hK_sub)).choose

private lemma scoreSupEnv_spec {n : ℕ} (α₀ β₀ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace) (hK_ne : K.Nonempty) (m : ℕ)
    (t : Fin m → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) :
    scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m t σ ∈ K ∧
      ∀ θ ∈ K,
        ‖mallowsEmpiricalScore n m (padSample m t) σ θ - mallowsPopScore n α₀ β₀ θ‖ ≤
          ‖mallowsEmpiricalScore n m (padSample m t) σ
              (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m t σ) -
            mallowsPopScore n α₀ β₀ (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m t σ)‖ :=
  (hK.exists_isMaxOn hK_ne
    (continuousOn_mallowsEmpiricalScore m (padSample m t) σ α₀ β₀ hK_sub)).choose_spec

/-- **Consistency in probability of approximate score estimators on compact sets with
`HasIdentifiableZero`**: on any compact subset $K \subseteq (0, \infty)^2$ on which
`mallowsPopScore n α₀ β₀` has an identifiable zero at $\theta_0 = (\alpha_0, \beta_0)$ (such as
the closed ball from `exists_closedBall_hasIdentifiableZero_mallowsPopScore`), any sequence of
estimators $\tilde{\theta}_m$ taking values in $K$ with
$\|\Psi_m(\tilde{\theta}_m; \hat{\sigma}_m)\| \xrightarrow{P} 0$ and $\hat{\sigma}_m \to \sigma_0$
eventually a.s. satisfies $\tilde{\theta}_m \xrightarrow{P} \theta_0$. -/
theorem tendsto_measureReal_mallowsApproxScore_of_hasIdentifiableZero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ K)
    (hid : HasIdentifiableZero (K.domRestrict (mallowsPopScore n α₀ β₀))
      ⟨mallowsParam α₀ β₀, hθ₀⟩)
    (θ_tilde : ℕ → Ω → K)
    (hZ : IsApproxZEstimator atTop (fun _ : ℕ ↦ P)
      (fun m ω (θ : K) ↦ mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ.1) θ_tilde)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_tilde m ω).1 (mallowsParam α₀ β₀)}) atTop (𝓝 0) := by
  have hunif := ae_uniform_tendsto_mallowsEmpiricalScore hindep hident hσ hK hK_sub
  have hK_ne : K.Nonempty := ⟨mallowsParam α₀ β₀, hθ₀⟩
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin n)) := fun m ω k ↦ πs k.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun k ↦ hπ_meas k.val
  let envFun : (m : ℕ) → (Fin m → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) → ℝ := fun m p ↦
    ‖mallowsEmpiricalScore n m (padSample m p.1) p.2
        (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m p.1 p.2) -
      mallowsPopScore n α₀ β₀ (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m p.1 p.2)‖
  let U : ℕ → Ω → ℝ := fun m ω ↦ envFun m (pack m ω, σ_hat m ω)
  have hU_meas : ∀ m, Measurable (U m) := fun m ↦
    (Measurable.of_discrete : Measurable (envFun m)).comp ((hpack_meas m).prodMk (hσ_meas m))
  have heq_score : ∀ (m : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin 2)),
      mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ =
        mallowsEmpiricalScore n m (padSample m (pack m ω)) (σ_hat m ω) θ := fun m ω θ ↦
    mallowsEmpiricalScore_eq_prefix m _ _ (fun k hk ↦ by simp [padSample, pack, hk]) _ θ
  have hU_bound : ∀ m ω (θ : K),
      ‖mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ.1 -
        mallowsPopScore n α₀ β₀ θ.1‖ ≤ U m ω := fun m ω θ ↦ by
    rw [heq_score]
    exact (scoreSupEnv_spec α₀ β₀ K hK hK_sub hK_ne m (pack m ω) (σ_hat m ω)).2 θ.1 θ.2
  have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ U m ω) atTop (𝓝 0) := by
    filter_upwards [hunif] with ω hω_unif
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hω_unif δ hδ)
    refine ⟨M₀, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hspec := scoreSupEnv_spec α₀ β₀ K hK hK_sub hK_ne m (pack m ω) (σ_hat m ω)
    have herr_lt := hM₀ m hm _ hspec.1
    change ‖mallowsEmpiricalScore n m (padSample m (pack m ω)) (σ_hat m ω)
        (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m (pack m ω) (σ_hat m ω)) -
      mallowsPopScore n α₀ β₀
        (scoreSupEnv α₀ β₀ K hK hK_sub hK_ne m (pack m ω) (σ_hat m ω))‖ < δ
    rwa [← heq_score]
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun m ↦ P.real {ω | c ≤ U m ω}) atTop (𝓝 0) :=
    fun c hc ↦ by
      have hdist := tendsto_measureReal_dist_ge_of_tendsto_ae (fun m ↦ (hU_meas m).aemeasurable)
        hU_ae hc
      refine hdist.congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
      have hU_nn : 0 ≤ U m ω := norm_nonneg _
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hU_nn]
  exact tendsto_measureReal_dist_ge_of_isApproxZEstimator hid hZ hU_bound hU_tend hε

/-- **Consistency in probability of approximate score estimators on unique-zero compact sets**:
specialization of `tendsto_measureReal_mallowsApproxScore_of_hasIdentifiableZero` to any compact
`K ⊆ mallowsParamSpace` on which `θ₀` is the unique zero of `mallowsPopScore n α₀ β₀`. -/
theorem tendsto_measureReal_mallowsApproxScore_of_unique_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ K)
    (huniq : ∀ θ ∈ K, mallowsPopScore n α₀ β₀ θ = 0 → θ = mallowsParam α₀ β₀)
    (θ_tilde : ℕ → Ω → K)
    (hZ : IsApproxZEstimator atTop (fun _ : ℕ ↦ P)
      (fun m ω (θ : K) ↦ mallowsEmpiricalScore n m (fun k ↦ πs k ω) (σ_hat m ω) θ.1) θ_tilde)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ dist (θ_tilde m ω).1 (mallowsParam α₀ β₀)}) atTop (𝓝 0) :=
  tendsto_measureReal_mallowsApproxScore_of_hasIdentifiableZero hindep hident hπ_meas hσ hσ_meas
    hK hK_sub hθ₀ (hasIdentifiableZero_mallowsPopScore_of_compact_subset n hK hK_sub hθ₀ huniq)
    θ_tilde hZ hε

end Papers.arxiv_2507_08108

end
