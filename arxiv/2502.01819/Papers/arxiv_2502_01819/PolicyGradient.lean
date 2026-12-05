module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyang Zhao, Haoxian Chen, Ji Zhang, David
   D. Yao, Wenpin Tang, "Score as Action: Fine-Tuning Diffusion Generative Models by
   Continuous-time Reinforcement Learning", arXiv:2502.01819 (v1),
   https://arxiv.org/abs/2502.01819. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01819.PerformanceDifference

import Mathlib.Analysis.Calculus.ParametricIntegral
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Continuous-Time Policy Gradient Formula

Formalizes Section 4.1 (`Policy Gradient`, Theorem 4.1 `Policy Gradient Formula`), the dominated
differentiation under the triple integral for the local approximation $L^\theta(\hat{\theta})$
and gradient matching $\nabla_{\hat{\theta}} L^\theta(\hat{\theta})|_{\hat{\theta}=\theta} =
\nabla_\theta V^\theta$, and Appendix B.2 (Lemma 8.2 / Jia–Zhou discounted policy gradient
representation and stochastic Itô substitution) of *Score as Action: Fine-Tuning Diffusion
Generative Models by Continuous-time Reinforcement Learning* (`arXiv:2502.01819v1`) under standard
Lean axioms, building on `Papers.arxiv_2502_01819.PerformanceDifference`.

## Main declarations

* `Papers.arxiv_2502_01819.HasDominatedTripleIntegral`, `hasDominatedTripleIntegral_iff`,
  `hasDerivAt_localApproxObjective_eq_policyGradient`,
  `hasGradientAt_localApproxObjective_eq_policyGradient`:
  Genuine dominated differentiation under the triple integral for $L^\theta(\hat{\theta})$.
* `Papers.arxiv_2502_01819.HasDominatedPolicyDensity`, `hasDominatedPolicyDensity_iff`,
  `HasPolicyGradientRegularity`, `hasPolicyGradientRegularity_iff`, `HasInitialValueLeibniz`,
  `hasInitialValueLeibniz_iff`:
  Regularity predicates and characterizations for differentiating policy evaluation PDEs and initial
  distributions.
* `Papers.arxiv_2502_01819.score_integral_eq_zero`, `policyEvalPDE_deriv_eq`,
  `policyGradient_ito_substitution_eq`, `jiaZhou_policy_gradient_representation`,
  `hasDerivAt_policyPerformance_eq_policyGradient`,
  `hasGradientAt_policyPerformance_eq_policyGradient`,
  `hasDerivAt_localApproxObjective_eq_policyPerformance`:
  Stochastic Itô substitution with martingale vanishing, Appendix B.2 Lemma 8.2, Theorem 4.1, and
  gradient matching $\partial_{\hat{\theta}} L^\theta(\theta) = \partial_\theta V^\theta$.

## Source correspondence

* `Papers/arxiv_2502_01819/PerformanceDifference.lean`: finite-difference estimator, local
  approximation $L^\theta(\hat{\theta})$, isotropic SDE Dynkin formula, and Lemma 4.2.
* Section 4.1 & 4.2 (`CRL4DM_arxiv.tex`, lines 577–635).
* Appendix B.2 (`CRL4DM_arxiv.tex`, lines 1032–1068).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2502_01819

variable {d p : ℕ} {A : Type*}

/-! ### Part 4: Genuine Differentiation Under the Triple Integral for `localApproxObjective` -/

/-- Dominated-convergence conditions for Fréchet differentiation under the triple integral defining
`localApproxObjective` over any normed parameter space `H` (`ℝ` or `ℝ^p`). -/
def HasDominatedTripleIntegral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace A] (πParam : H → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure A) (s : Set H) (θ : H) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν, πParam θ t x a ≠ 0) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun u ↦ πParam u t x a) ϑ) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, AEStronglyMeasurable
    (fun a ↦ policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a) ν) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, Integrable
    (fun a ↦ policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a) ν) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦
    ((q t x a * πParam θ t x a) / πParam θ t x a) • fderiv ℝ (fun u ↦ πParam u t x a) ϑ) ν) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦
    ∫ a, policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a ∂ν) (P t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, Integrable (fun x ↦
    ∫ a, policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a ∂ν) (P t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦ ∫ a, ((q t x a * πParam θ t x a) /
    πParam θ t x a) • fderiv ℝ (fun u ↦ πParam u t x a) ϑ ∂ν) (P t)) ∧
  (∀ ϑ ∈ s, AEStronglyMeasurable (fun t ↦ ∫ x, (∫ a, policyLikelihoodRatio (πParam ϑ) (πParam θ)
    t x a * q t x a * πParam θ t x a ∂ν) ∂(P t)) (volume.restrict (Set.Icc 0 T))) ∧
  IntegrableOn (fun t ↦ ∫ x, (∫ a, policyLikelihoodRatio (πParam θ) (πParam θ) t x a * q t x a *
    πParam θ t x a ∂ν) ∂(P t)) (Set.Icc 0 T) ∧
  AEStronglyMeasurable (fun t ↦ ∫ x, (∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
    fderiv ℝ (fun u ↦ πParam u t x a) θ ∂ν) ∂(P t)) (volume.restrict (Set.Icc 0 T)) ∧
  ∃ bound : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ,
    (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν,
      ∀ ϑ ∈ s, ‖q t x a • fderiv ℝ (fun u ↦ πParam u t x a) ϑ‖ ≤ bound t x a) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, Integrable (fun a ↦ bound t x a) ν) ∧
    (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ∫ a, bound t x a ∂ν) (P t)) ∧
    IntegrableOn (fun t ↦ ∫ x, (∫ a, bound t x a ∂ν) ∂(P t)) (Set.Icc 0 T)

/-- Characterization of `HasDominatedTripleIntegral`. -/
theorem hasDominatedTripleIntegral_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace A] (πParam : H → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure A) (s : Set H) (θ : H) (T : ℝ) :
    HasDominatedTripleIntegral πParam q P ν s θ T ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν, πParam θ t x a ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        ∀ᵐ a ∂ν, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun u ↦ πParam u t x a) ϑ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦
        policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a) ν) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, Integrable (fun a ↦
        policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a) ν) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦
        ((q t x a * πParam θ t x a) / πParam θ t x a) •
          fderiv ℝ (fun u ↦ πParam u t x a) ϑ) ν) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦
        ∫ a, policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a *
          πParam θ t x a ∂ν) (P t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, Integrable (fun x ↦
        ∫ a, policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a *
          πParam θ t x a ∂ν) (P t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦
        ∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
          fderiv ℝ (fun u ↦ πParam u t x a) ϑ ∂ν) (P t)) ∧
      (∀ ϑ ∈ s, AEStronglyMeasurable (fun t ↦ ∫ x, (∫ a,
        policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a *
          πParam θ t x a ∂ν) ∂(P t)) (volume.restrict (Set.Icc 0 T))) ∧
      IntegrableOn (fun t ↦ ∫ x, (∫ a, policyLikelihoodRatio (πParam θ) (πParam θ) t x a *
        q t x a * πParam θ t x a ∂ν) ∂(P t)) (Set.Icc 0 T) ∧
      AEStronglyMeasurable (fun t ↦ ∫ x, (∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
        fderiv ℝ (fun u ↦ πParam u t x a) θ ∂ν) ∂(P t)) (volume.restrict (Set.Icc 0 T)) ∧
      ∃ bound : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ,
        (∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν,
          ∀ ϑ ∈ s, ‖q t x a • fderiv ℝ (fun u ↦ πParam u t x a) ϑ‖ ≤ bound t x a) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, Integrable (fun a ↦ bound t x a) ν) ∧
        (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ∫ a, bound t x a ∂ν) (P t)) ∧
        IntegrableOn (fun t ↦ ∫ x, (∫ a, bound t x a ∂ν) ∂(P t)) (Set.Icc 0 T) := by rfl

private lemma hasFDerivAt_localApproxObjective_core {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace A] (VTheta : ℝ)
    (πParam : H → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) {s : Set H} {θ : H} (T : ℝ)
    (hs_open : IsOpen s) (hθs : θ ∈ s) (hDom : HasDominatedTripleIntegral πParam q P ν s θ T) :
    (∀ t ∈ Set.Icc 0 T, ∀ x, Integrable (fun a ↦
      ((q t x a * πParam θ t x a) / πParam θ t x a) • fderiv ℝ (fun u ↦ πParam u t x a) θ) ν) ∧
    (∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
      fderiv ℝ (fun u ↦ πParam u t x a) θ ∂ν) (P t)) ∧
    IntegrableOn (fun t ↦ ∫ x, (∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
      fderiv ℝ (fun u ↦ πParam u t x a) θ ∂ν) ∂(P t)) (Set.Icc 0 T) ∧
    HasFDerivAt (fun θHat ↦ localApproxObjective VTheta (πParam θHat) (πParam θ) q P ν T)
      (∫ t in Set.Icc 0 T, ∫ x, (∫ a, ((q t x a * πParam θ t x a) / πParam θ t x a) •
        fderiv ℝ (fun u ↦ πParam u t x a) θ ∂ν) ∂(P t)) θ := by
  obtain ⟨hPos, hDiff, hF_meas_a, hF_int_a, hF'_meas_a, hG_meas_x, hG_int_x, hG'_meas_x, hH_meas_t,
    hH_int_t, hH'_meas_t, ⟨bound, hBound_a, hBound_int_a, hBound_int_x, hBound_int_t⟩⟩ := hDom
  let F (ϑ : H) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
    policyLikelihoodRatio (πParam ϑ) (πParam θ) t x a * q t x a * πParam θ t x a
  let F' (ϑ : H) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : H →L[ℝ] ℝ :=
    ((q t x a * πParam θ t x a) / πParam θ t x a) • fderiv ℝ (fun u ↦ πParam u t x a) ϑ
  have hBound' (t) (ht : t ∈ Set.Icc 0 T) (x) : ∀ᵐ a ∂ν, ∀ u ∈ s, ‖F' u t x a‖ ≤ bound t x a := by
    filter_upwards [hPos t ht x, hBound_a t ht x] with a hpos hbd u hu
    rw [show F' u t x a = q t x a • fderiv ℝ (fun v ↦ πParam v t x a) u by
      simp only [F', mul_div_cancel_right₀ _ hpos]]; exact hbd u hu
  have hInt1 (t) (ht : t ∈ Set.Icc 0 T) (x) (ϑ) (hϑ : ϑ ∈ s) : Integrable (F' ϑ t x) ν :=
    (hBound_int_a t ht x).mono' (hF'_meas_a t ht x ϑ hϑ) ((hBound' t ht x).mono fun _ ha ↦ ha ϑ hϑ)
  have hLvl1 (t) (ht : t ∈ Set.Icc 0 T) (x) (ϑ) (hϑ : ϑ ∈ s) :
      HasFDerivAt (fun u ↦ ∫ a, F u t x a ∂ν) (∫ a, F' ϑ t x a ∂ν) ϑ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hs_open.mem_nhds hϑ)
      (Filter.eventually_of_mem (hs_open.mem_nhds hϑ) fun u hu ↦ hF_meas_a t ht x u hu)
      (hF_int_a t ht x ϑ hϑ) (hF'_meas_a t ht x ϑ hϑ) (hBound' t ht x) (hBound_int_a t ht x)
      ((hDiff t ht x).mono fun a hda u hu ↦ by
        rw [show (fun v ↦ F v t x a) = fun v ↦ ((q t x a * πParam θ t x a) / πParam θ t x a) *
            πParam v t x a by ext v; simp only [F, policyLikelihoodRatio_apply]; ring]
        exact (hda u hu).hasFDerivAt.const_mul _)
  have hBound_x_pt (t) (ht : t ∈ Set.Icc 0 T) (x) (u) (hu : u ∈ s) :
      ‖∫ a, F' u t x a ∂ν‖ ≤ ∫ a, bound t x a ∂ν :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae (hInt1 t ht x u hu).norm
      (hBound_int_a t ht x) ((hBound' t ht x).mono fun _ ha ↦ ha u hu))
  have hInt2 (t) (ht : t ∈ Set.Icc 0 T) (ϑ) (hϑ : ϑ ∈ s) :
      Integrable (fun x ↦ ∫ a, F' ϑ t x a ∂ν) (P t) :=
    (hBound_int_x t ht).mono' (hG'_meas_x t ht ϑ hϑ) (ae_of_all _ fun x ↦ hBound_x_pt t ht x ϑ hϑ)
  have hLvl2 (t) (ht : t ∈ Set.Icc 0 T) (ϑ) (hϑ : ϑ ∈ s) :
      HasFDerivAt (fun u ↦ ∫ x, (∫ a, F u t x a ∂ν) ∂(P t))
        (∫ x, (∫ a, F' ϑ t x a ∂ν) ∂(P t)) ϑ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hs_open.mem_nhds hϑ)
      (Filter.eventually_of_mem (hs_open.mem_nhds hϑ) fun u hu ↦ hG_meas_x t ht u hu)
      (hG_int_x t ht ϑ hϑ) (hG'_meas_x t ht ϑ hϑ)
      (ae_of_all _ fun x u hu ↦ hBound_x_pt t ht x u hu) (hBound_int_x t ht)
      (ae_of_all _ fun x u hu ↦ hLvl1 t ht x u hu)
  have hBound_t : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ u ∈ s,
      ‖∫ x, (∫ a, F' u t x a ∂ν) ∂(P t)‖ ≤ ∫ x, (∫ a, bound t x a ∂ν) ∂(P t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht u hu ↦
      (norm_integral_le_integral_norm _).trans (integral_mono_ae (hInt2 t ht u hu).norm
        (hBound_int_x t ht) (ae_of_all _ fun x ↦ hBound_x_pt t ht x u hu))
  refine ⟨fun t ht x ↦ hInt1 t ht x θ hθs, fun t ht ↦ hInt2 t ht θ hθs,
    hBound_int_t.mono' hH'_meas_t (hBound_t.mono fun _ ha ↦ ha θ hθs), ?_⟩
  simpa only [localApproxObjective_apply, F] using (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (hs_open.mem_nhds hθs)
      (Filter.eventually_of_mem (hs_open.mem_nhds hθs) fun u hu ↦ hH_meas_t u hu)
    hH_int_t hH'_meas_t hBound_t hBound_int_t
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht u hu ↦ hLvl2 t ht u hu)).const_add VTheta

/-- Genuine dominated differentiation under the triple integral for `localApproxObjective`
(scalar parameter $\theta \in \mathbb{R}$). -/
theorem hasDerivAt_localApproxObjective_eq_policyGradient [MeasurableSpace A] (VTheta : ℝ)
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) {s : Set ℝ} {θ : ℝ} (T : ℝ)
    (hs_open : IsOpen s) (hθs : θ ∈ s) (hDom : HasDominatedTripleIntegral πParam q P ν s θ T) :
    HasDerivAt (fun θHat ↦ localApproxObjective VTheta (πParam θHat) (πParam θ) q P ν T)
      (∫ t in Set.Icc 0 T, ∫ x, (∫ a, deriv (fun u ↦ Real.log (πParam u t x a)) θ * q t x a *
        πParam θ t x a ∂ν) ∂(P t)) θ := by
  obtain ⟨hInt1, hInt2, hInt3, hf⟩ :=
    hasFDerivAt_localApproxObjective_core VTheta πParam q P ν T hs_open hθs hDom
  refine hf.hasDerivAt.congr_deriv ?_
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  change ev1 _ = _; rw [← ev1.integral_comp_comm hInt3]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [← ev1.integral_comp_comm (hInt2 t ht)]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [← ev1.integral_comp_comm (hInt1 t ht x)]; refine integral_congr_ae ?_
  filter_upwards [hDom.1 t ht x, hDom.2.1 t ht x] with a hpos hda
  simp only [ev1, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, fderiv_eq_smul_deriv,
    one_mul, ((hda θ hθs).hasDerivAt.log hpos).deriv]
  field_simp [hpos]

/-- Genuine dominated differentiation under the triple integral for `localApproxObjective`
(vector parameter $\theta \in \mathbb{R}^p$). -/
theorem hasGradientAt_localApproxObjective_eq_policyGradient [MeasurableSpace A] (VTheta : ℝ)
    (πParam : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure A) {s : Set (EuclideanSpace ℝ (Fin p))} {θ : EuclideanSpace ℝ (Fin p)} (T : ℝ)
    (hs_open : IsOpen s) (hθs : θ ∈ s) (hDom : HasDominatedTripleIntegral πParam q P ν s θ T) :
    HasGradientAt (fun θHat ↦ localApproxObjective VTheta (πParam θHat) (πParam θ) q P ν T)
      (policyGradientFunctional (fun t x a ↦ gradient (fun u ↦ Real.log (πParam u t x a)) θ)
        (πParam θ) q P ν T) θ := by
  obtain ⟨hInt1, hInt2, hInt3, hf⟩ :=
    hasFDerivAt_localApproxObjective_core VTheta πParam q P ν T hs_open hθs hDom
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
  refine hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)
  apply L.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, policyGradientFunctional_apply]
  change L.symm.toContinuousLinearMap _ =
    _; rw [← L.symm.toContinuousLinearMap.integral_comp_comm hInt3]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  change L.symm.toContinuousLinearMap _ = _
  rw [← L.symm.toContinuousLinearMap.integral_comp_comm (hInt2 t ht)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; change L.symm.toContinuousLinearMap _ = _
  rw [← L.symm.toContinuousLinearMap.integral_comp_comm (hInt1 t ht x)]; refine integral_congr_ae ?_
  filter_upwards [hDom.1 t ht x, hDom.2.1 t ht x] with a hpos hda
  change L.symm _ = _
  have hlog := steinScore_eq_inv_smul_gradient (hda θ hθs) hpos
  simp only [steinScore_apply] at hlog
  have hfd : fderiv ℝ (fun u ↦ πParam u t x a) θ = L (gradient (fun u ↦ πParam u t x a) θ) :=
    (hasGradientAt_iff_hasFDerivAt.mp (hda θ hθs).hasGradientAt).fderiv
  simp only [hfd, map_smul, LinearIsometryEquiv.symm_apply_apply, hlog, smul_smul, div_eq_mul_inv]

/-! ### Part 5: Theorem 4.1 (`thm:PG formula`) and Appendix B.2 (Lemma 8.2 & Itô Substitution) -/

/-- Dominated-convergence regularity for a parameterized density family $\pi^\vartheta(a \mid t, x)$
wrt $\nu$ on $s \in \mathcal{N}(\theta)$. -/
def HasDominatedPolicyDensity [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (ν : Measure A) (s : Set ℝ) (θ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ϑ ∈ s, ∀ᵐ a ∂ν, 0 ≤ πParam ϑ t x a) ∧ (∀ ϑ ∈ s, (∫ a, πParam ϑ t x a ∂ν) = 1) ∧
  (∀ᵐ a ∂ν, πParam θ t x a ≠ 0) ∧
  (∀ᵐ a ∂ν, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun u ↦ πParam u t x a) ϑ) ∧
  (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a) ν) ∧
  Integrable (fun a ↦ πParam θ t x a) ν ∧
  AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ) ν ∧
  (∃ bound_π : A → ℝ, Integrable bound_π ν ∧
    ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ‖ ≤ bound_π a) ∧
  (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a • b t x a) ν) ∧
  Integrable (fun a ↦ πParam θ t x a • b t x a) ν ∧
  AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ • b t x a) ν ∧
  (∃ bound_b : A → ℝ, Integrable bound_b ν ∧
    ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ • b t x a‖ ≤ bound_b a) ∧
  (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a * r t x a) ν) ∧
  Integrable (fun a ↦ πParam θ t x a * r t x a) ν ∧
  AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ * r t x a) ν ∧
  (∃ bound_r : A → ℝ, Integrable bound_r ν ∧
    ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ * r t x a‖ ≤ bound_r a)

/-- Characterization of `HasDominatedPolicyDensity`. -/
theorem hasDominatedPolicyDensity_iff [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (ν : Measure A) (s : Set ℝ) (θ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDominatedPolicyDensity b r πParam ν s θ t x ↔
      (∀ ϑ ∈ s, ∀ᵐ a ∂ν, 0 ≤ πParam ϑ t x a) ∧ (∀ ϑ ∈ s, (∫ a, πParam ϑ t x a ∂ν) = 1) ∧
      (∀ᵐ a ∂ν, πParam θ t x a ≠ 0) ∧
      (∀ᵐ a ∂ν, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun u ↦ πParam u t x a) ϑ) ∧
      (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a) ν) ∧
      Integrable (fun a ↦ πParam θ t x a) ν ∧
      AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ) ν ∧
      (∃ bound_π : A → ℝ, Integrable bound_π ν ∧
        ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ‖ ≤ bound_π a) ∧
      (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a • b t x a) ν) ∧
      Integrable (fun a ↦ πParam θ t x a • b t x a) ν ∧
      AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ • b t x a) ν ∧
      (∃ bound_b : A → ℝ, Integrable bound_b ν ∧
        ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ • b t x a‖ ≤ bound_b a) ∧
      (∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a * r t x a) ν) ∧
      Integrable (fun a ↦ πParam θ t x a * r t x a) ν ∧
      AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ * r t x a) ν ∧
      (∃ bound_r : A → ℝ, Integrable bound_r ν ∧
        ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ * r t x a‖ ≤ bound_r a) := by rfl

/-- Space-time $C^{1,2}$ regularity, mixed-derivative commutation, and Brownian integrability of
the sensitivity $U(u, x) = \partial_\theta V(u, x; \pi^\theta)$ on `[t, T]`. -/
def HasPolicyGradientRegularity [MeasurableSpace A] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P_traj : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (ν : Measure A) (s : Set ℝ) (θ : ℝ) (t T : ℝ≥0) : Prop :=
  IsSpaceTimeC12 (fun u x ↦ deriv (fun ϑ ↦ V ϑ u x) θ) ∧
  (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDominatedPolicyDensity b r πParam ν s θ u x) ∧
  (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDerivAt (fun ϑ ↦ V ϑ u x) (deriv (fun ϑ ↦ V ϑ u x) θ) θ) ∧
  (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDerivAt (fun ϑ ↦ deriv (fun v ↦ V ϑ v x) u)
    (deriv (fun v ↦ deriv (fun ϑ ↦ V ϑ v x) θ) u) θ) ∧
  (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDerivAt (fun ϑ ↦ gradient (V ϑ u) x)
    (gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) θ) x) θ) ∧
  (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x,
    HasDerivAt (fun ϑ ↦ ∑ i : Fin d, hessianMatrix (V ϑ u) x i i)
      (∑ i : Fin d, hessianMatrix (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) θ) x i i) θ) ∧
  (∀ j : Fin d, BrownianIntegrable ℱ P_traj (fun (u : ℝ≥0) ω ↦
    gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ (u : ℝ) y) θ) (X (u : ℝ) ω) j * σ (u : ℝ)))

/-- Characterization of `HasPolicyGradientRegularity`. -/
theorem hasPolicyGradientRegularity_iff [MeasurableSpace A] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P_traj : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (ν : Measure A) (s : Set ℝ) (θ : ℝ) (t T : ℝ≥0) :
    HasPolicyGradientRegularity P_traj ℱ b σ r πParam V X ν s θ t T ↔
      IsSpaceTimeC12 (fun u x ↦ deriv (fun ϑ ↦ V ϑ u x) θ) ∧
      (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDominatedPolicyDensity b r πParam ν s θ u x) ∧
      (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x,
        HasDerivAt (fun ϑ ↦ V ϑ u x) (deriv (fun ϑ ↦ V ϑ u x) θ) θ) ∧
      (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDerivAt (fun ϑ ↦ deriv (fun v ↦ V ϑ v x) u)
        (deriv (fun v ↦ deriv (fun ϑ ↦ V ϑ v x) θ) u) θ) ∧
      (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, HasDerivAt (fun ϑ ↦ gradient (V ϑ u) x)
        (gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) θ) x) θ) ∧
      (∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x,
        HasDerivAt (fun ϑ ↦ ∑ i : Fin d, hessianMatrix (V ϑ u) x i i)
          (∑ i : Fin d, hessianMatrix (fun y ↦ deriv (fun ϑ ↦ V ϑ u y) θ) x i i) θ) ∧
      (∀ j : Fin d, BrownianIntegrable ℱ P_traj (fun (u : ℝ≥0) ω ↦
        gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ (u : ℝ) y) θ) (X (u : ℝ) ω) j * σ (u : ℝ))) := by
  rfl

/-- Score-function zero-integral identity derived by differentiating $\int \pi^\vartheta = 1$. -/
theorem score_integral_eq_zero [MeasurableSpace A]
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (ν : Measure A) {s : Set ℝ} {θ : ℝ}
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hs : s ∈ 𝓝 θ) (bound : A → ℝ)
    (hNorm : ∀ ϑ ∈ s, (∫ a, πParam ϑ t x a ∂ν) = 1) (hPos : ∀ᵐ a ∂ν, πParam θ t x a ≠ 0)
    (hDiff : ∀ᵐ a ∂ν, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun u ↦ πParam u t x a) ϑ)
    (hMeas : ∀ ϑ ∈ s, AEStronglyMeasurable (fun a ↦ πParam ϑ t x a) ν)
    (hInt : Integrable (fun a ↦ πParam θ t x a) ν)
    (hDerivMeas : AEStronglyMeasurable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ) ν)
    (hBound : ∀ᵐ a ∂ν, ∀ ϑ ∈ s, ‖deriv (fun u ↦ πParam u t x a) ϑ‖ ≤ bound a)
    (hBoundInt : Integrable bound ν) :
    (∫ a, deriv (fun u ↦ Real.log (πParam u t x a)) θ * πParam θ t x a ∂ν) = 0 := by
  have hLeib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs hMeas) hInt hDerivMeas hBound hBoundInt
    (hDiff.mono fun a ha ϑ hϑ ↦ (ha ϑ hϑ).hasDerivAt)).2
  rw [← hLeib.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hs hNorm))]
  refine integral_congr_ae ?_; filter_upwards [hPos, hDiff] with a hpos hda
  rw [((hda θ (mem_of_mem_nhds hs)).hasDerivAt.log hpos).deriv, div_mul_cancel₀ _ hpos]

private lemma integral_withDensity_ofReal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace A] (ν : Measure A) {w : A → ℝ} {g : A → E}
    (hw_nonneg : ∀ᵐ a ∂ν, 0 ≤ w a) (hw_meas : AEStronglyMeasurable w ν) :
    ∫ a, g a ∂(ν.withDensity (fun a ↦ ENNReal.ofReal (w a))) = ∫ a, w a • g a ∂ν := by
  have hm : AEMeasurable (fun a ↦ ENNReal.ofReal (w a)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw_meas.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw_nonneg.mono fun a ha ↦ by dsimp only; rw [ENNReal.toReal_ofReal ha])

/-- Differentiating the discounted Feynman–Kac policy evaluation PDE wrt $\vartheta$ at $\theta$. -/
theorem policyEvalPDE_deriv_eq [MeasurableSpace A]
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure A) (β_disc : ℝ) {s : Set ℝ} {θ : ℝ}
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hs : s ∈ 𝓝 θ)
    (hReg : HasDominatedPolicyDensity b r πParam ν s θ t x)
    (hPDE : ∀ ϑ ∈ s, deriv (fun u ↦ V ϑ u x) t +
      ⟪policyAvgDrift b t x (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ t x a))),
        gradient (V ϑ t) x⟫ +
      (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V ϑ t) x i i) +
      policyAvgReward r t x (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ t x a))) -
      β_disc * V ϑ t x = 0)
    (hDeriv_V : HasDerivAt (fun ϑ ↦ V ϑ t x) (deriv (fun ϑ ↦ V ϑ t x) θ) θ)
    (hDeriv_Vt : HasDerivAt (fun ϑ ↦ deriv (fun u ↦ V ϑ u x) t)
      (deriv (fun u ↦ deriv (fun ϑ ↦ V ϑ u x) θ) t) θ)
    (hDeriv_grad : HasDerivAt (fun ϑ ↦ gradient (V ϑ t) x)
      (gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ t y) θ) x) θ)
    (hDeriv_lap : HasDerivAt (fun ϑ ↦ ∑ i : Fin d, hessianMatrix (V ϑ t) x i i)
      (∑ i : Fin d, hessianMatrix (fun y ↦ deriv (fun ϑ ↦ V ϑ t y) θ) x i i) θ) :
    deriv (fun u ↦ deriv (fun ϑ ↦ V ϑ u x) θ) t +
      ⟪policyAvgDrift b t x (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ t x a))),
        gradient (fun y ↦ deriv (fun ϑ ↦ V ϑ t y) θ) x⟫ +
      (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d,
        hessianMatrix (fun y ↦ deriv (fun ϑ ↦ V ϑ t y) θ) x i i) -
      β_disc * deriv (fun ϑ ↦ V ϑ t x) θ =
      -(∫ a, deriv (fun u ↦ Real.log (πParam u t x a)) θ *
        (qValue b σ r (V θ) t x a - β_disc * V θ t x) * πParam θ t x a ∂ν) := by
  obtain ⟨hNonneg, hNorm, hPos, hDiff_π, hMeas_π, hInt_π, hDerivMeas_π,
    ⟨bound_π, hBoundInt_π, hBound_π⟩, hMeas_b, hInt_b, hDerivMeas_b,
    ⟨bound_b, hBoundInt_b, hBound_b⟩, hMeas_r, hInt_r, hDerivMeas_r,
    ⟨bound_r, hBoundInt_r, hBound_r⟩⟩ := hReg
  have hLeib_b := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs hMeas_b) hInt_b hDerivMeas_b hBound_b hBoundInt_b
    (hDiff_π.mono fun a ha ϑ hϑ ↦ (ha ϑ hϑ).hasDerivAt.smul_const (b t x a))
  have hLeib_r := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs hMeas_r) hInt_r hDerivMeas_r hBound_r hBoundInt_r
    (hDiff_π.mono fun a ha ϑ hϑ ↦ (ha ϑ hϑ).hasDerivAt.mul_const (r t x a))
  have hEq0 := ((((hDeriv_Vt.add ((hLeib_b.2.congr_of_eventuallyEq (Filter.eventually_of_mem hs
    fun ϑ hϑ ↦ by simp only [policyAvgDrift_apply, integral_withDensity_ofReal_eq ν (hNonneg ϑ hϑ)
      (hMeas_π ϑ hϑ)])).inner ℝ hDeriv_grad)).add (hDeriv_lap.const_mul _)).add
    (hLeib_r.2.congr_of_eventuallyEq (Filter.eventually_of_mem hs fun ϑ hϑ ↦ by
      simp only [policyAvgReward_apply, integral_withDensity_ofReal_eq ν (hNonneg ϑ hϑ)
        (hMeas_π ϑ hϑ), smul_eq_mul]))).sub (hDeriv_V.const_mul β_disc)).unique
    ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem hs hPDE))
  have hInner_comm : ⟪∫ a, deriv (fun u ↦ πParam u t x a) θ • b t x a ∂ν, gradient (V θ t) x⟫ =
      ∫ a, deriv (fun u ↦ πParam u t x a) θ * ⟪b t x a, gradient (V θ t) x⟫ ∂ν := by
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ (gradient (V θ t) x)).integral_comp_comm hLeib_b.1]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by
      simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm])
  have hInner_int : Integrable (fun a ↦ deriv (fun u ↦ πParam u t x a) θ *
      ⟪b t x a, gradient (V θ t) x⟫) ν := ((innerSL ℝ (gradient (V θ t) x)).integrable_comp
    hLeib_b.1).congr (ae_of_all _ fun a ↦ by
      simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm])
  let c₀ : ℝ := deriv (fun u ↦ V θ u x) t +
    (2 : ℝ)⁻¹ * (σ t) ^ 2 * (∑ i : Fin d, hessianMatrix (V θ t) x i i) - β_disc * V θ t x
  have hScore_c₀ : (∫ a, deriv (fun u ↦ πParam u t x a) θ * c₀ ∂ν) = 0 := by
    rw [integral_mul_const, show (∫ a, deriv (fun u ↦ πParam u t x a) θ ∂ν) = 0 by
      rw [← score_integral_eq_zero πParam ν t x hs bound_π hNorm hPos hDiff_π hMeas_π hInt_π
        hDerivMeas_π hBound_π hBoundInt_π]
      refine integral_congr_ae ?_; filter_upwards [hPos, hDiff_π] with a hpos hda
      rw [((hda θ (mem_of_mem_nhds hs)).hasDerivAt.log hpos).deriv, div_mul_cancel₀ _ hpos],
      zero_mul]
  have hQ_eq : ⟪∫ a, deriv (fun u ↦ πParam u t x a) θ • b t x a ∂ν, gradient (V θ t) x⟫ +
      (∫ a, deriv (fun u ↦ πParam u t x a) θ * r t x a ∂ν) =
      ∫ a, deriv (fun u ↦ Real.log (πParam u t x a)) θ *
        (qValue b σ r (V θ) t x a - β_disc * V θ t x) * πParam θ t x a ∂ν := by
    rw [hInner_comm, ← add_zero ((∫ a, _ ∂ν) + _), ← hScore_c₀, show
        (∫ a, deriv (fun u ↦ πParam u t x a) θ * ⟪b t x a, gradient (V θ t) x⟫ ∂ν) +
        (∫ a, deriv (fun u ↦ πParam u t x a) θ * r t x a ∂ν) +
        (∫ a, deriv (fun u ↦ πParam u t x a) θ * c₀ ∂ν) =
        ∫ a, (deriv (fun u ↦ πParam u t x a) θ * ⟪b t x a, gradient (V θ t) x⟫ +
          deriv (fun u ↦ πParam u t x a) θ * r t x a) +
          deriv (fun u ↦ πParam u t x a) θ * c₀ ∂ν from
      (congrArg₂ (· + ·) (integral_add hInner_int hLeib_r.1).symm rfl).trans
        (integral_add (hInner_int.add hLeib_r.1) ((hBoundInt_π.mono' hDerivMeas_π
          (hBound_π.mono fun _ ha ↦ ha θ (mem_of_mem_nhds hs))).mul_const c₀)).symm]
    refine integral_congr_ae ?_; filter_upwards [hPos, hDiff_π] with a hpos hda
    rw [((hda θ (mem_of_mem_nhds hs)).hasDerivAt.log hpos).deriv, mul_right_comm,
      div_mul_cancel₀ _ hpos]
    simp only [qValue_apply, hamiltonFunction_apply, c₀]; ring
  linarith [hEq0, hQ_eq]

private lemma isSpaceTimeC12_exp_mul {U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsSpaceTimeC12 U) (β_disc t₀ : ℝ) :
    IsSpaceTimeC12 (fun s y ↦ Real.exp (-β_disc * (s - t₀)) * U s y) := by
  have hExp_diff : Differentiable ℝ (fun s : ℝ ↦ Real.exp (-β_disc * (s - t₀))) :=
    ((differentiable_id.sub_const t₀).const_mul (-β_disc)).exp
  obtain ⟨hUt, hUt_cont, hUx2, hUf1_cont, hUf2_cont⟩ := (isSpaceTimeC12_iff U).mp hU
  rw [isSpaceTimeC12_iff]
  refine ⟨fun x ↦ hExp_diff.mul (hUt x), ?_, fun s ↦ contDiff_const.mul (hUx2 s), ?_, ?_⟩
  · rw [show (Function.uncurry fun s x ↦ deriv (fun u ↦ Real.exp (-β_disc * (u - t₀)) * U u x) s) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (-β_disc * Real.exp (-β_disc * (p.1 - t₀))) *
          U p.1 p.2 + Real.exp (-β_disc * (p.1 - t₀)) * deriv (fun u ↦ U u p.2) p.1 by
      funext ⟨s, x⟩; exact (((((hasDerivAt_id s).sub_const t₀).const_mul (-β_disc)).exp.congr_deriv
        (by simp only [id_eq]; ring)).mul (hUt x s).hasDerivAt).deriv]
    exact ((continuous_const.mul (hExp_diff.continuous.comp continuous_fst)).mul
      hU.continuous).add ((hExp_diff.continuous.comp continuous_fst).mul hUt_cont)
  · rw [show (Function.uncurry fun s x ↦
        fderiv ℝ (fun y ↦ Real.exp (-β_disc * (s - t₀)) * U s y) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β_disc * (p.1 - t₀)) • fderiv ℝ (U p.1) p.2
      by funext ⟨s, x⟩
         exact (((hUx2 s).differentiable (by decide) x).hasFDerivAt.const_mul _).fderiv]
    exact (hExp_diff.continuous.comp continuous_fst).smul hUf1_cont
  · rw [show (Function.uncurry fun s x ↦ fderiv ℝ (fun y ↦
        fderiv ℝ (fun z ↦ Real.exp (-β_disc * (s - t₀)) * U s z) y) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β_disc * (p.1 - t₀)) •
        fderiv ℝ (fun y ↦ fderiv ℝ (U p.1) y) p.2 by
      funext ⟨s, x⟩; dsimp only [Function.uncurry]
      rw [show (fun y ↦ fderiv ℝ (fun z ↦ Real.exp (-β_disc * (s - t₀)) * U s z) y) =
          fun y ↦ Real.exp (-β_disc * (s - t₀)) • fderiv ℝ (U s) y by
        funext y; exact (((hUx2 s).differentiable (by decide) y).hasFDerivAt.const_mul _).fderiv]
      exact ((((hUx2 s).fderiv_right (m := 1) (by decide)).differentiable (by decide)
        x).hasFDerivAt.const_smul (Real.exp (-β_disc * (s - t₀)))).fderiv]
    exact (hExp_diff.continuous.comp continuous_fst).smul hUf2_cont

private lemma brownianIntegrable_exp_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (β_disc t₀ : ℝ) :
    BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ Real.exp (-β_disc * ((s : ℝ) - t₀)) * H s ω) := by
  let K : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.exp (-β_disc * ((s : ℝ) - t₀))
  have hK_pred : IsStronglyPredictable ℱ K :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ Real.continuous_exp.comp
        ((NNReal.continuous_coe.sub continuous_const).const_mul (-β_disc))
  have hK_memLp (T : ℝ≥0) : MemLp (Function.uncurry K) ∞
      (((volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
    let μT : Measure ℝ≥0 :=
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
    refine memLp_top_of_bound ((hK_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable)
      (Real.exp (|β_disc| * ((T : ℝ) + |t₀|))) ?_
    have h_ae_t : ∀ᵐ (s : ℝ≥0) ∂μT, (s : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) := by
      rw [ae_iff, show {s : ℝ≥0 | ¬ (s : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ)} =
          ((↑) : ℝ≥0 → ℝ) ⁻¹' (Set.Ioc (0 : ℝ) (T : ℝ))ᶜ from rfl,
        (NNReal.isEmbedding_coe.measurableEmbedding
          (NNReal.range_coe ▸ measurableSet_Ici)).comap_apply]
      exact measure_mono_null (Set.image_preimage_subset _ _) (by simp)
    filter_upwards [(Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ioc.preimage NNReal.continuous_coe.measurable).preimage measurable_fst)).mpr
      (h_ae_t.mono fun _ hs ↦ ae_of_all _ fun _ ↦ hs)] with p hp
    simp only [Function.uncurry, K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])).trans
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by rw [abs_of_nonneg p.1.coe_nonneg]; linarith [hp.2])) (abs_nonneg _)))
  simpa only [show (fun (s : ℝ≥0) ω ↦ H s ω * K s ω) = fun (s : ℝ≥0) ω ↦
    Real.exp (-β_disc * ((s : ℝ) - t₀)) * H s ω by ext s ω; simp only [K, mul_comm]] using
    hH.mul hK_pred hK_memLp

/-- **Genuine Stochastic Itô Substitution and Martingale Vanishing (Appendix B.2, eq. (1060))**. -/
theorem policyGradient_ito_substitution_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω)
    [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : IsSpaceTimeC12 V) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ → Ω → A)
    (φ : ℝ → Ω → ℝ) (β_disc : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    (hSol : IsIsotropicSDESolution hB (fun u ω ↦ b u (X u ω) (a u ω)) σ T X)
    (hHw_bi : ∀ j : Fin d, BrownianIntegrable ℱ P_traj (fun (s : ℝ≥0) ω ↦ (Set.Ioc t T).indicator
      (fun _ ↦ Real.exp (-β_disc * ((s : ℝ) - (t : ℝ))) * φ (s : ℝ) ω *
        (gradient (V (s : ℝ)) (X (s : ℝ) ω) j * σ (s : ℝ))) s))
    (hQ_prod : Integrable (Function.uncurry fun s ω ↦ Real.exp (-β_disc * (s - (t : ℝ))) * φ s ω *
        (qValue b σ r V s (X s ω) (a s ω) - β_disc * V s (X s ω)))
      ((volume.restrict (Set.Icc (t : ℝ) (T : ℝ))).prod P_traj)) :
    (∀ᵐ ω ∂P_traj, V (T : ℝ) (X (T : ℝ) ω) - V (t : ℝ) (X (t : ℝ) ω) =
      multiLocalItoIntegral hB (fun j u ω' ↦ (Set.Ioc t T).indicator (fun _ ↦
        gradient (V (u : ℝ)) (X (u : ℝ) ω') j * σ (u : ℝ)) u) T ω +
      ∫ u in Set.Ioc t T, (deriv (fun s ↦ V s (X (u : ℝ) ω)) (u : ℝ) +
        ⟪b (u : ℝ) (X (u : ℝ) ω) (a (u : ℝ) ω), gradient (V (u : ℝ)) (X (u : ℝ) ω)⟫ +
        (2 : ℝ)⁻¹ * (σ (u : ℝ)) ^ 2 *
          ∑ i : Fin d, hessianMatrix (V (u : ℝ)) (X (u : ℝ) ω) i i) ∂nnvolume) ∧
    (∫ ω, (indepMultiIto hB (fun j (s : ℝ≥0) ω' ↦ (Set.Ioc t T).indicator (fun _ ↦
        Real.exp (-β_disc * ((s : ℝ) - (t : ℝ))) * φ (s : ℝ) ω' *
          (gradient (V (s : ℝ)) (X (s : ℝ) ω') j * σ (s : ℝ))) s) T ω +
      ∫ s in Set.Icc (t : ℝ) (T : ℝ), Real.exp (-β_disc * (s - (t : ℝ))) * φ s ω *
        ((deriv (fun u ↦ V u (X s ω)) s + ⟪b s (X s ω) (a s ω), gradient (V s) (X s ω)⟫ +
          (2 : ℝ)⁻¹ * (σ s) ^ 2 * ∑ i : Fin d, hessianMatrix (V s) (X s ω) i i) +
          (r s (X s ω) (a s ω) - β_disc * V s (X s ω)))) ∂P_traj =
      ∫ s in Set.Icc (t : ℝ) (T : ℝ), ∫ ω, Real.exp (-β_disc * (s - (t : ℝ))) * φ s ω *
        (qValue b σ r V s (X s ω) (a s ω) - β_disc * V s (X s ω)) ∂P_traj) := by
  have hIto := ito_formula_isotropic_sub hB hc hV htT hSol; refine ⟨hIto, ?_⟩
  simp_rw [show ∀ ω, (∫ s in Set.Icc (t : ℝ) (T : ℝ), Real.exp (-β_disc * (s - (t : ℝ))) *
      φ s ω * ((deriv (fun u ↦ V u (X s ω)) s + ⟪b s (X s ω) (a s ω), gradient (V s) (X s ω)⟫ +
        (2 : ℝ)⁻¹ * (σ s) ^ 2 * ∑ i : Fin d, hessianMatrix (V s) (X s ω) i i) +
        (r s (X s ω) (a s ω) - β_disc * V s (X s ω)))) =
      ∫ s in Set.Icc (t : ℝ) (T : ℝ), Real.exp (-β_disc * (s - (t : ℝ))) * φ s ω *
        (qValue b σ r V s (X s ω) (a s ω) - β_disc * V s (X s ω)) from fun ω ↦
    setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      simp only [qValue_apply, hamiltonFunction_apply]; ring]
  have hQ_right : Integrable (fun ω ↦ ∫ s in Set.Icc (t : ℝ) (T : ℝ),
      Real.exp (-β_disc * (s - (t : ℝ))) * φ s ω *
        (qValue b σ r V s (X s ω) (a s ω) - β_disc * V s (X s ω))) P_traj :=
    hQ_prod.integral_prod_right
  rw [integral_add ((hB.memLp_indepMultiIto hc hHw_bi T).integrable one_le_two) hQ_right,
    hB.integral_indepMultiIto_eq_zero hc hHw_bi T, zero_add]
  exact (integral_integral_swap hQ_prod).symm

/-- Dominated-convergence conditions for differentiating $V^\vartheta = \int V^\vartheta(0, x)
\,\rho(\mathrm{d}x)$ wrt $\vartheta$ in a normed space `H` (`ℝ` or `ℝ^p`) at `θ ∈ s`. -/
def HasInitialValueLeibniz {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (V : H → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (s : Set H) (θ : H) : Prop :=
  (∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦ V ϑ 0 x) ρ) ∧ Integrable (fun x ↦ V θ 0 x) ρ ∧
  AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun ϑ ↦ V ϑ 0 x) θ) ρ ∧
  (∀ᵐ x ∂ρ, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun v ↦ V v 0 x) ϑ) ∧
  ∃ bound_V0 : EuclideanSpace ℝ (Fin d) → ℝ, Integrable bound_V0 ρ ∧
    ∀ᵐ x ∂ρ, ∀ ϑ ∈ s, ‖fderiv ℝ (fun v ↦ V v 0 x) ϑ‖ ≤ bound_V0 x

/-- Characterization of `HasInitialValueLeibniz`. -/
theorem hasInitialValueLeibniz_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (V : H → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (s : Set H) (θ : H) :
    HasInitialValueLeibniz V ρ s θ ↔
      (∀ ϑ ∈ s, AEStronglyMeasurable (fun x ↦ V ϑ 0 x) ρ) ∧ Integrable (fun x ↦ V θ 0 x) ρ ∧
      AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun ϑ ↦ V ϑ 0 x) θ) ρ ∧
      (∀ᵐ x ∂ρ, ∀ ϑ ∈ s, DifferentiableAt ℝ (fun v ↦ V v 0 x) ϑ) ∧
      ∃ bound_V0 : EuclideanSpace ℝ (Fin d) → ℝ, Integrable bound_V0 ρ ∧
        ∀ᵐ x ∂ρ, ∀ ϑ ∈ s, ‖fderiv ℝ (fun v ↦ V v 0 x) ϑ‖ ≤ bound_V0 x := by rfl

/-- **Appendix B.2, Lemma 8.2 (Discounted Jia–Zhou Policy Gradient Representation)**. -/
theorem jiaZhou_policy_gradient_representation [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure A) (β_disc : ℝ) {s : Set ℝ} {θ : ℝ}
    {t T : ℝ≥0} (hs : s ∈ 𝓝 θ) (htT : t ≤ T) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hTerm : ∀ ϑ ∈ s, ∀ x, V ϑ (T : ℝ) x = h x)
    (hReg : HasPolicyGradientRegularity P_traj ℱ b σ r πParam V X ν s θ t T)
    (hPDE : ∀ ϑ ∈ s, ∀ u ∈ Set.Icc (t : ℝ) (T : ℝ), ∀ x, deriv (fun v ↦ V ϑ v x) u +
        ⟪policyAvgDrift b u x (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ u x a))),
          gradient (V ϑ u) x⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * (∑ i : Fin d, hessianMatrix (V ϑ u) x i i) +
        policyAvgReward r u x (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ u x a))) -
        β_disc * V ϑ u x = 0)
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω)
        (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ u (X u ω) a)))) σ T X)
    (hUt_int : Integrable (fun ω ↦ deriv (fun ϑ ↦ V ϑ (t : ℝ) (X (t : ℝ) ω)) θ) P_traj)
    (hRHS_prod : Integrable (Function.uncurry fun u ω ↦ Real.exp (-β_disc * (u - (t : ℝ))) *
        ∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
          (qValue b σ r (V θ) u (X u ω) a - β_disc * V θ u (X u ω)) *
          πParam θ u (X u ω) a ∂ν)
      ((volume.restrict (Set.Icc (t : ℝ) (T : ℝ))).prod P_traj)) :
    (∫ ω, deriv (fun ϑ ↦ V ϑ (t : ℝ) (X (t : ℝ) ω)) θ ∂P_traj) =
      ∫ u in Set.Icc (t : ℝ) (T : ℝ), ∫ ω, Real.exp (-β_disc * (u - (t : ℝ))) *
        (∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
          (qValue b σ r (V θ) u (X u ω) a - β_disc * V θ u (X u ω)) *
          πParam θ u (X u ω) a ∂ν) ∂P_traj := by
  obtain ⟨hU_C12, hDomπ, hDeriv_V, hDeriv_Vt, hDeriv_grad, hDeriv_lap, hHU_bi⟩ := hReg
  let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x ↦ deriv (fun ϑ ↦ V ϑ u x) θ
  let W : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x ↦ Real.exp (-β_disc * (u - (t : ℝ))) * U u x
  have hU_T (x) : U (T : ℝ) x = 0 := ((hasDerivAt_const θ (h x)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hs fun ϑ hϑ ↦ hTerm ϑ hϑ x)).deriv
  have hW_T (x) : W (T : ℝ) x = 0 := by simp only [W, hU_T, mul_zero]
  have hW_t (x) : W (t : ℝ) x = U (t : ℝ) x := by simp [W]
  have hU_diff (u x) : DifferentiableAt ℝ (U u) x :=
    ((isSpaceTimeC12_iff U).mp hU_C12 |>.2.2.1 u |>.differentiable (by decide)).differentiableAt
  have hW_grad (u x) : gradient (W u) x = Real.exp (-β_disc * (u - (t : ℝ))) • gradient (U u) x :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by
      simpa only [map_smul] using (hasGradientAt_iff_hasFDerivAt.mp
        (hU_diff u x).hasGradientAt).const_mul (Real.exp (-β_disc * (u - (t : ℝ)))))).gradient
  have hW_hess (u x) (i : Fin d) : hessianMatrix (W u) x i i =
      Real.exp (-β_disc * (u - (t : ℝ))) * hessianMatrix (U u) x i i := by
    have hfd (y) : fderiv ℝ (W u) y (EuclideanSpace.single i 1) =
        Real.exp (-β_disc * (u - (t : ℝ))) * fderiv ℝ (U u) y (EuclideanSpace.single i 1) := by
      rw [((hU_diff u y).hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul]
    simp only [hessianMatrix_apply, hfd]
    rw [(((((isSpaceTimeC12_iff U).mp hU_C12 |>.2.2.1 u).fderiv_right (m := 1)
      (by decide)).differentiable (by decide) x).clm_apply
      (differentiableAt_const _)).hasFDerivAt.const_mul _ |>.fderiv, smul_apply, smul_eq_mul]
  have hW_time (u x) : deriv (fun v ↦ W v x) u =
      Real.exp (-β_disc * (u - (t : ℝ))) * (deriv (fun v ↦ U v x) u - β_disc * U u x) := by
    have hExp : HasDerivAt (fun v : ℝ ↦ Real.exp (-β_disc * (v - (t : ℝ))))
        (-β_disc * Real.exp (-β_disc * (u - (t : ℝ)))) u :=
      ((((hasDerivAt_id u).sub_const (t : ℝ)).const_mul (-β_disc)).exp).congr_deriv
        (by simp only [id_eq]; ring)
    have hMul := hExp.mul ((isSpaceTimeC12_iff U).mp hU_C12 |>.1 x u).hasDerivAt
    rw [show (fun v ↦ W v x) = (fun v ↦ Real.exp (-β_disc * (v - (t : ℝ)))) * fun v ↦ U v x
      from rfl, hMul.deriv]; ring
  have hHW_bi (j : Fin d) : BrownianIntegrable ℱ P_traj
      (fun (u : ℝ≥0) ω ↦ gradient (W (u : ℝ)) (X (u : ℝ) ω) j * σ (u : ℝ)) := by
    rw [show (fun (u : ℝ≥0) ω ↦ gradient (W (u : ℝ)) (X (u : ℝ) ω) j * σ (u : ℝ)) =
        fun (u : ℝ≥0) ω ↦ Real.exp (-β_disc * ((u : ℝ) - (t : ℝ))) *
          (gradient (U (u : ℝ)) (X (u : ℝ) ω) j * σ (u : ℝ)) by
      ext u ω; rw [hW_grad]; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]]
    exact brownianIntegrable_exp_mul (hHU_bi j) β_disc (t : ℝ)
  let b_eff : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun u ω ↦
    policyAvgDrift b u (X u ω) (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ u (X u ω) a)))
  have hGen_match (u : ℝ) (hu : u ∈ Set.Icc (t : ℝ) (T : ℝ)) (ω : Ω) :
      deriv (fun v ↦ W v (X u ω)) u + ⟪b_eff u ω, gradient (W u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (W u) (X u ω) i i =
        -(Real.exp (-β_disc * (u - (t : ℝ))) *
          ∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
            (qValue b σ r (V θ) u (X u ω) a - β_disc * V θ u (X u ω)) *
            πParam θ u (X u ω) a ∂ν) := by
    have hPDE_U := policyEvalPDE_deriv_eq b σ r πParam V ν β_disc u (X u ω) hs
      (hDomπ u hu (X u ω)) (fun ϑ hϑ ↦ hPDE ϑ hϑ u hu (X u ω)) (hDeriv_V u hu (X u ω))
      (hDeriv_Vt u hu (X u ω)) (hDeriv_grad u hu (X u ω)) (hDeriv_lap u hu (X u ω))
    rw [hW_time, hW_grad, inner_smul_right]; simp_rw [hW_hess, ← Finset.mul_sum]
    rw [show Real.exp (-β_disc * (u - (t : ℝ))) * (deriv (fun v ↦ U v (X u ω)) u -
        β_disc * U u (X u ω)) + Real.exp (-β_disc * (u - (t : ℝ))) * ⟪b_eff u ω,
        gradient (U u) (X u ω)⟫ + (2 : ℝ)⁻¹ * (σ u) ^ 2 * (Real.exp (-β_disc * (u - (t : ℝ))) *
        ∑ i : Fin d, hessianMatrix (U u) (X u ω) i i) = Real.exp (-β_disc * (u - (t : ℝ))) *
        (deriv (fun v ↦ U v (X u ω)) u + ⟪b_eff u ω, gradient (U u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (U u) (X u ω) i i -
        β_disc * U u (X u ω)) by ring, hPDE_U]; ring
  have hDynkin := integral_ito_spacetime_sub_eq hB hc (isSpaceTimeC12_exp_mul hU_C12 β_disc (t : ℝ))
    htT hSol hHW_bi (by simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hUt_int)
    (by simpa only [show ∀ x, deriv (fun ϑ ↦ V ϑ (T : ℝ) x) θ = 0 from hU_T, mul_zero] using
      integrable_const (0 : ℝ))
    (hRHS_prod.neg.congr (((Measure.ae_prod_iff_ae_ae
      (measurableSet_Icc.preimage measurable_fst)).mpr ((ae_restrict_mem measurableSet_Icc).mono
      fun _ hu ↦ ae_of_all _ fun _ ↦ hu)).mono fun ⟨u, ω⟩ hu ↦ (hGen_match u hu ω).symm))
  have hLHS : (∫ ω, W (T : ℝ) (X (T : ℝ) ω) ∂P_traj) - (∫ ω, W (t : ℝ) (X (t : ℝ) ω) ∂P_traj) =
      -(∫ ω, U (t : ℝ) (X (t : ℝ) ω) ∂P_traj) := by
        simp_rw [hW_T, hW_t]; rw [integral_zero, zero_sub]
  have hRHS : (∫ u in Set.Icc (t : ℝ) (T : ℝ), ∫ ω, (deriv (fun v ↦ W v (X u ω)) u +
        ⟪b_eff u ω, gradient (W u) (X u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (W u) (X u ω) i i) ∂P_traj) =
      -(∫ u in Set.Icc (t : ℝ) (T : ℝ), ∫ ω, Real.exp (-β_disc * (u - (t : ℝ))) *
        (∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
          (qValue b σ r (V θ) u (X u ω) a - β_disc * V θ u (X u ω)) *
          πParam θ u (X u ω) a ∂ν) ∂P_traj) := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun ω ↦ hGen_match u hu ω)
  linarith [hDynkin, hLHS, hRHS]

/-- **Theorem 4.1 (`thm:PG formula`, scalar parameter $\theta \in \mathbb{R}$)**. -/
theorem hasDerivAt_policyPerformance_eq_policyGradient [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) {s : Set ℝ} {θ : ℝ} (T : ℝ≥0)
    (hs : s ∈ 𝓝 θ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hρ : P_traj.map (X 0) = ρ) (hPt : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), P_traj.map (X u) = P u)
    (hX_meas : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), AEMeasurable (X u) P_traj)
    (hTerm : ∀ ϑ ∈ s, ∀ x, V ϑ (T : ℝ) x = h x)
    (hReg : HasPolicyGradientRegularity P_traj ℱ b σ r πParam V X ν s θ 0 T)
    (hPDE : ∀ ϑ ∈ s, ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, SatisfiesPolicyEvaluationPDE b σ r
      (fun v y ↦ ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ v y a))) (V ϑ) u x)
    (hInit : HasInitialValueLeibniz V ρ s θ)
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω)
        (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ u (X u ω) a)))) σ T X)
    (hScoreQ_meas : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable (fun x ↦ ∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) θ *
        qValue b σ r (V θ) u x a * πParam θ u x a ∂ν) (P u))
    (hRHS_prod : Integrable (Function.uncurry fun u ω ↦
      ∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
        qValue b σ r (V θ) u (X u ω) a * πParam θ u (X u ω) a ∂ν)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj)) :
    HasDerivAt (fun ϑ ↦ policyPerformance (V ϑ 0) ρ)
      (∫ u in Set.Icc (0 : ℝ) (T : ℝ), ∫ x,
        (∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) θ *
          qValue b σ r (V θ) u x a * πParam θ u x a ∂ν) ∂(P u)) θ := by
  obtain ⟨hV0_meas, hV0_int, hF0_meas, hDiff_V0, ⟨bound_V0, hBoundInt_V0, hBound_V0⟩⟩ := hInit
  have hU0_meas : AEStronglyMeasurable (fun x ↦ deriv (fun ϑ ↦ V ϑ 0 x) θ) ρ :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_aestronglyMeasurable hF0_meas).congr
      (ae_of_all _ fun x ↦ by
        simp only [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv, smul_eq_mul, one_mul])
  have hBound_V0' : ∀ᵐ x ∂ρ, ∀ ϑ ∈ s, ‖deriv (fun v ↦ V v 0 x) ϑ‖ ≤ bound_V0 x :=
    hBound_V0.mono fun _ hx ϑ hϑ ↦ norm_deriv_eq_norm_fderiv.trans_le (hx ϑ hϑ)
  have hLeib_V0 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.eventually_of_mem hs hV0_meas) hV0_int hU0_meas hBound_V0' hBoundInt_V0
    (hDiff_V0.mono fun _ hx ϑ hϑ ↦ (hx ϑ hϑ).hasDerivAt)
  have hU0_int_traj : Integrable (fun ω ↦ deriv (fun ϑ ↦ V ϑ 0 (X 0 ω)) θ) P_traj :=
    (integrable_map_measure (hρ ▸ hU0_meas :
      AEStronglyMeasurable (fun x ↦ deriv (fun ϑ ↦ V ϑ 0 x) θ) (P_traj.map (X 0)))
      (hX_meas 0 ⟨le_rfl, T.coe_nonneg⟩)).mp (hρ ▸ hLeib_V0.1)
  have hJZ := jiaZhou_policy_gradient_representation P_traj hB hc b σ r h πParam V ν 0
    hs (zero_le (a := T)) X hTerm hReg
    (fun ϑ hϑ u hu x ↦ by
      have hp := (satisfiesPolicyEvaluationPDE_iff _ _ _ _ _ _ _).mp
        (hPDE ϑ hϑ u (by simpa only [NNReal.coe_zero] using hu) x); linarith)
    hSol (by simpa only [NNReal.coe_zero] using hU0_int_traj)
    (hRHS_prod.congr (ae_of_all _ fun ⟨u, ω⟩ ↦ by
      simp only [Function.uncurry, neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero]))
  have hEq_total : (∫ x, deriv (fun ϑ ↦ V ϑ 0 x) θ ∂ρ) =
      ∫ u in Set.Icc (0 : ℝ) (T : ℝ), ∫ x,
        (∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) θ *
          qValue b σ r (V θ) u x a * πParam θ u x a ∂ν) ∂(P u) := by
    rw [← hρ, integral_map (hX_meas 0 ⟨le_rfl, T.coe_nonneg⟩) (by rw [hρ]; exact hU0_meas),
      show (∫ ω, deriv (fun ϑ ↦ V ϑ 0 (X 0 ω)) θ ∂P_traj) = ∫ u in Set.Icc (0 : ℝ) (T : ℝ), ∫ ω,
        (∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
          qValue b σ r (V θ) u (X u ω) a * πParam θ u (X u ω) a ∂ν) ∂P_traj by
        simpa only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, one_mul,
          sub_zero] using hJZ]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    rw [← hPt u hu, integral_map (hX_meas u hu) (by rw [hPt u hu]; exact hScoreQ_meas u hu)]
  rw [hEq_total] at hLeib_V0; simpa only [policyPerformance_apply] using hLeib_V0.2

/-- **Theorem 4.1 (`thm:PG formula`, vector parameter $\theta \in \mathbb{R}^p$)**. -/
theorem hasGradientAt_policyPerformance_eq_policyGradient [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πParam : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure A) {s : Set (EuclideanSpace ℝ (Fin p))} {θ : EuclideanSpace ℝ (Fin p)} (T : ℝ≥0)
    (hs : s ∈ 𝓝 θ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hρ : P_traj.map (X 0) = ρ) (hPt : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), P_traj.map (X u) = P u)
    (hX_meas : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), AEMeasurable (X u) P_traj)
    (hTerm : ∀ ϑ ∈ s, ∀ x, V ϑ (T : ℝ) x = h x)
    (hPDE : ∀ ϑ ∈ s, ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, SatisfiesPolicyEvaluationPDE b σ r
      (fun v y ↦ ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ v y a))) (V ϑ) u x)
    (hInit : HasInitialValueLeibniz V ρ s θ)
    (hDiff_logπ : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ᵐ a ∂ν,
      DifferentiableAt ℝ (fun u ↦ Real.log (πParam u t x a)) θ)
    (hInt_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, Integrable (fun a ↦
      (qValue b σ r (V θ) t x a * πParam θ t x a) •
        gradient (fun u ↦ Real.log (πParam u t x a)) θ) ν)
    (hInt_x : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), Integrable (fun x ↦ ∫ a,
      (qValue b σ r (V θ) t x a * πParam θ t x a) •
        gradient (fun u ↦ Real.log (πParam u t x a)) θ ∂ν) (P t))
    (hInt_t : IntegrableOn (fun t ↦ ∫ x, (∫ a,
      (qValue b σ r (V θ) t x a * πParam θ t x a) •
        gradient (fun u ↦ Real.log (πParam u t x a)) θ ∂ν) ∂(P t)) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω)
        (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ u (X u ω) a)))) σ T X)
    (hSlice_Reg : ∀ k : Fin p, HasPolicyGradientRegularity P_traj ℱ b σ r
      (fun τ ↦ πParam (θ + τ • EuclideanSpace.single k 1))
      (fun τ ↦ V (θ + τ • EuclideanSpace.single k 1)) X ν
      {τ : ℝ | θ + τ • EuclideanSpace.single k 1 ∈ s} 0 0 T)
    (hSlice_ScoreQ_meas : ∀ k : Fin p, ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable (fun x ↦
        ∫ a, deriv (fun τ : ℝ ↦ Real.log (πParam (θ + τ • EuclideanSpace.single k 1) u x a)) 0 *
          qValue b σ r (V θ) u x a * πParam θ u x a ∂ν) (P u))
    (hSlice_RHS_prod : ∀ k : Fin p, Integrable (Function.uncurry fun u ω ↦
      ∫ a, deriv (fun τ : ℝ ↦
        Real.log (πParam (θ + τ • EuclideanSpace.single k 1) u (X u ω) a)) 0 *
        qValue b σ r (V θ) u (X u ω) a * πParam θ u (X u ω) a ∂ν)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj)) :
    HasGradientAt (fun ϑ ↦ policyPerformance (V ϑ 0) ρ)
      (policyGradientFunctional
        (fun t x a ↦ gradient (fun u ↦ Real.log (πParam u t x a)) θ)
        (πParam θ) (qValue b σ r (V θ)) P ν (T : ℝ)) θ := by
  obtain ⟨hV0_meas, hV0_int, hF0_meas, hDiff_V0, ⟨bound_V0, hBoundInt_V0, hBound_V0⟩⟩ := hInit
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
  have hLeib_fd := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Filter.eventually_of_mem hs hV0_meas) hV0_int hF0_meas hBound_V0 hBoundInt_V0
    (hDiff_V0.mono fun _ hx ϑ hϑ ↦ (hx ϑ hϑ).hasFDerivAt)
  set g₀ := L.symm (∫ x, fderiv ℝ (fun ϑ ↦ V ϑ 0 x) θ ∂ρ)
  set gPG := policyGradientFunctional
    (fun t x a ↦ gradient (fun u ↦ Real.log (πParam u t x a)) θ)
    (πParam θ) (qValue b σ r (V θ)) P ν (T : ℝ)
  have hEq : g₀ = gPG := by
    ext k
    let e_k : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single k (1 : ℝ)
    let line : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦ θ + τ • e_k
    have hline0 : line 0 = θ := by simp only [line, zero_smul, add_zero]
    have hs_k : line ⁻¹' s ∈ 𝓝 (0 : ℝ) :=
      (by fun_prop : Continuous line).continuousAt.preimage_mem_nhds (by rwa [hline0])
    have hline_deriv (τ : ℝ) : HasDerivAt line e_k τ := by
      convert ((hasDerivAt_id τ).smul_const e_k).const_add θ using 1 <;> simp [line]
    have hSlice_fderiv (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
        (hd : DifferentiableAt ℝ (fun v ↦ V v 0 x) (line τ)) :
        fderiv ℝ (fun v ↦ V (line v) 0 x) τ =
          (fderiv ℝ (fun v ↦ V v 0 x) (line τ) e_k) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [fderiv_eq_smul_deriv, one_smul,
        show (fun v ↦ V (line v) 0 x) = (fun v ↦ V v 0 x) ∘ line from rfl,
        (hd.hasFDerivAt.comp_hasDerivAt τ (hline_deriv τ)).deriv,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    have hSlice_init : HasInitialValueLeibniz (fun τ ↦ V (line τ)) ρ (line ⁻¹' s) 0 := by
      refine ⟨fun τ hτ ↦ hV0_meas (line τ) hτ, by dsimp only; rw [hline0]; exact hV0_int, ?_,
        hDiff_V0.mono fun _ hx τ hτ ↦ (hx (line τ) hτ).comp τ (hline_deriv τ).differentiableAt,
        ⟨bound_V0, hBoundInt_V0, ?_⟩⟩
      · refine (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).comp
          (ContinuousLinearMap.apply ℝ ℝ e_k)).continuous.comp_aestronglyMeasurable
          hF0_meas).congr ?_
        filter_upwards [hDiff_V0] with x hx
        rw [hSlice_fderiv x 0 (by rw [hline0]; exact hx θ (mem_of_mem_nhds hs)), hline0]; ext; simp
      · filter_upwards [hDiff_V0, hBound_V0] with x hdx hbd τ hτ
        rw [hSlice_fderiv x τ (hdx (line τ) hτ), norm_smul, ContinuousLinearMap.norm_id, mul_one]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [e_k])).trans (hbd (line τ) hτ)
    have hCoord := hasDerivAt_policyPerformance_eq_policyGradient P_traj hB hc b σ r h
      (fun τ ↦ πParam (line τ)) (fun τ ↦ V (line τ)) P ρ ν T hs_k X hρ hPt hX_meas
      (fun τ hτ x ↦ hTerm (line τ) hτ x) (hSlice_Reg k)
      (fun τ hτ u hu x ↦ hPDE (line τ) hτ u hu x) hSlice_init
      (by simp only [hline0]; exact hSol) (by simp only [hline0]; exact hSlice_ScoreQ_meas k)
      (by simp only [hline0]; exact hSlice_RHS_prod k)
    have hcomp : HasDerivAt (fun τ : ℝ ↦ policyPerformance (V (line τ) 0) ρ) (g₀ k) 0 := by
      simp only [policyPerformance_apply]
      refine ((hline0.symm ▸ hLeib_fd : HasFDerivAt (fun x ↦ ∫ a, V x 0 a ∂ρ)
        (∫ a, fderiv ℝ (fun v ↦ V v 0 a) θ ∂ρ) (line 0)).comp_hasDerivAt 0
        (hline_deriv 0)).congr_deriv ?_
      rw [show (∫ x, fderiv ℝ (fun ϑ ↦ V ϑ 0 x) θ ∂ρ) = L g₀ from
        (LinearIsometryEquiv.apply_symm_apply L _).symm]
      simp only [L, InnerProductSpace.toDual_apply_apply, e_k,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    rw [hcomp.unique (by simpa only [hline0] using hCoord)]
    let proj_k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj k
    dsimp only [gPG]; change _ = proj_k (policyGradientFunctional _ _ _ _ _ _)
    rw [policyGradientFunctional_apply, ← proj_k.integral_comp_comm hInt_t]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [← proj_k.integral_comp_comm (hInt_x t ht)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← proj_k.integral_comp_comm (hInt_a t ht x)]
    refine integral_congr_ae ?_
    filter_upwards [hDiff_logπ t ht x] with a hda
    have hda0 : DifferentiableAt ℝ (fun u ↦ Real.log (πParam u t x a)) (line 0) := hline0.symm ▸ hda
    have hlog_slice : HasDerivAt (fun τ : ℝ ↦ Real.log (πParam (line τ) t x a))
        ((gradient (fun u ↦ Real.log (πParam u t x a)) θ) k) 0 := by
      refine ((hasGradientAt_iff_hasFDerivAt.mp hda0.hasGradientAt).comp_hasDerivAt 0
        (hline_deriv 0)).congr_deriv ?_
      rw [hline0]; simp only [InnerProductSpace.toDual_apply_apply, e_k,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    rw [hlog_slice.deriv]; simp only [proj_k, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [← hEq]; refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  rw [LinearIsometryEquiv.apply_symm_apply L _]
  simpa only [policyPerformance_apply] using hLeib_fd

/-- **Gradient matching `CRL4DM_arxiv.tex:L630` eq. (ii)**:
$\partial_{\hat{\theta}} L^\theta(\hat{\theta})|_{\hat{\theta}=\theta} =
  \partial_\theta V^\theta$. -/
theorem hasDerivAt_localApproxObjective_eq_policyPerformance [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πParam : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) {s : Set ℝ} {θ : ℝ} (T : ℝ≥0)
    (hs_open : IsOpen s) (hθs : θ ∈ s) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hρ : P_traj.map (X 0) = ρ) (hPt : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), P_traj.map (X u) = P u)
    (hX_meas : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), AEMeasurable (X u) P_traj)
    (hTerm : ∀ ϑ ∈ s, ∀ x, V ϑ (T : ℝ) x = h x)
    (hReg : HasPolicyGradientRegularity P_traj ℱ b σ r πParam V X ν s θ 0 T)
    (hPDE : ∀ ϑ ∈ s, ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, SatisfiesPolicyEvaluationPDE b σ r
      (fun v y ↦ ν.withDensity (fun a ↦ ENNReal.ofReal (πParam ϑ v y a))) (V ϑ) u x)
    (hInit : HasInitialValueLeibniz V ρ s θ)
    (hSol : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (X u ω)
        (ν.withDensity (fun a ↦ ENNReal.ofReal (πParam θ u (X u ω) a)))) σ T X)
    (hScoreQ_meas : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ),
      AEStronglyMeasurable (fun x ↦ ∫ a, deriv (fun v ↦ Real.log (πParam v u x a)) θ *
        qValue b σ r (V θ) u x a * πParam θ u x a ∂ν) (P u))
    (hRHS_prod : Integrable (Function.uncurry fun u ω ↦
      ∫ a, deriv (fun v ↦ Real.log (πParam v u (X u ω) a)) θ *
        qValue b σ r (V θ) u (X u ω) a * πParam θ u (X u ω) a ∂ν)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hDomL : HasDominatedTripleIntegral πParam (qValue b σ r (V θ)) P ν s θ (T : ℝ)) :
    deriv (fun θHat ↦ localApproxObjective (policyPerformance (V θ 0) ρ)
        (πParam θHat) (πParam θ) (qValue b σ r (V θ)) P ν (T : ℝ)) θ =
      deriv (fun ϑ ↦ policyPerformance (V ϑ 0) ρ) θ := by
  rw [(hasDerivAt_localApproxObjective_eq_policyGradient (policyPerformance (V θ 0) ρ) πParam
      (qValue b σ r (V θ)) P ν (T : ℝ) hs_open hθs hDomL).deriv,
    (hasDerivAt_policyPerformance_eq_policyGradient P_traj hB hc b σ r h πParam V P ρ ν T
      (hs_open.mem_nhds hθs) X hρ hPt hX_meas hTerm hReg hPDE hInit hSol hScoreQ_meas
      hRHS_prod).deriv]

end Papers.arxiv_2502_01819
