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

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Moments.Covariance

/-!
# Score CLT and Stochastic Equicontinuity for Mallows Parameter Estimation (`arXiv:2507.08108v1`)

This module establishes the two technical pillars underlying asymptotic normality of the exact MLE
and approximate score estimators in Section 2.2–2.3 and Appendix B.2–B.3 of `arXiv:2507.08108v1`
under standard Lean axioms:

1. **Score Central Limit Theorem**:
   * `tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad` (and `_knownSigma`): for i.i.d. rankings
     `πs` drawn from `mallowsMeasure n α₀ β₀ σ₀` and central ranking estimators `σ_hat`
     satisfying `σ_hat m ω = σ₀` eventually almost surely, the rescaled negative log-likelihood
     gradient $\sqrt{m} \bigl(-\nabla \mathcal{L}_m(\theta_0; \hat{\sigma}_m)\bigr)$ converges in
     distribution to $\mathcal{N}(0, \mathcal{I}_{\alpha_0, \beta_0})$.
2. **Stochastic equicontinuity of the empirical negative gradient**:
   * `mallowsEmpiricalNegGrad_sub_popNegGrad_eq_centered`: exact algebraic cancellation of the
     model-implied expectations in the empirical minus population negative gradient difference at
     fixed central ranking $\sigma_0$.
   * `tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob` and
     `tendsto_measureReal_mallowsEmpiricalNegGrad_equicont`: on any compact subset
     $\Theta \subseteq (0, \infty)^2$, the empirical-minus-population difference satisfies the
     $o_P(m^{-1/2} + \|\hat{\theta}_m - \theta_0\|)$ stochastic equicontinuity bound required by
     `ProbabilityTheory.tendstoInDistribution_information_equality_multivariateGaussian`.

## Main declarations

* `Papers.«arxiv-2507.08108».tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad`,
  `Papers.«arxiv-2507.08108».tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad_knownSigma`.
* `Papers.«arxiv-2507.08108».mallowsEmpiricalNegGrad_sub_popNegGrad_eq_centered`,
  `Papers.«arxiv-2507.08108».tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob`,
  `Papers.«arxiv-2507.08108».tendsto_measureReal_mallowsEmpiricalNegGrad_equicont`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`, Appendix B.2 (`text/appendix.tex`, lines 673–690,
Asymptotic Normality Steps (iii)–(iv)).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Score Central Limit Theorem for `mallowsEmpiricalNegGrad` -/

private lemma euclideanSpace_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sqrt_mul_neg_avg_sub {m : ℕ} (hm : 1 ≤ m) (A B : ℝ) :
    √(m : ℝ) * (-(-((m : ℝ)⁻¹ * A) + B)) = (√(m : ℝ))⁻¹ * (A - (m : ℝ) * B) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have h1 : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  field_simp [hm_pos.ne', hsqrt_pos.ne']
  rw [h1]
  ring

private lemma mallowsEmpiricalNegGrad_at_self_eq_sum {n m : ℕ} (hm : 1 ≤ m)
    (πs : ℕ → Equiv.Perm (Fin n)) (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    √(m : ℝ) • mallowsEmpiricalNegGrad n m πs σ₀ (mallowsParam α₀ β₀) =
      (√(m : ℝ))⁻¹ • (∑ k ∈ Finset.range m, mallowsScoreObs n α₀ β₀ σ₀ (πs k) -
        (m : ℝ) • ∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀) := by
  have hint_eq := integral_mallowsMeasure_smul n α₀ β₀ σ₀ (mallowsScoreObs n α₀ β₀ σ₀)
  have hint0 : (∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀) 0 =
      β₀ * ∫ π, mallowsDerivDist α₀ π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀ := by
    rw [hint_eq, euclideanSpace_sum_apply, integral_mallowsMeasure, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, mallowsScoreObs_zero]
      ring
  have hint1 : (∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀) 1 =
      ∫ π, mallowsDist α₀ π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀ := by
    rw [hint_eq, euclideanSpace_sum_apply, integral_mallowsMeasure]
    exact Finset.sum_congr rfl fun π _ ↦ by simp
  ext i
  fin_cases i
  · change √(m : ℝ) * mallowsEmpiricalNegGrad n m πs σ₀ (mallowsParam α₀ β₀) 0 =
      (√(m : ℝ))⁻¹ * ((∑ k ∈ Finset.range m, mallowsScoreObs n α₀ β₀ σ₀ (πs k)) 0 -
        (m : ℝ) * (∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀) 0)
    rw [euclideanSpace_sum_apply (Finset.range m), hint0, mallowsEmpiricalNegGrad_zero,
      mallowsParam_one, mallowsEmpiricalScore_one, mallowsParam_zero, mallowsParam_one]
    simp_rw [mallowsScoreObs_zero]
    rw [← Finset.mul_sum, show -β₀ * (-((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
        mallowsDerivDist α₀ (πs k) σ₀) +
        ∫ π, mallowsDerivDist α₀ π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) =
      -(-((m : ℝ)⁻¹ * (β₀ * ∑ k ∈ Finset.range m, mallowsDerivDist α₀ (πs k) σ₀)) +
        β₀ * ∫ π, mallowsDerivDist α₀ π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) by ring,
      sqrt_mul_neg_avg_sub hm]
  · change √(m : ℝ) * mallowsEmpiricalNegGrad n m πs σ₀ (mallowsParam α₀ β₀) 1 =
      (√(m : ℝ))⁻¹ * ((∑ k ∈ Finset.range m, mallowsScoreObs n α₀ β₀ σ₀ (πs k)) 1 -
        (m : ℝ) * (∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀) 1)
    rw [euclideanSpace_sum_apply (Finset.range m), hint1, mallowsEmpiricalNegGrad_one,
      mallowsEmpiricalScore_zero, mallowsParam_zero, mallowsParam_one]
    simp_rw [mallowsScoreObs_one]
    exact sqrt_mul_neg_avg_sub hm _ _

private lemma measurable_euclideanSpace_of_discrete {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : α → EuclideanSpace ℝ (Fin 2)) : Measurable f :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete)

private lemma aemeasurable_euclideanSpace_of_perm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hπ : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ m, Measurable (σ_hat m))
    (F : (ℕ → Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin 2))
    (hF : ∀ t₁ t₂ σ, (∀ k < m, t₁ k = t₂ k) → F t₁ σ = F t₂ σ) :
    AEMeasurable (fun ω ↦ F (fun k ↦ πs k ω) (σ_hat m ω)) P := by
  let pack : Ω → (Fin m → Equiv.Perm (Fin n)) := fun ω k ↦ πs k.val ω
  have hpack_meas : Measurable pack := measurable_pi_iff.mpr fun k ↦ hπ k.val
  let g : (Fin m → Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ F (fun k ↦ if hk : k < m then p.1 ⟨k, hk⟩ else 1) p.2
  have hfun : (fun ω ↦ F (fun k ↦ πs k ω) (σ_hat m ω)) = fun ω ↦ g (pack ω, σ_hat m ω) := by
    ext ω i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (hF (fun k ↦ πs k ω) (fun k ↦ if hk : k < m then pack ω ⟨k, hk⟩ else 1) (σ_hat m ω)
        fun k hk ↦ by simp [pack, hk])
  rw [hfun]
  exact ((measurable_euclideanSpace_of_discrete g).comp
    (hpack_meas.prodMk (hσ m))).aemeasurable

private lemma tendsto_measureReal_ne_of_ae_eventually_eq_discrete {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [Countable E] {X Y : ℕ → Ω → E} (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    (heq : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, X m ω = Y m ω) :
    Tendsto (fun m ↦ P.real {ω | X m ω ≠ Y m ω}) atTop (𝓝 0) := by
  have hmeas_ne : ∀ k, NullMeasurableSet {ω | X k ω ≠ Y k ω} P := fun k ↦ by
    have hdiag : MeasurableSet (Set.diagonal E) := MeasurableSet.of_discrete
    have heq_set : {ω | X k ω = Y k ω} = (fun ω ↦ (X k ω, Y k ω)) ⁻¹' Set.diagonal E := rfl
    exact (heq_set ▸ ((hX k).prodMk (hY k)).nullMeasurable hdiag).compl
  let C : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, {ω | X k ω ≠ Y k ω}
  have hC_meas : ∀ n, NullMeasurableSet (C n) P := fun n ↦
    NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hmeas_ne k
  have hC_anti : Antitone C := fun i j hij ω hω ↦ by
    obtain ⟨k, hk, hkne⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨k, hij.trans hk, hkne⟩
  have hInter_zero : P (⋂ n : ℕ, C n) = 0 := by
    have hsub : (⋂ n : ℕ, C n) ⊆ {ω | ¬ ∀ᶠ n : ℕ in atTop, X n ω = Y n ω} := by
      intro ω hω hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hkN, hkne⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
      exact hkne (hN k hkN)
    exact measure_mono_null hsub (ae_iff.mp heq)
  have hC_lim : Tendsto (fun n ↦ P (C n)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P (C 0)⟩
  have hC_real : Tendsto (fun n ↦ P.real (C n)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC_lim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hC_real
  intro ω hω
  exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩

/-- **Score Central Limit Theorem**: under i.i.d. samples `πs` from `mallowsMeasure n α₀ β₀ σ₀`
and central ranking estimators `σ_hat` with `σ_hat m ω = σ₀` eventually almost surely, the
rescaled empirical negative gradient
$\sqrt{m}\, (-\nabla \mathcal{L}_m(\theta_0; \hat{\sigma}_m))$ converges in distribution to any
random vector `Z` with law `multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)`. -/
theorem tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω)
        (mallowsParam α₀ β₀))
      atTop Z (fun _ ↦ P) P' := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ mallowsScoreObs n α₀ β₀ σ₀ (πs k ω)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (measurable_euclideanSpace_of_discrete (mallowsScoreObs n α₀ β₀ σ₀)).comp (hπ_meas k)
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ π ↦ mallowsScoreObs n α₀ β₀ σ₀ π)
      fun _ ↦ measurable_euclideanSpace_of_discrete _
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ((hident k).identDistrib (hident 0)).comp
      (measurable_euclideanSpace_of_discrete (mallowsScoreObs n α₀ β₀ σ₀))
  have hX0_law : HasLaw (X 0) ((mallowsMeasure n α₀ β₀ σ₀).map (mallowsScoreObs n α₀ β₀ σ₀)) P :=
    ⟨(hX_meas 0).aemeasurable, by
      change Measure.map ((mallowsScoreObs n α₀ β₀ σ₀) ∘ πs 0) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_euclideanSpace_of_discrete (mallowsScoreObs n α₀ β₀ σ₀)).aemeasurable
        (hπ_meas 0).aemeasurable, (hident 0).map_eq]⟩
  have hX0_Lp : MemLp (X 0) 2 P :=
    MemLp.of_bound (hX_meas 0).aestronglyMeasurable
      (∑ π : Equiv.Perm (Fin n), ‖mallowsScoreObs n α₀ β₀ σ₀ π‖)
      (Eventually.of_forall fun ω ↦
        Finset.single_le_sum (fun π _ ↦ norm_nonneg (mallowsScoreObs n α₀ β₀ σ₀ π))
          (Finset.mem_univ (πs 0 ω)))
  have hcov : TauCeti.covMatrix (P.map (X 0)) = mallowsFisherMatrix n α₀ β₀ := by
    rw [hX0_law.map_eq, covMatrix_map_mallowsScoreObs]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX0_Lp (hcov.symm ▸ hZ)
  have hest_meas : ∀ m : ℕ, AEMeasurable (fun ω ↦ √(m : ℝ) •
      mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀)) P :=
    fun m ↦ aemeasurable_euclideanSpace_of_perm hπ_meas hσ_meas
      (fun t σ ↦ √(m : ℝ) • mallowsEmpiricalNegGrad n m t σ (mallowsParam α₀ β₀))
      fun t₁ t₂ σ hagree ↦ by
        ext i
        have hd : ∑ k ∈ Finset.range m, mallowsDist α₀ (t₁ k) σ =
            ∑ k ∈ Finset.range m, mallowsDist α₀ (t₂ k) σ :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]
        have hdd : ∑ k ∈ Finset.range m, mallowsDerivDist α₀ (t₁ k) σ =
            ∑ k ∈ Finset.range m, mallowsDerivDist α₀ (t₂ k) σ :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]
        fin_cases i <;> simp [mallowsEmpiricalNegGrad_def, mallowsEmpiricalScore_def, hd, hdd]
  have heq_ae : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      √(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀) =
        (√(m : ℝ))⁻¹ • (∑ k ∈ Finset.range m, X k ω - (m : ℝ) • ∫ ω', X 0 ω' ∂P) := by
    filter_upwards [hσ] with ω hω
    filter_upwards [hω, eventually_ge_atTop 1] with m hmσ hm1
    have hint_P : ∫ ω', X 0 ω' ∂P =
        ∫ π, mallowsScoreObs n α₀ β₀ σ₀ π ∂mallowsMeasure n α₀ β₀ σ₀ := by
      have hcomp := (hident 0).integral_comp
        ((measurable_euclideanSpace_of_discrete
          (mallowsScoreObs n α₀ β₀ σ₀)).aestronglyMeasurable)
      simpa only [Function.comp_def, X] using hcomp
    rw [hmσ, hint_P]
    exact mallowsEmpiricalNegGrad_at_self_eq_sum hm1 (fun k ↦ πs k ω) α₀ β₀ σ₀
  exact hclt.congr_ae_eventually_eq hest_meas heq_ae

/-- Known-$\sigma_0$ specialization of `tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad`. -/
theorem tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad_knownSigma {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (mallowsFisherMatrix n α₀ β₀)) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(m : ℝ) • mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) σ₀
        (mallowsParam α₀ β₀))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_sqrt_mallowsEmpiricalNegGrad hindep hident hπ_meas
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun _ ↦ measurable_const) hZ

/-! ### 2. Stochastic Equicontinuity of `mallowsEmpiricalNegGrad - mallowsPopNegGrad` -/

private noncomputable def mallowsCenteredSampleAvg {n : ℕ} (F : ℝ → Equiv.Perm (Fin n) → ℝ)
    (m : ℕ) (πs : ℕ → Equiv.Perm (Fin n)) (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n)) (α : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, F α (πs k) -
    ∫ π, F α π ∂mallowsMeasure n α₀ β₀ σ₀

/-- Exact cancellation of model-implied expectations in
`mallowsEmpiricalNegGrad - mallowsPopNegGrad`: for any sample `πs`, true parameters `(α₀, β₀, σ₀)`,
and evaluation point `θ`, the difference depends solely on the centered empirical averages of
`d_{θ 0}` and `\dot{d}_{θ 0}`. -/
theorem mallowsEmpiricalNegGrad_sub_popNegGrad_eq_centered (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalNegGrad n m πs σ₀ θ - mallowsPopNegGrad n α₀ β₀ θ =
      mallowsParam
        (θ 1 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k) σ₀ -
          ∫ π, mallowsDerivDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀))
        ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ₀ -
          ∫ π, mallowsDist (θ 0) π σ₀ ∂mallowsMeasure n α₀ β₀ σ₀) := by
  ext i
  fin_cases i
  · change mallowsEmpiricalNegGrad n m πs σ₀ θ 0 - mallowsPopNegGrad n α₀ β₀ θ 0 =
      (mallowsParam _ _) 0
    rw [mallowsEmpiricalNegGrad_zero, mallowsPopNegGrad_def, mallowsParam_zero,
      mallowsParam_zero, mallowsEmpiricalScore_one, mallowsPopScore_one,
      integral_mallowsDerivDist_eq_one n (θ 0) (θ 0) (θ 1) σ₀,
      integral_mallowsDerivDist_eq_one n (θ 0) α₀ β₀ σ₀]
    ring
  · change mallowsEmpiricalNegGrad n m πs σ₀ θ 1 - mallowsPopNegGrad n α₀ β₀ θ 1 =
      (mallowsParam _ _) 1
    rw [mallowsEmpiricalNegGrad_one, mallowsPopNegGrad_def, mallowsParam_one,
      mallowsParam_one, mallowsEmpiricalScore_zero, mallowsPopScore_zero,
      integral_mallowsDist_eq_one n (θ 0) (θ 0) (θ 1) σ₀,
      integral_mallowsDist_eq_one n (θ 0) α₀ β₀ σ₀]
    ring

private lemma hasFDerivAt_mallowsCenteredSampleAvg {n m : ℕ} (F F' : ℝ → Equiv.Perm (Fin n) → ℝ)
    (πs : ℕ → Equiv.Perm (Fin n)) (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n))
    {θ : EuclideanSpace ℝ (Fin 2)} (hF : ∀ π, HasStrictDerivAt (fun a ↦ F a π) (F' (θ 0) π) (θ 0)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        mallowsCenteredSampleAvg F m πs α₀ β₀ σ₀ (x 0))
      (mallowsCenteredSampleAvg F' m πs α₀ β₀ σ₀ (θ 0) • mallowsProj 0) θ := by
  have hsum_emp := HasStrictFDerivAt.fun_sum (u := Finset.range m) fun k _ ↦
    hasStrictFDerivAt_comp_mallowsProj_zero (θ := θ) (hF (πs k))
  have havg_emp := hsum_emp.const_mul (m : ℝ)⁻¹
  have hsum_pop := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero (θ := θ) (hF π)).const_mul
      (mallowsWeight α₀ β₀ π σ₀ / mallowsPartition n α₀ β₀ σ₀)
  have hfn_pop : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ π, F (x 0) π ∂mallowsMeasure n α₀ β₀ σ₀) =
      fun x ↦ ∑ π : Equiv.Perm (Fin n),
        (mallowsWeight α₀ β₀ π σ₀ / mallowsPartition n α₀ β₀ σ₀) * F (x 0) π :=
    funext fun x ↦ integral_mallowsMeasure n α₀ β₀ σ₀ (fun π ↦ F (x 0) π)
  have hpop : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ π, F (x 0) π ∂mallowsMeasure n α₀ β₀ σ₀) _ θ := hfn_pop ▸ hsum_pop
  refine (havg_emp.sub hpop).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [mallowsCenteredSampleAvg, sub_apply, smul_apply, sum_apply, mallowsProj_apply,
    smul_eq_mul, integral_mallowsMeasure]
  have h1 : ∑ i ∈ Finset.range m, F' (θ 0) (πs i) * v 0 =
      (∑ i ∈ Finset.range m, F' (θ 0) (πs i)) * v 0 := (Finset.sum_mul _ _ _).symm
  have h2 : ∑ i : Equiv.Perm (Fin n),
      mallowsWeight α₀ β₀ i σ₀ / mallowsPartition n α₀ β₀ σ₀ * (F' (θ 0) i * v 0) =
      (∑ i : Equiv.Perm (Fin n),
        mallowsWeight α₀ β₀ i σ₀ / mallowsPartition n α₀ β₀ σ₀ * F' (θ 0) i) * v 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  ring

private lemma opNorm_mallowsDiffFDeriv_le (b_max c₁ c₂ : ℝ) (hb : 0 ≤ b_max) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) {θ : EuclideanSpace ℝ (Fin 2)} (hθ1 : |θ 1| ≤ b_max)
    {a₁ a₂ : ℝ} (ha₁ : |a₁| ≤ c₁) (ha₂ : |a₂| ≤ c₂) :
    ‖((θ 1 * a₂) • mallowsProj 0 + a₁ • mallowsProj 1).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (a₁ • mallowsProj 0).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ≤
      (b_max * c₂ + c₁) + c₁ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_single, norm_one]
  have he1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_single, norm_one]
  calc ‖(((θ 1 * a₂) • mallowsProj 0 + a₁ • mallowsProj 1) v •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          ((a₁ • mallowsProj 0) v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖
      ≤ ‖((θ 1 * a₂) • mallowsProj 0 + a₁ • mallowsProj 1) v •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
          ‖(a₁ • mallowsProj 0) v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
    _ ≤ |θ 1 * a₂ * v 0 + a₁ * v 1| * 1 + |a₁ * v 0| * 1 := by
        simp only [add_apply, smul_apply, mallowsProj_apply, smul_eq_mul, norm_smul,
          Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left he0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left he1 (abs_nonneg _))
    _ ≤ (|θ 1| * |a₂| * |v 0| + |a₁| * |v 1|) + |a₁| * |v 0| := by
        have h1 : |θ 1 * a₂ * v 0 + a₁ * v 1| ≤ |θ 1 * a₂ * v 0| + |a₁ * v 1| := abs_add_le _ _
        simp only [abs_mul] at h1 ⊢
        linarith
    _ ≤ (b_max * c₂ * ‖v‖ + c₁ * ‖v‖) + c₁ * ‖v‖ := by
        have h1 : |θ 1| * |a₂| * |v 0| ≤ b_max * c₂ * ‖v‖ :=
          mul_le_mul (mul_le_mul hθ1 ha₂ (abs_nonneg _) hb) hv0 (abs_nonneg _) (mul_nonneg hb hc₂)
        linarith [mul_le_mul ha₁ hv1 (abs_nonneg _) hc₁, mul_le_mul ha₁ hv0 (abs_nonneg _) hc₁]
    _ = ((b_max * c₂ + c₁) + c₁) * ‖v‖ := by ring

private lemma norm_mallowsCentered_diff_le {n m : ℕ} (t : ℕ → Equiv.Perm (Fin n))
    (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n)) {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB_sub : B ⊆ mallowsParamSpace) (hB_conv : Convex ℝ B)
    {b_max c₁ c₂ : ℝ} (hb : 0 ≤ b_max) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hB_b : ∀ θ ∈ B, |θ 1| ≤ b_max)
    (hB_dd : ∀ θ ∈ B,
      |mallowsCenteredSampleAvg (fun a π ↦ mallowsDerivDist a π σ₀) m t α₀ β₀ σ₀ (θ 0)| ≤ c₁)
    (hB_sdd : ∀ θ ∈ B,
      |mallowsCenteredSampleAvg (fun a π ↦ mallowsSecondDerivDist a π σ₀) m t α₀ β₀ σ₀
        (θ 0)| ≤ c₂)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)} (hθ₁ : θ₁ ∈ B) (hθ₂ : θ₂ ∈ B) :
    ‖(mallowsEmpiricalNegGrad n m t σ₀ θ₁ - mallowsPopNegGrad n α₀ β₀ θ₁) -
      (mallowsEmpiricalNegGrad n m t σ₀ θ₂ - mallowsPopNegGrad n α₀ β₀ θ₂)‖ ≤
      ((b_max * c₂ + c₁) + c₁) * ‖θ₁ - θ₂‖ := by
  let d₀ : ℝ → Equiv.Perm (Fin n) → ℝ := fun a π ↦ mallowsDist a π σ₀
  let d₁ : ℝ → Equiv.Perm (Fin n) → ℝ := fun a π ↦ mallowsDerivDist a π σ₀
  let d₂ : ℝ → Equiv.Perm (Fin n) → ℝ := fun a π ↦ mallowsSecondDerivDist a π σ₀
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    mallowsEmpiricalNegGrad n m t σ₀ θ - mallowsPopNegGrad n α₀ β₀ θ
  have hF_deriv : ∀ θ ∈ B, HasFDerivWithinAt F
      (((θ 1 * mallowsCenteredSampleAvg d₂ m t α₀ β₀ σ₀ (θ 0)) • mallowsProj 0 +
          mallowsCenteredSampleAvg d₁ m t α₀ β₀ σ₀ (θ 0) • mallowsProj 1).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (mallowsCenteredSampleAvg d₁ m t α₀ β₀ σ₀ (θ 0) • mallowsProj 0).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) B θ := by
    intro θ hθ
    have hF_eq : F = fun x ↦
        (x 1 * mallowsCenteredSampleAvg d₁ m t α₀ β₀ σ₀ (x 0)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          mallowsCenteredSampleAvg d₀ m t α₀ β₀ σ₀ (x 0) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext x i
      dsimp only [F]
      rw [mallowsEmpiricalNegGrad_sub_popNegGrad_eq_centered]
      fin_cases i <;> simp [mallowsCenteredSampleAvg, d₀, d₁, EuclideanSpace.single]
    rw [hF_eq]
    have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 1 * mallowsCenteredSampleAvg d₁ m t α₀ β₀ σ₀ (x 0))
        ((θ 1 * mallowsCenteredSampleAvg d₂ m t α₀ β₀ σ₀ (θ 0)) • mallowsProj 0 +
          mallowsCenteredSampleAvg d₁ m t α₀ β₀ σ₀ (θ 0) • mallowsProj 1) θ := by
      have hm := (mallowsProj 1).hasFDerivAt.mul
        (hasFDerivAt_mallowsCenteredSampleAvg (m := m) d₁ d₂ t α₀ β₀ σ₀
          fun π ↦ hasStrictDerivAt_mallowsDerivDist (θ 0) π σ₀)
      refine hm.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, mallowsProj_apply, smul_eq_mul]
      ring
    have hd0 := hasFDerivAt_mallowsCenteredSampleAvg (m := m) d₀ d₁ t α₀ β₀ σ₀
      fun π ↦ hasStrictDerivAt_mallowsDist (hB_sub hθ).1 π σ₀
    have hcomb := (hd1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hd0.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine hcomb.hasFDerivWithinAt.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [ContinuousLinearMap.smulRight_apply, mallowsProj_apply, EuclideanSpace.single]
  exact hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hF_deriv
    (fun θ hθ ↦ opNorm_mallowsDiffFDeriv_le b_max c₁ c₂ hb hc₁ hc₂ (hB_b θ hθ) (hB_dd θ hθ)
      (hB_sdd θ hθ))
    hθ₂ hθ₁

private lemma continuous_rpow_proj {a : ℝ} (ha : 0 < a) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ a ^ (θ 0)) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (hasStrictFDerivAt_comp_mallowsProj_zero
      (Real.hasStrictDerivAt_const_rpow ha (θ 0))).continuousAt

private lemma continuous_centeredSampleAvg {n m : ℕ} (F : ℝ → Equiv.Perm (Fin n) → ℝ)
    (t : ℕ → Equiv.Perm (Fin n)) (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hF : ∀ π, Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦ F (θ 0) π) :
    Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦
      |mallowsCenteredSampleAvg F m t α₀ β₀ σ₀ (θ 0)| := by
  simp_rw [mallowsCenteredSampleAvg, integral_mallowsMeasure]
  exact ((continuous_const.mul (continuous_finsetSum (Finset.range m) fun k _ ↦ hF (t k))).sub
    (continuous_finsetSum Finset.univ fun π _ ↦ continuous_const.mul (hF π))).abs

private lemma continuous_mallowsDerivDist_proj' {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsDerivDist (θ 0) π σ := by
  simp_rw [mallowsDerivDist_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hi : π i = σ i
  · simp [hi, continuous_const]
  · simp_rw [mallowsDerivCoordDist_def]
    exact (continuous_rpow_proj ((coordAbsDiff_pos_iff _ _).mpr hi)).mul continuous_const

private lemma continuous_mallowsSecondDerivDist_proj' {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Continuous fun θ : EuclideanSpace ℝ (Fin 2) ↦ mallowsSecondDerivDist (θ 0) π σ := by
  simp_rw [mallowsSecondDerivDist_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hi : π i = σ i
  · simp [hi, mallowsSecondDerivCoordDist_self, continuous_const]
  · simp_rw [mallowsSecondDerivCoordDist_def]
    exact (continuous_rpow_proj ((coordAbsDiff_pos_iff _ _).mpr hi)).mul continuous_const

private def padPermSeq {n : ℕ} (m : ℕ) (t : Fin m → Equiv.Perm (Fin n)) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  if hk : k < m then t ⟨k, hk⟩ else 1

private lemma mallowsCenteredSampleAvg_eq_prefix {n m : ℕ} (F : ℝ → Equiv.Perm (Fin n) → ℝ)
    (t₁ t₂ : ℕ → Equiv.Perm (Fin n)) (hagree : ∀ k < m, t₁ k = t₂ k)
    (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n)) (α : ℝ) :
    mallowsCenteredSampleAvg F m t₁ α₀ β₀ σ₀ α =
      mallowsCenteredSampleAvg F m t₂ α₀ β₀ σ₀ α := by
  simp only [mallowsCenteredSampleAvg]
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hagree k (Finset.mem_range.mp hk)]]

private lemma tendsto_measureReal_abs_ge_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ → Ω → ℝ}
    (hM_meas : ∀ m, Measurable (M m))
    (hM_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ |M m ω|) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ P.real {ω | δ ≤ |M m ω|}) atTop (𝓝 0) := by
  have h1 := tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun m ↦ (continuous_abs.measurable.comp (hM_meas m)).aemeasurable) hM_ae hδ
  refine h1.congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.dist_eq, sub_zero, abs_abs]

/-- **Stochastic equicontinuity of `mallowsEmpiricalNegGrad - mallowsPopNegGrad`**: on any compact
subset $\Theta \subseteq (0, \infty)^2$ containing $\theta_0 = (\alpha_0, \beta_0)$, if
$\hat{\sigma}_m \to \sigma_0$ eventually a.s. and `P.real {ω | θ_hat m ω ∉ Θ} → 0` (which holds
either when $\hat{\theta}_m \in \Theta$ eventually a.s. with $\hat{\theta}_m$ measurable, or when
$\theta_0 \in \mathrm{int}(\Theta)$ and $\hat{\theta}_m \xrightarrow{P} \theta_0$), then the
centered empirical-minus-population gradient remainder vanishes at rate
$o_P(m^{-1/2} + \|\hat{\theta}_m - \theta_0\|)$. -/
theorem tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ}
    {σ₀ : Equiv.Perm (Fin n)} {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hmem_prob : Tendsto (fun m ↦ P.real {ω | θ_hat m ω ∉ Θ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (m : ℕ) ↦ P.real {ω | ε * ((√(m : ℝ))⁻¹ + ‖θ_hat m ω - mallowsParam α₀ β₀‖) ≤
      ‖(mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω) -
          mallowsPopNegGrad n α₀ β₀ (θ_hat m ω)) -
        (mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀) -
          mallowsPopNegGrad n α₀ β₀ (mallowsParam α₀ β₀))‖}) atTop (𝓝 0) := by
  obtain ⟨a_min, a_max, b_min, b_max, ha_min, ha_le, hb_min, hb_le, hΘ_B, hB_sub, hB_comp,
    hB_conv⟩ := exists_compact_convex_box_superset hΘ hΘ_sub
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | a_min ≤ θ 0 ∧ θ 0 ≤ a_max ∧ b_min ≤ θ 1 ∧ θ 1 ≤ b_max}
  change Θ ⊆ B at hΘ_B
  change B ⊆ mallowsParamSpace at hB_sub
  change IsCompact B at hB_comp
  change Convex ℝ B at hB_conv
  have hB_ne : B.Nonempty := ⟨mallowsParam α₀ β₀, hΘ_B hθ₀⟩
  have hb_nonneg : 0 ≤ b_max := (hb_min.trans_le hb_le).le
  have hB_b : ∀ θ ∈ B, |θ 1| ≤ b_max := fun θ hθ ↦
    abs_le.mpr ⟨by linarith [hb_min, hθ.2.2.1], hθ.2.2.2⟩
  let d₁ : ℝ → Equiv.Perm (Fin n) → ℝ := fun a π ↦ mallowsDerivDist a π σ₀
  let d₂ : ℝ → Equiv.Perm (Fin n) → ℝ := fun a π ↦ mallowsSecondDerivDist a π σ₀
  have hdd_unif := ae_uniform_tendsto_sampleAvg_mallowsDerivDist hindep hident hB_comp hB_sub
  have hsdd_unif := ae_uniform_tendsto_sampleAvg_mallowsSecondDerivDist hindep hident hB_comp hB_sub
  have hsup1_ex : ∀ (m : ℕ) (t : Fin m → Equiv.Perm (Fin n)),
      ∃ θ ∈ B, ∀ x ∈ B, |mallowsCenteredSampleAvg d₁ m (padPermSeq m t) α₀ β₀ σ₀ (x 0)| ≤
        |mallowsCenteredSampleAvg d₁ m (padPermSeq m t) α₀ β₀ σ₀ (θ 0)| := fun m t ↦
    hB_comp.exists_isMaxOn hB_ne
      (continuous_centeredSampleAvg d₁ (padPermSeq m t) α₀ β₀ σ₀
        fun π ↦ continuous_mallowsDerivDist_proj' π σ₀).continuousOn
  have hsup2_ex : ∀ (m : ℕ) (t : Fin m → Equiv.Perm (Fin n)),
      ∃ θ ∈ B, ∀ x ∈ B, |mallowsCenteredSampleAvg d₂ m (padPermSeq m t) α₀ β₀ σ₀ (x 0)| ≤
        |mallowsCenteredSampleAvg d₂ m (padPermSeq m t) α₀ β₀ σ₀ (θ 0)| := fun m t ↦
    hB_comp.exists_isMaxOn hB_ne
      (continuous_centeredSampleAvg d₂ (padPermSeq m t) α₀ β₀ σ₀
        fun π ↦ continuous_mallowsSecondDerivDist_proj' π σ₀).continuousOn
  choose θ₁_sup hθ₁_mem hθ₁_max using hsup1_ex
  choose θ₂_sup hθ₂_mem hθ₂_max using hsup2_ex
  let pack : (m : ℕ) → Ω → (Fin m → Equiv.Perm (Fin n)) := fun m ω k ↦ πs k.val ω
  have hpack_meas : ∀ m, Measurable (pack m) := fun m ↦ measurable_pi_iff.mpr fun k ↦ hπ_meas k.val
  let M₁ : ℕ → Ω → ℝ := fun m ω ↦
    |mallowsCenteredSampleAvg d₁ m (padPermSeq m (pack m ω)) α₀ β₀ σ₀ ((θ₁_sup m (pack m ω)) 0)|
  let M₂ : ℕ → Ω → ℝ := fun m ω ↦
    |mallowsCenteredSampleAvg d₂ m (padPermSeq m (pack m ω)) α₀ β₀ σ₀ ((θ₂_sup m (pack m ω)) 0)|
  have hM₁_meas : ∀ m, Measurable (M₁ m) := fun m ↦
    (Measurable.of_discrete : Measurable fun t : Fin m → Equiv.Perm (Fin n) ↦
      |mallowsCenteredSampleAvg d₁ m (padPermSeq m t) α₀ β₀ σ₀ ((θ₁_sup m t) 0)|).comp
      (hpack_meas m)
  have hM₂_meas : ∀ m, Measurable (M₂ m) := fun m ↦
    (Measurable.of_discrete : Measurable fun t : Fin m → Equiv.Perm (Fin n) ↦
      |mallowsCenteredSampleAvg d₂ m (padPermSeq m t) α₀ β₀ σ₀ ((θ₂_sup m t) 0)|).comp
      (hpack_meas m)
  have hM₁_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ |M₁ m ω|) atTop (𝓝 0) := by
    filter_upwards [hdd_unif] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω δ hδ)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs, abs_of_nonneg (abs_nonneg _)]
    have heq := mallowsCenteredSampleAvg_eq_prefix (m := m) d₁ (padPermSeq m (pack m ω))
      (fun k ↦ πs k ω) (fun k hk ↦ by simp [padPermSeq, pack, hk]) α₀ β₀ σ₀
      ((θ₁_sup m (pack m ω)) 0)
    change |mallowsCenteredSampleAvg d₁ m (padPermSeq m (pack m ω)) α₀ β₀ σ₀
        ((θ₁_sup m (pack m ω)) 0)| < δ
    rw [heq]
    exact hN m hm _ (hθ₁_mem m (pack m ω))
  have hM₂_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ |M₂ m ω|) atTop (𝓝 0) := by
    filter_upwards [hsdd_unif] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω δ hδ)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs, abs_of_nonneg (abs_nonneg _)]
    have heq := mallowsCenteredSampleAvg_eq_prefix (m := m) d₂ (padPermSeq m (pack m ω))
      (fun k ↦ πs k ω) (fun k hk ↦ by simp [padPermSeq, pack, hk]) α₀ β₀ σ₀
      ((θ₂_sup m (pack m ω)) 0)
    change |mallowsCenteredSampleAvg d₂ m (padPermSeq m (pack m ω)) α₀ β₀ σ₀
        ((θ₂_sup m (pack m ω)) 0)| < δ
    rw [heq]
    exact hN m hm _ (hθ₂_mem m (pack m ω))
  let δ : ℝ := ε / (b_max + 3)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hM₁_prob : Tendsto (fun m ↦ P.real {ω | δ ≤ M₁ m ω}) atTop (𝓝 0) := by
    have h1 := tendsto_measureReal_abs_ge_of_tendsto_ae hM₁_meas hM₁_ae hδ_pos
    refine h1.congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (abs_nonneg _)]
  have hM₂_prob : Tendsto (fun m ↦ P.real {ω | δ ≤ M₂ m ω}) atTop (𝓝 0) := by
    have h2 := tendsto_measureReal_abs_ge_of_tendsto_ae hM₂_meas hM₂_ae hδ_pos
    refine h2.congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (abs_nonneg _)]
  have hσ_prob : Tendsto (fun m ↦ P.real {ω | σ_hat m ω ≠ σ₀}) atTop (𝓝 0) := by
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    exact tendsto_measureReal_ne_of_ae_eventually_eq_discrete hσ_meas (fun _ ↦ measurable_const) hσ
  have hbad_lt : (b_max * δ + δ) + δ < ε := by
    have h2 : δ * (b_max + 3) = ε := div_mul_cancel₀ ε (by linarith : b_max + 3 ≠ 0)
    linarith [h2, hδ_pos]
  have hsub : ∀ᶠ m : ℕ in atTop,
      {ω | ε * ((√(m : ℝ))⁻¹ + ‖θ_hat m ω - mallowsParam α₀ β₀‖) ≤
        ‖(mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω) -
            mallowsPopNegGrad n α₀ β₀ (θ_hat m ω)) -
          (mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀) -
            mallowsPopNegGrad n α₀ β₀ (mallowsParam α₀ β₀))‖} ⊆
        {ω | σ_hat m ω ≠ σ₀} ∪ {ω | θ_hat m ω ∉ Θ} ∪
          ({ω | δ ≤ M₁ m ω} ∪ {ω | δ ≤ M₂ m ω}) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ω hω ↦ ?_⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨hσ_eq, hmem⟩, ⟨hM₁_lt, hM₂_lt⟩⟩ := hnot
    have hσ_val : σ_hat m ω = σ₀ := not_not.mp hσ_eq
    have hmem_val : θ_hat m ω ∈ Θ := not_not.mp hmem
    have hle1 : ∀ θ ∈ B, |mallowsCenteredSampleAvg d₁ m (fun k ↦ πs k ω) α₀ β₀ σ₀ (θ 0)| ≤
        M₁ m ω := fun θ hθ ↦ by
      have hle := hθ₁_max m (pack m ω) θ hθ
      rw [mallowsCenteredSampleAvg_eq_prefix (m := m) d₁ (padPermSeq m (pack m ω)) (fun k ↦ πs k ω)
        (fun k hk ↦ by simp [padPermSeq, pack, hk])] at hle
      exact hle
    have hle2 : ∀ θ ∈ B, |mallowsCenteredSampleAvg d₂ m (fun k ↦ πs k ω) α₀ β₀ σ₀ (θ 0)| ≤
        M₂ m ω := fun θ hθ ↦ by
      have hle := hθ₂_max m (pack m ω) θ hθ
      rw [mallowsCenteredSampleAvg_eq_prefix (m := m) d₂ (padPermSeq m (pack m ω)) (fun k ↦ πs k ω)
        (fun k hk ↦ by simp [padPermSeq, pack, hk])] at hle
      exact hle
    have hmvt := norm_mallowsCentered_diff_le (fun k ↦ πs k ω) α₀ β₀ σ₀ hB_sub hB_conv
      hb_nonneg hδ_pos.le hδ_pos.le hB_b
      (fun θ hθ ↦ (hle1 θ hθ).trans hM₁_lt.le)
      (fun θ hθ ↦ (hle2 θ hθ).trans hM₂_lt.le)
      (hΘ_B hmem_val) (hΘ_B hθ₀)
    have hω' : ε * ((√(m : ℝ))⁻¹ + ‖θ_hat m ω - mallowsParam α₀ β₀‖) ≤
        ‖(mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) σ₀ (θ_hat m ω) -
            mallowsPopNegGrad n α₀ β₀ (θ_hat m ω)) -
          (mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) σ₀ (mallowsParam α₀ β₀) -
            mallowsPopNegGrad n α₀ β₀ (mallowsParam α₀ β₀))‖ := by
      rw [← hσ_val]
      exact hω
    have hsqrt_pos : 0 < (√(m : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hlt_rhs : ((b_max * δ + δ) + δ) * ‖θ_hat m ω - mallowsParam α₀ β₀‖ <
        ε * ((√(m : ℝ))⁻¹ + ‖θ_hat m ω - mallowsParam α₀ β₀‖) :=
      (mul_le_mul_of_nonneg_right hbad_lt.le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hsqrt_pos) hε)
    exact not_lt_of_ge (hω'.trans hmvt) hlt_rhs
  have hsum_tend : Tendsto (fun m ↦
      P.real {ω | σ_hat m ω ≠ σ₀} + P.real {ω | θ_hat m ω ∉ Θ} +
        (P.real {ω | δ ≤ M₁ m ω} + P.real {ω | δ ≤ M₂ m ω})) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hσ_prob.add hmem_prob).add (hM₁_prob.add hM₂_prob))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [hsub] with m hm
  exact (measureReal_mono hm).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))

/-- Specialization of `tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob` when
`θ_hat` is a.e. measurable and eventually a.s. takes values in `Θ`. -/
theorem tendsto_measureReal_mallowsEmpiricalNegGrad_equicont {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {α₀ β₀ : ℝ} {σ₀ : Equiv.Perm (Fin n)}
    {πs : ℕ → Ω → Equiv.Perm (Fin n)} (hindep : iIndepFun πs P)
    (hident : ∀ k, HasLaw (πs k) (mallowsMeasure n α₀ β₀ σ₀) P)
    (hπ_meas : ∀ k, Measurable (πs k))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)} (hσ : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, σ_hat m ω = σ₀)
    (hσ_meas : ∀ m, Measurable (σ_hat m))
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : IsCompact Θ) (hΘ_sub : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) P)
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, θ_hat m ω ∈ Θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (m : ℕ) ↦ P.real {ω | ε * ((√(m : ℝ))⁻¹ + ‖θ_hat m ω - mallowsParam α₀ β₀‖) ≤
      ‖(mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (θ_hat m ω) -
          mallowsPopNegGrad n α₀ β₀ (θ_hat m ω)) -
        (mallowsEmpiricalNegGrad n m (fun k ↦ πs k ω) (σ_hat m ω) (mallowsParam α₀ β₀) -
          mallowsPopNegGrad n α₀ β₀ (mallowsParam α₀ β₀))‖}) atTop (𝓝 0) := by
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
  exact tendsto_measureReal_mallowsEmpiricalNegGrad_equicont_of_mem_prob hindep hident hπ_meas hσ
    hσ_meas hΘ hΘ_sub hθ₀ θ_hat hmem_prob hε

end Papers.arxiv_2507_08108

end
