/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.InferentialPrivacy
public import PaperLib.Probability.ConvexOrder.Basic

/-!
# Posterior-Mean Privacy and Sufficiency of Two-Point Statistic Beliefs

This module formalizes Section 4.2 (`pcs.tex`, lines 508–527) and the sufficiency and
mean-preserving spread parts of Appendix Section A.2 (`pcs.tex`, lines 781–822) of Zhang Xu and
Wei Zhao, *Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

1. **Posterior-Mean Privacy (`pcs.tex`, lines 511–519)**:
   - `posteriorMean f ν`: the posterior expectation `𝔼_ν[f(θ)]` of a bounded measurable statistic
     `f : Θ → ℝ`, together with its Giry measurability (`measurable_posteriorMean`).
   - `posteriorMeanDist`: the pushforward distribution `κ_γ` of posterior means induced by
     `γ ∈ Δ(Δ(Θ))`.
   - `posteriorMeanPermissibleSet`: the privacy-permissible set
     `𝒫_ℰ := {γ ∈ Γ : κ_γ ≤_{cx} \overline{κ}}` tested in convex stochastic order
     (`ProbabilityTheory.ConvexOrder`), and its Blackwell downward closure
     `isBlackwellLowerSet_posteriorMeanPermissibleSet`.
2. **Proposition 3 (`\label{prp:expectation}`, `pcs.tex`, lines 521–524 & 781–822)**:
   - `IsTwoPointStatisticBelief f ν`: `ν` is either a Dirac mass `δ_{θ₀}` or a two-point
     distribution `α δ_{θ₁} + (1 - α) δ_{θ₂}` (`α ∈ (0, 1)`) supported on distinct `f`-levels
     `f θ₁ ≠ f θ₂`.
   - `mem_frontier_posteriorMeanPermissibleSet`: sufficiency — if `γ` concentrates on
     `IsTwoPointStatisticBelief f` and attains `κ_γ = \overline{κ}`, then `γ ∈ \overline{𝒫}_ℰ`.
   - `not_mem_frontier_of_mean_preserving_dilation`: any mean-preserving dilation kernel `K`
     spreading `γ` to a distinct `γ'` disqualifies `γ` from
     `frontier (posteriorMeanPermissibleSet ...)`. The full unconditional necessity and equivalence
     are proved in `PosteriorMeanPrivacyNecessity`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BigOperators

namespace Papers.arxiv_2511_21196

/-! ### Posterior-mean privacy definitions and Blackwell downward closure -/

section PosteriorMeanDefinitions

/-- Posterior expected value `𝔼_ν[f(θ)] = ∫ θ, f θ ∂ν` of a real-valued statistic `f : Θ → ℝ`
(`pcs.tex`, line 513). -/
def posteriorMean {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ)
    (ν : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, f θ ∂(ν : Measure Θ)

/-- For any bounded measurable function `f : Θ → ℝ`, the posterior expectation map
`ν ↦ ∫ θ, f θ ∂ν` is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure Θ`. -/
lemma measurable_posteriorMean {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C) :
    Measurable (posteriorMean f) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · have : IsEmpty (ProbabilityMeasure Θ) :=
      ⟨fun ν ↦ absurd (Measure.eq_zero_of_isEmpty (ν : Measure Θ))
        (IsProbabilityMeasure.ne_zero (ν : Measure Θ))⟩
    exact Subsingleton.measurable
  obtain ⟨θ₀⟩ := hΘ
  obtain ⟨C, hC⟩ := hbdd
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC θ₀)
  let s : ℕ → SimpleFunc Θ ℝ := SimpleFunc.approxOn f hf Set.univ 0 trivial
  have hs_meas : ∀ n : ℕ,
      Measurable (fun ν : ProbabilityMeasure Θ ↦ ∫ θ, s n θ ∂(ν : Measure Θ)) := by
    intro n
    have h_eq : (fun ν : ProbabilityMeasure Θ ↦ ∫ θ, s n θ ∂(ν : Measure Θ)) =
        fun ν : ProbabilityMeasure Θ ↦
          ∑ y ∈ (s n).range, ((ν : Measure Θ) ((s n) ⁻¹' {y})).toReal * y := by
      ext ν
      rw [← SimpleFunc.integral_eq_integral,
        SimpleFunc.integral_eq_sum_of_subset (Finset.filter_subset _ (s n).range)]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_eq_mul]
        rfl
      · refine Integrable.of_bound (s n).aestronglyMeasurable (C + C) (ae_of_all _ fun θ ↦ ?_)
        rw [Real.norm_eq_abs]
        have h_norm := SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ (0 : ℝ)) θ n
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_norm
        linarith [hC θ]
    rw [h_eq]
    refine Finset.measurable_sum _ fun y _ ↦ ?_
    have h_eval :
        Measurable fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) ((s n) ⁻¹' {y}) := by
      have h_sk : (fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) ((s n) ⁻¹' {y})) =
          fun ν ↦ TauCeti.Probability.samplingKernel Θ ν ((s n) ⁻¹' {y}) := by
        ext ν
        rw [TauCeti.Probability.samplingKernel_apply]
      rw [h_sk]
      exact ProbabilityTheory.Kernel.measurable_coe (TauCeti.Probability.samplingKernel Θ)
        ((s n).measurableSet_fiber y)
    exact (h_eval.ennreal_toReal).mul_const y
  refine measurable_of_tendsto_metrizable (α := ProbabilityMeasure Θ)
    (f := fun n (ν : ProbabilityMeasure Θ) ↦ ∫ θ, s n θ ∂(ν : Measure Θ)) hs_meas ?_
  rw [tendsto_pi_nhds]
  intro ν
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
    (fun n ↦ (s n).aestronglyMeasurable) (integrable_const _) (fun n ↦ ?_) ?_
  · refine ae_of_all _ fun θ ↦ ?_
    rw [Real.norm_eq_abs]
    have h_norm := SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ (0 : ℝ)) θ n
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_norm
    linarith [hC θ]
  · refine ae_of_all _ fun θ ↦ ?_
    exact SimpleFunc.tendsto_approxOn hf (Set.mem_univ θ) (by simp)

/-- The induced distribution `κ_γ` of posterior expectations of `f` under `γ ∈ Δ(Δ(Θ))`
(`pcs.tex`, line 513). -/
def posteriorMeanDist {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) : ProbabilityMeasure ℝ :=
  ⟨(γ : Measure (ProbabilityMeasure Θ)).map (posteriorMean f),
    ⟨by
      rw [Measure.map_apply (measurable_posteriorMean f hf hbdd) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩

lemma posteriorMeanDist_coe {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    (posteriorMeanDist f hf hbdd γ : Measure ℝ) =
      (γ : Measure (ProbabilityMeasure Θ)).map (posteriorMean f) := rfl

lemma posteriorMeanDist_apply {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) {B : Set ℝ} (hB : MeasurableSet B) :
    (posteriorMeanDist f hf hbdd γ : Measure ℝ) B =
      (γ : Measure (ProbabilityMeasure Θ)) ((posteriorMean f) ⁻¹' B) := by
  rw [posteriorMeanDist_coe, Measure.map_apply (measurable_posteriorMean f hf hbdd) hB]

lemma abs_posteriorMean_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) (ν : ProbabilityMeasure Θ) :
    |posteriorMean f ν| ≤ C := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact False.elim (IsProbabilityMeasure.ne_zero (ν : Measure Θ)
      (Measure.eq_zero_of_isEmpty (ν : Measure Θ)))
  obtain ⟨θ₀⟩ := hΘ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC θ₀)
  calc |posteriorMean f ν|
      = ‖∫ θ, f θ ∂(ν : Measure Θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (ν : Measure Θ).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
    _ = C := by simp [Measure.real]

/-- The `f`-posterior-mean privacy-permissible set `𝒫_ℰ := {γ ∈ Γ : κ_γ ≤_{cx} \overline{κ}}`
(`pcs.tex`, lines 515–519). -/
def posteriorMeanPermissibleSet {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    (κ_bar : ProbabilityMeasure ℝ) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {γ | ProbabilityTheory.ConvexOrder
    (posteriorMeanDist f hf hbdd γ : Measure ℝ) (κ_bar : Measure ℝ)}

/-- A signal `π` is `f`-posterior-mean-privacy-constrained with respect to `\overline{κ}` if
`⟨π⟩^θ ∈ posteriorMeanPermissibleSet f hf hbdd κ_bar` (`pcs.tex`, Definition 4, lines 515–517). -/
def IsPosteriorMeanPrivacyConstrained {Ω Θ Ξ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ', |f θ'| ≤ C)
    (κ_bar : ProbabilityMeasure ℝ) (π : Signal Ω Ξ) : Prop :=
  IsPrivacyConstrained μ₀ θ (posteriorMeanPermissibleSet f hf hbdd κ_bar) π

/-- If `K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ)` is a Markov dilation kernel
spreading `γ'` to `γ` (`BlackwellDom γ γ'`), then pushing `(γ', K)` forward through
`(ν', ν) ↦ (posteriorMean f ν', posteriorMean f ν)` produces a transport-plan one-step martingale
coupling `π_mean` between `κ_{γ'}` and `κ_γ`. -/
lemma isMartingaleCouplingMeasure_map_posteriorMean {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {γ γ' : ProbabilityMeasure (ProbabilityMeasure Θ)}
    {K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ)}
    (hK_markov : IsMarkovKernel K)
    (hK_mean : ∀ᵐ μ' ∂(γ' : Measure (ProbabilityMeasure Θ)),
      TauCeti.Probability.samplingKernel Θ ∘ₘ K μ' = (μ' : Measure Θ))
    (hK_comp : (γ : Measure (ProbabilityMeasure Θ)) =
      K ∘ₘ (γ' : Measure (ProbabilityMeasure Θ))) :
    IsMartingaleCouplingMeasure
      (((γ' : Measure (ProbabilityMeasure Θ)) ⊗ₘ K).map
        (Prod.map (posteriorMean f) (posteriorMean f)))
      (posteriorMeanDist f hf hbdd γ' : Measure ℝ)
      (posteriorMeanDist f hf hbdd γ : Measure ℝ) := by
  obtain ⟨C, hC⟩ := hbdd
  have : IsMarkovKernel K := hK_markov
  let φ : ProbabilityMeasure Θ → ℝ := posteriorMean f
  have hφ_meas : Measurable φ := measurable_posteriorMean f hf ⟨C, hC⟩
  let joint : Measure (ProbabilityMeasure Θ × ProbabilityMeasure Θ) :=
    (γ' : Measure (ProbabilityMeasure Θ)) ⊗ₘ K
  let π_mean : Measure (ℝ × ℝ) := joint.map (Prod.map φ φ)
  have h_joint_fst : joint.fst = (γ' : Measure (ProbabilityMeasure Θ)) := by
    ext U hU
    have h_pre_fst : (Prod.fst : ProbabilityMeasure Θ × ProbabilityMeasure Θ →
        ProbabilityMeasure Θ) ⁻¹' U = U ×ˢ Set.univ := by
      ext q; simp
    dsimp only [joint]
    rw [Measure.fst_apply hU, h_pre_fst, Measure.compProd_apply (hU.prod MeasurableSet.univ)]
    have h_ind : (fun ν : ProbabilityMeasure Θ ↦ K ν (Prod.mk ν ⁻¹' (U ×ˢ Set.univ))) =
        Set.indicator U 1 := by
      ext ν
      by_cases hν : ν ∈ U <;> simp [hν, Set.mk_preimage_prod_right]
    rw [h_ind, lintegral_indicator_one hU]
  have h_joint_snd : joint.snd = (γ : Measure (ProbabilityMeasure Θ)) := by
    ext U hU
    have h_pre_snd : (Prod.snd : ProbabilityMeasure Θ × ProbabilityMeasure Θ →
        ProbabilityMeasure Θ) ⁻¹' U = Set.univ ×ˢ U := by
      ext q; simp
    dsimp only [joint]
    rw [Measure.snd_apply hU, h_pre_snd, Measure.compProd_apply (MeasurableSet.univ.prod hU),
      hK_comp, Measure.bind_apply hU K.aemeasurable]
    simp
  change IsMartingaleCouplingMeasure π_mean _ _
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [π_mean]
      rw [Measure.fst, Measure.map_map measurable_fst (hφ_meas.prodMap hφ_meas)]
      have h_comp : Prod.fst ∘ Prod.map φ φ = φ ∘ Prod.fst := rfl
      rw [h_comp, ← Measure.map_map hφ_meas measurable_fst]
      exact (congrArg (Measure.map φ) h_joint_fst).trans
        (posteriorMeanDist_coe f hf ⟨C, hC⟩ γ').symm
    · dsimp only [π_mean]
      rw [Measure.snd, Measure.map_map measurable_snd (hφ_meas.prodMap hφ_meas)]
      have h_comp : Prod.snd ∘ Prod.map φ φ = φ ∘ Prod.snd := rfl
      rw [h_comp, ← Measure.map_map hφ_meas measurable_snd]
      exact (congrArg (Measure.map φ) h_joint_snd).trans
        (posteriorMeanDist_coe f hf ⟨C, hC⟩ γ).symm
  · exact inferInstance
  · refine Integrable.of_bound measurable_id.aestronglyMeasurable C ?_
    rw [posteriorMeanDist_coe]
    refine (ae_map_iff hφ_meas.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr ?_
    exact ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC ν
  · refine Integrable.of_bound measurable_id.aestronglyMeasurable C ?_
    rw [posteriorMeanDist_coe]
    refine (ae_map_iff hφ_meas.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr ?_
    exact ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC ν
  · intro s hs
    have h_int_fst : IntegrableOn (fun p : ℝ × ℝ ↦ p.1) (s ×ˢ Set.univ) π_mean := by
      refine IntegrableOn.mono_set (Integrable.of_bound measurable_fst.aestronglyMeasurable C ?_)
        (Set.subset_univ _)
      rw [Measure.restrict_univ]
      refine (ae_map_iff (hφ_meas.prodMap hφ_meas).aemeasurable
        (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const)).mpr ?_
      exact ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC q.1
    have h_int_snd : IntegrableOn (fun p : ℝ × ℝ ↦ p.2) (s ×ˢ Set.univ) π_mean := by
      refine IntegrableOn.mono_set (Integrable.of_bound measurable_snd.aestronglyMeasurable C ?_)
        (Set.subset_univ _)
      rw [Measure.restrict_univ]
      refine (ae_map_iff (hφ_meas.prodMap hφ_meas).aemeasurable
        (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)).mpr ?_
      exact ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC q.2
    have h_pre : (Prod.map φ φ) ⁻¹' (s ×ˢ Set.univ) = (φ ⁻¹' s) ×ˢ Set.univ := by
      ext q
      simp
    have h_si2 : ∫ p in s ×ˢ Set.univ, p.2 ∂π_mean =
        ∫ q in (φ ⁻¹' s) ×ˢ Set.univ, φ q.2 ∂joint := by
      dsimp only [π_mean]
      rw [setIntegral_map (hs.prod MeasurableSet.univ)
        measurable_snd.aestronglyMeasurable (hφ_meas.prodMap hφ_meas).aemeasurable, h_pre]
      rfl
    have h_rhs_map : ∫ x in s, x ∂(posteriorMeanDist f hf ⟨C, hC⟩ γ' : Measure ℝ) =
        ∫ ν' in φ ⁻¹' s, φ ν' ∂(γ' : Measure (ProbabilityMeasure Θ)) := by
      change ∫ x in s, id x ∂(posteriorMeanDist f hf ⟨C, hC⟩ γ' : Measure ℝ) = _
      rw [posteriorMeanDist_coe, setIntegral_map hs measurable_id.aestronglyMeasurable
        hφ_meas.aemeasurable]
      rfl
    rw [h_si2, h_rhs_map, ← integral_indicator ((hφ_meas hs).prod MeasurableSet.univ),
      ← integral_indicator (hφ_meas hs)]
    dsimp only [joint]
    have h_int_ind : Integrable
        (((φ ⁻¹' s) ×ˢ Set.univ).indicator (fun q : ProbabilityMeasure Θ × ProbabilityMeasure Θ ↦
          φ q.2)) ((γ' : Measure (ProbabilityMeasure Θ)) ⊗ₘ K) :=
      (Integrable.of_bound (hφ_meas.comp measurable_snd).aestronglyMeasurable C
        (ae_of_all _ fun q ↦ by
          simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC q.2)).indicator
        ((hφ_meas hs).prod MeasurableSet.univ)
    rw [Measure.integral_compProd h_int_ind]
    refine integral_congr_ae ?_
    filter_upwards [hK_mean] with ν' hmean
    have h_bary_int : ∫ ν, φ ν ∂(K ν') = φ ν' := by
      have h_eq_f : ∫ ν, (∫ θ, f θ ∂(ν : Measure Θ)) ∂(K ν') =
          ∫ θ, f θ ∂(TauCeti.Probability.samplingKernel Θ ∘ₘ K ν') := by
        have h_sk : ∀ ν : ProbabilityMeasure Θ,
            ∫ θ, f θ ∂(TauCeti.Probability.samplingKernel Θ ν) = ∫ θ, f θ ∂(ν : Measure Θ) := by
          intro ν
          rw [TauCeti.Probability.samplingKernel_apply]
        simp_rw [← h_sk]
        have h_int_prod : Integrable (fun p : ProbabilityMeasure Θ × Θ ↦ f p.2)
            (K ν' ⊗ₘ TauCeti.Probability.samplingKernel Θ) :=
          Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
            (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC p.2)
        rw [← Measure.snd_compProd, Measure.snd,
          integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
          Measure.integral_compProd h_int_prod]
      dsimp only [φ, posteriorMean]
      rw [h_eq_f, hmean]
    by_cases hν' : ν' ∈ φ ⁻¹' s
    · have h_ind_eq : (fun ν : ProbabilityMeasure Θ ↦
          ((φ ⁻¹' s) ×ˢ Set.univ).indicator
            (fun q : ProbabilityMeasure Θ × ProbabilityMeasure Θ ↦ φ q.2) (ν', ν)) = φ := by
        ext ν
        simp [hν']
      rw [h_ind_eq, Set.indicator_of_mem hν', h_bary_int]
    · simp [hν']

/-- `posteriorMeanPermissibleSet f hf hbdd κ_bar` is downward closed under Blackwell dominance
(`pcs.tex`, lines 515–519). -/
lemma isBlackwellLowerSet_posteriorMeanPermissibleSet {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    (κ_bar : ProbabilityMeasure ℝ) :
    IsBlackwellLowerSet (posteriorMeanPermissibleSet f hf hbdd κ_bar) := by
  intro γ γ' hγ hdom
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
  exact (isMartingaleCouplingMeasure_map_posteriorMean f hf hbdd hK_markov hK_mean
    hK_comp).convexOrder.trans hγ

end PosteriorMeanDefinitions

/-! ### Proposition 3 (`\label{prp:expectation}`): Two-point support and frontier attainment -/

section Proposition3

/-- Two-point statistic support condition (`pcs.tex`, Proposition 3 item `(1)`, line 523):
a posterior belief `ν ∈ Δ(Θ)` is either a single point mass `δ_{θ₀}` or puts probability `α` on
some `θ₁` and `1 - α` on some `θ₂` (`α ∈ (0, 1)`) with distinct statistic values `f θ₁ ≠ f θ₂`. -/
def IsTwoPointStatisticBelief {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (ν : ProbabilityMeasure Θ) : Prop :=
  (∃ θ₀ : Θ, (ν : Measure Θ) = Measure.dirac θ₀) ∨
  (∃ θ₁ θ₂ : Θ, f θ₁ ≠ f θ₂ ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    (ν : Measure Θ) =
      ENNReal.ofReal α • Measure.dirac θ₁ + ENNReal.ofReal (1 - α) • Measure.dirac θ₂)

/-- Any mean-preserving dilation of a two-point statistic belief `ν` is concentrated at `δ_ν`. -/
lemma twoPointStatisticBelief_dilation_eq_dirac {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {ν : ProbabilityMeasure Θ} (hν_two : IsTwoPointStatisticBelief f ν)
    (P : ProbabilityMeasure (ProbabilityMeasure Θ))
    (hP_bary : TauCeti.Probability.samplingKernel Θ ∘ₘ
      (P : Measure (ProbabilityMeasure Θ)) = (ν : Measure Θ))
    (hP_mean : ∀ᵐ ν' ∂(P : Measure (ProbabilityMeasure Θ)),
      posteriorMean f ν' = posteriorMean f ν) :
    (P : Measure (ProbabilityMeasure Θ)) = Measure.dirac ν := by
  obtain ⟨C, hC⟩ := hbdd
  have hf_int : ∀ μ : ProbabilityMeasure Θ, Integrable f (μ : Measure Θ) := fun μ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have hae_eq : ∀ᵐ ν' ∂(P : Measure (ProbabilityMeasure Θ)), ν' = ν := by
    rcases hν_two with ⟨θ₀, hν_dirac⟩ | ⟨θ₁, θ₂, hf12, α, hα0, hα1, hν_pair⟩
    · have h_compl_zero : (P : Measure (ProbabilityMeasure Θ))
          {ν' | (ν' : Measure Θ) {θ₀}ᶜ ≠ 0} = 0 := by
        have h_lint : ∫⁻ ν', (ν' : Measure Θ) {θ₀}ᶜ ∂(P : Measure (ProbabilityMeasure Θ)) = 0 := by
          have h_bary_eval := congrArg (fun m : Measure Θ ↦ m {θ₀}ᶜ) hP_bary
          rw [Measure.bind_apply (measurableSet_singleton θ₀).compl
            (TauCeti.Probability.samplingKernel Θ).aemeasurable, hν_dirac,
            Measure.dirac_apply' _ (measurableSet_singleton θ₀).compl] at h_bary_eval
          simpa [TauCeti.Probability.samplingKernel_apply] using h_bary_eval
        have h_meas_eval : Measurable fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) {θ₀}ᶜ := by
          have h_sk : (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) {θ₀}ᶜ) =
              fun ν' ↦ TauCeti.Probability.samplingKernel Θ ν' {θ₀}ᶜ := by
            ext ν'
            rw [TauCeti.Probability.samplingKernel_apply]
          rw [h_sk]
          exact ProbabilityTheory.Kernel.measurable_coe (TauCeti.Probability.samplingKernel Θ)
            (measurableSet_singleton θ₀).compl
        exact (lintegral_eq_zero_iff h_meas_eval).mp h_lint
      filter_upwards [ae_iff.mpr h_compl_zero] with ν' hν'0
      apply ProbabilityMeasure.toMeasure_injective
      rw [hν_dirac]
      ext B hB
      rw [Measure.dirac_apply' _ hB]
      by_cases hθ₀ : θ₀ ∈ B
      · rw [Set.indicator_of_mem hθ₀, Pi.one_apply]
        have hBc_sub : Bᶜ ⊆ {θ₀}ᶜ := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hθ₀)
        have hBc0 : (ν' : Measure Θ) Bᶜ = 0 := measure_mono_null hBc_sub hν'0
        have hc := prob_compl_eq_one_sub (μ := (ν' : Measure Θ)) hB
        rw [hBc0] at hc
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
      · rw [Set.indicator_of_notMem hθ₀]
        have hB_sub : B ⊆ {θ₀}ᶜ := Set.subset_compl_singleton_iff.mpr hθ₀
        exact measure_mono_null hB_sub hν'0
    · have hθ12 : θ₁ ≠ θ₂ := fun h ↦ hf12 (congrArg f h)
      let S_pair : Set Θ := {θ₁, θ₂}
      have hS_meas : MeasurableSet S_pair := (measurableSet_singleton θ₂).insert θ₁
      have h_compl_zero : (P : Measure (ProbabilityMeasure Θ))
          {ν' | (ν' : Measure Θ) S_pairᶜ ≠ 0} = 0 := by
        have h_lint :
            ∫⁻ ν', (ν' : Measure Θ) S_pairᶜ ∂(P : Measure (ProbabilityMeasure Θ)) = 0 := by
          have h_bary_eval := congrArg (fun m : Measure Θ ↦ m S_pairᶜ) hP_bary
          rw [Measure.bind_apply hS_meas.compl
            (TauCeti.Probability.samplingKernel Θ).aemeasurable, hν_pair] at h_bary_eval
          simp only [add_apply, smul_apply, Measure.dirac_apply' _ hS_meas.compl, S_pair,
            smul_eq_mul] at h_bary_eval
          simpa [TauCeti.Probability.samplingKernel_apply] using h_bary_eval
        have h_meas_eval :
            Measurable fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) S_pairᶜ := by
          have h_sk : (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) S_pairᶜ) =
              fun ν' ↦ TauCeti.Probability.samplingKernel Θ ν' S_pairᶜ := by
            ext ν'
            rw [TauCeti.Probability.samplingKernel_apply]
          rw [h_sk]
          exact ProbabilityTheory.Kernel.measurable_coe (TauCeti.Probability.samplingKernel Θ)
            hS_meas.compl
        exact (lintegral_eq_zero_iff h_meas_eval).mp h_lint
      have h_mean_ν : posteriorMean f ν = α * f θ₁ + (1 - α) * f θ₂ := by
        have hfin1 : IsFiniteMeasure (ENNReal.ofReal α • Measure.dirac θ₁) := ⟨by simp⟩
        have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - α) • Measure.dirac θ₂) := ⟨by simp⟩
        dsimp only [posteriorMean]
        rw [hν_pair, integral_add_measure (Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ))
            (Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal hα0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1.le)]
        rfl
      filter_upwards [ae_iff.mpr h_compl_zero, hP_mean] with ν' hν'0 hmean'
      let β : ℝ := ((ν' : Measure Θ) {θ₁}).toReal
      have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
      have hβ_le1 : β ≤ 1 := by
        have hle : (ν' : Measure Θ) {θ₁} ≤ 1 := prob_le_one
        simpa [β] using ENNReal.toReal_mono ENNReal.one_ne_top hle
      have h_sum_pair : (ν' : Measure Θ) {θ₁} + (ν' : Measure Θ) {θ₂} = 1 := by
        have h_disj : Disjoint ({θ₁} : Set Θ) {θ₂} := Set.disjoint_singleton.mpr hθ12
        have h1 := prob_compl_eq_one_sub (μ := (ν' : Measure Θ)) hS_meas
        rw [hν'0] at h1
        have hS1 : (ν' : Measure Θ) S_pair = 1 :=
          le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
        have h_un : (ν' : Measure Θ) S_pair = (ν' : Measure Θ) {θ₁} + (ν' : Measure Θ) {θ₂} := by
          have : S_pair = {θ₁} ∪ {θ₂} := by ext x; simp [S_pair, or_comm]
          rw [this, measure_union h_disj (measurableSet_singleton θ₂)]
        rw [← h_un, hS1]
      have h_ν'_decomp : (ν' : Measure Θ) =
          ENNReal.ofReal β • Measure.dirac θ₁ + ENNReal.ofReal (1 - β) • Measure.dirac θ₂ := by
        have h1_eq : (ν' : Measure Θ) {θ₁} = ENNReal.ofReal β :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        have h2_eq : (ν' : Measure Θ) {θ₂} = ENNReal.ofReal (1 - β) := by
          have h_sub : (ν' : Measure Θ) {θ₂} = 1 - (ν' : Measure Θ) {θ₁} :=
            ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rwa [add_comm])
          rw [h_sub, h1_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hβ0]
        ext B hB
        rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hB,
          Measure.dirac_apply' _ hB, ← h1_eq, ← h2_eq]
        have h_split : (ν' : Measure Θ) B =
            (ν' : Measure Θ) (B ∩ S_pair) + (ν' : Measure Θ) (B \ S_pair) :=
          (measure_inter_add_sdiff B hS_meas).symm
        have h_diff0 : (ν' : Measure Θ) (B \ S_pair) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) hν'0
        rw [h_split, h_diff0, add_zero]
        by_cases h1 : θ₁ ∈ B <;> by_cases h2 : θ₂ ∈ B
        · have h_eq : B ∩ S_pair = {θ₁} ∪ {θ₂} := by
            ext x
            by_cases hx1 : x = θ₁ <;> by_cases hx2 : x = θ₂ <;> simp_all [S_pair]
          rw [h_eq, measure_union (Set.disjoint_singleton.mpr hθ12) (measurableSet_singleton θ₂),
            Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, Pi.one_apply,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        · have h_eq : B ∩ S_pair = {θ₁} := by
            ext x
            by_cases hx1 : x = θ₁ <;> by_cases hx2 : x = θ₂ <;> simp_all [S_pair]
          rw [h_eq, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply,
            smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
        · have h_eq : B ∩ S_pair = {θ₂} := by
            ext x
            by_cases hx1 : x = θ₁ <;> by_cases hx2 : x = θ₂ <;> simp_all [S_pair]
          rw [h_eq, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply,
            smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add]
        · have h_eq : B ∩ S_pair = ∅ := by
            ext x
            by_cases hx1 : x = θ₁ <;> by_cases hx2 : x = θ₂ <;> simp_all [S_pair]
          rw [h_eq, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
            smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
      have h_mean_ν' : posteriorMean f ν' = β * f θ₁ + (1 - β) * f θ₂ := by
        have hfin1 : IsFiniteMeasure (ENNReal.ofReal β • Measure.dirac θ₁) := ⟨by simp⟩
        have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - β) • Measure.dirac θ₂) := ⟨by simp⟩
        dsimp only [posteriorMean]
        rw [h_ν'_decomp, integral_add_measure (Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ))
            (Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal hβ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ_le1)]
        rfl
      rw [h_mean_ν', h_mean_ν] at hmean'
      have hβα : β = α := by
        have h_fac : (β - α) * (f θ₁ - f θ₂) = 0 := by linarith
        rcases mul_eq_zero.mp h_fac with h0 | h0
        · linarith
        · exact False.elim (hf12 (sub_eq_zero.mp h0))
      apply ProbabilityMeasure.toMeasure_injective
      rw [h_ν'_decomp, hν_pair, hβα]
  ext U hU
  rw [Measure.dirac_apply' _ hU]
  by_cases hmem : ν ∈ U
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hUc0 : (P : Measure (ProbabilityMeasure Θ)) Uᶜ = 0 := by
      have hsub : Uᶜ ⊆ {ν' | ν' ≠ ν} := fun ν' hν' h_eq ↦ hν' (h_eq ▸ hmem)
      exact measure_mono_null hsub (ae_iff.mp hae_eq)
    have h1 := prob_compl_eq_one_sub (μ := (P : Measure (ProbabilityMeasure Θ))) hU
    rw [hUc0] at h1
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
  · rw [Set.indicator_of_notMem hmem]
    have hsub : U ⊆ {ν' | ν' ≠ ν} := fun ν' hν' h_eq ↦ hmem (h_eq ▸ hν')
    exact measure_mono_null hsub (ae_iff.mp hae_eq)

/-- **Proposition 3 (`\label{prp:expectation}`, Sufficiency)**: if `γ ∈ Γ` concentrates on
two-point statistic beliefs (`IsTwoPointStatisticBelief f`) and its induced posterior-mean
distribution attains the upper bound `κ_γ = \overline{κ}`, then `γ` belongs to the Blackwell
frontier `frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)` (`pcs.tex`, lines 521–524 &
798–821). -/
theorem mem_frontier_posteriorMeanPermissibleSet {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_two : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), IsTwoPointStatisticBelief f ν)
    (hγ_attain : posteriorMeanDist f hf hbdd γ = κ_bar) :
    γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar) := by
  let C : ℝ := hbdd.choose
  have hC : ∀ θ, |f θ| ≤ C := hbdd.choose_spec
  have h_supp_bound : ∀ μ : ProbabilityMeasure (ProbabilityMeasure Θ),
      ∀ᵐ y ∂(posteriorMeanDist f hf hbdd μ : Measure ℝ), |y| ≤ C := by
    intro μ
    rw [posteriorMeanDist_coe]
    refine (ae_map_iff (measurable_posteriorMean f hf hbdd).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr ?_
    exact ae_of_all _ fun ν ↦ abs_posteriorMean_le hC ν
  have h_ffm : HasFiniteFirstMoment (κ_bar : Measure ℝ) := by
    rw [← hγ_attain]
    refine hasFiniteFirstMoment_iff.mpr
      ⟨inferInstance, Integrable.of_bound measurable_id.aestronglyMeasurable C ?_⟩
    filter_upwards [h_supp_bound γ] with y hy
    simpa [Real.norm_eq_abs] using hy
  have hγ_mem : γ ∈ posteriorMeanPermissibleSet f hf hbdd κ_bar := by
    change ConvexOrder (posteriorMeanDist f hf hbdd γ : Measure ℝ) (κ_bar : Measure ℝ)
    rw [hγ_attain]
    exact ConvexOrder.refl h_ffm
  refine mem_frontier_iff.mpr ⟨hγ_mem, ?_⟩
  rintro ⟨γ', hγ'_mem, hdom, h_not_rev⟩
  apply h_not_rev
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
  have : IsMarkovKernel K := hK_markov
  let π_mean : Measure (ℝ × ℝ) :=
    ((γ : Measure (ProbabilityMeasure Θ)) ⊗ₘ K).map
      (Prod.map (posteriorMean f) (posteriorMean f))
  have hπ_mart : IsMartingaleCouplingMeasure π_mean
      (posteriorMeanDist f hf hbdd γ : Measure ℝ)
      (posteriorMeanDist f hf hbdd γ' : Measure ℝ) :=
    isMartingaleCouplingMeasure_map_posteriorMean f hf hbdd hK_markov hK_mean hK_comp
  have : IsFiniteMeasure π_mean := hπ_mart.isCoupling.isFiniteMeasure
  have hC0 : 0 ≤ C := by
    obtain ⟨y, hy⟩ := (h_supp_bound γ).exists
    exact (abs_nonneg y).trans hy
  have h_cx_1 : ConvexOrder (κ_bar : Measure ℝ)
      (posteriorMeanDist f hf hbdd γ' : Measure ℝ) := by
    rw [← hγ_attain]
    exact hπ_mart.convexOrder
  have h_cx_2 : ConvexOrder (posteriorMeanDist f hf hbdd γ' : Measure ℝ)
      (κ_bar : Measure ℝ) := hγ'_mem
  have h_sq_conv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2) := Even.convexOn_pow (by decide)
  have h_sq_cont : Continuous (fun y : ℝ ↦ y ^ 2) := by fun_prop
  have h_sq_int_bar : Integrable (fun y : ℝ ↦ y ^ 2) (κ_bar : Measure ℝ) := by
    rw [← hγ_attain]
    refine Integrable.of_bound h_sq_cont.aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [h_supp_bound γ] with y hy
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    nlinarith [abs_nonneg y, hC0]
  have h_sq_int_γ' : Integrable (fun y : ℝ ↦ y ^ 2)
      (posteriorMeanDist f hf hbdd γ' : Measure ℝ) := by
    refine Integrable.of_bound h_sq_cont.aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [h_supp_bound γ'] with y hy
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    nlinarith [abs_nonneg y, hC0]
  have h_sq_eq : ∫ y, y ^ 2 ∂(posteriorMeanDist f hf hbdd γ' : Measure ℝ) =
      ∫ y, y ^ 2 ∂(κ_bar : Measure ℝ) :=
    le_antisymm (h_cx_2.integral_le h_sq_conv h_sq_cont h_sq_int_γ' h_sq_int_bar)
      (h_cx_1.integral_le h_sq_conv h_sq_cont h_sq_int_bar h_sq_int_γ')
  have h_fst_eq : π_mean.map Prod.fst = (κ_bar : Measure ℝ) :=
    hπ_mart.fst_eq.trans (congrArg Subtype.val hγ_attain)
  have h_snd_eq : π_mean.map Prod.snd = (posteriorMeanDist f hf hbdd γ' : Measure ℝ) :=
    hπ_mart.snd_eq
  have h_int_p1_sq : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂π_mean = ∫ y, y ^ 2 ∂(κ_bar : Measure ℝ) := by
    have h1 := integral_map measurable_fst.aemeasurable
      (h_sq_cont.aestronglyMeasurable (μ := π_mean.map Prod.fst))
    rw [h_fst_eq] at h1
    exact h1.symm
  have h_int_p2_sq : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂π_mean = ∫ y, y ^ 2 ∂(κ_bar : Measure ℝ) := by
    have h1 := integral_map measurable_snd.aemeasurable
      (h_sq_cont.aestronglyMeasurable (μ := π_mean.map Prod.snd))
    rw [h_snd_eq] at h1
    exact h1.symm.trans h_sq_eq
  have h_p1_bound : ∀ᵐ p : ℝ × ℝ ∂π_mean, |p.1| ≤ C := by
    have h_ae := h_supp_bound γ
    rw [hγ_attain, ← h_fst_eq,
      ae_map_iff measurable_fst.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)]
      at h_ae
    exact h_ae
  have h_p2_bound : ∀ᵐ p : ℝ × ℝ ∂π_mean, |p.2| ≤ C := by
    have h_ae := h_supp_bound γ'
    rw [← h_snd_eq,
      ae_map_iff measurable_snd.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)]
      at h_ae
    exact h_ae
  have h_int_p1p2_sub : ∫ p : ℝ × ℝ, p.1 * (p.2 - p.1) ∂π_mean = 0 := by
    let clampC : ℝ → ℝ := fun x ↦ max (-C) (min C x)
    have h_clamp_cont : Continuous clampC := by
      dsimp only [clampC]
      fun_prop
    have h_clamp_bdd : ∀ x : ℝ, |clampC x| ≤ C := by
      intro x
      dsimp only [clampC]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have h_clamp_eq : (fun p : ℝ × ℝ ↦ p.1 * (p.2 - p.1)) =ᵐ[π_mean]
        fun p : ℝ × ℝ ↦ clampC p.1 * (p.2 - p.1) := by
      filter_upwards [h_p1_bound] with p hp
      have h_eq : clampC p.1 = p.1 := by
        dsimp only [clampC]
        rw [min_eq_right (abs_le.mp hp).2, max_eq_right (abs_le.mp hp).1]
      rw [h_eq]
    rw [integral_congr_ae h_clamp_eq]
    have h_mart_cond := hπ_mart.condExp_snd_ae_eq
    have h_meas_clamp : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : ℝ × ℝ ↦ clampC p.1) :=
      h_clamp_cont.measurable.comp (comap_measurable Prod.fst)
    have h_int_prod_clamp : Integrable (fun p : ℝ × ℝ ↦ clampC p.1 * p.2) π_mean := by
      refine Integrable.of_bound ((h_clamp_cont.measurable.comp measurable_fst).mul
        measurable_snd).aestronglyMeasurable (C * C) ?_
      filter_upwards [h_p2_bound] with p hp2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h_clamp_bdd p.1) hp2 (abs_nonneg _) hC0
    have h_ce_mul : π_mean[(fun p : ℝ × ℝ ↦ clampC p.1 * p.2) |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[π_mean]
        fun p : ℝ × ℝ ↦ clampC p.1 * p.1 := by
      refine (MeasureTheory.condExp_mul_of_stronglyMeasurable_left
        (h_meas_clamp.stronglyMeasurable) h_int_prod_clamp hπ_mart.integrable_snd).trans ?_
      filter_upwards [h_mart_cond] with p hp
      dsimp only [Pi.mul_apply]
      rw [hp]
    have h_eq_int : ∫ p : ℝ × ℝ, clampC p.1 * p.2 ∂π_mean =
        ∫ p : ℝ × ℝ, clampC p.1 * p.1 ∂π_mean := by
      rw [← integral_condExp measurable_fst.comap_le]
      exact integral_congr_ae h_ce_mul
    have h_int_c1 : Integrable (fun p : ℝ × ℝ ↦ clampC p.1 * p.1) π_mean := by
      refine Integrable.of_bound ((h_clamp_cont.measurable.comp measurable_fst).mul
        measurable_fst).aestronglyMeasurable (C * C) ?_
      filter_upwards [h_p1_bound] with p hp1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h_clamp_bdd p.1) hp1 (abs_nonneg _) hC0
    have h_sub_fn : (fun p : ℝ × ℝ ↦ clampC p.1 * (p.2 - p.1)) =
        (fun p : ℝ × ℝ ↦ clampC p.1 * p.2) - (fun p : ℝ × ℝ ↦ clampC p.1 * p.1) := by
      ext p
      simp [mul_sub]
    simp only [h_sub_fn]
    rw [integral_sub' h_int_prod_clamp h_int_c1, h_eq_int, sub_self]
  have h_int_diff_sq : ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 2 ∂π_mean = 0 := by
    have h_int_p1_sq' : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) π_mean := by
      refine Integrable.of_bound (measurable_fst.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      filter_upwards [h_p1_bound] with p hp
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg p.1, hC0]
    have h_int_p2_sq' : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) π_mean := by
      refine Integrable.of_bound (measurable_snd.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      filter_upwards [h_p2_bound] with p hp
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg p.2, hC0]
    have h_int_p1p2 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) π_mean := by
      refine Integrable.of_bound (measurable_fst.mul measurable_snd).aestronglyMeasurable (C * C) ?_
      filter_upwards [h_p1_bound, h_p2_bound] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hp1 hp2 (abs_nonneg _) hC0
    have h_eq1 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂π_mean = ∫ y, y ^ 2 ∂(κ_bar : Measure ℝ) := by
      have h_sub : (fun p : ℝ × ℝ ↦ p.1 * (p.2 - p.1)) =
          (fun p : ℝ × ℝ ↦ p.1 * p.2) - (fun p : ℝ × ℝ ↦ p.1 ^ 2) := by
        ext p
        simp only [Pi.sub_apply]
        ring
      simp only [h_sub] at h_int_p1p2_sub
      rw [integral_sub' h_int_p1p2 h_int_p1_sq', h_int_p1_sq] at h_int_p1p2_sub
      linarith
    have h_expand : (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) =
        (fun p : ℝ × ℝ ↦ p.2 ^ 2) - ((fun p : ℝ × ℝ ↦ (2 : ℝ) * (p.1 * p.2)) -
          (fun p : ℝ × ℝ ↦ p.1 ^ 2)) := by
      ext p
      simp only [Pi.sub_apply]
      ring
    simp only [h_expand]
    rw [integral_sub' h_int_p2_sq' ((h_int_p1p2.const_mul 2).sub h_int_p1_sq'),
      integral_sub' (h_int_p1p2.const_mul 2) h_int_p1_sq', integral_const_mul,
      h_int_p2_sq, h_int_p1_sq, h_eq1]
    ring
  have h_ae_p_eq : ∀ᵐ p : ℝ × ℝ ∂π_mean, p.2 = p.1 := by
    have h_nonneg : 0 ≤ᵐ[π_mean] fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2 :=
      ae_of_all _ fun _ ↦ sq_nonneg _
    have h_int_sq : Integrable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) π_mean := by
      refine Integrable.of_bound
        ((measurable_snd.sub measurable_fst).pow_const 2).aestronglyMeasurable
        ((2 * C) ^ 2) ?_
      filter_upwards [h_p1_bound, h_p2_bound] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_pow]
      have habs : |p.2 - p.1| ≤ 2 * C := by
        have htri := abs_sub p.2 p.1
        linarith
      nlinarith [abs_nonneg (p.2 - p.1), hC0]
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int_sq).mp h_int_diff_sq
    filter_upwards [h_ae_zero] with p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have h_ae_joint_eq : ∀ᵐ q : ProbabilityMeasure Θ × ProbabilityMeasure Θ
      ∂((γ : Measure (ProbabilityMeasure Θ)) ⊗ₘ K),
      posteriorMean f q.2 = posteriorMean f q.1 := by
    let φ := measurable_posteriorMean f hf ⟨C, hC⟩
    have h_meas_set : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
      measurableSet_eq_fun measurable_snd measurable_fst
    have h_null : π_mean {p : ℝ × ℝ | p.2 ≠ p.1} = 0 := by
      simpa using ae_iff.mp h_ae_p_eq
    have h_compl : {p : ℝ × ℝ | p.2 ≠ p.1} = {p : ℝ × ℝ | p.2 = p.1}ᶜ := rfl
    dsimp only [π_mean] at h_null
    rw [h_compl, Measure.map_apply (φ.prodMap φ) h_meas_set.compl] at h_null
    exact ae_iff.mpr h_null
  have h_ae_K_mean : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      ∀ᵐ ν' ∂(K ν), posteriorMean f ν' = posteriorMean f ν :=
    Measure.ae_ae_of_ae_compProd h_ae_joint_eq
  have h_ae_K_dirac : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      K ν = Measure.dirac ν := by
    filter_upwards [hγ_two, hK_mean, h_ae_K_mean] with ν htwo hmean hK_m
    let P_ν : ProbabilityMeasure (ProbabilityMeasure Θ) := ⟨K ν, inferInstance⟩
    exact twoPointStatisticBelief_dilation_eq_dirac hf ⟨C, hC⟩ htwo P_ν hmean hK_m
  have hγ'_eq : γ' = γ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hK_comp, Measure.bind_congr_right h_ae_K_dirac, Measure.bind_dirac]
  rw [hγ'_eq]
  exact BlackwellDom.refl γ

/-- **Proposition 3 (`\label{prp:expectation}`, Necessity of two-point support)**: if there exists a
Markov dilation kernel `K` spreading `γ` to a distinct `γ'` while preserving `posteriorMean f`
`K`-almost surely (`pcs.tex`, lines 783–786), then `γ` does not belong to
`frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)`. -/
theorem not_mem_frontier_of_mean_preserving_dilation {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ γ' : ProbabilityMeasure (ProbabilityMeasure Θ)} (hne : γ' ≠ γ)
    (hγ : γ ∈ posteriorMeanPermissibleSet f hf hbdd κ_bar)
    (K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ)) [IsMarkovKernel K]
    (hK_comp : (γ' : Measure (ProbabilityMeasure Θ)) = K ∘ₘ (γ : Measure (ProbabilityMeasure Θ)))
    (hK_bary : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      TauCeti.Probability.samplingKernel Θ ∘ₘ K ν = (ν : Measure Θ))
    (hK_mean : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      ∀ᵐ ν' ∂(K ν), posteriorMean f ν' = posteriorMean f ν) :
    γ ∉ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar) := by
  intro hfront
  have hdom : BlackwellDom γ' γ := ⟨K, ⟨inferInstance, hK_bary⟩, hK_comp⟩
  have h_dist_eq : posteriorMeanDist f hf hbdd γ' = posteriorMeanDist f hf hbdd γ := by
    apply ProbabilityMeasure.toMeasure_injective
    ext B hB
    rw [posteriorMeanDist_apply f hf hbdd γ' hB, posteriorMeanDist_apply f hf hbdd γ hB,
      hK_comp, Measure.bind_apply ((measurable_posteriorMean f hf hbdd) hB) K.aemeasurable]
    have h_congr : (fun ν : ProbabilityMeasure Θ ↦ K ν ((posteriorMean f) ⁻¹' B)) =ᵐ[
        (γ : Measure (ProbabilityMeasure Θ))]
        fun ν : ProbabilityMeasure Θ ↦ Set.indicator ((posteriorMean f) ⁻¹' B) 1 ν := by
      filter_upwards [hK_mean] with ν hKm
      by_cases hmem : ν ∈ (posteriorMean f) ⁻¹' B
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        have h_compl0 : K ν ((posteriorMean f) ⁻¹' B)ᶜ = 0 := by
          have hsub : ((posteriorMean f) ⁻¹' B)ᶜ ⊆ {ν' | posteriorMean f ν' ≠ posteriorMean f ν} :=
            fun ν' hnot heq ↦ hnot (by simpa [Set.mem_preimage, heq] using hmem)
          exact measure_mono_null hsub (ae_iff.mp hKm)
        have hc := prob_compl_eq_one_sub (μ := K ν) ((measurable_posteriorMean f hf hbdd) hB)
        rw [h_compl0] at hc
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
      · rw [Set.indicator_of_notMem hmem]
        have hsub : (posteriorMean f) ⁻¹' B ⊆ {ν' | posteriorMean f ν' ≠ posteriorMean f ν} :=
          fun ν' hmem' heq ↦ hmem (by simpa [Set.mem_preimage, heq] using hmem')
        exact measure_mono_null hsub (ae_iff.mp hKm)
    rw [lintegral_congr_ae h_congr,
      lintegral_indicator ((measurable_posteriorMean f hf hbdd) hB)]
    simp
  have hγ'_mem : γ' ∈ posteriorMeanPermissibleSet f hf hbdd κ_bar := by
    change ConvexOrder (posteriorMeanDist f hf hbdd γ' : Measure ℝ) (κ_bar : Measure ℝ)
    rw [h_dist_eq]
    exact hγ
  have hrev : BlackwellDom γ γ' := by
    by_contra hnot
    exact hfront.2 ⟨γ', hγ'_mem, hdom, hnot⟩
  exact hne (BlackwellEquiv.eq ⟨hdom, hrev⟩)

end Proposition3

end Papers.arxiv_2511_21196
