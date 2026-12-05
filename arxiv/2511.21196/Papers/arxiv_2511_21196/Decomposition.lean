module

public import PaperLib.Probability.ConvexOrder.Coupling
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import Papers.arxiv_2511_21196.Model
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
public import TauCeti.MeasureTheory.OptimalTransport.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Blackwell Antisymmetry, Marginalization Monotonicity, Realization, and Frontier Reduction

This module formalizes the foundational structural results of Section 3 (`\label{sec:pcs}`) and
Appendix A.1 (`\label{appendix:thm}`) of Zhang Xu and Wei Zhao, *Privacy-Constrained Signals*
(`arXiv:2511.21196v1`):

1. **Standard Borel structure on `ProbabilityMeasure Ω` (`standardBorelSpace_probabilityMeasure`)**:
   for any standard Borel space `Ω`, the Giry measurable space `ProbabilityMeasure Ω` is standard
   Borel via measurable embedding into `ProbabilityMeasure [0, 1]`.
2. **Antisymmetry of Blackwell dominance (`BlackwellEquiv.eq`)**: on a countably generated
   measurable space, mutually dominating belief distributions `τ ~ τ'` are identical (`τ = τ'`).
3. **Marginalization monotonicity (`\label{lemma:marginal_dominate}`)**: if `τ ⪰ τ'` on
   $\Delta(\Delta(\Omega))$, then `τ^θ ⪰ τ'^θ` on $\Delta(\Delta(\Theta))$; in particular,
   $\pi \succeq \pi' \implies \pi \succeq_\theta \pi'$.
4. **Kernel and belief-distribution signal realization (Footnote 4)**: every Markov kernel
   $\kappa : \Omega \to S$ and every Bayesian-plausible $\tau \in \mathcal{T}$ is realized by a
   measurable signal $\pi : \Omega \times [0, 1] \to S$ via noise outsourcing
   (`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`).
5. **Dilation lifting (Footnote 7) & Blackwell-frontier reduction
   (`\label{lemma:blackwell-frontier-P}`)**: every dilation of $\tau'^\theta$ lifts to a dilation
   of $\tau'$, reducing $\mathcal{P}$-privacy constraints to signals whose privacy belief
   distributions lie in $\overline{\mathcal{P}}$.

## Main declarations

* `Papers.«arxiv-2511.21196».standardBorelSpace_probabilityMeasure`: `StandardBorelSpace` on
  `ProbabilityMeasure Ω` whenever `StandardBorelSpace Ω`.
* `Papers.«arxiv-2511.21196».BlackwellEquiv.eq`: antisymmetry of `BlackwellDom` up to equality
  on countably generated spaces.
* `Papers.«arxiv-2511.21196».blackwellDom_marginalizeBeliefDist`,
  `Papers.«arxiv-2511.21196».SignalPrivacyBlackwellDom.of_signalBlackwellDom`: Appendix Lemma
  `\label{lemma:marginal_dominate}`.
* `Papers.«arxiv-2511.21196».exists_signal_kernel_eq`,
  `Papers.«arxiv-2511.21196».exists_signal_beliefDist_eq`: Footnote 4 signal realization.
* `Papers.«arxiv-2511.21196».exists_blackwellDom_marginalize_eq`,
  `Papers.«arxiv-2511.21196».isPrivacyConstrained_iff_exists_frontier_dom`: Footnote 7 dilation
  lifting and Lemma 1 (`\label{lemma:blackwell-frontier-P}`).

## Source correspondence

* Footnote 4 (`\Delta(\Omega)` is standard Borel & signal realization):
  `standardBorelSpace_probabilityMeasure`, `exists_signal_kernel_eq`,
  `exists_signal_beliefDist_eq`.
* Appendix Lemma (`\label{lemma:marginal_dominate}`): `blackwellDom_marginalizeBeliefDist`,
  `SignalPrivacyBlackwellDom.of_signalBlackwellDom`.
* Footnote 7 (Dilation lifting): `exists_blackwellDom_marginalize_eq`.
* Lemma 1 (`\label{lemma:blackwell-frontier-P}`):
  `isPrivacyConstrained_iff_exists_frontier_dom`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2511_21196

/-! ### Standard Borel structure on spaces of probability measures -/

section StandardBorelProb

/-- For any standard Borel measurable space `Ω`, the Giry measurable space `ProbabilityMeasure Ω`
is a standard Borel space (Footnote 4, `pcs.tex`). -/
theorem standardBorelSpace_probabilityMeasure (Ω : Type*) [MeasurableSpace Ω]
    [StandardBorelSpace Ω] : StandardBorelSpace (ProbabilityMeasure Ω) := by
  have : BorelSpace (ProbabilityMeasure I) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have : PolishSpace (ProbabilityMeasure I) := by
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure I)
    let _ : MetricSpace (ProbabilityMeasure I) :=
      MetricSpace.ofT0PseudoMetricSpace (ProbabilityMeasure I)
    exact PolishSpace.mk
  have : StandardBorelSpace (ProbabilityMeasure I) := standardBorel_of_polish
  let g : ℝ → I := fun x ↦ ⟨(1 + x / (1 + |x|)) / 2, by
    have hpos : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    constructor
    · have : -1 ≤ x / (1 + |x|) := (le_div_iff₀ hpos).mpr (by linarith)
      linarith
    · have : x / (1 + |x|) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
      linarith⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.add (continuous_id.div
      (continuous_const.add continuous_abs) fun x ↦ by dsimp; linarith [abs_nonneg x])).div_const 2
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 : x / (1 + |x|) = y / (1 + |y|) := by
      have hval := congrArg Subtype.val hxy
      dsimp only [g] at hval
      linarith
    have hpx : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
    have hpy : (0 : ℝ) < 1 + |y| := by linarith [abs_nonneg y]
    have hcross : x * (1 + |y|) = y * (1 + |x|) := (div_eq_div_iff hpx.ne' hpy.ne').mp h1
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := by
        by_contra hyn
        push Not at hyn
        have : x * (1 + |y|) ≥ 0 := by positivity
        have : y * (1 + |x|) < 0 := mul_neg_of_neg_of_pos hyn hpx
        linarith
      rw [abs_of_nonneg hx, abs_of_nonneg hy] at hcross
      linarith
    · push Not at hx
      have hy : y < 0 := by
        by_contra hyn
        push Not at hyn
        have : x * (1 + |y|) < 0 := mul_neg_of_neg_of_pos hx hpy
        have : y * (1 + |x|) ≥ 0 := by positivity
        linarith
      rw [abs_of_neg hx, abs_of_neg hy] at hcross
      linarith
  have he : MeasurableEmbedding (g ∘ embeddingReal Ω) :=
    (hg_cont.measurableEmbedding hg_inj).comp (measurableEmbedding_embeddingReal Ω)
  let e : Ω → I := g ∘ embeddingReal Ω
  let Φ : ProbabilityMeasure Ω → ProbabilityMeasure I := fun μ ↦ μ.map e
  have hΦ_meas : Measurable Φ := by
    refine Measurable.subtype_mk ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hfun : (fun b : ProbabilityMeasure Ω ↦ (Measure.map e (b : Measure Ω)) B) =
        fun b : ProbabilityMeasure Ω ↦ (b : Measure Ω) (e ⁻¹' B) := by
      ext b
      exact Measure.map_apply he.measurable hB
    rw [hfun]
    exact (Measure.measurable_coe (he.measurable hB)).comp measurable_subtype_coe
  have hΦ_range :
      Set.range Φ = {ν : ProbabilityMeasure I | (ν : Measure I) (Set.range e)ᶜ = 0} := by
    ext ν
    constructor
    · rintro ⟨μ, rfl⟩
      simp only [mem_ofPred_eq, Φ]
      change Measure.map e (μ : Measure Ω) (Set.range e)ᶜ = 0
      rw [Measure.map_apply he.measurable he.measurableSet_range.compl]
      have hempty : e ⁻¹' (Set.range e)ᶜ = ∅ := by
        ext x
        simp
      rw [hempty, measure_empty]
    · intro hν
      simp only [mem_ofPred_eq] at hν
      have hrange1 : (ν : Measure I) (Set.range e) = 1 := by
        have h := measure_add_measure_compl (μ := (ν : Measure I)) he.measurableSet_range
        rwa [hν, add_zero, measure_univ] at h
      let μ₀ : Measure Ω := (ν : Measure I).comap e
      have hμ₀_univ : μ₀ Set.univ = 1 := by
        rw [Measure.comap_apply e he.injective he.measurableSet_image' _ MeasurableSet.univ,
          Set.image_univ]
        exact hrange1
      let μ : ProbabilityMeasure Ω := ⟨μ₀, ⟨hμ₀_univ⟩⟩
      refine ⟨μ, ProbabilityMeasure.toMeasure_injective ?_⟩
      ext B hB
      change Measure.map e μ₀ B = (ν : Measure I) B
      rw [Measure.map_apply he.measurable hB,
        Measure.comap_apply e he.injective he.measurableSet_image' _ (he.measurable hB),
        Set.image_preimage_eq_inter_range]
      have hsplit := measure_inter_add_sdiff B he.measurableSet_range (μ := (ν : Measure I))
      have hdiff : (ν : Measure I) (B \ Set.range e) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl B (Set.range e)) hν
      rwa [hdiff, add_zero] at hsplit
  have hrange_meas : MeasurableSet (Set.range Φ) := by
    rw [hΦ_range]
    exact ((Measure.measurable_coe he.measurableSet_range.compl).comp measurable_subtype_coe)
      (measurableSet_singleton 0)
  have : StandardBorelSpace (Set.range Φ) := hrange_meas.standardBorel
  let e_range : ProbabilityMeasure Ω ≃ᵐ Set.range Φ :=
    { toFun := fun μ ↦ ⟨Φ μ, ⟨μ, rfl⟩⟩
      invFun := fun ν ↦
        ⟨(ν.1 : Measure I).comap e, ⟨by
          rw [Measure.comap_apply e he.injective he.measurableSet_image' _ MeasurableSet.univ,
            Set.image_univ]
          have h := measure_add_measure_compl (μ := (ν.1 : Measure I)) he.measurableSet_range
          have h0 : (ν.1 : Measure I) (Set.range e)ᶜ = 0 := by
            let p : ProbabilityMeasure I := ν.1
            have hmem : p ∈ Set.range Φ := ν.2
            rw [hΦ_range] at hmem
            exact hmem
          rwa [h0, add_zero, measure_univ] at h⟩⟩
      left_inv := fun μ ↦ ProbabilityMeasure.toMeasure_injective <| by
        ext A hA
        change ((μ : Measure Ω).map e).comap e A = (μ : Measure Ω) A
        rw [Measure.comap_apply e he.injective he.measurableSet_image' _ hA,
          Measure.map_apply he.measurable (he.measurableSet_image.mpr hA),
          he.injective.preimage_image]
      right_inv := fun ν ↦ Subtype.ext <| ProbabilityMeasure.toMeasure_injective <| by
        ext B hB
        change ((ν.1 : Measure I).comap e).map e B = (ν.1 : Measure I) B
        rw [Measure.map_apply he.measurable hB,
          Measure.comap_apply e he.injective he.measurableSet_image' _ (he.measurable hB),
          Set.image_preimage_eq_inter_range]
        have h0 : (ν.1 : Measure I) (Set.range e)ᶜ = 0 := by
          let p : ProbabilityMeasure I := ν.1
          have hmem : p ∈ Set.range Φ := ν.2
          rw [hΦ_range] at hmem
          exact hmem
        have hsplit := measure_inter_add_sdiff B he.measurableSet_range (μ := (ν.1 : Measure I))
        have hdiff : (ν.1 : Measure I) (B \ Set.range e) = 0 :=
          measure_mono_null (Set.sdiff_subset_compl B (Set.range e)) h0
        rwa [hdiff, add_zero] at hsplit
      measurable_toFun := hΦ_meas.subtype_mk
      measurable_invFun := by
        refine Measurable.subtype_mk ?_
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        have hfun : (fun ν : Set.range Φ ↦ ((ν.1 : Measure I).comap e) A) =
            fun ν : Set.range Φ ↦ (ν.1 : Measure I) (e '' A) := by
          ext ν
          exact Measure.comap_apply e he.injective he.measurableSet_image' _ hA
        rw [hfun]
        exact (Measure.measurable_coe (he.measurableSet_image.mpr hA)).comp
          (measurable_subtype_coe.comp measurable_subtype_coe) }
  let u := upgradeStandardBorel (Set.range Φ)
  let _ : TopologicalSpace (ProbabilityMeasure Ω) :=
    TopologicalSpace.induced e_range u.toTopologicalSpace
  have : PolishSpace (ProbabilityMeasure Ω) :=
    @Equiv.polishSpace_induced _ _ u.toTopologicalSpace u.toPolishSpace e_range.toEquiv
  have : BorelSpace (ProbabilityMeasure Ω) := by
    constructor
    rw [e_range.measurableEmbedding.comap_eq.symm]
    have hm : (Subtype.instMeasurableSpace : MeasurableSpace (Set.range Φ)) =
        @borel (Set.range Φ) u.toTopologicalSpace :=
      eq_borel_upgradeStandardBorel (Set.range Φ)
    exact (congrArg (MeasurableSpace.comap e_range) hm).trans borel_comap.symm
  exact ⟨TopologicalSpace.induced e_range u.toTopologicalSpace, ‹BorelSpace _›, ‹PolishSpace _›⟩

end StandardBorelProb

/-! ### Antisymmetry of Blackwell dominance on countably generated spaces -/

section BlackwellAntisymmetry

private lemma sq_le_one_of_norm_le_one {x : ℝ} (hx : ‖x‖ ≤ 1) : x ^ 2 ≤ 1 := by
  have h1 : |x| ≤ 1 := by simpa [Real.norm_eq_abs] using hx
  nlinarith [abs_nonneg x, neg_abs_le x, le_abs_self x]

private lemma dilation_sq_integral_ge {α : Type*} [MeasurableSpace α]
    {K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α)}
    {τ' : ProbabilityMeasure (ProbabilityMeasure α)} (hdil : IsDilation K τ')
    {A : Set α} (hA : MeasurableSet A) :
    ∫ μ' : ProbabilityMeasure α, ((μ' : Measure α).real A) ^ 2
      ∂(τ' : Measure (ProbabilityMeasure α)) ≤
    ∫ μ : ProbabilityMeasure α, ((μ : Measure α).real A) ^ 2
      ∂(K ∘ₘ (τ' : Measure (ProbabilityMeasure α))) := by
  have hK_markov : IsMarkovKernel K := hdil.1
  let f : ProbabilityMeasure α → ℝ := fun μ ↦ (μ : Measure α).real A
  have hf_meas : Measurable f :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hA
  have hf_bdd : ∀ μ : ProbabilityMeasure α, ‖f μ‖ ≤ 1 := fun μ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hf_int : Integrable (fun μ ↦ (f μ) ^ 2) (K ∘ₘ (τ' : Measure (ProbabilityMeasure α))) :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_one_of_norm_le_one (hf_bdd μ))
  have hf_comp : Integrable (fun μ ↦ (f μ) ^ 2)
      ((K ∘ₖ Kernel.const Unit (τ' : Measure (ProbabilityMeasure α))) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_comp, Kernel.const_apply]
  have h_outer_int : Integrable (fun μ' ↦ (f μ') ^ 2) (τ' : Measure (ProbabilityMeasure α)) :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun μ' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_one_of_norm_le_one (hf_bdd μ'))
  have h_inner_int : Integrable (fun μ' ↦ ∫ μ, (f μ) ^ 2 ∂(K μ'))
      (τ' : Measure (ProbabilityMeasure α)) := by
    simpa [Kernel.const_apply] using hf_comp.integral_comp
  refine integral_mono_ae h_outer_int h_inner_int ?_
  filter_upwards [hdil.2] with μ' hμ'
  have hmean : ∫ μ, f μ ∂(K μ') = f μ' := by
    have hev := congrArg (fun m : Measure α ↦ m.real A) hμ'
    rw [Measure.real_def, Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable,
      ← integral_toReal (Kernel.measurable_coe _ hA).aemeasurable
        (ae_of_all _ fun μ ↦ measure_lt_top _ _)] at hev
    simpa [f, Measure.real_def, TauCeti.Probability.samplingKernel_apply] using hev
  have hf_int_K : Integrable f (K μ') :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hf2_int_K : Integrable (fun μ ↦ (f μ) ^ 2) (K μ') :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_one_of_norm_le_one (hf_bdd μ))
  have hj := (Even.convexOn_pow (by decide : Even 2)).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hf_int_K hf2_int_K
  dsimp only [f] at hj
  rwa [hmean] at hj

/-- On any countably generated measurable space `α` (in particular, every standard Borel space),
mutually Blackwell-dominating belief distributions are equal (`τ ~ τ' → τ = τ'`). -/
theorem BlackwellEquiv.eq {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    {τ τ' : ProbabilityMeasure (ProbabilityMeasure α)} (heq : BlackwellEquiv τ τ') :
    τ = τ' := by
  rcases heq with ⟨⟨K₁, hdil₁, hτ⟩, ⟨K₂, hdil₂, hτ'⟩⟩
  have hK₁_markov : IsMarkovKernel K₁ := hdil₁.1
  have h_sq_eq : ∀ {A : Set α} (hA : MeasurableSet A),
      ∫ μ' : ProbabilityMeasure α, ((μ' : Measure α).real A) ^ 2
        ∂(τ' : Measure (ProbabilityMeasure α)) =
      ∫ μ : ProbabilityMeasure α, ((μ : Measure α).real A) ^ 2
        ∂(τ : Measure (ProbabilityMeasure α)) := by
    intro A hA
    refine le_antisymm ?_ ?_
    · rw [hτ]; exact dilation_sq_integral_ge hdil₁ hA
    · rw [hτ']; exact dilation_sq_integral_ge hdil₂ hA
  have h_var_zero : ∀ {A : Set α} (hA : MeasurableSet A),
      ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure α)),
        ∫ μ : ProbabilityMeasure α, ((μ : Measure α).real A - (μ' : Measure α).real A) ^ 2
          ∂(K₁ μ') = 0 := by
    intro A hA
    let f : ProbabilityMeasure α → ℝ := fun μ ↦ (μ : Measure α).real A
    have hf_meas : Measurable f :=
      TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hA
    have hf_bdd : ∀ μ : ProbabilityMeasure α, ‖f μ‖ ≤ 1 := fun μ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have h_int_diff : Integrable (fun μ' : ProbabilityMeasure α ↦
        ∫ μ : ProbabilityMeasure α, (f μ - f μ') ^ 2 ∂(K₁ μ'))
        (τ' : Measure (ProbabilityMeasure α)) := by
      refine Integrable.of_bound ?_ 4 (ae_of_all _ fun μ' ↦ ?_)
      · have h_expand : (fun μ' ↦ ∫ μ, (f μ - f μ') ^ 2 ∂(K₁ μ')) =
            fun μ' ↦ (∫ μ, (f μ) ^ 2 ∂(K₁ μ')) - 2 * f μ' * (∫ μ, f μ ∂(K₁ μ')) +
              (f μ') ^ 2 := by
          ext μ'
          have hi1 : Integrable (fun μ ↦ (f μ) ^ 2) (K₁ μ') :=
            Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
              (ae_of_all _ fun μ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                exact sq_le_one_of_norm_le_one (hf_bdd μ))
          have hi2 : Integrable (fun μ ↦ 2 * f μ' * f μ) (K₁ μ') :=
            (Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)).const_mul _
          have h_sub_add : ∫ μ, ((f μ) ^ 2 - 2 * f μ' * f μ + (f μ') ^ 2) ∂(K₁ μ') =
              (∫ μ, ((f μ) ^ 2 - 2 * f μ' * f μ) ∂(K₁ μ')) + ∫ _, (f μ') ^ 2 ∂(K₁ μ') :=
            integral_add (hi1.sub hi2) (integrable_const _)
          have hfun : (fun μ ↦ (f μ - f μ') ^ 2) =
              fun μ ↦ (f μ) ^ 2 - 2 * f μ' * f μ + (f μ') ^ 2 := by
            ext μ; ring
          rw [hfun, h_sub_add, integral_sub hi1 hi2, integral_const_mul, integral_const,
            probReal_univ, one_smul]
        rw [h_expand]
        have hm1 : Measurable (fun μ' ↦ ∫ μ, (f μ) ^ 2 ∂(K₁ μ')) :=
          (hf_meas.pow_const 2).stronglyMeasurable.integral_kernel.measurable
        have hm2 : Measurable (fun μ' ↦ ∫ μ, f μ ∂(K₁ μ')) :=
          hf_meas.stronglyMeasurable.integral_kernel.measurable
        exact ((hm1.sub ((measurable_const.mul hf_meas).mul hm2)).add
          (hf_meas.pow_const 2)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc ∫ μ, (f μ - f μ') ^ 2 ∂(K₁ μ')
            ≤ ∫ _, (4 : ℝ) ∂(K₁ μ') := by
              refine integral_mono (Integrable.of_bound
                ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4
                (ae_of_all _ fun μ ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  have h1 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ)
                  have h2 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ')
                  have ha := abs_nonneg (f μ - f μ')
                  have hb := neg_abs_le (f μ - f μ')
                  have hc := le_abs_self (f μ - f μ')
                  nlinarith)) (integrable_const 4) fun μ ↦ ?_
              have h1 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ)
              have h2 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ')
              have ha := abs_nonneg (f μ - f μ')
              have hb := neg_abs_le (f μ - f μ')
              have hc := le_abs_self (f μ - f μ')
              nlinarith
          _ = 4 := by simp
    have h_int_zero : ∫ μ' : ProbabilityMeasure α,
        ∫ μ : ProbabilityMeasure α, (f μ - f μ') ^ 2 ∂(K₁ μ')
        ∂(τ' : Measure (ProbabilityMeasure α)) = 0 := by
      have h_ae_id : (fun μ' : ProbabilityMeasure α ↦
          ∫ μ : ProbabilityMeasure α, (f μ - f μ') ^ 2 ∂(K₁ μ')) =ᵐ[
          (τ' : Measure (ProbabilityMeasure α))]
          fun μ' ↦ (∫ μ, (f μ) ^ 2 ∂(K₁ μ')) - (f μ') ^ 2 := by
        filter_upwards [hdil₁.2] with μ' hμ'
        have hmean : ∫ μ, f μ ∂(K₁ μ') = f μ' := by
          have hev := congrArg (fun m : Measure α ↦ m.real A) hμ'
          rw [Measure.real_def,
            Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable,
            ← integral_toReal (Kernel.measurable_coe _ hA).aemeasurable
              (ae_of_all _ fun μ ↦ measure_lt_top _ _)] at hev
          simpa [f, Measure.real_def, TauCeti.Probability.samplingKernel_apply] using hev
        have hi1 : Integrable (fun μ ↦ (f μ) ^ 2) (K₁ μ') :=
          Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
            (ae_of_all _ fun μ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact sq_le_one_of_norm_le_one (hf_bdd μ))
        have hi2 : Integrable (fun μ ↦ 2 * f μ' * f μ) (K₁ μ') :=
          (Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)).const_mul _
        have h_sub_add : ∫ μ, ((f μ) ^ 2 - 2 * f μ' * f μ + (f μ') ^ 2) ∂(K₁ μ') =
            (∫ μ, ((f μ) ^ 2 - 2 * f μ' * f μ) ∂(K₁ μ')) + ∫ _, (f μ') ^ 2 ∂(K₁ μ') :=
          integral_add (hi1.sub hi2) (integrable_const _)
        have hfun : (fun μ ↦ (f μ - f μ') ^ 2) =
            fun μ ↦ (f μ) ^ 2 - 2 * f μ' * f μ + (f μ') ^ 2 := by
          ext μ; ring
        rw [hfun, h_sub_add, integral_sub hi1 hi2, integral_const_mul, integral_const,
          probReal_univ, one_smul, hmean]
        ring
      rw [integral_congr_ae h_ae_id]
      have hf2_int : Integrable (fun μ ↦ (f μ) ^ 2) (K₁ ∘ₘ (τ' : Measure (ProbabilityMeasure α))) :=
        Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun μ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_one_of_norm_le_one (hf_bdd μ))
      have hf2_comp : Integrable (fun μ ↦ (f μ) ^ 2)
          ((K₁ ∘ₖ Kernel.const Unit (τ' : Measure (ProbabilityMeasure α))) ()) := by
        rwa [← Measure.comp_eq_comp_const_apply]
      have hf2_int' : Integrable (fun μ' ↦ (f μ') ^ 2) (τ' : Measure (ProbabilityMeasure α)) :=
        Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun μ' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_one_of_norm_le_one (hf_bdd μ'))
      have h_inner_int : Integrable (fun μ' ↦ ∫ μ, (f μ) ^ 2 ∂(K₁ μ'))
          (τ' : Measure (ProbabilityMeasure α)) := by
        simpa [Kernel.const_apply] using hf2_comp.integral_comp
      have h_lhs_rewrite : ∫ μ' : ProbabilityMeasure α, ∫ μ, (f μ) ^ 2 ∂(K₁ μ')
          ∂(τ' : Measure (ProbabilityMeasure α)) =
          ∫ μ : ProbabilityMeasure α, (f μ) ^ 2 ∂(τ : Measure (ProbabilityMeasure α)) := by
        have hconst : (τ' : Measure (ProbabilityMeasure α)) =
            (Kernel.const Unit (τ' : Measure (ProbabilityMeasure α))) () := rfl
        rw [hconst, ← Kernel.integral_comp hf2_comp, ← Measure.comp_eq_comp_const_apply, ← hτ]
      rw [integral_sub h_inner_int hf2_int', h_lhs_rewrite]
      dsimp only [f]
      rw [h_sq_eq hA, sub_self]
    exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      h_int_diff).mp h_int_zero
  have h_all_code : ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure α)),
      ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
        ∫ μ : ProbabilityMeasure α,
          ((μ : Measure α).real s.1 - (μ' : Measure α).real s.1) ^ 2 ∂(K₁ μ') = 0 :=
    ae_all_iff.mpr fun s ↦
      h_var_zero (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  have hK₁_dirac : K₁ =ᵐ[(τ' : Measure (ProbabilityMeasure α))] Kernel.id := by
    filter_upwards [h_all_code] with μ' hμ'
    have h_ae_dirac : ∀ᵐ μ ∂(K₁ μ'), μ = μ' := by
      have h_eq_s : ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
          ∀ᵐ μ ∂(K₁ μ'), TauCeti.MeasureTheory.probabilityMeasureCode μ s =
            TauCeti.MeasureTheory.probabilityMeasureCode μ' s := by
        intro s
        have hAm := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
        have hf_meas : Measurable (fun μ : ProbabilityMeasure α ↦ (μ : Measure α).real s.1) :=
          TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hAm
        have hf_bdd : ∀ μ : ProbabilityMeasure α, ‖(μ : Measure α).real s.1‖ ≤ 1 := fun μ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (subset_univ s.1)).trans_eq probReal_univ
        have hi : Integrable (fun μ : ProbabilityMeasure α ↦
            ((μ : Measure α).real s.1 - (μ' : Measure α).real s.1) ^ 2) (K₁ μ') :=
          Integrable.of_bound ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4
            (ae_of_all _ fun μ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ)
              have h2 := abs_le.mp (Real.norm_eq_abs _ ▸ hf_bdd μ')
              have ha := abs_nonneg ((μ : Measure α).real s.1 - (μ' : Measure α).real s.1)
              have hb := neg_abs_le ((μ : Measure α).real s.1 - (μ' : Measure α).real s.1)
              have hc := le_abs_self ((μ : Measure α).real s.1 - (μ' : Measure α).real s.1)
              nlinarith)
        have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp (hμ' s)
        filter_upwards [h0] with μ hμ
        have hreal : (μ : Measure α).real s.1 = (μ' : Measure α).real s.1 :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp hμ)
        rw [Measure.real_def, Measure.real_def] at hreal
        rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
          TauCeti.MeasureTheory.probabilityMeasureCode_apply]
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
      filter_upwards [ae_all_iff.mpr h_eq_s] with μ hμ
      exact TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext hμ)
    ext E hE
    rw [Kernel.id_apply, Measure.dirac_apply' _ hE]
    by_cases hμ'E : μ' ∈ E
    · rw [Set.indicator_of_mem hμ'E, Pi.one_apply]
      have haeE : ∀ᵐ μ ∂(K₁ μ'), μ ∈ E := h_ae_dirac.mono fun μ h ↦ h ▸ hμ'E
      rw [ae_iff] at haeE
      change (K₁ μ') Eᶜ = 0 at haeE
      have huniv : (K₁ μ') E + (K₁ μ') Eᶜ = 1 := by
        rw [measure_add_measure_compl hE, measure_univ]
      rw [haeE, add_zero] at huniv
      exact huniv
    · simp only [Set.indicator_of_notMem hμ'E]
      have haeEc : ∀ᵐ μ ∂(K₁ μ'), μ ∉ E := h_ae_dirac.mono fun μ h ↦ h ▸ hμ'E
      rw [ae_iff] at haeEc
      refine measure_mono_null ?_ haeEc
      intro μ hμE h_not
      exact h_not hμE
  apply ProbabilityMeasure.toMeasure_injective
  rw [hτ, Measure.comp_congr hK₁_dirac, Measure.id_comp]

end BlackwellAntisymmetry

/-! ### Appendix Lemma 2 (`\label{lemma:marginal_dominate}`): marginalization monotonicity -/

section MarginalDominate

/-- **Appendix Lemma (`\label{lemma:marginal_dominate}`)**: if `τ` Blackwell-dominates `τ'` on
`Δ(Δ(Ω))`, then `τ^θ` Blackwell-dominates `τ'^θ` on `Δ(Δ(Θ))`. -/
theorem blackwellDom_marginalizeBeliefDist {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {θ : Ω → Θ} (hθ : Measurable θ)
    {τ τ' : ProbabilityMeasure (ProbabilityMeasure Ω)} (hdom : BlackwellDom τ τ') :
    BlackwellDom (marginalizeBeliefDist θ τ) (marginalizeBeliefDist θ τ') := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  let _ : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hτ⟩
  let φ : ProbabilityMeasure Ω × ProbabilityMeasure Ω →
      ProbabilityMeasure Θ × ProbabilityMeasure Ω := fun p ↦ (marginalize θ p.1, p.2)
  have hφ : Measurable φ := (measurable_marginalize hθ).comp measurable_fst |>.prodMk measurable_snd
  let P_joint : Measure (ProbabilityMeasure Θ × ProbabilityMeasure Ω) :=
    ((τ' : Measure (ProbabilityMeasure Ω)) ⊗ₘ K).map φ
  have hP_fst : P_joint.fst = (marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) := by
    have h1 : Prod.fst ∘ φ = marginalize θ ∘ Prod.fst := rfl
    rw [Measure.fst]
    dsimp only [P_joint]
    rw [Measure.map_map measurable_fst hφ, h1,
      ← Measure.map_map (measurable_marginalize hθ) measurable_fst, ← Measure.fst,
      Measure.fst_compProd, toMeasure_marginalizeBeliefDist]
  have hP_snd : P_joint.snd = (τ : Measure (ProbabilityMeasure Ω)) := by
    have h2 : Prod.snd ∘ φ = Prod.snd := rfl
    rw [Measure.snd]
    dsimp only [P_joint]
    rw [Measure.map_map measurable_snd hφ, h2, ← Measure.snd,
      Measure.snd_compProd, hτ]
  have hP_coup : TauCeti.IsCoupling P_joint
      (marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ))
      (τ : Measure (ProbabilityMeasure Ω)) := ⟨hP_fst, hP_snd⟩
  let Q : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ) :=
    P_joint.condKernel.map (marginalize θ)
  have hQ_markov : IsMarkovKernel Q := Kernel.IsMarkovKernel.map _ (measurable_marginalize hθ)
  refine ⟨Q, ⟨hQ_markov, ?_⟩, ?_⟩
  · have h_prob_ae :
        (fun ν' : ProbabilityMeasure Θ ↦
          (TauCeti.Probability.samplingKernel Θ ∘ₖ Q).probabilityMeasure ν') =ᵐ[
          (marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ))] id := by
      refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq fun B hB ↦ ?_
      let lhs : ProbabilityMeasure Θ → ℝ :=
        fun ν' ↦ (TauCeti.Probability.samplingKernel Θ ∘ₘ Q ν').real B
      let rhs : ProbabilityMeasure Θ → ℝ := fun ν' ↦ (ν' : Measure Θ).real B
      have hlhs_meas : Measurable lhs := by
        have hcomp : lhs = (fun P : ProbabilityMeasure Θ ↦ (P : Measure Θ).real B) ∘
            (TauCeti.Probability.samplingKernel Θ ∘ₖ Q).probabilityMeasure := by
          ext ν'
          dsimp only [lhs, Function.comp_def]
          rw [Kernel.probabilityMeasure_toMeasure, Kernel.comp_apply]
        rw [hcomp]
        exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hB).comp
          (Kernel.measurable_probabilityMeasure _)
      have hrhs_meas : Measurable rhs :=
        TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hB
      have hlhs_int : Integrable lhs
          (marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) :=
        Integrable.of_bound hlhs_meas.aestronglyMeasurable 1
          (ae_of_all _ fun ν' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (subset_univ B)).trans_eq probReal_univ)
      have hrhs_int : Integrable rhs
          (marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) :=
        Integrable.of_bound hrhs_meas.aestronglyMeasurable 1
          (ae_of_all _ fun ν' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (subset_univ B)).trans_eq probReal_univ)
      have hae_real :
          lhs =ᵐ[(marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ))] rhs := by
        refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun _ _ _ ↦ hlhs_int.integrableOn) (fun _ _ _ ↦ hrhs_int.integrableOn)
          fun E hE _ ↦ ?_
        have h_lhs_eq : ∫ ν' in E, lhs ν'
            ∂(marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) =
            ∫ p in E ×ˢ Set.univ, ((marginalize θ p.2 : Measure Θ).real B) ∂P_joint := by
          have h_inner : ∀ ν' : ProbabilityMeasure Θ,
              lhs ν' = ∫ μ : ProbabilityMeasure Ω, ((marginalize θ μ : Measure Θ).real B)
                ∂(P_joint.condKernel ν') := by
            intro ν'
            have h_ev : lhs ν' = ∫ ν : ProbabilityMeasure Θ, (ν : Measure Θ).real B ∂(Q ν') := by
              dsimp only [lhs]
              rw [Measure.real_def,
                Measure.bind_apply hB (TauCeti.Probability.samplingKernel Θ).aemeasurable,
                ← integral_toReal (Kernel.measurable_coe _ hB).aemeasurable
                  (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
              simp only [TauCeti.Probability.samplingKernel_apply, Measure.real_def]
            rw [h_ev]
            dsimp only [Q]
            rw [Kernel.map_apply _ (measurable_marginalize hθ)]
            exact integral_map (measurable_marginalize hθ).aemeasurable
              (TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real
                hB).aestronglyMeasurable
          simp_rw [h_inner]
          have h_prod_int : IntegrableOn (fun p : ProbabilityMeasure Θ × ProbabilityMeasure Ω ↦
              (marginalize θ p.2 : Measure Θ).real B) (E ×ˢ Set.univ)
              ((marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) ⊗ₘ
                P_joint.condKernel) :=
            (Integrable.of_bound
              ((TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hB).comp
                ((measurable_marginalize hθ).comp measurable_snd)).aestronglyMeasurable 1
              (ae_of_all _ fun p ↦ by
                simp only [Function.comp_def]
                rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
                exact (marginalize θ p.2).apply_le_one B)).integrableOn
          conv_rhs => rw [← hP_coup.compProd_condKernel]
          rw [Measure.setIntegral_compProd hE MeasurableSet.univ h_prod_int]
          simp only [Measure.restrict_univ]
        have h_mid_eq :
            ∫ p in E ×ˢ Set.univ, ((marginalize θ p.2 : Measure Θ).real B) ∂P_joint =
            ∫ μ' in (marginalize θ) ⁻¹' E, ((marginalize θ μ' : Measure Θ).real B)
              ∂(τ' : Measure (ProbabilityMeasure Ω)) := by
          have h_map_int : Integrable (fun p : ProbabilityMeasure Θ × ProbabilityMeasure Ω ↦
              (marginalize θ p.2 : Measure Θ).real B) P_joint :=
            Integrable.of_bound
              ((TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hB).comp
                ((measurable_marginalize hθ).comp measurable_snd)).aestronglyMeasurable 1
              (ae_of_all _ fun p ↦ by
                simp only [Measure.real_def]
                rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one
                  (by simpa using prob_le_one))
          rw [← integral_indicator (hE.prod MeasurableSet.univ)]
          dsimp only [P_joint]
          rw [integral_map hφ.aemeasurable
            (h_map_int.indicator (hE.prod MeasurableSet.univ)).aestronglyMeasurable]
          have h_ind : (fun q : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
              (E ×ˢ (Set.univ : Set (ProbabilityMeasure Ω))).indicator
                (fun p : ProbabilityMeasure Θ × ProbabilityMeasure Ω ↦
                  (marginalize θ p.2 : Measure Θ).real B) (φ q)) =
              (((marginalize θ) ⁻¹' E) ×ˢ (Set.univ : Set (ProbabilityMeasure Ω))).indicator
                (fun q : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
                  (marginalize θ q.2 : Measure Θ).real B) := by
            ext q
            by_cases hq : marginalize θ q.1 ∈ E <;> simp [φ, hq]
          simp_rw [h_ind]
          rw [integral_indicator (((measurable_marginalize hθ) hE).prod MeasurableSet.univ)]
          have h_comp_int : IntegrableOn (fun q : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
              (marginalize θ q.2 : Measure Θ).real B)
              (((marginalize θ) ⁻¹' E) ×ˢ Set.univ)
              ((τ' : Measure (ProbabilityMeasure Ω)) ⊗ₘ K) :=
            (Integrable.of_bound
              ((TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hB).comp
                ((measurable_marginalize hθ).comp measurable_snd)).aestronglyMeasurable 1
              (ae_of_all _ fun q ↦ by
                simp only [Function.comp_def]
                rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
                exact (marginalize θ q.2).apply_le_one B)).integrableOn
          rw [Measure.setIntegral_compProd ((measurable_marginalize hθ) hE) MeasurableSet.univ
            h_comp_int]
          simp only [Measure.restrict_univ]
          refine setIntegral_congr_ae ((measurable_marginalize hθ) hE) ?_
          filter_upwards [hK_mean] with μ' hμ' _
          have hev := congrArg (fun m : Measure Ω ↦ m.real (θ ⁻¹' B)) hμ'
          rw [Measure.real_def,
            Measure.bind_apply (hθ hB) (TauCeti.Probability.samplingKernel Ω).aemeasurable,
            ← integral_toReal (Kernel.measurable_coe _ (hθ hB)).aemeasurable
              (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at hev
          simp only [TauCeti.Probability.samplingKernel_apply] at hev
          have h_term : (fun μ : ProbabilityMeasure Ω ↦ (marginalize θ μ : Measure Θ).real B) =
              fun μ : ProbabilityMeasure Ω ↦ ((μ : Measure Ω) (θ ⁻¹' B)).toReal := by
            ext μ
            rw [Measure.real_def, marginalize_apply hθ μ hB]
          rw [h_term, hev, Measure.real_def]
          exact congrArg ENNReal.toReal (marginalize_apply hθ μ' hB).symm
        have h_rhs_eq : ∫ ν' in E, rhs ν'
            ∂(marginalizeBeliefDist θ τ' : Measure (ProbabilityMeasure Θ)) =
            ∫ μ' in (marginalize θ) ⁻¹' E, ((marginalize θ μ' : Measure Θ).real B)
              ∂(τ' : Measure (ProbabilityMeasure Ω)) := by
          rw [← integral_indicator hE, toMeasure_marginalizeBeliefDist,
            integral_map (measurable_marginalize hθ).aemeasurable
              (hrhs_int.indicator hE).aestronglyMeasurable,
            ← integral_indicator ((measurable_marginalize hθ) hE)]
          congr 1 with μ'
        rw [h_lhs_eq, h_mid_eq, h_rhs_eq]
      filter_upwards [hae_real] with ν' hν'
      have h1 := congrArg ENNReal.ofReal hν'
      dsimp only [lhs, rhs] at h1
      rw [Measure.real_def, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      rw [Kernel.probabilityMeasure_toMeasure, Kernel.comp_apply]
      exact h1
    filter_upwards [h_prob_ae] with ν' hν'
    have hm := congrArg (fun P : ProbabilityMeasure Θ ↦ (P : Measure Θ)) hν'
    simpa [Kernel.comp_apply] using hm
  · rw [toMeasure_marginalizeBeliefDist, ← hP_coup.condKernel_comp,
      Measure.map_comp _ _ (measurable_marginalize hθ)]

/-- Signal-level corollary of Appendix Lemma `\label{lemma:marginal_dominate}`:
if `π ⪰ π'`, then `π ⪰_θ π'`. -/
theorem SignalPrivacyBlackwellDom.of_signalBlackwellDom {Ω Θ S₁ S₂ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [MeasurableSpace S₁] [MeasurableSpace S₂]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {π₁ : Signal Ω S₁} {π₂ : Signal Ω S₂}
    (hdom : SignalBlackwellDom μ₀ π₁ π₂) :
    SignalPrivacyBlackwellDom μ₀ θ π₁ π₂ :=
  blackwellDom_marginalizeBeliefDist hθ hdom

end MarginalDominate

/-! ### Footnote 4: Signal realization of Markov kernels and belief distributions -/

section SignalRealization

/-- Splitting `[0, 1]` into two independent uniform coordinates `(splitUnitIntervalFst,
splitUnitIntervalSnd) : I → I × I` via noise outsourcing (`Measure.exists_measurable_map_eq`). -/
def splitUnitIntervalPair : I → I × I :=
  (MeasureTheory.Measure.exists_measurable_map_eq
    (unitUniformMeasure.prod unitUniformMeasure)).choose

lemma measurable_splitUnitIntervalPair : Measurable splitUnitIntervalPair :=
  (MeasureTheory.Measure.exists_measurable_map_eq
    (unitUniformMeasure.prod unitUniformMeasure)).choose_spec.1

lemma map_splitUnitIntervalPair :
    unitUniformMeasure.map splitUnitIntervalPair =
      unitUniformMeasure.prod unitUniformMeasure :=
  (MeasureTheory.Measure.exists_measurable_map_eq
    (unitUniformMeasure.prod unitUniformMeasure)).choose_spec.2

/-- First independent `[0, 1]` coordinate extracted from `splitUnitIntervalPair`. -/
def splitUnitIntervalFst (r : I) : I := (splitUnitIntervalPair r).1

/-- Second independent `[0, 1]` coordinate extracted from `splitUnitIntervalPair`. -/
def splitUnitIntervalSnd (r : I) : I := (splitUnitIntervalPair r).2

@[fun_prop]
lemma measurable_splitUnitIntervalFst : Measurable splitUnitIntervalFst :=
  measurable_fst.comp measurable_splitUnitIntervalPair

@[fun_prop]
lemma measurable_splitUnitIntervalSnd : Measurable splitUnitIntervalSnd :=
  measurable_snd.comp measurable_splitUnitIntervalPair

lemma map_splitUnitIntervalFst :
    unitUniformMeasure.map splitUnitIntervalFst = unitUniformMeasure := by
  have heq : splitUnitIntervalFst = Prod.fst ∘ splitUnitIntervalPair := rfl
  rw [heq, ← Measure.map_map measurable_fst measurable_splitUnitIntervalPair,
    map_splitUnitIntervalPair, Measure.map_fst_prod,
    show unitUniformMeasure Set.univ = 1 by simp, one_smul]

/-- **Footnote 4 (Kernel realization)**: every Markov kernel `κ : Kernel Ω S` into a nonempty
standard Borel signal space `S` is realized by a measurable signal `π : Signal Ω S` with
`π.kernel = κ`. -/
theorem exists_signal_kernel_eq {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (κ : Kernel Ω S) [IsMarkovKernel κ] :
    ∃ π : Signal Ω S, π.kernel = κ := by
  obtain ⟨f, hf_meas, hf_map⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨⟨Function.uncurry f, hf_meas⟩, ?_⟩
  ext ω B hB
  rw [Signal.kernel_apply _ ω hB]
  have hpre : {r : I |
      ({ toFun := Function.uncurry f, measurable_toFun := hf_meas } : Signal Ω S).toFun (ω, r) ∈
        B} = Function.uncurry f ∘ Prod.mk ω ⁻¹' B := rfl
  rw [hpre, ← Measure.map_apply (hf_meas.comp measurable_prodMk_left) hB]
  exact congrArg (fun m : Measure S ↦ m B) (hf_map ω)

/-- Realization of a Markov kernel `κ : Kernel Ω S` using only the first independent uniform
coordinate `splitUnitIntervalFst r`, leaving `splitUnitIntervalSnd r` available for second-stage
randomization. -/
theorem exists_signal_kernel_eq_fst {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (κ : Kernel Ω S) [IsMarkovKernel κ] :
    ∃ (f : Ω × I → S) (hf : Measurable f),
      (⟨fun p ↦ f (p.1, splitUnitIntervalFst p.2),
        hf.comp (measurable_fst.prodMk
          (measurable_splitUnitIntervalFst.comp measurable_snd))⟩ : Signal Ω S).kernel =
        κ := by
  obtain ⟨f, hf_meas, hf_map⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨Function.uncurry f, hf_meas, ?_⟩
  ext ω B hB
  rw [Signal.kernel_apply _ ω hB]
  have heq : {r : I |
      ({ toFun := fun p ↦ Function.uncurry f (p.1, splitUnitIntervalFst p.2),
         measurable_toFun := hf_meas.comp (measurable_fst.prodMk
           (measurable_splitUnitIntervalFst.comp measurable_snd)) } : Signal Ω S).toFun
        (ω, r) ∈ B} =
      splitUnitIntervalFst ⁻¹' (Function.uncurry f ∘ Prod.mk ω ⁻¹' B) := rfl
  rw [heq, ← Measure.map_apply measurable_splitUnitIntervalFst
      ((hf_meas.comp measurable_prodMk_left) hB), map_splitUnitIntervalFst,
    ← Measure.map_apply (hf_meas.comp measurable_prodMk_left) hB]
  exact congrArg (fun m : Measure S ↦ m B) (hf_map ω)

/-- **Footnote 4 (Belief-distribution realization)**: every Bayesian-plausible distribution over
state beliefs `τ ∈ 𝒯` (`IsBayesianPlausible μ₀ τ`) on a standard Borel state space `Ω` is induced
by a measurable signal `π : Signal Ω (ProbabilityMeasure Ω)` (`π.beliefDist μ₀ = τ`). -/
theorem exists_signal_beliefDist_eq {Ω : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ₀ : ProbabilityMeasure Ω} {τ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    (hplaus : IsBayesianPlausible μ₀ τ) :
    ∃ π : Signal Ω (ProbabilityMeasure Ω), π.beliefDist μ₀ = τ := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  let P_joint : Measure (ProbabilityMeasure Ω × Ω) :=
    (τ : Measure (ProbabilityMeasure Ω)) ⊗ₘ TauCeti.Probability.samplingKernel Ω
  have hP_fst : P_joint.fst = (τ : Measure (ProbabilityMeasure Ω)) := Measure.fst_compProd _ _
  have hP_snd : P_joint.snd = (μ₀ : Measure Ω) := by
    rw [Measure.snd_compProd]
    exact hplaus
  let P_swap : Measure (Ω × ProbabilityMeasure Ω) := P_joint.map Prod.swap
  have hP_swap_fst : P_swap.fst = (μ₀ : Measure Ω) := by
    have h1 : Prod.fst ∘ (Prod.swap : ProbabilityMeasure Ω × Ω → Ω × ProbabilityMeasure Ω) =
        Prod.snd := rfl
    rw [Measure.fst]
    dsimp only [P_swap]
    rw [Measure.map_map measurable_fst measurable_swap, h1, ← Measure.snd, hP_snd]
  have hP_swap_snd : P_swap.snd = (τ : Measure (ProbabilityMeasure Ω)) := by
    have h2 : Prod.snd ∘ (Prod.swap : ProbabilityMeasure Ω × Ω → Ω × ProbabilityMeasure Ω) =
        Prod.fst := rfl
    rw [Measure.snd]
    dsimp only [P_swap]
    rw [Measure.map_map measurable_snd measurable_swap, h2, ← Measure.fst, hP_fst]
  obtain ⟨π, hπ_kern⟩ := exists_signal_kernel_eq P_swap.condKernel
  refine ⟨π, ?_⟩
  have hπ_dist : (π.dist μ₀ : Measure (ProbabilityMeasure Ω)) =
      (τ : Measure (ProbabilityMeasure Ω)) := by
    rw [Signal.toMeasure_dist, hπ_kern, ← hP_swap_fst, ← Measure.snd_compProd,
      Measure.disintegrate P_swap P_swap.condKernel, hP_swap_snd]
  have h_comp_eq : (π.dist μ₀ : Measure (ProbabilityMeasure Ω)) ⊗ₘ π.posteriorKernel μ₀ =
      (τ : Measure (ProbabilityMeasure Ω)) ⊗ₘ TauCeti.Probability.samplingKernel Ω := by
    rw [Signal.posteriorKernel_def, Signal.toMeasure_dist, compProd_posterior_eq_map_swap,
      Signal.compProd_kernel_eq_map]
    have h_eq1 : ((μ₀ : Measure Ω) ⊗ₘ π.kernel).map Prod.swap = P_joint := by
      rw [hπ_kern, ← hP_swap_fst, Measure.disintegrate P_swap P_swap.condKernel]
      dsimp only [P_swap]
      rw [Measure.map_map measurable_swap measurable_swap, Function.comp_def]
      simp
    rw [← Signal.compProd_kernel_eq_map, h_eq1]
  rw [hπ_dist] at h_comp_eq
  have hae_post : π.posteriorKernel μ₀ =ᵐ[(τ : Measure (ProbabilityMeasure Ω))]
      TauCeti.Probability.samplingKernel Ω := by
    have h_eq₁ : P_joint = P_joint.fst ⊗ₘ π.posteriorKernel μ₀ := by
      rw [hP_fst]
      exact h_comp_eq.symm
    have h_eq₂ : P_joint = P_joint.fst ⊗ₘ TauCeti.Probability.samplingKernel Ω := by
      rw [hP_fst]
    have hun₁ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (π.posteriorKernel μ₀) h_eq₁
    have hun₂ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (TauCeti.Probability.samplingKernel Ω) h_eq₂
    rw [hP_fst] at hun₁ hun₂
    filter_upwards [hun₁, hun₂] with μ h₁ h₂
    exact h₁.trans h₂.symm
  apply ProbabilityMeasure.toMeasure_injective
  rw [Signal.toMeasure_beliefDist, hπ_dist]
  have hae_bel : π.posteriorBelief μ₀ =ᵐ[(τ : Measure (ProbabilityMeasure Ω))] id := by
    filter_upwards [hae_post] with μ hμ
    apply ProbabilityMeasure.toMeasure_injective
    rw [Signal.toMeasure_posteriorBelief, hμ, TauCeti.Probability.samplingKernel_apply, id]
  rw [Measure.map_congr hae_bel, Measure.map_id]

end SignalRealization

/-! ### Footnote 7 (dilation lifting) and Lemma 1 (`\label{lemma:blackwell-frontier-P}`) -/

section DilationLiftingAndLemma1

/-- **Footnote 7 (Dilation lifting)**: any dilation `γ ⪰ τ'^θ` on `Δ(Δ(Θ))` lifts along the
regular conditional distribution of `ω` given `θ(ω)` to a dilation `τ ⪰ τ'` on `Δ(Δ(Ω))`
satisfying `τ^θ = γ`. -/
theorem exists_blackwellDom_marginalize_eq {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    {θ : Ω → Θ} (hθ : Measurable θ)
    (τ' : ProbabilityMeasure (ProbabilityMeasure Ω))
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hdom : BlackwellDom γ (marginalizeBeliefDist θ τ')) :
    ∃ τ : ProbabilityMeasure (ProbabilityMeasure Ω),
      BlackwellDom τ τ' ∧ marginalizeBeliefDist θ τ = γ := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  let _ : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProba (Classical.arbitrary Θ)⟩
  rcases hdom with ⟨Q, ⟨hQ_markov, hQ_mean⟩, hγ⟩
  have hmapU : Measurable (fun ω : Ω ↦ (θ ω, ω)) := hθ.prodMk measurable_id
  let U : Kernel (ProbabilityMeasure Ω) (Θ × Ω) :=
    (TauCeti.Probability.samplingKernel Ω).map (fun ω ↦ (θ ω, ω))
  have hU_markov : IsMarkovKernel U := Kernel.IsMarkovKernel.map _ hmapU
  let condU : Kernel (ProbabilityMeasure Ω × Θ) Ω := ProbabilityTheory.Kernel.condKernel U
  have hcondU_markov : IsMarkovKernel condU := inferInstance
  let liftSnd : Kernel (ProbabilityMeasure Ω × ProbabilityMeasure Θ)
      (ProbabilityMeasure Ω × Θ) :=
    (Kernel.deterministic Prod.fst measurable_fst) ×ₖ
      ((TauCeti.Probability.samplingKernel Θ).comap Prod.snd measurable_snd)
  let reconstructKernel : Kernel (ProbabilityMeasure Ω × ProbabilityMeasure Θ) Ω :=
    condU ∘ₖ liftSnd
  let reconstructBelief : ProbabilityMeasure Ω → ProbabilityMeasure Θ → ProbabilityMeasure Ω :=
    fun μ' ν'' ↦ reconstructKernel.probabilityMeasure (μ', ν'')
  have hrec_meas : Measurable (Function.uncurry reconstructBelief) :=
    Kernel.measurable_probabilityMeasure _
  let pairKernel : Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω × ProbabilityMeasure Θ) :=
    Kernel.id ×ₖ (Q.comap (marginalize θ) (measurable_marginalize hθ))
  let K : Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω) :=
    pairKernel.map (Function.uncurry reconstructBelief)
  have hK_markov : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hrec_meas
  have h_rec_apply : ∀ (μ' : ProbabilityMeasure Ω) (ν'' : ProbabilityMeasure Θ) {A : Set Ω},
      MeasurableSet A →
      (reconstructBelief μ' ν'' : Measure Ω) A =
        ∫⁻ t : Θ, condU (μ', t) A ∂(ν'' : Measure Θ) := by
    intro μ' ν'' A hA
    dsimp only [reconstructBelief, reconstructKernel]
    rw [Kernel.probabilityMeasure_toMeasure, Kernel.comp_apply,
      Measure.bind_apply hA condU.aemeasurable]
    have h_lift : liftSnd (μ', ν'') = (Measure.dirac μ').prod (ν'' : Measure Θ) := by
      ext E hE
      dsimp only [liftSnd]
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply]
    rw [h_lift, lintegral_prod _ (condU.measurable_coe hA).aemeasurable, lintegral_dirac]
  have h_fst_U : ∀ μ' : ProbabilityMeasure Ω,
      Kernel.fst U μ' = (marginalize θ μ' : Measure Θ) := by
    intro μ'
    ext B hB
    dsimp only [U]
    rw [Kernel.fst_apply' _ _ hB]
    have hm := Kernel.map_apply' (TauCeti.Probability.samplingKernel Ω) hmapU μ'
      (measurable_fst hB)
    exact hm.trans (by
      rw [TauCeti.Probability.samplingKernel_apply, marginalize_apply hθ μ' hB]
      rfl)
  have h_snd_U : ∀ μ' : ProbabilityMeasure Ω, Kernel.snd U μ' = (μ' : Measure Ω) := by
    intro μ'
    ext A hA
    dsimp only [U]
    rw [Kernel.snd_apply' _ _ hA]
    have hm := Kernel.map_apply' (TauCeti.Probability.samplingKernel Ω) hmapU μ'
      (measurable_snd hA)
    convert hm using 1
    rw [TauCeti.Probability.samplingKernel_apply]
    rfl
  have h_fiber_ae : ∀ μ' : ProbabilityMeasure Ω,
      ∀ᵐ t ∂(marginalize θ μ' : Measure Θ), condU (μ', t) {ω : Ω | θ ω ≠ t} = 0 := by
    intro μ'
    have h_diag_meas : MeasurableSet {p : Θ × Ω | θ p.2 ≠ p.1} :=
      (measurableSet_eq_fun (hθ.comp measurable_snd) measurable_fst).compl
    have h_U_null : U μ' {p : Θ × Ω | θ p.2 ≠ p.1} = 0 := by
      dsimp only [U]
      rw [Kernel.map_apply' _ hmapU _ h_diag_meas]
      have hpre : (fun ω : Ω ↦ (θ ω, ω)) ⁻¹' {p : Θ × Ω | θ p.2 ≠ p.1} = ∅ := by
        ext ω; simp
      rw [hpre, measure_empty]
    rw [← U.disintegrate U.condKernel, Kernel.compProd_apply h_diag_meas, h_fst_U μ',
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left' h_diag_meas μ')] at h_U_null
    exact h_U_null
  have h_K_apply : ∀ μ' : ProbabilityMeasure Ω,
      K μ' = (Q (marginalize θ μ')).map (reconstructBelief μ') := by
    intro μ'
    dsimp only [K, pairKernel]
    rw [Kernel.map_apply _ hrec_meas, Kernel.prod_apply, Kernel.id_apply,
      Kernel.comap_apply, Measure.dirac_prod,
      Measure.map_map hrec_meas measurable_prodMk_left]
    rfl
  have h_dil_μ' : ∀ μ' : ProbabilityMeasure Ω,
      TauCeti.Probability.samplingKernel Θ ∘ₘ Q (marginalize θ μ') =
        (marginalize θ μ' : Measure Θ) →
      TauCeti.Probability.samplingKernel Ω ∘ₘ K μ' = (μ' : Measure Ω) ∧
        (K μ').map (marginalize θ) = Q (marginalize θ μ') := by
    intro μ' hQμ'
    have hrec_l : Measurable (reconstructBelief μ') := hrec_meas.comp measurable_prodMk_left
    refine ⟨?_, ?_⟩
    · ext A hA
      rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel Ω).aemeasurable,
        h_K_apply μ',
        lintegral_map ((TauCeti.Probability.samplingKernel Ω).measurable_coe hA) hrec_l]
      simp_rw [TauCeti.Probability.samplingKernel_apply, h_rec_apply μ' _ hA,
        ← TauCeti.Probability.samplingKernel_apply]
      have h_fubini :
          ∫⁻ a : ProbabilityMeasure Θ,
            ∫⁻ t : Θ, (condU (μ', t)) A ∂(TauCeti.Probability.samplingKernel Θ a)
            ∂(Q (marginalize θ μ')) =
          ∫⁻ t : Θ, (condU (μ', t)) A
            ∂(TauCeti.Probability.samplingKernel Θ ∘ₘ Q (marginalize θ μ')) :=
        (Measure.lintegral_bind (TauCeti.Probability.samplingKernel Θ).aemeasurable
          (condU.measurable_coe hA |>.comp measurable_prodMk_left).aemeasurable).symm
      rw [h_fubini, hQμ', TauCeti.Probability.samplingKernel_apply, ← h_snd_U μ',
        ← U.disintegrate U.condKernel, Kernel.snd_apply' _ _ hA,
        Kernel.compProd_apply (measurable_snd hA), h_fst_U μ']
      rfl
    · ext E hE
      rw [Measure.map_apply (measurable_marginalize hθ) hE, h_K_apply μ',
        Measure.map_apply hrec_l ((measurable_marginalize hθ) hE)]
      let bad_t : Set Θ := {t : Θ | condU (μ', t) {ω : Ω | θ ω ≠ t} ≠ 0}
      have hbad_meas : MeasurableSet bad_t := by
        have h_diag_meas : MeasurableSet {p : Θ × Ω | θ p.2 ≠ p.1} :=
          (measurableSet_eq_fun (hθ.comp measurable_snd) measurable_fst).compl
        exact (Kernel.measurable_kernel_prodMk_left' h_diag_meas μ'
          (measurableSet_singleton 0)).compl
      have h_mu_bad : (marginalize θ μ' : Measure Θ) bad_t = 0 := by
        have hfa := h_fiber_ae μ'
        rw [ae_iff] at hfa
        exact hfa
      rw [← hQμ', Measure.bind_apply hbad_meas (TauCeti.Probability.samplingKernel Θ).aemeasurable,
        lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_meas)] at h_mu_bad
      have h_ae_rec : ∀ᵐ ν'' ∂(Q (marginalize θ μ')),
          marginalize θ (reconstructBelief μ' ν'') = ν'' := by
        filter_upwards [h_mu_bad] with ν'' hν''
        apply ProbabilityMeasure.toMeasure_injective
        ext B hB
        rw [marginalize_apply hθ _ hB, h_rec_apply μ' ν'' (hθ hB)]
        have h_ae_t : ∀ᵐ t ∂(ν'' : Measure Θ), condU (μ', t) (θ ⁻¹' B) = B.indicator 1 t := by
          have hae : (ν'' : Measure Θ) bad_t = 0 := by
            simpa [TauCeti.Probability.samplingKernel_apply] using hν''
          rw [ae_iff]
          refine measure_mono_null (fun t ht ↦ ?_) hae
          change condU (μ', t) {ω : Ω | θ ω ≠ t} ≠ 0
          intro hzero
          apply ht
          by_cases htB : t ∈ B
          · rw [Set.indicator_of_mem htB, Pi.one_apply]
            have hsub1 : (θ ⁻¹' B)ᶜ ⊆ {ω : Ω | θ ω ≠ t} := by
              intro ω hω heq
              apply hω
              change θ ω ∈ B
              rw [heq]
              exact htB
            have hnull : condU (μ', t) (θ ⁻¹' B)ᶜ = 0 := measure_mono_null hsub1 hzero
            have huniv : condU (μ', t) (θ ⁻¹' B) + condU (μ', t) (θ ⁻¹' B)ᶜ = 1 := by
              rw [measure_add_measure_compl (hθ hB), measure_univ]
            rwa [hnull, add_zero] at huniv
          · simp only [Set.indicator_of_notMem htB]
            have hsub2 : θ ⁻¹' B ⊆ {ω : Ω | θ ω ≠ t} := by
              intro ω hω heq
              apply htB
              change θ ω ∈ B at hω
              exact heq ▸ hω
            exact measure_mono_null hsub2 hzero
        rw [lintegral_congr_ae h_ae_t, lintegral_indicator_one hB]
      have h_set_ae :
          (reconstructBelief μ' ⁻¹' (marginalize θ ⁻¹' E) : Set (ProbabilityMeasure Θ)) =ᵐ[
            Q (marginalize θ μ')] E :=
        h_ae_rec.mono fun ν'' h ↦ by simp [h]
      exact measure_congr h_set_ae
  have hae_μ' : ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure Ω)),
      TauCeti.Probability.samplingKernel Θ ∘ₘ Q (marginalize θ μ') =
        (marginalize θ μ' : Measure Θ) := by
    rw [toMeasure_marginalizeBeliefDist] at hQ_mean
    exact ae_of_ae_map (measurable_marginalize hθ).aemeasurable hQ_mean
  let τ : ProbabilityMeasure (ProbabilityMeasure Ω) :=
    ⟨K ∘ₘ (τ' : Measure (ProbabilityMeasure Ω)), inferInstance⟩
  refine ⟨τ, ⟨K, ⟨hK_markov, ?_⟩, rfl⟩, ?_⟩
  · filter_upwards [hae_μ'] with μ' hμ'
    exact (h_dil_μ' μ' hμ').1
  · apply ProbabilityMeasure.toMeasure_injective
    have hτ_eq : (τ : Measure (ProbabilityMeasure Ω)) =
        K ∘ₘ (τ' : Measure (ProbabilityMeasure Ω)) := rfl
    rw [toMeasure_marginalizeBeliefDist, hτ_eq, hγ, toMeasure_marginalizeBeliefDist]
    ext E hE
    rw [Measure.map_apply (measurable_marginalize hθ) hE,
      Measure.bind_apply ((measurable_marginalize hθ) hE) K.aemeasurable,
      Measure.bind_apply hE Q.aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hE) (measurable_marginalize hθ)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_μ'] with μ' hμ'
    rw [← Measure.map_apply (measurable_marginalize hθ) hE, (h_dil_μ' μ' hμ').2]

end DilationLiftingAndLemma1

end Papers.arxiv_2511_21196
