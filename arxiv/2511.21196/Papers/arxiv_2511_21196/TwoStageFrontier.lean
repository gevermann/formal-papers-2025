module

public import Papers.arxiv_2511_21196.Decomposition

/-!
# Minimum-Informative Extensions and Repaired Appendix Lemma (`\label{preserving}`)

This module formalizes the minimum-informative extension predicate `\underline{\mathcal{T}}_\gamma`,
the two-stage join realization of a privacy-preserving Blackwell refinement, and the repaired
Appendix Lemma (`\label{preserving}`) from Section 3 (`\label{sec:pcs}`) and Appendix A.1
(`\label{appendix:thm}`) of Zhang Xu and Wei Zhao, *Privacy-Constrained Signals*
(`arXiv:2511.21196v1`):

1. **Minimum-informative extensions `\underline{\mathcal{T}}_\gamma` (`IsMinInformativeExt`)**:
   Bayesian-plausible distributions $\tau_\gamma \in \mathcal{T}$ satisfying
   $\tau_\gamma^\theta = \gamma$ that are minimal in the Blackwell informativeness order among
   all extensions of $\gamma$.
2. **Dilation-to-join realization (`exists_condPrivacyPreserving_join_beliefDist_eq`)**:
   whenever $\pi_2 \succeq \pi_1$ and $\langle \pi_2 \rangle^\theta = \langle \pi_1 \rangle^\theta$,
   there exist a Blackwell-equivalent copy $\pi_1' \sim \pi_1$ and a conditionally
   privacy-preserving second-stage signal $q$ given $\pi_1'$ such that
   $\pi_1' \lor q \sim \pi_2$.
3. **Repaired Appendix Lemma `\label{preserving}`
   (`mem_signalFrontier_iff_no_cond_privacy_preserving`)**: for any signal $\pi$ whose privacy
   belief distribution $\langle \pi \rangle^\theta$ lies on the Blackwell frontier
   $\overline{\mathcal{P}}$, $\pi \in \overline{\Pi}_{\mathcal{P}}$ if and only if no
   Blackwell-equivalent copy $\pi' \sim \pi$ admits a conditionally privacy-preserving signal
   $q$ with $\pi' \lor q \succ \pi'$.

## Main declarations

* `Papers.«arxiv-2511.21196».IsMinInformativeExt`: the set $\underline{\mathcal{T}}_\gamma$ of
  minimum-informative extensions of $\gamma$.
* `Papers.«arxiv-2511.21196».exists_condPrivacyPreserving_join_beliefDist_eq`: two-stage join
  realization of a privacy-preserving Blackwell refinement.
* `Papers.«arxiv-2511.21196».mem_signalFrontier_iff_no_cond_privacy_preserving`: repaired Appendix
  Lemma `\label{preserving}`.

## Source correspondence

* Section 3 (`\underline{\mathcal{T}}_\gamma`, lines 255–264): `IsMinInformativeExt`.
* Appendix A.1 (lines 585–600): `exists_condPrivacyPreserving_join_beliefDist_eq`.
* Appendix Lemma (`\label{preserving}`, lines 601–608):
  `mem_signalFrontier_iff_no_cond_privacy_preserving`.

## Formalization notes

* Appendix Lemma `\label{preserving}` (`pcs.tex`, lines 601–608) omits the frontier condition
  $\langle \pi \rangle^\theta \in \overline{\mathcal{P}}$ (stating only
  $\langle \pi \rangle^\theta \in \mathcal{P}$) and states the join characterization directly on a
  fixed signal $\pi$ rather than up to Blackwell-equivalent realization $\pi' \sim \pi$ reserving
  independent second-stage randomization. `mem_signalFrontier_iff_no_cond_privacy_preserving`
  formalizes the repaired characterization; see `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace Papers.arxiv_2511_21196

/-! ### Minimum-informative extensions `\underline{\mathcal{T}}_\gamma` -/

section MinInformativeDef

/-- A Bayesian-plausible belief distribution `τ ∈ 𝒯` is a **minimum-informative extension** of
`γ ∈ Δ(Δ(Θ))` (`τ ∈ \underline{\mathcal{T}}_\gamma`, `pcs.tex` lines 255–264) if `τ^θ = γ` and no
Bayesian-plausible `τ'` with `τ'^θ = γ` is strictly Blackwell-dominated by `τ`. -/
def IsMinInformativeExt {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ))
    (τ : ProbabilityMeasure (ProbabilityMeasure Ω)) : Prop :=
  IsBayesianPlausible μ₀ τ ∧
    marginalizeBeliefDist θ τ = γ ∧
    ∀ τ' : ProbabilityMeasure (ProbabilityMeasure Ω),
      IsBayesianPlausible μ₀ τ' →
      marginalizeBeliefDist θ τ' = γ →
      ¬ StrictBlackwellDom τ τ'

lemma IsMinInformativeExt.isBayesianPlausible {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    {τ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    (h : IsMinInformativeExt μ₀ θ γ τ) : IsBayesianPlausible μ₀ τ := h.1

lemma IsMinInformativeExt.marginalizeBeliefDist_eq {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    {τ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    (h : IsMinInformativeExt μ₀ θ γ τ) : marginalizeBeliefDist θ τ = γ := h.2.1

end MinInformativeDef

/-! ### Two-stage join realization of a privacy-preserving refinement -/

section JoinRealization

private lemma map_id_prodMap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] {g : β → γ} (hg : Measurable g) :
    (μ.prod ν).map (Prod.map id g) = μ.prod (ν.map g) := by
  have : IsProbabilityMeasure (ν.map g) := by
    constructor
    rw [Measure.map_apply hg MeasurableSet.univ]
    simp
  symm
  refine Measure.prod_eq fun {A B} hA hB ↦ ?_
  symm
  rw [Measure.map_apply (measurable_id.prodMap hg) (hA.prod hB),
    Measure.map_apply hg hB]
  have hpre : (Prod.map id g) ⁻¹' (A ×ˢ B) = A ×ˢ (g ⁻¹' B) := by
    ext p; simp
  rw [hpre, Measure.prod_prod]

private lemma measure_ext_triple_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {m₁ m₂ : Measure ((α × β) × γ)} [IsFiniteMeasure m₁]
    (h_univ : m₁ Set.univ = m₂ Set.univ)
    (h_rect : ∀ {E : Set α} {F : Set β} {A : Set γ},
      MeasurableSet E → MeasurableSet F → MeasurableSet A →
      m₁ ((E ×ˢ F) ×ˢ A) = m₂ ((E ×ˢ F) ×ˢ A)) :
    m₁ = m₂ := by
  let C : Set (Set ((α × β) × γ)) :=
    {S | ∃ (E : Set α) (F : Set β) (A : Set γ),
      MeasurableSet E ∧ MeasurableSet F ∧ MeasurableSet A ∧ S = (E ×ˢ F) ×ˢ A}
  have hpi : IsPiSystem C := by
    rintro _ ⟨E₁, F₁, A₁, hE₁, hF₁, hA₁, rfl⟩ _ ⟨E₂, F₂, A₂, hE₂, hF₂, hA₂, rfl⟩ _
    refine ⟨E₁ ∩ E₂, F₁ ∩ F₂, A₁ ∩ A₂, hE₁.inter hE₂, hF₁.inter hF₂, hA₁.inter hA₂, ?_⟩
    ext ⟨⟨x, y⟩, z⟩
    simp [and_left_comm, and_assoc]
  have hgen : (inferInstance : MeasurableSpace ((α × β) × γ)) = MeasurableSpace.generateFrom C := by
    rw [← generateFrom_prod]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨U, hU, A, hA, rfl⟩
      have hU' : MeasurableSet U := hU
      rw [← generateFrom_prod] at hU'
      induction U, hU' using MeasurableSpace.generateFrom_induction with
      | hC S hS =>
        rcases hS with ⟨E, hE, F, hF, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨E, F, A, hE, hF, hA, rfl⟩
      | empty => simp
      | compl U hU_ms ih =>
        dsimp only
        have hcomp : (Uᶜ ×ˢ A) = ((Set.univ ×ˢ Set.univ) ×ˢ A) \ (U ×ˢ A) := by
          ext ⟨⟨x, y⟩, z⟩
          simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and]
          tauto
        rw [hcomp]
        have hU_mem : U ∈ {s | MeasurableSet s} := by
          change MeasurableSet U
          rw [← generateFrom_prod]
          exact hU_ms
        exact MeasurableSet.diff
          (MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, Set.univ, A, MeasurableSet.univ, MeasurableSet.univ, hA, rfl⟩)
          (ih hU_mem)
      | iUnion f hf ih =>
        dsimp only
        rw [Set.iUnion_prod_const]
        refine MeasurableSet.iUnion fun n ↦ ih n ?_
        change MeasurableSet (f n)
        rw [← generateFrom_prod]
        exact hf n
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨E, F, A, hE, hF, hA, rfl⟩
      rw [← generateFrom_prod]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨E ×ˢ F, MeasurableSpace.measurableSet_generateFrom ⟨E, hE, F, hF, rfl⟩, A, hA, rfl⟩
  refine MeasureTheory.ext_of_generate_finite C hgen hpi (fun S hS ↦ ?_) h_univ
  rcases hS with ⟨E, F, A, hE, hF, hA, rfl⟩
  exact h_rect hE hF hA

lemma ae_marginalize_eq_of_dilation_eq {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {θ : Ω → Θ} (hθ : Measurable θ)
    {τ₁ τ₂ : ProbabilityMeasure (ProbabilityMeasure Ω)}
    {K : Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)} [IsMarkovKernel K]
    (hτ₂ : (τ₂ : Measure (ProbabilityMeasure Ω)) = K ∘ₘ (τ₁ : Measure (ProbabilityMeasure Ω)))
    (hK_mean : ∀ᵐ μ' ∂(τ₁ : Measure (ProbabilityMeasure Ω)),
      TauCeti.Probability.samplingKernel Ω ∘ₘ K μ' = ↑μ')
    (hpriv : marginalizeBeliefDist θ τ₂ = marginalizeBeliefDist θ τ₁) :
    ∀ᵐ p : ProbabilityMeasure Ω × ProbabilityMeasure Ω
      ∂((τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ K),
      marginalize θ p.2 = marginalize θ p.1 := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  let _ : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
  set P_dil : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω) :=
    (τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ K with hP_def
  have hP_prob : IsProbabilityMeasure P_dil := by
    rw [hP_def]
    infer_instance
  clear_value P_dil
  have h_coord : ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Θ,
      ∀ᵐ p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ∂P_dil,
        TauCeti.MeasureTheory.probabilityMeasureCode (marginalize θ p.2) s =
          TauCeti.MeasureTheory.probabilityMeasureCode (marginalize θ p.1) s := by
    intro s
    have hs : MeasurableSet s.1 :=
      TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    let g : ProbabilityMeasure Ω → ℝ := fun μ ↦
      ((marginalize θ μ : ProbabilityMeasure Θ) : Measure Θ).real s.1
    have hg_eq : ∀ μ : ProbabilityMeasure Ω, g μ = (μ : Measure Ω).real (θ ⁻¹' s.1) := by
      intro μ
      simp only [g, Measure.real, toMeasure_marginalize, Measure.map_apply hθ hs]
    have hg_meas : Measurable g :=
      ENNReal.measurable_toReal.comp
        (((Measure.measurable_coe hs).comp measurable_subtype_coe).comp
          (measurable_marginalize hθ))
    have hg_nonneg : ∀ μ : ProbabilityMeasure Ω, 0 ≤ g μ := fun _ ↦ ENNReal.toReal_nonneg
    have hg_le_one : ∀ μ : ProbabilityMeasure Ω, g μ ≤ 1 := fun μ ↦ by
      rw [hg_eq]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
    have hg_sq_bound : ∀ μ : ProbabilityMeasure Ω, ‖(g μ) ^ 2‖ ≤ 1 := by
      intro μ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hg_nonneg μ, hg_le_one μ]
    have h_inner_mean : ∀ᵐ μ₁ ∂(τ₁ : Measure (ProbabilityMeasure Ω)),
        ∫ μ₂, g μ₂ ∂(K μ₁) = g μ₁ := by
      filter_upwards [hK_mean] with μ₁ hμ₁
      have h_nn : 0 ≤ ∫ μ₂, g μ₂ ∂(K μ₁) := integral_nonneg hg_nonneg
      have h_ofReal := ofReal_integral_eq_lintegral_ofReal (μ := K μ₁)
        (Integrable.of_bound hg_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun μ₂ ↦ by
            rw [Real.norm_of_nonneg (hg_nonneg μ₂)]; exact hg_le_one μ₂))
        (Filter.Eventually.of_forall hg_nonneg)
      have h_enn : ENNReal.ofReal (∫ μ₂, g μ₂ ∂(K μ₁)) = ENNReal.ofReal (g μ₁) := by
        rw [h_ofReal]
        have h_congr : (fun μ₂ ↦ ENNReal.ofReal (g μ₂)) =
            fun μ₂ : ProbabilityMeasure Ω ↦ (μ₂ : Measure Ω) (θ ⁻¹' s.1) := by
          ext μ₂
          rw [hg_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [h_congr]
        have h_bind : ∫⁻ μ₂, (μ₂ : Measure Ω) (θ ⁻¹' s.1) ∂(K μ₁) =
            (TauCeti.Probability.samplingKernel Ω ∘ₘ K μ₁) (θ ⁻¹' s.1) := by
          rw [Measure.bind_apply (hθ hs) (TauCeti.Probability.samplingKernel Ω).aemeasurable]
          refine lintegral_congr fun μ₂ ↦ ?_
          rw [TauCeti.Probability.samplingKernel_apply]
        rw [h_bind, hμ₁, hg_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_eq_ofReal_iff h_nn (hg_nonneg μ₁)).mp h_enn
    have h_second_sq : ∫ μ₂, (g μ₂) ^ 2 ∂(τ₂ : Measure (ProbabilityMeasure Ω)) =
        ∫ μ₁, (g μ₁) ^ 2 ∂(τ₁ : Measure (ProbabilityMeasure Ω)) := by
      let h_ν : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ).real s.1) ^ 2
      have hh_meas : Measurable h_ν :=
        (ENNReal.measurable_toReal.comp
          ((Measure.measurable_coe hs).comp measurable_subtype_coe)).pow_const 2
      have h_m1 : ∫ μ₁, (g μ₁) ^ 2 ∂(τ₁ : Measure (ProbabilityMeasure Ω)) =
          ∫ ν, h_ν ν ∂(marginalizeBeliefDist θ τ₁ : Measure (ProbabilityMeasure Θ)) := by
        rw [toMeasure_marginalizeBeliefDist, integral_map (measurable_marginalize hθ).aemeasurable
          hh_meas.aestronglyMeasurable]
      have h_m2 : ∫ μ₂, (g μ₂) ^ 2 ∂(τ₂ : Measure (ProbabilityMeasure Ω)) =
          ∫ ν, h_ν ν ∂(marginalizeBeliefDist θ τ₂ : Measure (ProbabilityMeasure Θ)) := by
        rw [toMeasure_marginalizeBeliefDist, integral_map (measurable_marginalize hθ).aemeasurable
          hh_meas.aestronglyMeasurable]
      rw [h_m2, h_m1, hpriv]
    have h_int_p1 : ∫ p, (g p.1) ^ 2 ∂P_dil =
        ∫ μ₁, (g μ₁) ^ 2 ∂(τ₁ : Measure (ProbabilityMeasure Ω)) := by
      rw [← integral_map measurable_fst.aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable]
      have hfst : P_dil.fst = (τ₁ : Measure (ProbabilityMeasure Ω)) := by
        rw [hP_def]
        exact Measure.fst_compProd (μ := (τ₁ : Measure (ProbabilityMeasure Ω))) (κ := K)
      change ∫ μ₁, (g μ₁) ^ 2 ∂P_dil.fst = _
      rw [hfst]
    have h_int_p2 : ∫ p, (g p.2) ^ 2 ∂P_dil =
        ∫ μ₁, (g μ₁) ^ 2 ∂(τ₁ : Measure (ProbabilityMeasure Ω)) := by
      rw [← integral_map measurable_snd.aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable]
      have hsnd : P_dil.snd = (τ₂ : Measure (ProbabilityMeasure Ω)) := by
        rw [hP_def, Measure.snd_compProd, ← hτ₂]
      change ∫ μ₂, (g μ₂) ^ 2 ∂P_dil.snd = _
      rw [hsnd, h_second_sq]
    have h_int_cross : ∫ p, g p.1 * g p.2 ∂P_dil =
        ∫ μ₁, (g μ₁) ^ 2 ∂(τ₁ : Measure (ProbabilityMeasure Ω)) := by
      have hint_prod : Integrable (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
          g p.1 * g p.2) P_dil :=
        Integrable.of_bound
          ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg p.1) (hg_nonneg p.2))]
            nlinarith [hg_nonneg p.1, hg_nonneg p.2, hg_le_one p.1, hg_le_one p.2])
      rw [hP_def] at hint_prod ⊢
      rw [Measure.integral_compProd hint_prod]
      refine integral_congr_ae ?_
      filter_upwards [h_inner_mean] with μ₁ hμ₁
      rw [integral_const_mul, hμ₁, sq]
    have hint1 : Integrable (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦ (g p.2) ^ 2)
        P_dil :=
      Integrable.of_bound
        ((hg_meas.comp measurable_snd).pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ hg_sq_bound p.2)
    have hint2 : Integrable (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
        2 * (g p.1 * g p.2)) P_dil :=
      (Integrable.of_bound
        ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp
          rw [abs_of_nonneg (mul_nonneg (hg_nonneg p.1) (hg_nonneg p.2))]
          nlinarith [hg_nonneg p.1, hg_nonneg p.2, hg_le_one p.1, hg_le_one p.2])).const_mul 2
    have hint3 : Integrable (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦ (g p.1) ^ 2)
        P_dil :=
      Integrable.of_bound
        ((hg_meas.comp measurable_fst).pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ hg_sq_bound p.1)
    have hint_diff : Integrable (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦
        (g p.2 - g p.1) ^ 2) P_dil :=
      Integrable.of_bound
        (((hg_meas.comp measurable_snd).sub
          (hg_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p ↦ by
          dsimp
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hg_nonneg p.1, hg_nonneg p.2, hg_le_one p.1, hg_le_one p.2])
    have h_sq_zero : ∫ p, (g p.2 - g p.1) ^ 2 ∂P_dil = 0 := by
      have hexp : ∀ p : ProbabilityMeasure Ω × ProbabilityMeasure Ω,
          (g p.2 - g p.1) ^ 2 = (g p.2) ^ 2 - 2 * (g p.1 * g p.2) + (g p.1) ^ 2 := fun p ↦ by
        ring
      simp_rw [hexp]
      have h_add := integral_add (hint1.sub hint2) hint3
      have h_sub := integral_sub hint1 hint2
      have h_cm := integral_const_mul (μ := P_dil) (2 : ℝ)
        (fun p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ↦ g p.1 * g p.2)
      dsimp only [Pi.add_apply, Pi.sub_apply] at h_add h_sub
      rw [h_add, h_sub, h_cm, h_int_p2, h_int_cross, h_int_p1]
      ring
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff).mp h_sq_zero
    filter_upwards [hae_sq] with p hp
    have hdiff : g p.2 = g p.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    have h_real : ((marginalize θ p.2 : ProbabilityMeasure Θ) : Measure Θ).real s.1 =
        ((marginalize θ p.1 : ProbabilityMeasure Θ) : Measure Θ).real s.1 := hdiff
    simp only [TauCeti.MeasureTheory.probabilityMeasureCode_apply, Measure.real] at h_real ⊢
    rw [← ENNReal.ofReal_toReal (measure_ne_top (marginalize θ p.2 : Measure Θ) s.1),
      ← ENNReal.ofReal_toReal (measure_ne_top (marginalize θ p.1 : Measure Θ) s.1)]
    exact congrArg ENNReal.ofReal h_real
  have h_all := ae_all_iff.mpr h_coord
  filter_upwards [h_all] with p hp
  exact TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext hp)

/-- If `π₂` Blackwell-dominates `π₁` and induces the same privacy belief distribution
(`⟨π₂⟩^θ = ⟨π₁⟩^θ`), then there exist a Blackwell-equivalent copy `π₁'` of `π₁` (with the same
Markov kernel) and a conditionally privacy-preserving second-stage signal `q` given `π₁'` such
that `π₁'.join q` has belief distribution `⟨π₂⟩`. -/
theorem exists_condPrivacyPreserving_join_beliefDist_eq {Ω Θ S₁ S₂ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [MeasurableSpace S₁] [StandardBorelSpace S₁] [Nonempty S₁]
    [MeasurableSpace S₂]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂)
    (hdom : SignalBlackwellDom μ₀ π₂ π₁)
    (hpriv : π₂.privacyBeliefDist θ μ₀ = π₁.privacyBeliefDist θ μ₀) :
    ∃ (π₁' : Signal Ω S₁) (q : Signal Ω (ProbabilityMeasure Ω)),
      π₁'.beliefDist μ₀ = π₁.beliefDist μ₀ ∧
      π₁'.IsCondPrivacyPreserving μ₀ θ q ∧
      (π₁'.join q).beliefDist μ₀ = π₂.beliefDist μ₀ := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  set τ₁ := π₁.beliefDist μ₀
  set τ₂ := π₂.beliefDist μ₀
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hτ₂⟩
  have : IsMarkovKernel K := hK_markov
  have : IsSFiniteKernel K := inferInstance
  obtain ⟨f₁, hf₁_meas, hπ₁'_kern⟩ := exists_signal_kernel_eq_fst π₁.kernel
  let π₁' : Signal Ω S₁ :=
    ⟨fun p ↦ f₁ (p.1, splitUnitIntervalFst p.2),
      hf₁_meas.comp (measurable_fst.prodMk
        (measurable_splitUnitIntervalFst.comp measurable_snd))⟩
  have hk_eq : π₁'.kernel = π₁.kernel := hπ₁'_kern
  have hπ₁'_bel : π₁'.beliefDist μ₀ = τ₁ := by
    have hpost_eq : π₁'.posteriorBelief μ₀ = π₁.posteriorBelief μ₀ := by
      funext s
      apply ProbabilityMeasure.toMeasure_injective
      rw [Signal.toMeasure_posteriorBelief, Signal.toMeasure_posteriorBelief]
      simp only [Signal.posteriorKernel_def, hk_eq]
    apply ProbabilityMeasure.toMeasure_injective
    rw [Signal.toMeasure_beliefDist, Signal.toMeasure_beliefDist, hpost_eq,
      Signal.toMeasure_dist, Signal.toMeasure_dist, hk_eq]
  let P_dil : Measure (ProbabilityMeasure Ω × ProbabilityMeasure Ω) :=
    (τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ K
  let κ_snd : Kernel (ProbabilityMeasure Ω × ProbabilityMeasure Ω) Ω :=
    (TauCeti.Probability.samplingKernel Ω).comap Prod.snd measurable_snd
  let M_raw : Measure ((ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω) :=
    P_dil ⊗ₘ κ_snd
  let swapM : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω →
      (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω :=
    fun t ↦ ((t.1.1, t.2), t.1.2)
  have hswapM_meas : Measurable swapM :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  let M : Measure ((ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω) := M_raw.map swapM
  have hM_fst : M.fst = (τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ
      TauCeti.Probability.samplingKernel Ω := by
    ext R hR
    have hm1 : MeasurableSet
        {t : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω | (t.1.1, t.2) ∈ R} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hR
    rw [Measure.fst_apply hR]
    dsimp only [M]
    rw [Measure.map_apply hswapM_meas (measurable_fst hR), Measure.compProd_apply hR]
    have hpre : swapM ⁻¹' (Prod.fst ⁻¹' R) =
        {t : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω | (t.1.1, t.2) ∈ R} := rfl
    rw [hpre]
    dsimp only [M_raw]
    rw [Measure.compProd_apply hm1]
    dsimp only [P_dil]
    rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hm1)]
    refine lintegral_congr_ae ?_
    filter_upwards [hK_mean] with μ₁ hμ₁
    have hsec : MeasurableSet (Prod.mk μ₁ ⁻¹' R) := measurable_prodMk_left hR
    have hbind := (K μ₁).bind_apply hsec (TauCeti.Probability.samplingKernel Ω).aemeasurable
    rw [hμ₁] at hbind
    rw [TauCeti.Probability.samplingKernel_apply, hbind]
    refine lintegral_congr fun μ₂ ↦ ?_
    rw [Kernel.comap_apply]
    rfl
  have hM_snd : M.snd = (τ₂ : Measure (ProbabilityMeasure Ω)) := by
    ext F hF
    rw [Measure.snd_apply hF]
    dsimp only [M]
    rw [Measure.map_apply hswapM_meas (measurable_snd hF)]
    have hpre : swapM ⁻¹' (Prod.snd ⁻¹' F) = (Set.univ ×ˢ F) ×ˢ Set.univ := by
      ext t; simp [swapM]
    rw [hpre]
    dsimp only [M_raw]
    rw [Measure.compProd_apply ((MeasurableSet.univ.prod hF).prod MeasurableSet.univ)]
    have hconst : ∀ pair : ProbabilityMeasure Ω × ProbabilityMeasure Ω,
        κ_snd pair (Prod.mk pair ⁻¹' ((Set.univ ×ˢ F) ×ˢ Set.univ)) =
          (Set.univ ×ˢ F).indicator (fun _ ↦ (1 : ℝ≥0∞)) pair := by
      intro pair
      dsimp only [κ_snd]
      rw [Kernel.comap_apply]
      by_cases hq : pair ∈ Set.univ ×ˢ F
      · rw [Set.indicator_of_mem hq]
        have huniv : Prod.mk pair ⁻¹' ((Set.univ ×ˢ F) ×ˢ (Set.univ : Set Ω)) = Set.univ := by
          ext ω; simp [hq]
        rw [huniv, measure_univ]
      · rw [Set.indicator_of_notMem hq]
        have hemp : Prod.mk pair ⁻¹' ((Set.univ ×ˢ F) ×ˢ (Set.univ : Set Ω)) = ∅ := by
          ext ω; simp [hq]
        rw [hemp, measure_empty]
    simp_rw [hconst]
    rw [lintegral_indicator (MeasurableSet.univ.prod hF), setLIntegral_const, one_mul]
    dsimp only [P_dil]
    rw [Measure.compProd_apply (MeasurableSet.univ.prod hF), hτ₂,
      Measure.bind_apply hF K.aemeasurable]
    refine lintegral_congr fun μ₁ ↦ ?_
    have hsec : Prod.mk μ₁ ⁻¹' (Set.univ ×ˢ F) = F := by ext μ₂; simp
    rw [hsec]
  obtain ⟨g₂, hg₂_meas, hg₂_map⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval M.condKernel
  let q : Signal Ω (ProbabilityMeasure Ω) :=
    ⟨fun p ↦ g₂ (π₁'.posteriorBelief μ₀ (π₁'.toFun p), p.1) (splitUnitIntervalSnd p.2),
      hg₂_meas.comp (((((π₁'.measurable_posteriorBelief μ₀).comp π₁'.measurable_toFun).prodMk
        measurable_fst)).prodMk (measurable_splitUnitIntervalSnd.comp measurable_snd))⟩
  have h_joint_law :
      (((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun p : Ω × I ↦ ((π₁'.posteriorBelief μ₀ (π₁'.toFun p), p.1), q.toFun p))) = M := by
    rw [← M.disintegrate M.condKernel, hM_fst]
    let base : Ω × I → ProbabilityMeasure Ω × Ω :=
      fun p ↦ (π₁'.posteriorBelief μ₀ (π₁'.toFun p), p.1)
    have hbase_meas : Measurable base :=
      ((π₁'.measurable_posteriorBelief μ₀).comp π₁'.measurable_toFun).prodMk measurable_fst
    have hbase_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map base =
        (τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ TauCeti.Probability.samplingKernel Ω := by
      have h1 : base = (fun r : S₁ × Ω ↦ (π₁'.posteriorBelief μ₀ r.1, r.2)) ∘
          Prod.swap ∘ (fun p : Ω × I ↦ (p.1, π₁'.toFun p)) := rfl
      have hm_post_pair : Measurable (fun r : S₁ × Ω ↦ (π₁'.posteriorBelief μ₀ r.1, r.2)) :=
        ((π₁'.measurable_posteriorBelief μ₀).comp measurable_fst).prodMk measurable_snd
      rw [h1, ← Measure.map_map hm_post_pair
        (measurable_swap.comp (measurable_fst.prodMk π₁'.measurable_toFun)),
        ← Measure.map_map measurable_swap (measurable_fst.prodMk π₁'.measurable_toFun),
        ← Signal.compProd_kernel_eq_map, ← compProd_posterior_eq_map_swap]
      ext R hR
      rw [Measure.map_apply hm_post_pair hR, Measure.compProd_apply hR,
        Measure.compProd_apply (hm_post_pair hR),
        ← hπ₁'_bel, Signal.toMeasure_beliefDist,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hR)
          (π₁'.measurable_posteriorBelief μ₀)]
      refine lintegral_congr fun s₁ ↦ ?_
      rw [TauCeti.Probability.samplingKernel_apply,
        Signal.toMeasure_posteriorBelief]
      rfl
    let splitAll : Ω × I → (Ω × I) × I :=
      fun p ↦ ((p.1, splitUnitIntervalFst p.2), splitUnitIntervalSnd p.2)
    have hsplitAll_meas : Measurable splitAll :=
      (measurable_fst.prodMk (measurable_splitUnitIntervalFst.comp measurable_snd)).prodMk
        (measurable_splitUnitIntervalSnd.comp measurable_snd)
    have hsplitAll_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map splitAll =
        ((μ₀ : Measure Ω).prod unitUniformMeasure).prod unitUniformMeasure := by
      have h_assoc : splitAll =
          (fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) ∘
            Prod.map id splitUnitIntervalPair := rfl
      rw [h_assoc, ← Measure.map_map (by fun_prop)
        (measurable_id.prodMap measurable_splitUnitIntervalPair),
        map_id_prodMap _ _ measurable_splitUnitIntervalPair,
        map_splitUnitIntervalPair]
      symm
      refine Measure.prod_eq fun {R B} hR hB ↦ ?_
      symm
      have hm_assoc : Measurable (fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) :=
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      rw [Measure.map_apply hm_assoc (hR.prod hB),
        Measure.prod_apply (hm_assoc (hR.prod hB)),
        Measure.prod_apply hR,
        ← lintegral_mul_const _ (measurable_measure_prodMk_left hR)]
      refine lintegral_congr fun ω ↦ ?_
      have hpre : Prod.mk ω ⁻¹' ((fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) ⁻¹' (R ×ˢ B)) =
          (Prod.mk ω ⁻¹' R) ×ˢ B := by
        ext p; simp
      rw [hpre, Measure.prod_prod]
    let f_base_raw : Ω × I → ProbabilityMeasure Ω × Ω :=
      fun u ↦ (π₁'.posteriorBelief μ₀ (f₁ u), u.1)
    have hf_base_raw : Measurable f_base_raw :=
      ((π₁'.measurable_posteriorBelief μ₀).comp hf₁_meas).prodMk measurable_fst
    have hf_base_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map f_base_raw =
        (τ₁ : Measure (ProbabilityMeasure Ω)) ⊗ₘ TauCeti.Probability.samplingKernel Ω := by
      have hcomp : base = f_base_raw ∘ (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) := rfl
      have hfst_m : Measurable (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) :=
        measurable_fst.prodMk (measurable_splitUnitIntervalFst.comp measurable_snd)
      have hfst_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map
          (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) =
          (μ₀ : Measure Ω).prod unitUniformMeasure := by
        have hm : (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) =
            Prod.map id splitUnitIntervalFst := rfl
        rw [hm, map_id_prodMap _ _ measurable_splitUnitIntervalFst, map_splitUnitIntervalFst]
      rw [← hbase_law, hcomp, ← Measure.map_map hf_base_raw hfst_m, hfst_law]
    have h_step : (fun p : Ω × I ↦ ((π₁'.posteriorBelief μ₀ (π₁'.toFun p), p.1), q.toFun p)) =
        (fun z : (ProbabilityMeasure Ω × Ω) × I ↦ (z.1, g₂ z.1 z.2)) ∘
          (Prod.map f_base_raw id) ∘ splitAll := rfl
    have h_prod_id :
        (((μ₀ : Measure Ω).prod unitUniformMeasure).prod unitUniformMeasure).map
          (Prod.map f_base_raw id) =
        (((μ₀ : Measure Ω).prod unitUniformMeasure).map f_base_raw).prod unitUniformMeasure := by
      have : IsProbabilityMeasure (((μ₀ : Measure Ω).prod unitUniformMeasure).map f_base_raw) := by
        constructor
        rw [Measure.map_apply hf_base_raw MeasurableSet.univ]
        simp
      symm
      refine Measure.prod_eq fun {A B} hA hB ↦ ?_
      symm
      rw [Measure.map_apply (hf_base_raw.prodMap measurable_id) (hA.prod hB),
        Measure.map_apply hf_base_raw hA]
      have hpre : (Prod.map f_base_raw id) ⁻¹' (A ×ˢ B) = (f_base_raw ⁻¹' A) ×ˢ B := by
        ext p; simp
      rw [hpre, Measure.prod_prod]
    have hm_step : Measurable (fun z : (ProbabilityMeasure Ω × Ω) × I ↦ (z.1, g₂ z.1 z.2)) :=
      measurable_fst.prodMk (hg₂_meas.comp (measurable_fst.prodMk measurable_snd))
    rw [h_step, ← Measure.map_map hm_step
        ((hf_base_raw.prodMap measurable_id).comp hsplitAll_meas),
      ← Measure.map_map (hf_base_raw.prodMap measurable_id) hsplitAll_meas,
      hsplitAll_law, h_prod_id, hf_base_law]
    ext E hE
    rw [Measure.map_apply hm_step hE, Measure.compProd_apply hE,
      Measure.prod_apply (hm_step hE)]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹'
        ((fun z : (ProbabilityMeasure Ω × Ω) × I ↦ (z.1, g₂ z.1 z.2)) ⁻¹' E) =
        g₂ x ⁻¹' (Prod.mk x ⁻¹' E) := rfl
    rw [hpre]
    have h_meas_gx : Measurable (g₂ x) := hg₂_meas.comp measurable_prodMk_left
    change (ℙ : Measure I) (g₂ x ⁻¹' (Prod.mk x ⁻¹' E)) = (M.condKernel x) (Prod.mk x ⁻¹' E)
    rw [← Measure.map_apply h_meas_gx (measurable_prodMk_left hE), hg₂_map x]
  have h_q_dist : (q.dist μ₀ : Measure (ProbabilityMeasure Ω)) =
      (τ₂ : Measure (ProbabilityMeasure Ω)) := by
    have hq_map : (q.dist μ₀ : Measure (ProbabilityMeasure Ω)) = M.snd := by
      have hm_joint : Measurable (fun p : Ω × I ↦
          ((π₁'.posteriorBelief μ₀ (π₁'.toFun p), p.1), q.toFun p)) :=
        (((π₁'.measurable_posteriorBelief μ₀).comp π₁'.measurable_toFun).prodMk
          measurable_fst).prodMk q.measurable_toFun
      have h_rhs_snd : M.snd = ((μ₀ : Measure Ω).prod unitUniformMeasure).map
          (fun p : Ω × I ↦ q.toFun p) := by
        rw [← h_joint_law]
        ext F hF
        rw [Measure.snd_apply hF, Measure.map_apply q.measurable_toFun hF,
          Measure.map_apply hm_joint (measurable_snd hF)]
        rfl
      rw [h_rhs_snd, Signal.toMeasure_dist, ← Measure.snd_compProd, Signal.compProd_kernel_eq_map]
      ext F hF
      rw [Measure.snd_apply hF, Measure.map_apply q.measurable_toFun hF,
        Measure.map_apply (measurable_fst.prodMk q.measurable_toFun) (measurable_snd hF)]
      rfl
    exact hq_map.trans hM_snd
  have hM_fiber_rect : ∀ {F : Set (ProbabilityMeasure Ω)} {A : Set Ω},
      MeasurableSet F → MeasurableSet A →
      (fun μ₁ : ProbabilityMeasure Ω ↦ ∫⁻ ω in A, M.condKernel (μ₁, ω) F ∂(μ₁ : Measure Ω)) =ᵐ[
        (τ₁ : Measure (ProbabilityMeasure Ω))]
      fun μ₁ : ProbabilityMeasure Ω ↦ ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K μ₁) := by
    intro F A hF hA
    let lhsF : ProbabilityMeasure Ω → ℝ≥0∞ :=
      fun μ₁ ↦ ∫⁻ ω in A, M.condKernel (μ₁, ω) F ∂(μ₁ : Measure Ω)
    let rhsF : ProbabilityMeasure Ω → ℝ≥0∞ :=
      fun μ₁ ↦ ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K μ₁)
    have hlhsF_meas : Measurable lhsF := by
      have h_eq : lhsF = fun μ₁ ↦
          ∫⁻ ω, A.indicator (fun ω' ↦ M.condKernel (μ₁, ω') F) ω
            ∂(TauCeti.Probability.samplingKernel Ω μ₁) := by
        ext μ₁
        rw [TauCeti.Probability.samplingKernel_apply, lintegral_indicator hA]
      have hm_ind : Measurable (fun p : ProbabilityMeasure Ω × Ω ↦
          A.indicator (fun ω' ↦ M.condKernel (p.1, ω') F) p.2) := by
        have heq : (fun p : ProbabilityMeasure Ω × Ω ↦
            A.indicator (fun ω' ↦ M.condKernel (p.1, ω') F) p.2) =
            (Set.univ ×ˢ A).indicator (fun p ↦ M.condKernel p F) := by
          ext p; by_cases hp : p.2 ∈ A <;> simp [hp]
        rw [heq]
        exact (M.condKernel.measurable_coe hF).indicator (MeasurableSet.univ.prod hA)
      rw [h_eq]
      exact hm_ind.lintegral_kernel_prod_right'
    have hrhsF_meas : Measurable rhsF := by
      have h_eq : rhsF = fun μ₁ ↦
          ∫⁻ μ₂, F.indicator (fun μ₂' ↦ (μ₂' : Measure Ω) A) μ₂ ∂(K μ₁) := by
        ext μ₁
        rw [lintegral_indicator hF]
      rw [h_eq]
      exact @Measurable.lintegral_kernel_prod_right' _ _ _ _ K (by assumption) _
        (((Measure.measurable_coe hA).comp measurable_subtype_coe).indicator hF |>.comp
          measurable_snd)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hlhsF_meas hrhsF_meas fun E hE _ ↦ ?_
    have hEFA : MeasurableSet ((E ×ˢ A) ×ˢ F) := (hE.prod hA).prod hF
    have h1 : ∫⁻ μ₁ in E, lhsF μ₁ ∂(τ₁ : Measure (ProbabilityMeasure Ω)) = M ((E ×ˢ A) ×ˢ F) := by
      rw [← M.disintegrate M.condKernel, hM_fst, Measure.compProd_apply hEFA,
        Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hEFA),
        ← lintegral_indicator hE]
      refine lintegral_congr fun μ₁ ↦ ?_
      by_cases hμ₁ : μ₁ ∈ E
      · rw [Set.indicator_of_mem hμ₁]
        dsimp only [lhsF]
        rw [← lintegral_indicator hA, TauCeti.Probability.samplingKernel_apply]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          have hpre : Prod.mk (μ₁, ω) ⁻¹' ((E ×ˢ A) ×ˢ F) = F := by
            ext μ₂; simp [hμ₁, hω]
          rw [hpre]
        · rw [Set.indicator_of_notMem hω]
          have hpre : Prod.mk (μ₁, ω) ⁻¹' ((E ×ˢ A) ×ˢ F) = ∅ := by
            ext μ₂; simp [hω]
          rw [hpre, measure_empty]
      · rw [Set.indicator_of_notMem hμ₁]
        have hpre : ∀ ω : Ω, Prod.mk (μ₁, ω) ⁻¹' ((E ×ˢ A) ×ˢ F) = ∅ := by
          intro ω; ext μ₂; simp [hμ₁]
        simp_rw [hpre, measure_empty, lintegral_zero]
    have h2 : ∫⁻ μ₁ in E, rhsF μ₁ ∂(τ₁ : Measure (ProbabilityMeasure Ω)) = M ((E ×ˢ A) ×ˢ F) := by
      dsimp only [M]
      rw [Measure.map_apply hswapM_meas hEFA]
      have hpre : swapM ⁻¹' ((E ×ˢ A) ×ˢ F) = (E ×ˢ F) ×ˢ A := by
        ext t; simp only [Set.mem_preimage, Set.mem_prod, swapM]; tauto
      rw [hpre]
      dsimp only [M_raw]
      rw [Measure.compProd_apply ((hE.prod hF).prod hA)]
      dsimp only [P_dil]
      rw [@Measure.lintegral_compProd _ _ _ _ (τ₁ : Measure (ProbabilityMeasure Ω)) K
        inferInstance (by assumption) _
        (Kernel.measurable_kernel_prodMk_left (κ := κ_snd) ((hE.prod hF).prod hA)),
        ← lintegral_indicator hE]
      refine lintegral_congr fun μ₁ ↦ ?_
      by_cases hμ₁ : μ₁ ∈ E
      · rw [Set.indicator_of_mem hμ₁]
        dsimp only [rhsF]
        rw [← lintegral_indicator hF]
        refine lintegral_congr fun μ₂ ↦ ?_
        dsimp only [κ_snd]
        rw [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
        by_cases hμ₂ : μ₂ ∈ F
        · rw [Set.indicator_of_mem hμ₂]
          have hsec : Prod.mk (μ₁, μ₂) ⁻¹' ((E ×ˢ F) ×ˢ A) = A := by
            ext ω; simp [hμ₁, hμ₂]
          rw [hsec]
        · rw [Set.indicator_of_notMem hμ₂]
          have hsec : Prod.mk (μ₁, μ₂) ⁻¹' ((E ×ˢ F) ×ˢ A) = ∅ := by
            ext ω; simp [hμ₂]
          rw [hsec, measure_empty]
      · rw [Set.indicator_of_notMem hμ₁]
        have hsec : ∀ μ₂ : ProbabilityMeasure Ω, Prod.mk (μ₁, μ₂) ⁻¹' ((E ×ˢ F) ×ˢ A) = ∅ := by
          intro μ₂; ext ω; simp [hμ₁]
        simp_rw [hsec, measure_empty, lintegral_zero]
    rw [h1, h2]
  have hM_fiber_eval : ∀ {F : Set (ProbabilityMeasure Ω)} {A : Set Ω},
      MeasurableSet F → MeasurableSet A →
      (fun μ₁ : ProbabilityMeasure Ω ↦
        ∫⁻ ω : Ω, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (μ₁, ω)) ∂(μ₁ : Measure Ω)) =ᵐ[
        (τ₁ : Measure (ProbabilityMeasure Ω))]
      fun μ₁ : ProbabilityMeasure Ω ↦ ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K μ₁) := by
    intro F A hF hA
    let lhsE : ProbabilityMeasure Ω → ℝ≥0∞ := fun μ₁ ↦
      ∫⁻ ω : Ω, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (μ₁, ω)) ∂(μ₁ : Measure Ω)
    let rhsE : ProbabilityMeasure Ω → ℝ≥0∞ := fun μ₁ ↦
      ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K μ₁)
    have h_f_meas : Measurable (fun μ₂ : ProbabilityMeasure Ω ↦ (μ₂ : Measure Ω) A) :=
      (Measure.measurable_coe hA).comp measurable_subtype_coe
    have hlhsE_meas : Measurable lhsE := by
      have h_eq : lhsE = fun μ₁ ↦
          ∫⁻ ω, (∫⁻ μ₂, F.indicator (fun μ₂' ↦ (μ₂' : Measure Ω) A) μ₂
            ∂(M.condKernel (μ₁, ω))) ∂(TauCeti.Probability.samplingKernel Ω μ₁) := by
        ext μ₁
        rw [TauCeti.Probability.samplingKernel_apply]
        refine lintegral_congr fun ω ↦ ?_
        rw [lintegral_indicator hF]
      rw [h_eq]
      exact ((h_f_meas.indicator hF).comp
        measurable_snd).lintegral_kernel_prod_right'.lintegral_kernel_prod_right'
    have hrhsE_meas : Measurable rhsE := by
      have h_eq : rhsE = fun μ₁ ↦
          ∫⁻ μ₂, F.indicator (fun μ₂' ↦ (μ₂' : Measure Ω) A) μ₂ ∂(K μ₁) := by
        ext μ₁
        rw [lintegral_indicator hF]
      rw [h_eq]
      exact @Measurable.lintegral_kernel_prod_right' _ _ _ _ K (by assumption) _
        ((h_f_meas.indicator hF).comp measurable_snd)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hlhsE_meas hrhsE_meas fun E hE _ ↦ ?_
    have hm_ind_A : Measurable (((E ×ˢ Set.univ) ×ˢ F).indicator
        (fun t' : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦
          (t'.2 : Measure Ω) A)) :=
      ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_snd)).indicator
        ((hE.prod MeasurableSet.univ).prod hF)
    have hm_ind_B : Measurable (((E ×ˢ F) ×ˢ Set.univ).indicator
        (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦
          (s.1.2 : Measure Ω) A)) :=
      ((Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).indicator
        ((hE.prod hF).prod MeasurableSet.univ)
    have h1 : ∫⁻ μ₁ in E, lhsE μ₁ ∂(τ₁ : Measure (ProbabilityMeasure Ω)) =
        ∫⁻ t in (E ×ˢ Set.univ) ×ˢ F, (t.2 : Measure Ω) A ∂M := by
      rw [← M.disintegrate M.condKernel, hM_fst,
        ← lintegral_indicator ((hE.prod MeasurableSet.univ).prod hF),
        Measure.lintegral_compProd hm_ind_A,
        Measure.lintegral_compProd hm_ind_A.lintegral_kernel_prod_right',
        ← lintegral_indicator hE]
      refine lintegral_congr fun μ₁ ↦ ?_
      by_cases hμ₁ : μ₁ ∈ E
      · rw [Set.indicator_of_mem hμ₁]
        dsimp only [lhsE]
        rw [TauCeti.Probability.samplingKernel_apply]
        refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_indicator hF]
        refine lintegral_congr fun μ₂ ↦ ?_
        by_cases hμ₂ : μ₂ ∈ F <;> simp [hμ₁, hμ₂]
      · rw [Set.indicator_of_notMem hμ₁, TauCeti.Probability.samplingKernel_apply]
        have hz : ∀ ω : Ω, ∫⁻ μ₂ : ProbabilityMeasure Ω,
            ((E ×ˢ Set.univ) ×ˢ F).indicator
              (fun t' : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦ (t'.2 : Measure Ω) A)
              ((μ₁, ω), μ₂) ∂(M.condKernel (μ₁, ω)) = 0 := by
          intro ω
          have h0 : (fun μ₂ : ProbabilityMeasure Ω ↦
              ((E ×ˢ Set.univ) ×ˢ F).indicator
                (fun t' : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦ (t'.2 : Measure Ω) A)
                ((μ₁, ω), μ₂)) = 0 := by
            ext μ₂; simp [hμ₁]
          rw [h0]; exact lintegral_zero
        simp_rw [hz, lintegral_zero]
    have h2 : ∫⁻ μ₁ in E, rhsE μ₁ ∂(τ₁ : Measure (ProbabilityMeasure Ω)) =
        ∫⁻ t in (E ×ˢ Set.univ) ×ˢ F, (t.2 : Measure Ω) A ∂M := by
      dsimp only [M]
      rw [← lintegral_indicator ((hE.prod MeasurableSet.univ).prod hF),
        lintegral_map hm_ind_A hswapM_meas]
      have h_ind_swap : (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦
          ((E ×ˢ Set.univ) ×ˢ F).indicator
            (fun t' : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦ (t'.2 : Measure Ω) A)
            (swapM s)) =
          ((E ×ˢ F) ×ˢ Set.univ).indicator
            (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦
              (s.1.2 : Measure Ω) A) := by
        ext s
        by_cases hs : s.1.1 ∈ E ∧ s.1.2 ∈ F <;> simp [swapM, hs]
      simp_rw [h_ind_swap]
      dsimp only [M_raw, P_dil]
      rw [Measure.lintegral_compProd hm_ind_B,
        @Measure.lintegral_compProd _ _ _ _ (τ₁ : Measure (ProbabilityMeasure Ω)) K
          inferInstance (by assumption) _
          (Measurable.lintegral_kernel_prod_right' (κ := κ_snd) hm_ind_B),
        ← lintegral_indicator hE]
      refine lintegral_congr fun μ₁ ↦ ?_
      by_cases hμ₁ : μ₁ ∈ E
      · rw [Set.indicator_of_mem hμ₁]
        dsimp only [rhsE]
        rw [← lintegral_indicator hF]
        refine lintegral_congr fun μ₂ ↦ ?_
        by_cases hμ₂ : μ₂ ∈ F
        · rw [Set.indicator_of_mem hμ₂]
          have h_const_ω : (fun ω : Ω ↦ ((E ×ˢ F) ×ˢ Set.univ).indicator
              (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦ (s.1.2 : Measure Ω) A)
              ((μ₁, μ₂), ω)) = fun _ ↦ (μ₂ : Measure Ω) A := by
            ext ω; simp [hμ₁, hμ₂]
          rw [h_const_ω, lintegral_const, measure_univ, mul_one]
        · rw [Set.indicator_of_notMem hμ₂]
          have h_const_0 : (fun ω : Ω ↦ ((E ×ˢ F) ×ˢ Set.univ).indicator
              (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦ (s.1.2 : Measure Ω) A)
              ((μ₁, μ₂), ω)) = 0 := by
            ext ω; simp [hμ₂]
          rw [h_const_0]; exact lintegral_zero.symm
      · rw [Set.indicator_of_notMem hμ₁]
        have hz : ∀ μ₂ : ProbabilityMeasure Ω, ∫⁻ ω : Ω,
            ((E ×ˢ F) ×ˢ Set.univ).indicator
              (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦ (s.1.2 : Measure Ω) A)
              ((μ₁, μ₂), ω)
            ∂(κ_snd (μ₁, μ₂)) =
              0 := by
          intro μ₂
          have h0 : (fun ω : Ω ↦ ((E ×ˢ F) ×ˢ Set.univ).indicator
              (fun s : (ProbabilityMeasure Ω × ProbabilityMeasure Ω) × Ω ↦ (s.1.2 : Measure Ω) A)
              ((μ₁, μ₂), ω)) = 0 := by
            ext ω; simp [hμ₁]
          rw [h0]; exact lintegral_zero
        simp_rw [hz, lintegral_zero]
    rw [h1, h2]
  have h_join_compProd : ((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
      (π₁'.join q).posteriorKernel μ₀ =
      (((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun p : Ω × I ↦ ((π₁'.toFun p, q.toFun p), p.1))) := by
    rw [Signal.posteriorKernel_def, Signal.toMeasure_dist, compProd_posterior_eq_map_swap,
      Signal.compProd_kernel_eq_map,
      Measure.map_map measurable_swap
        (measurable_fst.prodMk (π₁'.join q).measurable_toFun)]
    rfl
  have h_join_eq_snd :
      (((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun p : Ω × I ↦ ((π₁'.toFun p, q.toFun p), p.1))) =
      (((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
        ((TauCeti.Probability.samplingKernel Ω).comap Prod.snd measurable_snd)) := by
    have h_split_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun p : Ω × I ↦ ((p.1, splitUnitIntervalFst p.2), splitUnitIntervalSnd p.2)) =
        ((μ₀ : Measure Ω).prod unitUniformMeasure).prod unitUniformMeasure := by
      have h_assoc : (fun p : Ω × I ↦ ((p.1, splitUnitIntervalFst p.2), splitUnitIntervalSnd p.2)) =
          (fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) ∘
            Prod.map id splitUnitIntervalPair := rfl
      rw [h_assoc, ← Measure.map_map (by fun_prop)
        (measurable_id.prodMap measurable_splitUnitIntervalPair),
        map_id_prodMap _ _ measurable_splitUnitIntervalPair,
        map_splitUnitIntervalPair]
      symm
      refine Measure.prod_eq fun {R B} hR hB ↦ ?_
      symm
      have hm_assoc : Measurable (fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) :=
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      rw [Measure.map_apply hm_assoc (hR.prod hB),
        Measure.prod_apply (hm_assoc (hR.prod hB)),
        Measure.prod_apply hR,
        ← lintegral_mul_const _ (measurable_measure_prodMk_left hR)]
      refine lintegral_congr fun ω ↦ ?_
      have hpre : Prod.mk ω ⁻¹' ((fun t : Ω × (I × I) ↦ ((t.1, t.2.1), t.2.2)) ⁻¹' (R ×ˢ B)) =
          (Prod.mk ω ⁻¹' R) ×ˢ B := by
        ext p; simp
      rw [hpre, Measure.prod_prod]
    have h_u_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun u : Ω × I ↦ (f₁ u, u.1)) =
        (π₁'.dist μ₀ : Measure S₁) ⊗ₘ π₁'.posteriorKernel μ₀ := by
      have h_u_eq : ((μ₀ : Measure Ω).prod unitUniformMeasure).map (fun u : Ω × I ↦ (f₁ u, u.1)) =
          ((μ₀ : Measure Ω).prod unitUniformMeasure).map
            (fun p : Ω × I ↦ (π₁'.toFun p, p.1)) := by
        have hc : (fun p : Ω × I ↦ (π₁'.toFun p, p.1)) =
            (fun u : Ω × I ↦ (f₁ u, u.1)) ∘
              (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) := rfl
        have hfst_law : ((μ₀ : Measure Ω).prod unitUniformMeasure).map
            (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) =
            (μ₀ : Measure Ω).prod unitUniformMeasure := by
          have hm : (fun p : Ω × I ↦ (p.1, splitUnitIntervalFst p.2)) =
              Prod.map id splitUnitIntervalFst := rfl
          rw [hm, map_id_prodMap _ _ measurable_splitUnitIntervalFst, map_splitUnitIntervalFst]
        rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), hfst_law]
      rw [h_u_eq, Signal.posteriorKernel_def, Signal.toMeasure_dist, compProd_posterior_eq_map_swap,
        Signal.compProd_kernel_eq_map,
        Measure.map_map measurable_swap (measurable_fst.prodMk π₁'.measurable_toFun)]
      rfl
    refine measure_ext_triple_prod (by simp) fun {E F A} hE hF hA ↦ ?_
    have hae_s₁ :
        (fun s₁ : S₁ ↦ ∫⁻ ω in A, M.condKernel (π₁'.posteriorBelief μ₀ s₁, ω) F
          ∂(π₁'.posteriorKernel μ₀ s₁)) =ᵐ[(π₁'.dist μ₀ : Measure S₁)]
        fun s₁ : S₁ ↦ ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K (π₁'.posteriorBelief μ₀ s₁)) := by
      have hmap : ∀ᵐ y : ProbabilityMeasure Ω
          ∂((π₁'.dist μ₀ : Measure S₁).map (π₁'.posteriorBelief μ₀)),
          (∫⁻ ω in A, M.condKernel (y, ω) F ∂(y : Measure Ω)) =
          ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K y) := by
        rw [← Signal.toMeasure_beliefDist, hπ₁'_bel]
        exact hM_fiber_rect hF hA
      have hae := ae_of_ae_map (π₁'.measurable_posteriorBelief μ₀).aemeasurable hmap
      filter_upwards [hae] with s₁ hs₁
      simpa only [Signal.toMeasure_posteriorBelief] using hs₁
    have hae_s₁_eval :
        (fun s₁ : S₁ ↦ ∫⁻ ω : Ω, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A
          ∂(M.condKernel (π₁'.posteriorBelief μ₀ s₁, ω)) ∂(π₁'.posteriorKernel μ₀ s₁)) =ᵐ[
          (π₁'.dist μ₀ : Measure S₁)]
        fun s₁ : S₁ ↦ ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K (π₁'.posteriorBelief μ₀ s₁)) := by
      have hmap : ∀ᵐ y : ProbabilityMeasure Ω
          ∂((π₁'.dist μ₀ : Measure S₁).map (π₁'.posteriorBelief μ₀)),
          (∫⁻ ω : Ω, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (y, ω)) ∂(y : Measure Ω)) =
          ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(K y) := by
        rw [← Signal.toMeasure_beliefDist, hπ₁'_bel]
        exact hM_fiber_eval hF hA
      have hae := ae_of_ae_map (π₁'.measurable_posteriorBelief μ₀).aemeasurable hmap
      filter_upwards [hae] with s₁ hs₁
      simpa only [Signal.toMeasure_posteriorBelief] using hs₁
    have h_lhs_val :
        (((μ₀ : Measure Ω).prod unitUniformMeasure).map
          (fun p : Ω × I ↦ ((π₁'.toFun p, q.toFun p), p.1))) ((E ×ˢ F) ×ˢ A) =
        ∫⁻ s₁ in E, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A
          ∂(K (π₁'.posteriorBelief μ₀ s₁)) ∂(π₁'.dist μ₀ : Measure S₁) := by
      have hm_step3 : Measurable (fun z : (Ω × I) × I ↦
          ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) :=
        ((hf₁_meas.comp measurable_fst).prodMk (hg₂_meas.comp
          ((((π₁'.measurable_posteriorBelief μ₀).comp (hf₁_meas.comp measurable_fst)).prodMk
            (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).prodMk
          (measurable_fst.comp measurable_fst)
      have h_step3 : (fun p : Ω × I ↦ ((π₁'.toFun p, q.toFun p), p.1)) =
          (fun z : (Ω × I) × I ↦
            ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) ∘
            (fun p : Ω × I ↦ ((p.1, splitUnitIntervalFst p.2), splitUnitIntervalSnd p.2)) := rfl
      rw [h_step3, ← Measure.map_map hm_step3 (by fun_prop), h_split_law,
        Measure.map_apply hm_step3 ((hE.prod hF).prod hA),
        Measure.prod_apply (hm_step3 ((hE.prod hF).prod hA))]
      have h_in_u : ∀ u : Ω × I,
          unitUniformMeasure (Prod.mk u ⁻¹'
            ((fun z : (Ω × I) × I ↦
              ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) ⁻¹'
              ((E ×ˢ F) ×ˢ A))) =
          E.indicator (fun s₁ ↦
            A.indicator (fun ω ↦ M.condKernel (π₁'.posteriorBelief μ₀ s₁, ω) F) u.1) (f₁ u) := by
        intro u
        by_cases huE : f₁ u ∈ E
        · rw [Set.indicator_of_mem huE]
          by_cases huA : u.1 ∈ A
          · rw [Set.indicator_of_mem huA]
            have hpre : Prod.mk u ⁻¹'
                ((fun z : (Ω × I) × I ↦
                  ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) ⁻¹'
                  ((E ×ˢ F) ×ˢ A)) =
                g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) ⁻¹' F := by
              ext r₂; simp [huE, huA]
            rw [hpre]
            change (ℙ : Measure I) (g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) ⁻¹' F) = _
            rw [← hg₂_map]
            exact (Measure.map_apply (hg₂_meas.comp measurable_prodMk_left) hF).symm
          · rw [Set.indicator_of_notMem huA]
            have hpre : Prod.mk u ⁻¹'
                ((fun z : (Ω × I) × I ↦
                  ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) ⁻¹'
                  ((E ×ˢ F) ×ˢ A)) = ∅ := by
              ext r₂; simp [huE, huA]
            rw [hpre, measure_empty]
        · rw [Set.indicator_of_notMem huE]
          have hpre : Prod.mk u ⁻¹'
              ((fun z : (Ω × I) × I ↦
                ((f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2), z.1.1)) ⁻¹'
                ((E ×ˢ F) ×ˢ A)) = ∅ := by
            ext r₂; simp [huE]
          rw [hpre, measure_empty]
      simp_rw [h_in_u]
      let φ_s₁ : S₁ × Ω → ℝ≥0∞ := fun r ↦
        E.indicator (fun s₁ ↦
          A.indicator (fun ω ↦ M.condKernel (π₁'.posteriorBelief μ₀ s₁, ω) F) r.2) r.1
      have hφ_meas : Measurable φ_s₁ := by
        have h_inner : Measurable (fun r : S₁ × Ω ↦
            A.indicator (fun ω ↦ M.condKernel (π₁'.posteriorBelief μ₀ r.1, ω) F) r.2) :=
          ((Kernel.measurable_coe M.condKernel hF).comp
            (((π₁'.measurable_posteriorBelief μ₀).comp measurable_fst).prodMk
              measurable_snd)).indicator (measurable_snd hA)
        have h_eq : φ_s₁ = (E ×ˢ Set.univ).indicator (fun r : S₁ × Ω ↦
            A.indicator (fun ω ↦ M.condKernel (π₁'.posteriorBelief μ₀ r.1, ω) F) r.2) := by
          ext r
          by_cases hr : r.1 ∈ E <;> simp [φ_s₁, hr]
        rw [h_eq]
        exact h_inner.indicator (hE.prod MeasurableSet.univ)
      have h_lint_u : ∫⁻ u : Ω × I, φ_s₁ (f₁ u, u.1)
          ∂((μ₀ : Measure Ω).prod unitUniformMeasure) =
          ∫⁻ r : S₁ × Ω, φ_s₁ r
            ∂(((μ₀ : Measure Ω).prod unitUniformMeasure).map (fun u : Ω × I ↦ (f₁ u, u.1))) :=
        (lintegral_map hφ_meas (hf₁_meas.prodMk measurable_fst)).symm
      change ∫⁻ u : Ω × I, φ_s₁ (f₁ u, u.1) ∂((μ₀ : Measure Ω).prod unitUniformMeasure) = _
      rw [h_lint_u, h_u_law, Measure.lintegral_compProd hφ_meas, ← lintegral_indicator hE]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_s₁] with s₁ hs₁
      dsimp only [φ_s₁]
      by_cases hs₁E : s₁ ∈ E
      · rw [Set.indicator_of_mem hs₁E]
        simp_rw [Set.indicator_of_mem hs₁E]
        rw [lintegral_indicator hA]
        exact hs₁
      · rw [Set.indicator_of_notMem hs₁E]
        simp_rw [Set.indicator_of_notMem hs₁E]
        rw [lintegral_zero]
    have h_rhs_val :
        (((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
          ((TauCeti.Probability.samplingKernel Ω).comap Prod.snd measurable_snd))
          ((E ×ˢ F) ×ˢ A) =
        ∫⁻ s₁ in E, ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A
          ∂(K (π₁'.posteriorBelief μ₀ s₁)) ∂(π₁'.dist μ₀ : Measure S₁) := by
      rw [Measure.compProd_apply ((hE.prod hF).prod hA)]
      let κ_join : Kernel (S₁ × ProbabilityMeasure Ω) Ω :=
        (TauCeti.Probability.samplingKernel Ω).comap Prod.snd measurable_snd
      have h_ind_z : ∀ z : S₁ × ProbabilityMeasure Ω,
          (κ_join z) (Prod.mk z ⁻¹' ((E ×ˢ F) ×ˢ A)) =
          (E ×ˢ F).indicator (fun z' : S₁ × ProbabilityMeasure Ω ↦ (z'.2 : Measure Ω) A) z := by
        intro z
        by_cases hz : z ∈ E ×ˢ F
        · rw [Set.indicator_of_mem hz]
          dsimp only [κ_join]
          rw [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
          have hpre : Prod.mk z ⁻¹' ((E ×ˢ F) ×ˢ A) = A := by ext ω; simp [hz]
          rw [hpre]
        · rw [Set.indicator_of_notMem hz]
          dsimp only [κ_join]
          rw [Kernel.comap_apply]
          have hpre : Prod.mk z ⁻¹' ((E ×ˢ F) ×ˢ A) = ∅ := by ext ω; simp [hz]
          rw [hpre, measure_empty]
      rw [lintegral_congr h_ind_z]
      rw [lintegral_indicator (hE.prod hF), Signal.toMeasure_dist_eq_map_prod]
      have hm_step2 : Measurable (fun z : (Ω × I) × I ↦
          (f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2)) :=
        (hf₁_meas.comp measurable_fst).prodMk (hg₂_meas.comp
          ((((π₁'.measurable_posteriorBelief μ₀).comp (hf₁_meas.comp measurable_fst)).prodMk
            (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
      have hm_ind2 : Measurable ((E ×ˢ F).indicator
          (fun z' : S₁ × ProbabilityMeasure Ω ↦ (z'.2 : Measure Ω) A)) :=
        ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp measurable_snd)).indicator
          (hE.prod hF)
      have h_step2 : (fun p : Ω × I ↦ (π₁'.toFun p, q.toFun p)) =
          (fun z : (Ω × I) × I ↦
            (f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2)) ∘
            (fun p : Ω × I ↦ ((p.1, splitUnitIntervalFst p.2), splitUnitIntervalSnd p.2)) := rfl
      change ∫⁻ a in E ×ˢ F, (a.2 : Measure Ω) A
        ∂(((μ₀ : Measure Ω).prod unitUniformMeasure).map
          (fun p : Ω × I ↦ (π₁'.toFun p, q.toFun p))) = _
      rw [h_step2, ← Measure.map_map hm_step2 (by fun_prop), h_split_law,
        ← lintegral_indicator (hE.prod hF),
        lintegral_map hm_ind2 hm_step2,
        MeasureTheory.lintegral_prod
          (fun z : (Ω × I) × I ↦ (E ×ˢ F).indicator (fun z' : S₁ × ProbabilityMeasure Ω ↦
            (z'.2 : Measure Ω) A) (f₁ z.1, g₂ (π₁'.posteriorBelief μ₀ (f₁ z.1), z.1.1) z.2))
          (hm_ind2.comp hm_step2).aemeasurable]
      have h_in2 : ∀ u : Ω × I,
          ∫⁻ r₂ : I,
            (E ×ˢ F).indicator (fun z' : S₁ × ProbabilityMeasure Ω ↦ (z'.2 : Measure Ω) A)
              (f₁ u, g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) r₂) ∂unitUniformMeasure =
          E.indicator (fun s₁ ↦
            ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (π₁'.posteriorBelief μ₀ s₁, u.1)))
            (f₁ u) := by
        intro u
        by_cases huE : f₁ u ∈ E
        · rw [Set.indicator_of_mem huE]
          have h_ind_f : (fun r₂ : I ↦
              (E ×ˢ F).indicator (fun z' : S₁ × ProbabilityMeasure Ω ↦ (z'.2 : Measure Ω) A)
                (f₁ u, g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) r₂)) =
              fun r₂ : I ↦ F.indicator (fun μ₂ : ProbabilityMeasure Ω ↦ (μ₂ : Measure Ω) A)
                (g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) r₂) := by
            ext r₂
            by_cases hrF : g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) r₂ ∈ F <;>
              simp [huE, hrF]
          rw [h_ind_f]
          rw [← lintegral_indicator hF, ← hg₂_map]
          exact (lintegral_map
            (((Measure.measurable_coe hA).comp measurable_subtype_coe).indicator hF)
            (hg₂_meas.comp measurable_prodMk_left)).symm
        · rw [Set.indicator_of_notMem huE]
          have h_ind_0 : (fun r₂ : I ↦
              (E ×ˢ F).indicator (fun z' : S₁ × ProbabilityMeasure Ω ↦ (z'.2 : Measure Ω) A)
                (f₁ u, g₂ (π₁'.posteriorBelief μ₀ (f₁ u), u.1) r₂)) = 0 := by
            ext r₂; simp [huE]
          rw [h_ind_0]; exact lintegral_zero
      simp_rw [h_in2]
      let φ_s₂ : S₁ × Ω → ℝ≥0∞ := fun r ↦
        E.indicator (fun s₁ ↦
          ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (π₁'.posteriorBelief μ₀ s₁, r.2))) r.1
      have hφ₂_meas : Measurable φ_s₂ := by
        have h_inner2 : Measurable (fun r : S₁ × Ω ↦
            ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (π₁'.posteriorBelief μ₀ r.1, r.2))) := by
          have h_eq : (fun r : S₁ × Ω ↦
              ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (π₁'.posteriorBelief μ₀ r.1, r.2))) =
              fun r : S₁ × Ω ↦ ∫⁻ μ₂, F.indicator (fun μ₂' ↦ (μ₂' : Measure Ω) A) μ₂
                ∂(M.condKernel (π₁'.posteriorBelief μ₀ r.1, r.2)) := by
            ext r
            rw [lintegral_indicator hF]
          rw [h_eq]
          let κ_post : Kernel (S₁ × Ω) (ProbabilityMeasure Ω) :=
            M.condKernel.comap
              (fun r : S₁ × Ω ↦ (π₁'.posteriorBelief μ₀ r.1, r.2))
              (((π₁'.measurable_posteriorBelief μ₀).comp measurable_fst).prodMk measurable_snd)
          exact @Measurable.lintegral_kernel_prod_right' _ _ _ _ κ_post inferInstance _
            (((Measure.measurable_coe hA).comp
              (measurable_subtype_coe.comp measurable_snd)).indicator (measurable_snd hF))
        have h_eq2 : φ_s₂ = (E ×ˢ Set.univ).indicator (fun r : S₁ × Ω ↦
            ∫⁻ μ₂ in F, (μ₂ : Measure Ω) A ∂(M.condKernel (π₁'.posteriorBelief μ₀ r.1, r.2))) := by
          ext r
          by_cases hr : r.1 ∈ E <;> simp [φ_s₂, hr]
        rw [h_eq2]
        exact h_inner2.indicator (hE.prod MeasurableSet.univ)
      have h_lint_u2 : ∫⁻ u : Ω × I, φ_s₂ (f₁ u, u.1)
          ∂((μ₀ : Measure Ω).prod unitUniformMeasure) =
          ∫⁻ r : S₁ × Ω, φ_s₂ r
            ∂(((μ₀ : Measure Ω).prod unitUniformMeasure).map (fun u : Ω × I ↦ (f₁ u, u.1))) :=
        (lintegral_map hφ₂_meas (hf₁_meas.prodMk measurable_fst)).symm
      change ∫⁻ u : Ω × I, φ_s₂ (f₁ u, u.1) ∂((μ₀ : Measure Ω).prod unitUniformMeasure) = _
      rw [h_lint_u2, h_u_law, Measure.lintegral_compProd hφ₂_meas, ← lintegral_indicator hE]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_s₁_eval] with s₁ hs₁
      by_cases hs₁E : s₁ ∈ E
      · dsimp only [φ_s₂]
        simp_rw [Set.indicator_of_mem hs₁E]
        exact hs₁
      · dsimp only [φ_s₂]
        simp_rw [Set.indicator_of_notMem hs₁E]
        exact lintegral_zero
    rw [h_lhs_val, h_rhs_val]
  have hae_post : ∀ᵐ z : S₁ × ProbabilityMeasure Ω
      ∂((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)),
      (π₁'.join q).posteriorKernel μ₀ z = (z.2 : Measure Ω) := by
    have h_eq_self : ((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
        (π₁'.join q).posteriorKernel μ₀ =
        (((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
          (π₁'.join q).posteriorKernel μ₀).fst ⊗ₘ
          (π₁'.join q).posteriorKernel μ₀ := by
      rw [Measure.fst_compProd]
    have h_eq_snd : ((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
        (π₁'.join q).posteriorKernel μ₀ =
        (((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)) ⊗ₘ
          (π₁'.join q).posteriorKernel μ₀).fst ⊗ₘ
          ((TauCeti.Probability.samplingKernel Ω).comap Prod.snd measurable_snd) := by
      rw [Measure.fst_compProd]
      exact h_join_compProd.trans h_join_eq_snd
    have hun1 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      ((π₁'.join q).posteriorKernel μ₀) h_eq_self
    have hun2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd _ h_eq_snd
    rw [Measure.fst_compProd] at hun1 hun2
    filter_upwards [hun1, hun2] with z h1 h2
    rw [h1, ← h2, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
  have hae_bel : (π₁'.join q).posteriorBelief μ₀ =ᵐ[
      ((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω))] Prod.snd := by
    filter_upwards [hae_post] with z hz
    apply ProbabilityMeasure.toMeasure_injective
    rw [Signal.toMeasure_posteriorBelief, hz]
  have hjoin_bel : (π₁'.join q).beliefDist μ₀ = τ₂ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Signal.toMeasure_beliefDist, Measure.map_congr hae_bel]
    have h_snd_join : (((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)).map Prod.snd) =
        (q.dist μ₀ : Measure (ProbabilityMeasure Ω)) := by
      rw [Signal.toMeasure_dist_eq_map_prod, Signal.toMeasure_dist_eq_map_prod,
        Measure.map_map measurable_snd (π₁'.join q).measurable_toFun]
      rfl
    rw [h_snd_join, h_q_dist]
  refine ⟨π₁', q, hπ₁'_bel, ?_, hjoin_bel⟩
  have hP_dil_priv : ∀ᵐ p : ProbabilityMeasure Ω × ProbabilityMeasure Ω ∂P_dil,
      marginalize θ p.2 = marginalize θ p.1 :=
    ae_marginalize_eq_of_dilation_eq hθ hτ₂ hK_mean hpriv
  have h_proj_P_dil : M.map (fun t : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦
      (t.1.1, t.2)) = P_dil := by
    dsimp only [M]
    rw [Measure.map_map (by fun_prop) hswapM_meas]
    change M_raw.fst = P_dil
    dsimp only [M_raw]
    exact Measure.fst_compProd (μ := P_dil) (κ := κ_snd)
  have h_u_priv : ∀ᵐ u : Ω × I ∂((μ₀ : Measure Ω).prod unitUniformMeasure),
      marginalize θ (q.toFun u) = marginalize θ (π₁'.posteriorBelief μ₀ (π₁'.toFun u)) := by
    have hmap_law : (((μ₀ : Measure Ω).prod unitUniformMeasure).map
        (fun u : Ω × I ↦ (π₁'.posteriorBelief μ₀ (π₁'.toFun u), q.toFun u))) = P_dil := by
      have hcomp : (fun u : Ω × I ↦ (π₁'.posteriorBelief μ₀ (π₁'.toFun u), q.toFun u)) =
          (fun t : (ProbabilityMeasure Ω × Ω) × ProbabilityMeasure Ω ↦ (t.1.1, t.2)) ∘
            (fun u : Ω × I ↦ ((π₁'.posteriorBelief μ₀ (π₁'.toFun u), u.1), q.toFun u)) := rfl
      have hm_u3 : Measurable (fun u : Ω × I ↦
          ((π₁'.posteriorBelief μ₀ (π₁'.toFun u), u.1), q.toFun u)) :=
        (((π₁'.measurable_posteriorBelief μ₀).comp π₁'.measurable_toFun).prodMk
          measurable_fst).prodMk q.measurable_toFun
      rw [hcomp, ← Measure.map_map (by fun_prop) hm_u3, h_joint_law, h_proj_P_dil]
    have hm_u2 : Measurable (fun u : Ω × I ↦
        (π₁'.posteriorBelief μ₀ (π₁'.toFun u), q.toFun u)) :=
      ((π₁'.measurable_posteriorBelief μ₀).comp π₁'.measurable_toFun).prodMk q.measurable_toFun
    exact ae_of_ae_map hm_u2.aemeasurable (hmap_law ▸ hP_dil_priv)
  have h_z_priv : ∀ᵐ z : S₁ × ProbabilityMeasure Ω
      ∂((π₁'.join q).dist μ₀ : Measure (S₁ × ProbabilityMeasure Ω)),
      marginalize θ z.2 = marginalize θ (π₁'.posteriorBelief μ₀ z.1) := by
    let _ : StandardBorelSpace (ProbabilityMeasure Θ) := standardBorelSpace_probabilityMeasure Θ
    rw [Signal.toMeasure_dist_eq_map_prod]
    exact (ae_map_iff (π₁'.join q).measurable_toFun.aemeasurable
      (measurableSet_eq_fun ((measurable_marginalize hθ).comp measurable_snd)
        ((measurable_marginalize hθ).comp
          ((π₁'.measurable_posteriorBelief μ₀).comp measurable_fst)))).mpr h_u_priv
  rw [Signal.isCondPrivacyPreserving_def]
  filter_upwards [hae_bel, h_z_priv] with z h1 h2
  rw [h1, h2]

end JoinRealization

/-! ### Repaired Appendix Lemma `\label{preserving}` -/

section RepairedPreserving

/-- **Repaired Appendix Lemma (`\label{preserving}`)**: for any signal
`π : Signal Ω (ProbabilityMeasure Ω)` whose privacy belief distribution `⟨π⟩^θ` lies on the
Blackwell frontier `frontier P`, `π` lies on the signal frontier
`signalFrontier (ProbabilityMeasure Ω) μ₀ θ P` if and only if no Blackwell-equivalent copy `π'`
of `π` admits a conditionally privacy-preserving signal `q : Signal Ω (ProbabilityMeasure Ω)` such
that `π'.join q` strictly Blackwell-dominates `π'`.

Both conditions—that `⟨π⟩^θ ∈ frontier P` (rather than merely `∈ P`) and that `π'` varies over
Blackwell-equivalent copies of `π`—are necessary; see `ErrataCounterexamples.lean` and
`README.md#formalization-notes`. -/
theorem mem_signalFrontier_iff_no_cond_privacy_preserving {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    {π : Signal Ω (ProbabilityMeasure Ω)}
    (hfront : π.privacyBeliefDist θ μ₀ ∈ frontier P) :
    π ∈ signalFrontier (ProbabilityMeasure Ω) μ₀ θ P ↔
      ∀ (π' : Signal Ω (ProbabilityMeasure Ω)) (q : Signal Ω (ProbabilityMeasure Ω)),
        SignalBlackwellEquiv μ₀ π' π →
        π'.IsCondPrivacyPreserving μ₀ θ q →
        ¬ StrictBlackwellDom ((π'.join q).beliefDist μ₀) (π'.beliefDist μ₀) := by
  let _ : StandardBorelSpace (ProbabilityMeasure Ω) := standardBorelSpace_probabilityMeasure Ω
  have : Nonempty (ProbabilityMeasure Ω) := ⟨diracProba (Classical.arbitrary Ω)⟩
  constructor
  · intro hπ π' q hequiv hq hstrict
    have hπ'_priv : π'.privacyBeliefDist θ μ₀ = π.privacyBeliefDist θ μ₀ := by
      rw [Signal.privacyBeliefDist_def, Signal.privacyBeliefDist_def,
        BlackwellEquiv.eq hequiv]
    have hjoin_priv : IsPrivacyConstrained μ₀ θ P (π'.join q) := by
      rw [isPrivacyConstrained_def,
        Signal.privacyBeliefDist_join_eq_of_isCondPrivacyPreserving hθ hq, hπ'_priv]
      exact hfront.1
    have hstrict_π : StrictBlackwellDom ((π'.join q).beliefDist μ₀) (π.beliefDist μ₀) := by
      refine ⟨BlackwellDom.trans hequiv.1 hstrict.1, fun hdom_back ↦ hstrict.2 ?_⟩
      exact BlackwellDom.trans hdom_back hequiv.1
    have hex : ∃ π_dom : Signal Ω (ProbabilityMeasure Ω),
        π_dom.beliefDist μ₀ = (π'.join q).beliefDist μ₀ :=
      exists_signal_beliefDist_eq
        (hstrict_π.1.isBayesianPlausible (Signal.isBayesianPlausible_beliefDist π μ₀))
    rcases hex with ⟨π_dom, hπ_dom_bel⟩
    have hπ_dom_priv : IsPrivacyConstrained μ₀ θ P π_dom := by
      rw [isPrivacyConstrained_def, Signal.privacyBeliefDist_def, hπ_dom_bel]
      exact hjoin_priv
    have hπ_dom_strict : StrictBlackwellDom (π_dom.beliefDist μ₀) (π.beliefDist μ₀) := by
      rwa [hπ_dom_bel]
    exact hπ.2 ⟨π_dom, hπ_dom_priv, hπ_dom_strict⟩
  · intro hno
    refine ⟨hfront.1, fun ⟨π₂, hπ₂, hstrict₂⟩ ↦ ?_⟩
    have hpriv_dom : BlackwellDom (π₂.privacyBeliefDist θ μ₀) (π.privacyBeliefDist θ μ₀) :=
      blackwellDom_marginalizeBeliefDist hθ hstrict₂.1
    have hpriv_eq : π₂.privacyBeliefDist θ μ₀ = π.privacyBeliefDist θ μ₀ := by
      apply BlackwellEquiv.eq
      refine ⟨hpriv_dom, ?_⟩
      by_contra hnot
      exact hfront.2 ⟨π₂.privacyBeliefDist θ μ₀, hπ₂, hpriv_dom, hnot⟩
    obtain ⟨π', q, hbel, hq, hjoin_bel⟩ :=
      exists_condPrivacyPreserving_join_beliefDist_eq hθ π π₂ hstrict₂.1 hpriv_eq
    have hequiv : SignalBlackwellEquiv μ₀ π' π := by
      rw [signalBlackwellEquiv_def, blackwellEquiv_def, hbel]
      exact ⟨BlackwellDom.refl _, BlackwellDom.refl _⟩
    have hstrict' : StrictBlackwellDom ((π'.join q).beliefDist μ₀) (π'.beliefDist μ₀) := by
      rw [hjoin_bel, BlackwellEquiv.eq hequiv]
      exact hstrict₂
    exact hno π' q hequiv hq hstrict'

end RepairedPreserving

end Papers.arxiv_2511_21196
