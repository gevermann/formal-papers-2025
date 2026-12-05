module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Prystawski, Dilip Arumugam, Noah D.
   Goodman, "Lossy communication constrains iterated learning", arXiv:2511.18220 (v1),
   https://arxiv.org/abs/2511.18220. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18220.FanoAndVariational

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Cultural Fano's Inequality for Iterated Learning

Canonical hypothesis-testing iterated learning chains, step-by-step data-processing and chain-rule
bounds for belief trajectories and observations, and the Cultural Fano inequality and rate-limit
corollaries from Section 4 and Appendix E of Prystawski, Arumugam, and Goodman, *"Lossy
communication constrains iterated learning"* (`arXiv:2511.18220v1`), formalized under standard Lean
axioms.

## Main declarations

- **Iterated learning chain**: `IteratedLearningChain`.
- **Intermediate bounds**: `cmi_fano_lower_bound`, `cmi_guess_le_beliefs`, `ecmi_guess_le_obs`,
  `cmi_guess_le_obs`, `cultural_fano_intermediate_min`, `eobs_belief_cmi_le_sum_channel_mi`,
  `obs_belief_cmi_le_sum_channel_mi`, `obs_cmi_past_beliefs_le_current`,
  `mi_beliefs_le_prior_plus_sum_obs_cmi`.
- **Main theorem, corollaries, and non-vacuity**: `cultural_fano_inequality`,
  `cultural_fano_inequality_of_uninformative_prior`, `cultural_fano_inequality_rate_limit`,
  `cultural_fano_inequality_zero_rate`, `nonvacuousIteratedLearningChain`,
  `exists_nonvacuous_iterated_learning_chain`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_18220

/-! ### 1. Measurable-Equivalence and Conditional-Independence Helpers -/

section Helpers

private lemma log_two_pos'' : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma ofReal_log_two_ne_zero'' : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos'').ne'
private lemma ofReal_log_two_ne_top'' : ENNReal.ofReal (Real.log 2) ≠ ∞ := ENNReal.ofReal_ne_top

private lemma emutualInfoBitsRV_comp_le {Ω α β α' β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y)
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g) :
    emutualInfoBitsRV (f ∘ X) (g ∘ Y) P ≤ emutualInfoBitsRV X Y P := by
  rw [emutualInfoBitsRV_def, emutualInfoBitsRV_def]; gcongr
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
  have hmap : (P.map fun ω ↦ ((f ∘ X) ω, (g ∘ Y) ω)) =
      (P.map fun ω ↦ (X ω, Y ω)).map (Prod.map f g) := by
    rw [Measure.map_map (hf.prodMap hg) (hX.prodMk hY)]; rfl
  rw [hmap]; exact InformationTheory.mutualInfo_map_prodMap_le _ hf hg

private lemma emutualInfoBitsRV_comp_equiv {Ω α β α' β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    emutualInfoBitsRV (e₁ ∘ X) (e₂ ∘ Y) P = emutualInfoBitsRV X Y P := by
  refine le_antisymm (emutualInfoBitsRV_comp_le hX hY e₁.measurable e₂.measurable) ?_
  have hback := emutualInfoBitsRV_comp_le (P := P) (e₁.measurable.comp hX) (e₂.measurable.comp hY)
    e₁.symm.measurable e₂.symm.measurable
  have h1 : e₁.symm ∘ (e₁ ∘ X) = X := by ext ω; simp
  have h2 : e₂.symm ∘ (e₂ ∘ Y) = Y := by ext ω; simp
  rwa [h1, h2] at hback

private lemma mutualInfoBitsRV_comp_equiv {Ω α β α' β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    mutualInfoBitsRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoBitsRV X Y P := by
  rw [← toReal_emutualInfoBitsRV, ← toReal_emutualInfoBitsRV,
    emutualInfoBitsRV_comp_equiv hX hY e₁ e₂]

private lemma econdMutualInfoBitsRV_right_comp_le {Ω α β β' γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {g : β → β'} (hg : Measurable g) :
    econdMutualInfoBitsRV X (g ∘ Y) Z P ≤ econdMutualInfoBitsRV X Y Z P := by
  rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; gcongr
  have hcomp : (g ∘ Y) = fun ω ↦ g (Y ω, Z ω).1 := rfl
  rw [hcomp]
  exact InformationTheory.condMutualInfoRV_comp_right_le hX.aemeasurable hY.aemeasurable
    hZ.aemeasurable (hg.comp measurable_fst)

private lemma econdMutualInfoBitsRV_right_comp_equiv {Ω α β β' γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (e : β ≃ᵐ β') :
    econdMutualInfoBitsRV X (e ∘ Y) Z P = econdMutualInfoBitsRV X Y Z P := by
  refine le_antisymm (econdMutualInfoBitsRV_right_comp_le hX hY hZ e.measurable) ?_
  have hback := econdMutualInfoBitsRV_right_comp_le (P := P) hX (e.measurable.comp hY) hZ
    e.symm.measurable
  have h1 : e.symm ∘ (e ∘ Y) = Y := by ext ω; simp
  rwa [h1] at hback

private lemma econdMutualInfoBitsRV_cond_comp_equiv {Ω α β γ γ' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace γ']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (e : γ ≃ᵐ γ') :
    econdMutualInfoBitsRV X Y (e ∘ Z) P = econdMutualInfoBitsRV X Y Z P := by
  rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; congr 1
  let ρ₁ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ₂ := P.map fun ω ↦ ((e ∘ Z) ω, (X ω, Y ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map e id) := by
    rw [Measure.map_map (e.measurable.prodMap measurable_id) (hZ.prodMk (hX.prodMk hY))]; rfl
  have hfst : ρ₂.fst = ρ₁.fst.map e := by
    rw [hρ₂, Measure.fst, Measure.map_map measurable_fst (e.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map e.measurable measurable_fst]; rfl
  let κ₂ := ProbabilityTheory.Kernel.comap ρ₁.condKernel e.symm e.symm.measurable
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ κ₂ := by
    rw [hfst, hρ₂]; conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs, Measure.compProd_apply hs,
      Measure.compProd_apply ((e.measurable.prodMap measurable_id) hs),
      lintegral_map _ e.measurable]
    · refine lintegral_congr fun z ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, e.symm_apply_apply]; rfl
    · exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs
  have hae := eq_condKernel_of_measure_eq_compProd κ₂ hcomp
  rw [InformationTheory.condMutualInfoRV_def, InformationTheory.condMutualInfoRV_def]
  dsimp only
  have hmeas : Measurable fun z : γ ↦ InformationTheory.mutualInfo (ρ₁.condKernel z) := by
    have heq : (fun z : γ ↦ InformationTheory.mutualInfo (ρ₁.condKernel z)) =
        fun z ↦ InformationTheory.klDiv (ρ₁.condKernel z)
          ((ProbabilityTheory.Kernel.fst ρ₁.condKernel).prod
            (ProbabilityTheory.Kernel.snd ρ₁.condKernel) z) := by
      ext z; rw [InformationTheory.mutualInfo_def, ProbabilityTheory.Kernel.prod_apply,
        ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.snd_apply]; rfl
    rw [heq]; exact ProbabilityTheory.Kernel.measurable_klDiv _ _
  calc ∫⁻ q, InformationTheory.mutualInfo (ρ₂.condKernel q) ∂ρ₂.fst
    _ = ∫⁻ q, InformationTheory.mutualInfo (κ₂ q) ∂ρ₂.fst := by
        refine lintegral_congr_ae ?_; filter_upwards [hae] with q hq
        exact congrArg InformationTheory.mutualInfo hq.symm
    _ = ∫⁻ z, InformationTheory.mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst := by
        have hcomp_eq : (fun q : γ' ↦ InformationTheory.mutualInfo (κ₂ q)) =
            (fun z : γ ↦ InformationTheory.mutualInfo (ρ₁.condKernel z)) ∘ e.symm := by
          ext q; simp [κ₂, ProbabilityTheory.Kernel.comap_apply]
        rw [hfst, hcomp_eq, lintegral_map (hmeas.comp e.symm.measurable) e.measurable]
        refine lintegral_congr fun z ↦ ?_; simp

private lemma condIndepFun_const_right {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (c : γ) :
    X ⟂ᵢ[Y, hY; P] (fun _ : Ω ↦ c) := by
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul hX measurable_const]
  intro s t _ _
  let m : MeasurableSpace Ω := MeasurableSpace.comap Y mβ
  have hm : m ≤ mΩ := hY.comap_le
  by_cases hc : c ∈ t
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' t = Set.univ := by ext ω; simp [hc]
    have hce := MeasureTheory.condExp_const (μ := P) hm (1 : ℝ)
    rw [hpre, Set.inter_univ, Set.indicator_univ]
    exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [congrFun hce ω]; simp
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := by ext ω; simp [hc]
    have hce := MeasureTheory.condExp_const (μ := P) hm (0 : ℝ)
    rw [hpre, Set.inter_empty, Set.indicator_empty]
    exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [congrFun hce ω]; simp

private lemma condIndepFun_const_left {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (c : α) (hY : Measurable Y) (hZ : Measurable Z) :
    (fun _ : Ω ↦ c) ⟂ᵢ[Y, hY; P] Z :=
  (condIndepFun_const_right hZ hY c).symm

private lemma condIndepFun_of_measurable_comp_right {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) {g : β → γ} (hg : Measurable g) :
    X ⟂ᵢ[Y, hY; P] (g ∘ Y) := by
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul hX (hg.comp hY)]
  intro s t hs ht
  let m : MeasurableSpace Ω := MeasurableSpace.comap Y mβ
  have hm : m ≤ mΩ := hY.comap_le
  have hm_t : MeasurableSet[m] ((g ∘ Y) ⁻¹' t) := ⟨g ⁻¹' t, hg ht, rfl⟩
  have hstr_t : StronglyMeasurable[m] (((g ∘ Y) ⁻¹' t).indicator fun _ : Ω ↦ (1 : ℝ)) :=
    (stronglyMeasurable_const).indicator hm_t
  have hint_s : Integrable ((X ⁻¹' s).indicator fun _ : Ω ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hX hs)
  have hint_st : Integrable ((X ⁻¹' s ∩ (g ∘ Y) ⁻¹' t).indicator fun _ : Ω ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator ((hX hs).inter ((hg.comp hY) ht))
  have hprod : (X ⁻¹' s ∩ (g ∘ Y) ⁻¹' t).indicator (fun _ : Ω ↦ (1 : ℝ)) =
      ((X ⁻¹' s).indicator fun _ : Ω ↦ (1 : ℝ)) *
        (((g ∘ Y) ⁻¹' t).indicator fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ X ⁻¹' s <;> by_cases h2 : ω ∈ (g ∘ Y) ⁻¹' t <;> simp [h1, h2]
  have h1 := MeasureTheory.condExp_mul_of_stronglyMeasurable_right
    (m := m) hstr_t (hprod ▸ hint_st) hint_s
  have h2 := MeasureTheory.condExp_indicator (μ := P) (m := m) (integrable_const (1 : ℝ)) hm_t
  have hce := MeasureTheory.condExp_const (μ := P) hm (1 : ℝ)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [← hprod] at hω1; simp only [Pi.mul_apply] at hω1
  rw [hω1, hω2, hce]

end Helpers

/-! ### 2. Canonical Hypothesis-Testing Iterated Learning Chain -/

section IteratedLearning

/-- Canonical hypothesis-testing iterated learning chain over $T$ generations
(`main.tex` Section 4, `appendices.tex` Appendix E, `fano.tex`).

Indexing convention: `Btilde 0` represents the initial prior $\widetilde{B}_1$; for `t : Fin T`,
`Btilde t.castSucc` represents $\widetilde{B}_{t+1}$, `X t` represents observation $X_{t+1}$,
`Btilde t.succ` represents compressed posterior $\widetilde{B}_{t+2}$, and `VhatFinal` represents
terminal estimate $\widehat{V}_{T+1}$. -/
structure IteratedLearningChain (Ω 𝒱 𝒳 ℬ : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ] (T : ℕ) where
  /-- Underlying probability measure on the sample space $\Omega$. -/
  P : Measure Ω
  isProb : IsProbabilityMeasure P
  hcard : 2 ≤ Fintype.card 𝒱
  /-- True hypothesis random variable $V : \Omega \to \mathcal{V}$. -/
  V : Ω → 𝒱
  hV : Measurable V
  hunif : ∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹
  /-- Generation-$t$ observation random variable $X_t : \Omega \to \mathcal{X}$. -/
  X : Fin T → Ω → 𝒳
  hX : ∀ t, Measurable (X t)
  /-- Generation-$t$ transmitted/compressed belief $\widetilde{B}_{t+1} : \Omega \to
  \mathcal{B}$. -/
  Btilde : Fin (T + 1) → Ω → ℬ
  hBtilde : ∀ t, Measurable (Btilde t)
  /-- Terminal hypothesis estimate $\widehat{V}_{T+1} : \Omega \to \mathcal{V}$. -/
  VhatFinal : Ω → 𝒱
  hVhatFinal : Measurable VhatFinal
  hmarkov_beliefs :
    V ⟂ᵢ[(fun ω ↦ ((fun i : Fin T ↦ Btilde i.succ ω), Btilde 0 ω)),
      (measurable_pi_iff.mpr fun i : Fin T ↦ hBtilde i.succ).prodMk (hBtilde 0); P] VhatFinal
  hmarkov_obs_mid :
    V ⟂ᵢ[(fun ω ↦ ((fun t : Fin T ↦ X t ω), Btilde 0 ω)),
      (measurable_pi_iff.mpr hX).prodMk (hBtilde 0); P]
      (fun ω ↦ ((fun i : Fin T ↦ Btilde i.succ ω), VhatFinal ω))
  hmarkov_obs_end :
    (fun ω (t : Fin T) ↦ X t ω) ⟂ᵢ[(fun ω ↦ ((fun i : Fin T ↦ Btilde i.succ ω), Btilde 0 ω)),
      (measurable_pi_iff.mpr fun i : Fin T ↦ hBtilde i.succ).prodMk (hBtilde 0); P] VhatFinal
  hchannel_markov : ∀ t : Fin T,
    (fun ω ↦ ((fun s : Fin T ↦ X s ω), prefixTuple Btilde t.castSucc ω)) ⟂ᵢ[
      (fun ω ↦ (Btilde t.castSucc ω, X t ω)),
      (hBtilde t.castSucc).prodMk (hX t); P] (Btilde t.succ)
  hlossy_step_markov : ∀ t : Fin T,
    V ⟂ᵢ[(fun ω ↦ (X t ω, prefixTuple Btilde t.succ ω)),
      (hX t).prodMk (measurable_pi_iff.mpr fun j ↦
        hBtilde ⟨j.1, lt_trans j.2 t.succ.2⟩); P] (Btilde t.succ)
  hobs_cond_indep : ∀ t : Fin T,
    X t ⟂ᵢ[V, hV; P] (prefixTuple Btilde t.succ)

attribute [instance] IteratedLearningChain.isProb

namespace IteratedLearningChain

variable {Ω 𝒱 𝒳 ℬ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ] {T : ℕ}

private lemma measurable_X_seq (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    Measurable fun ω (t : Fin T) ↦ C.X t ω := measurable_pi_iff.mpr C.hX

private lemma measurable_Btilde_seq (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    Measurable fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω := measurable_pi_iff.mpr C.hBtilde

private lemma measurable_Btilde_succ_seq (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    Measurable fun ω (i : Fin T) ↦ C.Btilde i.succ ω :=
  measurable_pi_iff.mpr fun i ↦ C.hBtilde i.succ

private lemma measurable_prefixTuple_Btilde (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (i : Fin (T + 1)) : Measurable (prefixTuple C.Btilde i) :=
  measurable_pi_iff.mpr fun j ↦ C.hBtilde ⟨j.1, lt_trans j.2 i.2⟩

private def headTailEquiv (n : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin (n + 1) → α) ≃ᵐ (Fin n → α) × α where
  toEquiv :=
    { toFun := fun f ↦ (fun i : Fin n ↦ f i.succ, f 0)
      invFun := fun p ↦ Fin.cases p.2 p.1
      left_inv := fun f ↦ by ext t; refine Fin.cases ?_ (fun i ↦ ?_) t <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ).prodMk (measurable_pi_apply 0)
  measurable_invFun := measurable_pi_iff.mpr fun t ↦ by
    dsimp only [Equiv.coe_fn_symm_mk]
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · simp only [Fin.cases_zero]; exact measurable_snd
    · simp only [Fin.cases_succ]; exact (measurable_pi_apply i).comp measurable_fst

private def prefixSuccEquiv (t : Fin T) (α : Type*) [MeasurableSpace α] :
    (α × (Fin t.1 → α)) ≃ᵐ (Fin (t.1 + 1) → α) where
  toEquiv :=
    { toFun := fun p ↦ Fin.cases p.1 p.2
      invFun := fun f ↦ (f 0, fun j : Fin t.1 ↦ f j.succ)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun f ↦ by ext j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp }
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ by
    dsimp only [Equiv.coe_fn_mk]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cases_zero]; exact measurable_fst
    · simp only [Fin.cases_succ]; exact (measurable_pi_apply k).comp measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)

private def snocEquiv (t : Fin T) (α : Type*) [MeasurableSpace α] :
    (Fin t.1 → α) × α ≃ᵐ (Fin (t.1 + 1) → α) where
  toEquiv :=
    { toFun := fun p ↦ Fin.lastCases p.2 p.1
      invFun := fun f ↦ (fun j : Fin t.1 ↦ f (Fin.castSucc j), f (Fin.last t.1))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun f ↦ by ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp }
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ by
    dsimp only [Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.lastCases_last]; exact measurable_snd
    · simp only [Fin.lastCases_castSucc]; exact (measurable_pi_apply k).comp measurable_fst
  measurable_invFun := (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)).prodMk
    (measurable_pi_apply (Fin.last t.1))

private def emptySuffixEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    α × (Fin 0 → β) ≃ᵐ α where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun a ↦ (a, fun j : Fin 0 ↦ Fin.elim0 j)
      left_inv := fun ⟨_, _⟩ ↦ by
        ext
        · rfl
        · rename_i x; exact Fin.elim0 x
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const

/-! ### 3. Intermediate Bounds in the Proof of Cultural Fano's Inequality -/

/-- **General conditional Fano lower bound on the terminal guess (`fano.tex` proof, step 0)**:
for any prior $\widetilde{B}_1$,
$\mathbb{P}(V \neq \widehat{V}_{T+1}) \ge 1 - \frac{\mathbb{I}_2(V; \widetilde{B}_1) +
\mathbb{I}_2(V; \widehat{V}_{T+1} \mid \widetilde{B}_1) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem cmi_fano_lower_bound_general (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    1 - (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
          condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hmarkov_self :
      C.V ⟂ᵢ[(fun ω ↦ (C.VhatFinal ω, C.Btilde 0 ω)),
        C.hVhatFinal.prodMk (C.hBtilde 0); C.P] C.VhatFinal :=
    condIndepFun_of_measurable_comp_right C.hV (C.hVhatFinal.prodMk (C.hBtilde 0))
      measurable_fst
  have hfano := (fano_inequality_uniform C.hcard C.hV (C.hVhatFinal.prodMk (C.hBtilde 0))
    C.hVhatFinal C.hunif hmarkov_self).1.trans
    (fano_inequality_uniform C.hcard C.hV (C.hVhatFinal.prodMk (C.hBtilde 0))
      C.hVhatFinal C.hunif hmarkov_self).2
  have hchain : mutualInfoBitsRV C.V (fun a ↦ (C.VhatFinal a, C.Btilde 0 a)) C.P =
      mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P :=
    mutualInfoBitsRV_prod_right_eq_add C.hV.aemeasurable C.hVhatFinal.aemeasurable
      (C.hBtilde 0).aemeasurable
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        (C.hVhatFinal.prodMk (C.hBtilde 0)).aemeasurable)
  rwa [hchain] at hfano

/-- **Conditional Fano lower bound under an uninformative initial prior (`fano.tex` proof,
step 0)**: when $V \perp \widetilde{B}_1$,
$\mathbb{P}(V \neq \widehat{V}_{T+1}) \ge 1 - \frac{\mathbb{I}_2(V; \widehat{V}_{T+1} \mid
\widetilde{B}_1) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem cmi_fano_lower_bound (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0) :
    1 - (condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hmi0 : mutualInfoBitsRV C.V (C.Btilde 0) C.P = 0 :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun C.hV.aemeasurable (C.hBtilde 0).aemeasurable
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        (C.hBtilde 0).aemeasurable)).2 hind
  have h := C.cmi_fano_lower_bound_general
  rwa [hmi0, zero_add] at h

/-- **Prior-plus-guess information upper bound (`fano.tex` proof, step 1, general prior)**:
$\mathbb{I}_2(V; \widetilde{B}_1) + \mathbb{I}_2(V; \widehat{V}_{T+1} \mid \widetilde{B}_1) \le
\mathbb{I}_2(V; \{\widetilde{B}_t\}_{t=1}^{T+1})$. -/
theorem prior_plus_cmi_guess_le_beliefs (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P := by
  have hdpi : condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      condMutualInfoBitsRV C.V (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P :=
    condMutualInfoBitsRV_le_of_condIndepFun C.hV C.measurable_Btilde_succ_seq C.hVhatFinal
      (C.hBtilde 0) C.hmarkov_beliefs
      (condMutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        C.measurable_Btilde_succ_seq.aemeasurable (C.hBtilde 0).aemeasurable)
  have hchain := mutualInfoBitsRV_prod_right_eq_add C.hV.aemeasurable
    C.measurable_Btilde_succ_seq.aemeasurable (C.hBtilde 0).aemeasurable
    (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
      (C.measurable_Btilde_succ_seq.prodMk (C.hBtilde 0)).aemeasurable)
  have heq_seq : mutualInfoBitsRV C.V
      (fun ω ↦ ((fun i : Fin T ↦ C.Btilde i.succ ω), C.Btilde 0 ω)) C.P =
      mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P := by
    have hcomp : (fun ω ↦ ((fun i : Fin T ↦ C.Btilde i.succ ω), C.Btilde 0 ω)) =
        (headTailEquiv T ℬ) ∘ (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) := rfl
    have hid : C.V = (MeasurableEquiv.refl 𝒱) ∘ C.V := rfl
    rw [hcomp]; conv_lhs => rw [hid]
    exact mutualInfoBitsRV_comp_equiv C.hV C.measurable_Btilde_seq
      (MeasurableEquiv.refl 𝒱) (headTailEquiv T ℬ)
  linarith

/-- **Belief-trajectory data-processing bound (`fano.tex` proof, step 1)**:
$\mathbb{I}_2(V; \widehat{V}_{T+1} \mid \widetilde{B}_1) \le
\mathbb{I}_2(V; \{\widetilde{B}_t\}_{t=1}^{T+1})$. -/
theorem cmi_guess_le_beliefs (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P := by
  have h1 := C.prior_plus_cmi_guess_le_beliefs
  have hnonneg := mutualInfoBitsRV_nonneg C.V (C.Btilde 0) C.P
  linarith

/-- **Observation-to-belief four-variable data-processing bound (`fano.tex` proof, step 2)**,
extended form:
$\mathbb{I}_2(V; \widehat{V}_{T+1} \mid \widetilde{B}_1) \le
\mathbb{I}_2(\{X_t\}_{t=1}^T; \{\widetilde{B}_t\}_{t=2}^{T+1} \mid \widetilde{B}_1)$. -/
theorem ecmi_guess_le_obs (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    econdMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      econdMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
        (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P :=
  econdMutualInfoBitsRV_four_rv_le C.hV C.measurable_X_seq C.measurable_Btilde_succ_seq
    C.hVhatFinal (C.hBtilde 0) C.hmarkov_obs_mid C.hmarkov_obs_end

/-- **Observation-to-belief four-variable data-processing bound (`fano.tex` proof, step 2)**,
real-valued form under finiteness. -/
theorem cmi_guess_le_obs (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hfin : InformationTheory.condMutualInfoRV (fun ω (t : Fin T) ↦ C.X t ω)
      (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≠ ∞) :
    condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      condMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
        (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P :=
  condMutualInfoBitsRV_four_rv_le C.hV C.measurable_X_seq C.measurable_Btilde_succ_seq
    C.hVhatFinal (C.hBtilde 0) C.hmarkov_obs_mid C.hmarkov_obs_end hfin

/-- **Intermediate minimum bound via conditional Fano's inequality (`fano.tex` proof, step 3)**:
under an uninformative initial prior $V \perp \widetilde{B}_1$,
$\mathbb{P}(V \neq \widehat{V}_{T+1}) \ge 1 - \frac{\min(\mathbb{I}_2(\{X_t\}_{t=1}^T;
\{\widetilde{B}_t\}_{t=2}^{T+1} \mid \widetilde{B}_1), \mathbb{I}_2(V;
\{\widetilde{B}_t\}_{t=1}^{T+1})) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem cultural_fano_intermediate_min (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0)
    (hfin : InformationTheory.condMutualInfoRV (fun ω (t : Fin T) ↦ C.X t ω)
      (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≠ ∞) :
    1 - (min (condMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
              (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P)
            (mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P) +
          Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast C.hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have hmin : condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      min (condMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
            (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P)
          (mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P) :=
    le_min (C.cmi_guess_le_obs hfin) C.cmi_guess_le_beliefs
  have hdiv : (min (condMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
          (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P)
        (mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P) +
      Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≥
      (condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P + Real.logb 2 2) /
        Real.logb 2 (Fintype.card 𝒱) := by gcongr
  linarith [C.cmi_fano_lower_bound hind]

/-- **Channel-rate chain-rule bound (`fano.tex` proof, step 4)**, extended form:
$\mathbb{I}_2(\{X_t\}_{t=1}^T; \{\widetilde{B}_t\}_{t=2}^{T+1} \mid \widetilde{B}_1) \le
\sum_{t=1}^T \mathbb{I}_2(\widetilde{B}_t, X_t; \widetilde{B}_{t+1})$. -/
theorem eobs_belief_cmi_le_sum_channel_mi (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    econdMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
      (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≤
      ∑ t : Fin T, emutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P := by
  let Xseq := fun ω (s : Fin T) ↦ C.X s ω
  let Bsucc : Fin T → Ω → ℬ := fun i ω ↦ C.Btilde i.succ ω
  rw [econdMutualInfoBitsRV_pi_fin_eq_sum C.measurable_X_seq.aemeasurable
    (fun i ↦ (C.hBtilde i.succ).aemeasurable) (C.hBtilde 0).aemeasurable]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hmeas_pref : Measurable (prefixTuple Bsucc t) :=
    measurable_pi_iff.mpr fun j ↦ C.hBtilde ⟨j.1 + 1, Nat.succ_lt_succ (lt_trans j.2 t.2)⟩
  have hcond_eq : econdMutualInfoBitsRV Xseq (C.Btilde t.succ)
      (fun ω ↦ (C.Btilde 0 ω, prefixTuple Bsucc t ω)) C.P =
      econdMutualInfoBitsRV Xseq (C.Btilde t.succ) (prefixTuple C.Btilde t.succ) C.P := by
    have hcomp : prefixTuple C.Btilde t.succ =
        (prefixSuccEquiv t ℬ) ∘ (fun ω ↦ (C.Btilde 0 ω, prefixTuple Bsucc t ω)) := by
      ext ω j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [prefixSuccEquiv, Bsucc]
    rw [hcomp]
    exact (econdMutualInfoBitsRV_cond_comp_equiv (P := C.P) C.measurable_X_seq (C.hBtilde t.succ)
      ((C.hBtilde 0).prodMk hmeas_pref) (prefixSuccEquiv t ℬ)).symm
  have hdrop_cond : econdMutualInfoBitsRV Xseq (C.Btilde t.succ)
      (prefixTuple C.Btilde t.succ) C.P ≤
      emutualInfoBitsRV (fun ω ↦ (Xseq ω, prefixTuple C.Btilde t.succ ω))
        (C.Btilde t.succ) C.P := by
    have hprod := emutualInfoBitsRV_prod_right_eq_add (P := C.P) (C.hBtilde t.succ).aemeasurable
      C.measurable_X_seq.aemeasurable (C.measurable_prefixTuple_Btilde t.succ).aemeasurable
    rw [emutualInfoBitsRV_comm (C.measurable_X_seq.prodMk
        (C.measurable_prefixTuple_Btilde t.succ)).aemeasurable
        (C.hBtilde t.succ).aemeasurable, hprod,
      econdMutualInfoBitsRV_comm (P := C.P) C.measurable_X_seq.aemeasurable
        (C.hBtilde t.succ).aemeasurable
        (C.measurable_prefixTuple_Btilde t.succ).aemeasurable]
    exact le_add_self
  let Wt := fun ω ↦ (Xseq ω, prefixTuple C.Btilde t.castSucc ω)
  let St := fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)
  have hWt_meas : Measurable Wt :=
    C.measurable_X_seq.prodMk (C.measurable_prefixTuple_Btilde t.castSucc)
  have hSt_meas : Measurable St := (C.hBtilde t.castSucc).prodMk (C.hX t)
  have hproj_le : emutualInfoBitsRV (fun ω ↦ (Xseq ω, prefixTuple C.Btilde t.succ ω))
      (C.Btilde t.succ) C.P ≤
      emutualInfoBitsRV (fun ω ↦ (Wt ω, St ω)) (C.Btilde t.succ) C.P := by
    let g : ((Fin T → 𝒳) × (Fin t.1 → ℬ)) × (ℬ × 𝒳) → (Fin T → 𝒳) × (Fin t.succ.1 → ℬ) :=
      fun p ↦ (p.1.1, Fin.lastCases p.2.1 p.1.2)
    have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ by
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.lastCases_last]; exact measurable_fst.comp measurable_snd
        · simp only [Fin.lastCases_castSucc]
          exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
    have hcomp : (fun ω ↦ (Xseq ω, prefixTuple C.Btilde t.succ ω)) =
        g ∘ (fun ω ↦ (Wt ω, St ω)) := by
      ext ω
      · rfl
      · rename_i j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [g, St, Function.comp_apply, Fin.lastCases_last, prefixTuple_apply]; rfl
        · simp only [g, Wt, Function.comp_apply, Fin.lastCases_castSucc, prefixTuple_apply]; rfl
    have hid : C.Btilde t.succ = id ∘ C.Btilde t.succ := rfl
    rw [hcomp]; conv_lhs => rw [hid]
    exact emutualInfoBitsRV_comp_le (hWt_meas.prodMk hSt_meas) (C.hBtilde t.succ)
      hg measurable_id
  have hmarkov_eq : emutualInfoBitsRV (fun ω ↦ (Wt ω, St ω)) (C.Btilde t.succ) C.P =
      emutualInfoBitsRV St (C.Btilde t.succ) C.P := by
    rw [emutualInfoBitsRV_comm (hWt_meas.prodMk hSt_meas).aemeasurable
        (C.hBtilde t.succ).aemeasurable,
      emutualInfoBitsRV_comm hSt_meas.aemeasurable (C.hBtilde t.succ).aemeasurable,
      emutualInfoBitsRV_prod_right_eq_add (P := C.P) (C.hBtilde t.succ).aemeasurable
        hWt_meas.aemeasurable hSt_meas.aemeasurable,
      econdMutualInfoBitsRV_comm (P := C.P) (C.hBtilde t.succ).aemeasurable
        hWt_meas.aemeasurable hSt_meas.aemeasurable,
      econdMutualInfoBitsRV_eq_zero_of_condIndepFun hWt_meas hSt_meas (C.hBtilde t.succ)
        (C.hchannel_markov t), add_zero]
  exact (hcond_eq.trans_le hdrop_cond).trans (hproj_le.trans_eq hmarkov_eq)

/-- **Channel-rate chain-rule bound (`fano.tex` proof, step 4)**, real-valued form under
finiteness of each step's channel mutual information. -/
theorem obs_belief_cmi_le_sum_channel_mi (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞) :
    condMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
      (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≤
      ∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P := by
  have hfin_i : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      emutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P ≠ ∞ :=
    fun t _ ↦ ENNReal.div_ne_top (hfin t) ofReal_log_two_ne_zero''
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_i)
    C.eobs_belief_cmi_le_sum_channel_mi
  rw [toReal_econdMutualInfoBitsRV, ENNReal.toReal_sum hfin_i] at hreal
  simpa only [toReal_emutualInfoBitsRV] using hreal

/-- **Conditioning reduction (`fano.tex` proof, step 5)**: since
$X_t \perp \{\widetilde{B}_s\}_{s \le t} \mid V$,
$\mathbb{I}_2(V; X_t \mid \{\widetilde{B}_s\}_{s \le t}) \le
\mathbb{I}_2(V; X_t \mid \widetilde{B}_t)$. -/
theorem obs_cmi_past_beliefs_le_current (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) (t : Fin T) :
    condMutualInfoBitsRV C.V (C.X t) (prefixTuple C.Btilde t.succ) C.P ≤
      condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P := by
  let W := prefixTuple C.Btilde t.succ
  let Wprev := prefixTuple C.Btilde t.castSucc
  let Bt := C.Btilde t.castSucc
  have hW_meas := C.measurable_prefixTuple_Btilde t.succ
  have hWprev_meas := C.measurable_prefixTuple_Btilde t.castSucc
  have hBt_meas := C.hBtilde t.castSucc
  have hsnoc : W = (snocEquiv t ℬ) ∘ (fun ω ↦ (Wprev ω, Bt ω)) := by
    ext ω j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [snocEquiv, W, Bt, Function.comp_apply, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, Fin.lastCases_last, prefixTuple_apply]
      rfl
    · simp only [snocEquiv, W, Wprev, Function.comp_apply, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, Fin.lastCases_castSucc, prefixTuple_apply]
      rfl
  have hpair_zero : econdMutualInfoBitsRV (C.X t)
      (fun ω ↦ (Bt ω, Wprev ω)) C.V C.P = 0 := by
    have hswap : (fun ω ↦ (Bt ω, Wprev ω)) =
        (MeasurableEquiv.prodComm) ∘ (fun ω ↦ (Wprev ω, Bt ω)) := rfl
    rw [hswap, econdMutualInfoBitsRV_right_comp_equiv (P := C.P) (C.hX t)
      (hWprev_meas.prodMk hBt_meas) C.hV MeasurableEquiv.prodComm,
      ← econdMutualInfoBitsRV_right_comp_equiv (P := C.P) (C.hX t)
      (hWprev_meas.prodMk hBt_meas) C.hV (snocEquiv t ℬ), ← hsnoc]
    exact econdMutualInfoBitsRV_eq_zero_of_condIndepFun (C.hX t) C.hV hW_meas (C.hobs_cond_indep t)
  have hchain_V := econdMutualInfoBitsRV_prod_right_eq_add (P := C.P) (C.hX t).aemeasurable
    hBt_meas.aemeasurable hWprev_meas.aemeasurable C.hV.aemeasurable
  rw [hpair_zero, eq_comm, add_eq_zero] at hchain_V
  have hcond_zero : econdMutualInfoBitsRV (C.X t) (prefixTuple C.Btilde t.castSucc)
      (fun ω ↦ (C.V ω, C.Btilde t.castSucc ω)) C.P = 0 := by
    have hcomm : (fun ω ↦ (C.V ω, C.Btilde t.castSucc ω)) =
        (MeasurableEquiv.prodComm) ∘ (fun ω ↦ (C.Btilde t.castSucc ω, C.V ω)) := rfl
    rw [hcomm, econdMutualInfoBitsRV_cond_comp_equiv (P := C.P) (C.hX t) hWprev_meas
      (hBt_meas.prodMk C.hV) MeasurableEquiv.prodComm]
    exact hchain_V.2
  have hway1 := econdMutualInfoBitsRV_prod_right_eq_add (P := C.P) (C.hX t).aemeasurable
    C.hV.aemeasurable hWprev_meas.aemeasurable hBt_meas.aemeasurable
  have hway2 := econdMutualInfoBitsRV_prod_right_eq_add (P := C.P) (C.hX t).aemeasurable
    hWprev_meas.aemeasurable C.hV.aemeasurable hBt_meas.aemeasurable
  have hswap12 : econdMutualInfoBitsRV (C.X t) (fun ω ↦ (C.V ω, Wprev ω)) Bt C.P =
      econdMutualInfoBitsRV (C.X t) (fun ω ↦ (Wprev ω, C.V ω)) Bt C.P := by
    have hcomp : (fun ω ↦ (Wprev ω, C.V ω)) =
        (MeasurableEquiv.prodComm) ∘ (fun ω ↦ (C.V ω, Wprev ω)) := rfl
    rw [hcomp, econdMutualInfoBitsRV_right_comp_equiv (P := C.P) (C.hX t)
      (C.hV.prodMk hWprev_meas) hBt_meas MeasurableEquiv.prodComm]
  rw [hcond_zero, add_zero, econdMutualInfoBitsRV_comm (P := C.P) (C.hX t).aemeasurable
    C.hV.aemeasurable hBt_meas.aemeasurable] at hway1
  have hway2_eq : econdMutualInfoBitsRV (C.X t) C.V W C.P =
      econdMutualInfoBitsRV (C.X t) C.V (fun ω ↦ (Wprev ω, Bt ω)) C.P := by
    rw [hsnoc]
    exact econdMutualInfoBitsRV_cond_comp_equiv (P := C.P) (C.hX t) C.hV
      (hWprev_meas.prodMk hBt_meas) (snocEquiv t ℬ)
  rw [← hway2_eq, econdMutualInfoBitsRV_comm (P := C.P) (C.hX t).aemeasurable
    C.hV.aemeasurable hW_meas.aemeasurable] at hway2
  have hele_le : econdMutualInfoBitsRV C.V (C.X t) W C.P ≤
      econdMutualInfoBitsRV C.V (C.X t) Bt C.P := by
    calc econdMutualInfoBitsRV C.V (C.X t) W C.P
      _ ≤ econdMutualInfoBitsRV (C.X t) Wprev Bt C.P +
            econdMutualInfoBitsRV C.V (C.X t) W C.P := le_add_self
      _ = econdMutualInfoBitsRV (C.X t) (fun ω ↦ (Wprev ω, C.V ω)) Bt C.P := hway2.symm
      _ = econdMutualInfoBitsRV (C.X t) (fun ω ↦ (C.V ω, Wprev ω)) Bt C.P := hswap12.symm
      _ = econdMutualInfoBitsRV C.V (C.X t) Bt C.P := hway1
  have hfin_bt : econdMutualInfoBitsRV C.V (C.X t) Bt C.P ≠ ∞ := ENNReal.div_ne_top
    (condMutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable (C.hX t).aemeasurable
      hBt_meas.aemeasurable) ofReal_log_two_ne_zero''
  rw [← toReal_econdMutualInfoBitsRV, ← toReal_econdMutualInfoBitsRV]
  exact ENNReal.toReal_mono hfin_bt hele_le

/-- **Belief-trajectory information upper bound (`fano.tex` proof, step 6)**:
$\mathbb{I}_2(V; \{\widetilde{B}_t\}_{t=1}^{T+1}) \le
\mathbb{I}_2(V; \widetilde{B}_1) + \sum_{t=1}^T \mathbb{I}_2(V; X_t \mid \widetilde{B}_t)$. -/
theorem mi_beliefs_le_prior_plus_sum_obs_cmi (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T) :
    mutualInfoBitsRV C.V (fun ω (t : Fin (T + 1)) ↦ C.Btilde t ω) C.P ≤
      mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P := by
  rw [mutualInfoBitsRV_pi_fin_eq_sum C.hV.aemeasurable (fun s ↦ (C.hBtilde s).aemeasurable)
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        C.measurable_Btilde_seq.aemeasurable),
    Fin.sum_univ_succ]
  have hzero_term : condMutualInfoBitsRV C.V (C.Btilde 0) (prefixTuple C.Btilde 0) C.P =
      mutualInfoBitsRV C.V (C.Btilde 0) C.P := by
    have hprod := mutualInfoBitsRV_prod_right_eq_add C.hV.aemeasurable (C.hBtilde 0).aemeasurable
      (C.measurable_prefixTuple_Btilde 0).aemeasurable
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        ((C.hBtilde 0).prodMk (C.measurable_prefixTuple_Btilde 0)).aemeasurable)
    have hind_pref : C.V ⟂ᵢ[C.P] prefixTuple C.Btilde 0 := by
      have hconst : prefixTuple C.Btilde 0 = fun _ : Ω ↦ (fun j : Fin 0 ↦ Fin.elim0 j) := by
        ext ω j; exact Fin.elim0 j
      rw [hconst]
      exact ProbabilityTheory.indepFun_const_right C.V (fun j : Fin 0 ↦ Fin.elim0 j)
    have hmi_zero : mutualInfoBitsRV C.V (prefixTuple C.Btilde 0) C.P = 0 :=
      (mutualInfoBitsRV_eq_zero_iff_indepFun C.hV.aemeasurable
        (C.measurable_prefixTuple_Btilde 0).aemeasurable
        (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
          (C.measurable_prefixTuple_Btilde 0).aemeasurable)).2 hind_pref
    have heq_b0 : mutualInfoBitsRV C.V
        (fun ω ↦ (C.Btilde 0 ω, prefixTuple C.Btilde 0 ω)) C.P =
        mutualInfoBitsRV C.V (C.Btilde 0) C.P := by
      have hid : C.V = (MeasurableEquiv.refl 𝒱) ∘ C.V := rfl
      have hcomp : C.Btilde 0 =
          (emptySuffixEquiv ℬ ℬ) ∘ (fun ω ↦ (C.Btilde 0 ω, prefixTuple C.Btilde 0 ω)) := rfl
      conv_rhs => rw [hid, hcomp]
      exact (mutualInfoBitsRV_comp_equiv C.hV
        ((C.hBtilde 0).prodMk (C.measurable_prefixTuple_Btilde 0))
        (MeasurableEquiv.refl 𝒱) (emptySuffixEquiv ℬ ℬ)).symm
    linarith
  rw [hzero_term]
  gcongr with t _
  have hlossy : condMutualInfoBitsRV C.V (C.Btilde t.succ) (prefixTuple C.Btilde t.succ) C.P ≤
      condMutualInfoBitsRV C.V (C.X t) (prefixTuple C.Btilde t.succ) C.P :=
    condMutualInfoBitsRV_le_of_condIndepFun C.hV (C.hX t) (C.hBtilde t.succ)
      (C.measurable_prefixTuple_Btilde t.succ) (C.hlossy_step_markov t)
      (condMutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable (C.hX t).aemeasurable
        (C.measurable_prefixTuple_Btilde t.succ).aemeasurable)
  exact hlossy.trans (C.obs_cmi_past_beliefs_le_current t)

/-! ### 4. Cultural Fano's Inequality, Rate-Limit Corollaries, and Non-Vacuity -/

/-- **General Cultural Fano's Inequality for arbitrary (possibly informative) initial priors**:
$$\mathbb{P}(V \neq \widehat{V}_{T+1}) \geq 1 - \frac{\mathbb{I}_2(V; \widetilde{B}_1) +
\min\left(\sum_{t=1}^T \mathbb{I}_2(\widetilde{B}_t, X_t; \widetilde{B}_{t+1}),\;
\sum_{t=1}^T \mathbb{I}_2(V; X_t \mid \widetilde{B}_t)\right) + \log_2 2}{\log_2
|\mathcal{V}|}.$$ -/
theorem cultural_fano_inequality_general (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞) :
    1 - (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
          min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
                (C.Btilde t.succ) C.P)
              (∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
          Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast C.hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have h1 : mutualInfoBitsRV C.V (C.Btilde 0) C.P +
      condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        ∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
          (C.Btilde t.succ) C.P :=
    add_le_add_right (C.ecmi_guess_le_obs |> fun _ ↦
      have hfin_i : ∀ t ∈ (Finset.univ : Finset (Fin T)),
          emutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P ≠ ∞ :=
        fun t _ ↦ ENNReal.div_ne_top (hfin t) ofReal_log_two_ne_zero''
      have hfin_cmi_bits : econdMutualInfoBitsRV (fun ω (t : Fin T) ↦ C.X t ω)
          (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hfin_i) C.eobs_belief_cmi_le_sum_channel_mi
      have hfin_cmi : InformationTheory.condMutualInfoRV (fun ω (t : Fin T) ↦ C.X t ω)
          (fun ω (i : Fin T) ↦ C.Btilde i.succ ω) (C.Btilde 0) C.P ≠ ∞ := by
        intro htop
        rw [econdMutualInfoBitsRV_def, htop, ENNReal.top_div] at hfin_cmi_bits
        simp at hfin_cmi_bits
      (C.cmi_guess_le_obs hfin_cmi).trans (C.obs_belief_cmi_le_sum_channel_mi hfin)) _
  have h2 : mutualInfoBitsRV C.V (C.Btilde 0) C.P +
      condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P :=
    C.prior_plus_cmi_guess_le_beliefs.trans C.mi_beliefs_le_prior_plus_sum_obs_cmi
  have hmin : mutualInfoBitsRV C.V (C.Btilde 0) C.P +
      condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P ≤
      mutualInfoBitsRV C.V (C.Btilde 0) C.P +
        min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
              (C.Btilde t.succ) C.P)
            (∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) := by
    rw [add_min]
    exact le_min h1 h2
  have hdiv : (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
          min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
                (C.Btilde t.succ) C.P)
              (∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
          Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≥
        (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
          condMutualInfoBitsRV C.V C.VhatFinal (C.Btilde 0) C.P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) := by gcongr
  linarith [C.cmi_fano_lower_bound_general]

/-- **Theorem 1 (Cultural Fano's Inequality, `thm:cultural_fano`, `main.tex:212-215`,
`fano.tex:3-50`)**: for any iterated learning chain over $T$ generations with uninformative
initial prior $V \perp \widetilde{B}_1$ and finite per-step channel mutual information,
$$\mathbb{P}(V \neq \widehat{V}_{T+1}) \geq 1 - \frac{\min\left(\sum_{t=1}^T
\mathbb{I}_2(\widetilde{B}_t, X_t; \widetilde{B}_{t+1}),\; \mathbb{I}_2(V; \widetilde{B}_1) +
\sum_{t=1}^T \mathbb{I}_2(V; X_t \mid \widetilde{B}_t)\right) + \log_2 2}{\log_2
|\mathcal{V}|}.$$ -/
theorem cultural_fano_inequality (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞) :
    1 - (min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
                (C.Btilde t.succ) C.P)
              (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
                ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
            Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hmi0 : mutualInfoBitsRV C.V (C.Btilde 0) C.P = 0 :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun C.hV.aemeasurable (C.hBtilde 0).aemeasurable
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        (C.hBtilde 0).aemeasurable)).2 hind
  have h := C.cultural_fano_inequality_general hfin
  rwa [hmi0, zero_add, ← zero_add (∑ t : Fin T,
    condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P), ← hmi0] at h

/-- **Cultural Fano's Inequality under an uninformative initial prior**:
when $V \perp \widetilde{B}_1$, $\mathbb{I}_2(V; \widetilde{B}_1) = 0$ and the second argument
of the minimum reduces to $\sum_{t=1}^T \mathbb{I}_2(V; X_t \mid \widetilde{B}_t)$. -/
theorem cultural_fano_inequality_of_uninformative_prior
    (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞) :
    1 - (min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
                (C.Btilde t.succ) C.P)
              (∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
            Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hmi0 : mutualInfoBitsRV C.V (C.Btilde 0) C.P = 0 :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun C.hV.aemeasurable (C.hBtilde 0).aemeasurable
      (mutualInfoRV_ne_top_of_finite_left (P := C.P) C.hV.aemeasurable
        (C.hBtilde 0).aemeasurable)).2 hind
  have h := C.cultural_fano_inequality_general hfin
  rwa [hmi0, zero_add] at h

/-- **Per-generation channel capacity rate-limit bound (`main.tex` Section 4, `fano.tex`)**:
when $V \perp \widetilde{B}_1$ and every generation's communication channel satisfies
$\mathbb{I}_2(\widetilde{B}_t, X_t; \widetilde{B}_{t+1}) \le R$,
$$\mathbb{P}(V \neq \widehat{V}_{T+1}) \ge 1 - \frac{\min\left(T \cdot R,\;
\mathbb{I}_2(V; \widetilde{B}_1) + \sum_{t=1}^T \mathbb{I}_2(V; X_t \mid \widetilde{B}_t)\right) +
\log_2 2}{\log_2 |\mathcal{V}|}.$$ -/
theorem cultural_fano_inequality_rate_limit (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞)
    {R : ℝ}
    (hrate : ∀ t : Fin T,
      mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P ≤ R) :
    1 - (min ((T : ℝ) * R)
              (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
                ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
            Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast C.hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have hsum_le : ∑ t : Fin T,
      mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P ≤
      (T : ℝ) * R := by
    calc ∑ t : Fin T,
          mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P
      _ ≤ ∑ _ : Fin T, R := Finset.sum_le_sum fun t _ ↦ hrate t
      _ = (T : ℝ) * R := by simp
  have hdiv : (min ((T : ℝ) * R)
            (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
              ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
          Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≥
        (min (∑ t : Fin T, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
              (C.Btilde t.succ) C.P)
            (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
              ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
          Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) := by gcongr
  linarith [C.cultural_fano_inequality hind hfin]

/-- **Zero-rate horizon-invariance corollary (`main.tex` Section 4)**:
when $V \perp \widetilde{B}_1$ and channel capacity vanishes ($R = 0$),
$\mathbb{P}(V \neq \widehat{V}_{T+1}) \ge 1 - \frac{1}{\log_2 |\mathcal{V}|}$ for arbitrary time
horizon $T$. -/
theorem cultural_fano_inequality_zero_rate (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ T)
    (hind : C.V ⟂ᵢ[C.P] C.Btilde 0)
    (hfin : ∀ t : Fin T,
      InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
        (C.Btilde t.succ) C.P ≠ ∞)
    (hrate : ∀ t : Fin T,
      mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P ≤ 0) :
    1 - 1 / Real.logb 2 (Fintype.card 𝒱) ≤ C.P.real {ω | C.V ω ≠ C.VhatFinal ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast C.hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have h := C.cultural_fano_inequality_rate_limit hind hfin hrate
  rw [mul_zero, Real.logb_self_eq_one (by norm_num)] at h
  have hdiv : (min (0 : ℝ) (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
          ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) + 1) /
        Real.logb 2 (Fintype.card 𝒱) ≤ 1 / Real.logb 2 (Fintype.card 𝒱) := by
    gcongr; linarith [min_le_left (0 : ℝ) (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
      ∑ t : Fin T, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P)]
  linarith

end IteratedLearningChain

/-! ### 5. Non-Vacuity Witness and Informative-Prior Counterexample -/

private def unifFin4 : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure

private instance instIsProbabilityMeasureUnifFin4 : IsProbabilityMeasure unifFin4 := by
  unfold unifFin4; infer_instance

private lemma unifFin4_singleton (v : Fin 4) :
    (unifFin4.map id) {v} = (Fintype.card (Fin 4) : ℝ≥0∞)⁻¹ := by
  unfold unifFin4; simp

attribute [irreducible] unifFin4

private lemma const_right_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} (P : Measure Ω) [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (c : γ) :
    X ⟂ᵢ[Y, hY; P] (fun _ : Ω ↦ c) :=
  condIndepFun_const_right hX hY c

private lemma const_left_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {Y : Ω → β} {Z : Ω → γ} (P : Measure Ω) [IsFiniteMeasure P]
    (c : α) (hY : Measurable Y) (hZ : Measurable Z) :
    (fun _ : Ω ↦ c) ⟂ᵢ[Y, hY; P] Z :=
  condIndepFun_const_left c hY hZ

private lemma hBtConstUnit : ∀ _ : Fin 3, Measurable (fun _ : Fin 4 ↦ ()) :=
  fun _ ↦ measurable_const

/-- Explicit non-vacuous iterated learning chain on $\mathcal{V} = \mathrm{Fin}\,4$ with
$V \sim \mathrm{Uniform}(\mathrm{Fin}\,4)$, uninformative prior $\widetilde{B}_1 \equiv ()$,
and horizon $T = 2$. -/
def nonvacuousIteratedLearningChain : IteratedLearningChain (Fin 4) (Fin 4) Unit Unit 2 :=
  { P := unifFin4
    isProb := instIsProbabilityMeasureUnifFin4
    hcard := by decide
    V := id
    hV := measurable_id
    hunif := unifFin4_singleton
    X := fun _ _ ↦ ()
    hX := fun _ ↦ measurable_const
    Btilde := fun _ _ ↦ ()
    hBtilde := hBtConstUnit
    VhatFinal := fun _ ↦ (0 : Fin 4)
    hVhatFinal := measurable_const
    hmarkov_beliefs :=
      const_right_condIndepFun unifFin4 measurable_id measurable_const (0 : Fin 4)
    hmarkov_obs_mid :=
      const_right_condIndepFun unifFin4 measurable_id measurable_const
        ((fun _ : Fin 2 ↦ ()), (0 : Fin 4))
    hmarkov_obs_end :=
      const_right_condIndepFun unifFin4
        (measurable_pi_iff.mpr fun _ ↦ measurable_const) measurable_const (0 : Fin 4)
    hchannel_markov := fun _ ↦
      const_right_condIndepFun unifFin4
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
          (measurable_pi_iff.mpr fun _ ↦ measurable_const))
        measurable_const ()
    hlossy_step_markov := fun _ ↦
      const_right_condIndepFun unifFin4 measurable_id
        (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_const)) ()
    hobs_cond_indep := fun _ ↦
      const_left_condIndepFun unifFin4 () measurable_id
        (measurable_pi_iff.mpr fun _ ↦ measurable_const) }

/-- Joint satisfiability of all axioms of `IteratedLearningChain` with an uninformative prior
$V \perp \widetilde{B}_1$. -/
theorem exists_nonvacuous_iterated_learning_chain :
    ∃ C : IteratedLearningChain (Fin 4) (Fin 4) Unit Unit 2, C.V ⟂ᵢ[C.P] C.Btilde 0 :=
  ⟨nonvacuousIteratedLearningChain,
    show id ⟂ᵢ[unifFin4] (fun _ : Fin 4 ↦ ()) from ProbabilityTheory.indepFun_const_right id ()⟩

private lemma hBtPriorCounter : ∀ t : Fin 2, Measurable (fun ω : Fin 4 ↦ if t = 0 then ω else 0)
  | ⟨0, _⟩ => measurable_id
  | ⟨1, _⟩ => measurable_const

private def counterexamplePriorChain : IteratedLearningChain (Fin 4) (Fin 4) Unit (Fin 4) 1 :=
  { P := unifFin4
    isProb := instIsProbabilityMeasureUnifFin4
    hcard := by decide
    V := id
    hV := measurable_id
    hunif := unifFin4_singleton
    X := fun _ _ ↦ ()
    hX := fun _ ↦ measurable_const
    Btilde := fun t ω ↦ if t = 0 then ω else 0
    hBtilde := hBtPriorCounter
    VhatFinal := id
    hVhatFinal := measurable_id
    hmarkov_beliefs := by
      have hcomp : (id : Fin 4 → Fin 4) =
          Prod.snd ∘ (fun ω : Fin 4 ↦ ((fun _ : Fin 1 ↦ (0 : Fin 4)), ω)) := rfl
      rw [hcomp]
      exact condIndepFun_of_measurable_comp_right measurable_id
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk measurable_id) measurable_snd
    hmarkov_obs_mid := by
      simp only [Fin.succ_ne_zero, ↓reduceIte, id_eq]
      have hcomp : (fun ω : Fin 4 ↦ ((fun _ : Fin 1 ↦ (0 : Fin 4)), ω)) =
          (fun p : (Fin 1 → Unit) × Fin 4 ↦ ((fun _ : Fin 1 ↦ (0 : Fin 4)), p.2)) ∘
            (fun ω : Fin 4 ↦ ((fun _ : Fin 1 ↦ ()), ω)) := rfl
      rw [hcomp]
      exact condIndepFun_of_measurable_comp_right measurable_id
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk measurable_id)
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk measurable_snd)
    hmarkov_obs_end := const_left_condIndepFun unifFin4 (fun _ : Fin 1 ↦ ())
      ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk measurable_id) measurable_id
    hchannel_markov := fun t ↦ by
      have heq : (fun ω : Fin 4 ↦ if t.succ = 0 then ω else 0) = fun _ ↦ (0 : Fin 4) := by
        ext ω; simp [Fin.succ_ne_zero]
      rw [heq]
      exact const_right_condIndepFun unifFin4
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
          (measurable_pi_iff.mpr fun _ ↦ hBtPriorCounter _))
        ((hBtPriorCounter t.castSucc).prodMk measurable_const) (0 : Fin 4)
    hlossy_step_markov := fun t ↦ by
      have heq : (fun ω : Fin 4 ↦ if t.succ = 0 then ω else 0) = fun _ ↦ (0 : Fin 4) := by
        ext ω; simp [Fin.succ_ne_zero]
      rw [heq]
      exact const_right_condIndepFun unifFin4 measurable_id
        (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ hBtPriorCounter _)) (0 : Fin 4)
    hobs_cond_indep := fun _ ↦
      const_left_condIndepFun unifFin4 () measurable_id
        (measurable_pi_iff.mpr fun _ ↦ hBtPriorCounter _) }

/-- **Counterexample showing Theorem 1 (`thm:cultural_fano`, `main.tex:212-215`) requires an
uninformative prior $V \perp \widetilde{B}_1$ (or $+\,\mathbb{I}_2(V; \widetilde{B}_1)$ outside the
$\min$)**: for $T = 1$, $\mathcal{V} = \mathcal{B} = \mathrm{Fin}\,4$, $V \sim \mathrm{Uniform}$,
informative prior $\widetilde{B}_1 = V$, zero-rate channel $X_1 \equiv (), \widetilde{B}_2 \equiv
()$, and $\widehat{V}_2 = \widetilde{B}_1 = V$, the error probability is $0 < 1/2$. -/
theorem exists_counterexample_cultural_fano_informative_prior :
    ∃ (Ω 𝒱 𝒳 ℬ : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (_ : Fintype 𝒱) (_ : Nonempty 𝒱)
      (_ : MeasurableSpace 𝒱) (_ : MeasurableSingletonClass 𝒱)
      (_ : MeasurableSpace 𝒳) (_ : StandardBorelSpace 𝒳) (_ : Nonempty 𝒳)
      (_ : MeasurableSpace ℬ) (_ : StandardBorelSpace ℬ) (_ : Nonempty ℬ)
      (C : IteratedLearningChain Ω 𝒱 𝒳 ℬ 1),
      (∀ t : Fin 1,
        InformationTheory.mutualInfoRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
          (C.Btilde t.succ) C.P ≠ ∞) ∧
      C.P.real {ω | C.V ω ≠ C.VhatFinal ω} <
        1 - (min (∑ t : Fin 1, mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω))
                    (C.Btilde t.succ) C.P)
                  (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
                    ∑ t : Fin 1, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
                Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) := by
  let C := counterexamplePriorChain
  refine ⟨Fin 4, Fin 4, Unit, Fin 4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, C, ?_, ?_⟩
  · intro t
    exact mutualInfoRV_ne_top_of_finite_left (P := unifFin4)
      ((C.hBtilde t.castSucc).prodMk (C.hX t)).aemeasurable (C.hBtilde t.succ).aemeasurable
  · have hch : mutualInfoBitsRV (fun ω ↦ (C.Btilde (0 : Fin 1).castSucc ω, C.X 0 ω))
        (C.Btilde (0 : Fin 1).succ) unifFin4 = 0 := by
      rw [mutualInfoBitsRV_eq_zero_iff_indepFun
        ((C.hBtilde (0 : Fin 1).castSucc).prodMk (C.hX 0)).aemeasurable
        (C.hBtilde (0 : Fin 1).succ).aemeasurable
        (mutualInfoRV_ne_top_of_finite_left (P := unifFin4)
          ((C.hBtilde (0 : Fin 1).castSucc).prodMk (C.hX 0)).aemeasurable
          (C.hBtilde (0 : Fin 1).succ).aemeasurable)]
      exact ProbabilityTheory.indepFun_const_right _ (0 : Fin 4)
    have hmin_le : min (∑ t : Fin 1,
            mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P)
          (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
            ∑ t : Fin 1, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) ≤ 0 := by
      refine (min_le_left _ _).trans ?_
      rw [Fin.sum_univ_one]
      exact hch.le
    have herr : C.P.real {ω | C.V ω ≠ C.VhatFinal ω} = 0 := by simp [C, counterexamplePriorChain]
    have hlog4 : Real.logb 2 (Fintype.card (Fin 4)) = 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    have hdiv_le : (min (∑ t : Fin 1,
            mutualInfoBitsRV (fun ω ↦ (C.Btilde t.castSucc ω, C.X t ω)) (C.Btilde t.succ) C.P)
          (mutualInfoBitsRV C.V (C.Btilde 0) C.P +
            ∑ t : Fin 1, condMutualInfoBitsRV C.V (C.X t) (C.Btilde t.castSucc) C.P) +
        Real.logb 2 2) / Real.logb 2 (Fintype.card (Fin 4)) ≤ 1 / 2 := by
      rw [hlog4, Real.logb_self_eq_one (by norm_num)]
      linarith
    linarith

end IteratedLearning

end Papers.arxiv_2511_18220
end
