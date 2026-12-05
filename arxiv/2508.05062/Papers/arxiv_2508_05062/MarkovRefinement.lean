module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Badings, Alessandro Abate,
   "Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
   Systems", arXiv:2508.05062 (v1), https://arxiv.org/abs/2508.05062v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05062.PolicyRefinement

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Markov-Adversary Policy Refinement

This module formalizes Markov-adversary policy refinement results for Thom Badings and Alessandro
Abate, *Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic
Dynamical Systems* (`arXiv:2508.05062v1`), proved under standard Lean axioms:

1. **Markov-adversary refinement under Borel left-invertible relations
   (`pasr_policy_refinement_markov_of_leftInverse`,
   `pasr_policy_refinement_markov_of_leftInverse_iInf`)**: when the single-valued relation
   selector $r : \mathbb{X}_1 \to \mathbb{X}_2$ admits a Borel measurable left inverse
   $g : \mathbb{X}_2 \to \mathbb{X}_1$, pulling back any concrete Markov adversary $\tau_1$
   along $g$ yields a Markov adversary $\tau_2$ with identical trajectory label law.
2. **One-step Markov-adversary refinement on arbitrary Polish PASRs
   (`pasr_policy_refinement_markov_oneStep`, `pasr_policy_refinement_markov_oneStep_iInf`)**:
   on arbitrary Polish RMDPs $\mathcal{M}_1, \mathcal{M}_2$, disintegrating the initial joint
   law produces a Markov adversary $\tau_2$ matching $\tau_1$ on all measurable one-step label
   events.

See `Papers/arxiv_2508_05062/ReachAvoid.lean` for Section IV.D reach-avoid specifications and
finite-state abstract RMDP Markov-adversary synthesis.

## Main declarations

- `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_of_leftInverse`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_of_leftInverse_iInf`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_leftInverse_nonvacuous`:
  Markov-adversary refinement when $r : \mathbb{X}_1 \to \mathbb{X}_2$ admits a Borel measurable
  left inverse.
- `Papers.arxiv_2508_05062.oneStepLabelEvent`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_oneStep`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_oneStep_iInf`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_markov_oneStep_nonvacuous`: one-step
  Markov-adversary refinement on arbitrary Polish RMDPs.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Theorem `\label{thm:PASR_synthesis}` (`lines 444–457`):
    `pasr_policy_refinement_markov_of_leftInverse`,
    `pasr_policy_refinement_markov_of_leftInverse_iInf`,
    `pasr_policy_refinement_markov_oneStep`, `pasr_policy_refinement_markov_oneStep_iInf`.

## Formalization notes

- For general multi-step trajectory events on infinite or non-invertible state spaces,
  `thm:PASR_synthesis` requires history-dependent abstract adversaries $\tilde{\tau}_2$
  (`PolicyRefinement.lean`); see `Papers/arxiv_2508_05062/Counterexamples.lean` and
  `Papers/arxiv_2508_05062/README.md` (`## Formalization Notes`). This module and `ReachAvoid.lean`
  establish the positive Markov-adversary cases.
-/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_05062

attribute [local instance] MeasureTheory.ProbabilityMeasure.instCountablyGenerated
  MeasureTheory.ProbabilityMeasure.instMeasurableEq

/-! ### Markov-Adversary Refinement under Left-Invertible Relations -/

section LeftInvertibleMarkovRefinement

/-- **Markov-adversary policy refinement under a Borel left-invertible relation**: if
`IsPASR M₁ M₂ R` via a Borel measurable single-valued relation `R` whose selector
`r = relFun R hPASR.1` admits a Borel measurable left inverse `g : X₂ → X₁`, then for any
interface-compatible deterministic policies `u₂, u₁` and any concrete Markov adversary `τ₁`,
there exists a **Markov adversary** `τ₂` for `M₂` inducing the exact same trajectory distribution
over label sequences. -/
theorem pasr_policy_refinement_markov_of_leftInverse {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel] (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel] (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (g : X₂ → X₁) (hg_meas : Measurable g) (hg_inv : Function.LeftInverse g (relFun R hPASR.1))
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁)
    (τ₁ : MarkovAdversary X₁ V₁) [∀ k, IsMarkovKernel (τ₁ k)] :
    ∃ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₁.labelTrajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ =
        M₂.labelTrajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ ∧
      ∀ φ : Set (ℕ → Set L), MeasurableSet φ →
        M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ {x | M₂.labelTraj x ∈ φ} =
          M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ {x | M₁.labelTraj x ∈ φ} := by
  let r : X₁ → X₂ := relFun R hPASR.1
  have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPASR.1
  let μ₁ := MarkovPolicy.deterministic u₁ hu₁
  let μ₂ := MarkovPolicy.deterministic u₂ hu₂
  obtain ⟨φ_v, hφ_v_univ, hφ_v_eq⟩ :=
    exists_univMeasurable_pasr_disturb_selector M₁ M₂ hR_meas hPASR u₂ hu₂ u₁ hu₁ hint
  let τ₁_pull : ℕ → Kernel[universallyMeasurable X₂] X₂ V₁ := fun k ↦
    @Kernel.comap X₁ V₁ (universallyMeasurable X₁) inferInstance
      X₂ (universallyMeasurable X₂) (τ₁ k) g hg_meas.universallyMeasurable
  have hτ₁_pull_markov (k : ℕ) : IsMarkovKernel (τ₁_pull k) :=
    ⟨fun x₂ ↦ by
      dsimp only [τ₁_pull]
      rw [Kernel.comap_apply]
      exact (‹∀ k, IsMarkovKernel (τ₁ k)› k).isProbabilityMeasure _⟩
  let τ₂ : MarkovAdversary X₂ V₂ := fun k ↦
    Kernel.mapUnivProd (τ₁_pull k) (fun q : X₂ × V₁ ↦ φ_v k (g q.1, q.2))
      ((hφ_v_univ k).comp
        ((hg_meas.comp measurable_fst).prodMk measurable_snd).universallyMeasurable)
  have hτ₂_markov (k : ℕ) : IsMarkovKernel (τ₂ k) :=
    Kernel.instIsMarkovKernelMapUnivProd (τ₁_pull k) _ _
  have hinit : M₁.initState.1.map r = M₂.initState.1 :=
    liftedRel_map_eq hPASR.1 hr_meas hPASR.2.1
  have hstep : ∀ (k : ℕ) (h : Π _ : Finset.Iic k, X₁),
      (M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁) k h).map r =
        M₂.histStepKernel μ₂ (MarkovAdversary.toHistory τ₂) k (fun i ↦ r (h i)) := by
    intro k h
    let x₁ : X₁ := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hr_meas hB,
      M₁.histStepKernel_apply_set μ₁ (MarkovAdversary.toHistory τ₁) k h (hr_meas hB),
      M₂.histStepKernel_apply_set μ₂ (MarkovAdversary.toHistory τ₂) k _ hB]
    have hμ₁_dirac : μ₁ k x₁ = Measure.dirac (u₁ k x₁) := rfl
    have hμ₂_dirac : μ₂ k (r x₁) = Measure.dirac (u₂ k (r x₁)) := rfl
    have hmeas₁ : Measurable (fun p : U₁ × V₁ ↦ M₁.kernel ((x₁, p.1), p.2) (r ⁻¹' B)) :=
      (M₁.kernel.measurable_coe (hr_meas hB)).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hmeas₂ : Measurable (fun p : U₂ × V₂ ↦ M₂.kernel ((r x₁, p.1), p.2) B) :=
      (M₂.kernel.measurable_coe hB).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have : SFinite (μ₁ k x₁) := inferInstance
    have : SFinite (μ₂ k (r x₁)) := inferInstance
    have : IsProbabilityMeasure (MarkovAdversary.toHistory τ₁ k h) :=
      (instIsMarkovKernelMarkovAdversaryToHistory τ₁ k).isProbabilityMeasure h
    have : IsProbabilityMeasure (MarkovAdversary.toHistory τ₂ k (fun i ↦ r (h i))) :=
      (instIsMarkovKernelMarkovAdversaryToHistory τ₂ k).isProbabilityMeasure _
    rw [MeasureTheory.lintegral_prod _ hmeas₁.aemeasurable, hμ₁_dirac,
      lintegral_dirac' _ hmeas₁.lintegral_prod_right', MarkovAdversary.toHistory_apply,
      MeasureTheory.lintegral_prod _ hmeas₂.aemeasurable, hμ₂_dirac,
      lintegral_dirac' _ hmeas₂.lintegral_prod_right', MarkovAdversary.toHistory_apply]
    have hker_v₂ : Measurable (fun v₂ : V₂ ↦ M₂.kernel ((r x₁, u₂ k (r x₁)), v₂) B) :=
      hmeas₂.comp measurable_prodMk_left
    dsimp only [τ₂]
    rw [Kernel.lintegral_mapUnivProd (τ₁_pull k) _ _ (r x₁) hker_v₂]
    have hpull_eq : τ₁_pull k (r x₁) = τ₁ k x₁ := by
      dsimp only [τ₁_pull]
      rw [Kernel.comap_apply, hg_inv x₁]
    have hpull_um : (τ₁_pull k (r x₁)).toUniversallyMeasurable =
        (τ₁ k x₁).toUniversallyMeasurable := by
      refine eq_toUniversallyMeasurable_of_forall_measurableSet fun s hs ↦ ?_
      rw [toUniversallyMeasurable_apply_of_measurableSet _ hs, hpull_eq]
    have hcomp_v₁ : @Measurable V₁ ℝ≥0∞ (universallyMeasurable V₁) inferInstance
        (fun v₁ : V₁ ↦ M₂.kernel ((r x₁, u₂ k (r x₁)), φ_v k (g (r x₁), v₁)) B) := by
      have harg :=
        (@measurable_prodMk_left X₁ V₁ inferInstance inferInstance (g (r x₁))).universallyMeasurable
      exact hker_v₂.comp ((hφ_v_univ k).comp harg)
    rw [hpull_um, lintegral_toUniversallyMeasurable (τ₁ k x₁) hcomp_v₁]
    refine lintegral_congr fun v₁ ↦ ?_
    rw [hg_inv x₁, ← Measure.map_apply hr_meas hB, hφ_v_eq k x₁ v₁]
  let mapR : (ℕ → X₁) → (ℕ → X₂) := fun x n ↦ r (x n)
  have hmapR : Measurable mapR :=
    measurable_pi_iff.mpr fun n ↦ hr_meas.comp (measurable_pi_apply n)
  have htraj : (M₁.trajMeasure μ₁ τ₁).map mapR = M₂.trajMeasure μ₂ τ₂ :=
    @Kernel.univTrajMeasure_map_eq (fun _ : ℕ ↦ X₁) (fun _ : ℕ ↦ X₂) _ _ _ _
      M₁.initState.1 M₁.initState.2 M₂.initState.1 M₂.initState.2
      (M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M₁ μ₁ _ k)
      (M₂.histStepKernel μ₂ (MarkovAdversary.toHistory τ₂))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M₂ μ₂ _ k)
      (fun _ ↦ r) (fun _ ↦ hr_meas) hinit hstep
  have hlabel_comp : M₁.labelTraj = M₂.labelTraj ∘ mapR := by
    funext x m
    exact hPASR.2.2.2 (x m) (r (x m)) (relFun_mem R hPASR.1 (x m))
  have hlabel_eq : M₁.labelTrajMeasure μ₁ τ₁ = M₂.labelTrajMeasure μ₂ τ₂ := by
    rw [RMDP.labelTrajMeasure_def, RMDP.labelTrajMeasure_def, hlabel_comp,
      ← Measure.map_map (M₂.measurable_labelTraj hM₂_label) hmapR]
    exact congrArg (Measure.map M₂.labelTraj) htraj
  refine ⟨τ₂, hτ₂_markov, hlabel_eq, fun φ hφ ↦ ?_⟩
  rw [← M₂.labelTrajMeasure_apply μ₂ τ₂ hM₂_label hφ,
    ← M₁.labelTrajMeasure_apply μ₁ τ₁ hM₁_label hφ, hlabel_eq]

/-- Worst-case infimum inequality over **Markov adversaries** on both sides when
`relFun R hPASR.1` admits a Borel measurable left inverse. -/
theorem pasr_policy_refinement_markov_of_leftInverse_iInf {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel] (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel] (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (g : X₂ → X₁) (hg_meas : Measurable g) (hg_inv : Function.LeftInverse g (relFun R hPASR.1))
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁)
    {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    (⨅ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ {x | M₂.labelTraj x ∈ φ}) ≤
    (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ {x | M₁.labelTraj x ∈ φ}) := by
  refine le_iInf₂ fun τ₁ hτ₁ ↦ ?_
  obtain ⟨τ₂, hτ₂, _, heq⟩ :=
    pasr_policy_refinement_markov_of_leftInverse M₁ hM₁_label M₂ hM₂_label hR_meas hPASR g
      hg_meas hg_inv u₂ hu₂ u₁ hu₁ hint τ₁
  exact (iInf₂_le τ₂ hτ₂).trans (le_of_eq (heq φ hφ))

end LeftInvertibleMarkovRefinement

/-! ### One-Step Markov-Adversary Refinement on Arbitrary Polish PASRs -/

section OneStepMarkovRefinement

/-- A one-step label trajectory event `{ω | (ω 0, ω 1) ∈ ψ}` determined by the initial pair
of label observations. -/
@[expose]
def oneStepLabelEvent {L : Type*} (ψ : Set (Set L × Set L)) : Set (ℕ → Set L) :=
  {ω | (ω 0, ω 1) ∈ ψ}

theorem oneStepLabelEvent_def {L : Type*} (ψ : Set (Set L × Set L)) :
    oneStepLabelEvent ψ = {ω | (ω 0, ω 1) ∈ ψ} :=
  rfl

@[simp]
theorem mem_oneStepLabelEvent {L : Type*} (ψ : Set (Set L × Set L)) (ω : ℕ → Set L) :
    ω ∈ oneStepLabelEvent ψ ↔ (ω 0, ω 1) ∈ ψ :=
  Iff.rfl

theorem measurableSet_oneStepLabelEvent {L : Type*} {ψ : Set (Set L × Set L)}
    (hψ : MeasurableSet ψ) :
    MeasurableSet (oneStepLabelEvent ψ) :=
  hψ.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

/-- Evaluation of `M.trajMeasure μ τ` on any measurable initial-step state-pair event
`{x | (x 0, x 1) ∈ S}`. -/
theorem RMDP.trajMeasure_pair_zero_one_apply {X U V L : Type*} [MeasurableSpace X]
    [CountablyGenerated X] [MeasurableSpace U] [MeasurableSpace V]
    (M : RMDP X U V L) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    {S : Set (X × X)} (hS : MeasurableSet S) :
    M.trajMeasure μ τ {x | (x 0, x 1) ∈ S} =
      ∫⁻ x₀, (∫⁻ p : U × V, M.kernel ((x₀, p.1), p.2) {x' | (x₀, x') ∈ S}
        ∂((μ 0 x₀).prod (τ 0 x₀))) ∂M.initState.1 := by
  let P := M.trajMeasure μ τ
  have : IsProbabilityMeasure M.initState.1 := M.initState.2
  let e₀ : (Π _ : Finset.Iic 0, X) ≃ᵐ X := MeasurableEquiv.piUnique _
  have hproj_eq : (fun x : ℕ → X ↦ (x 0, x 1)) =
      (Prod.map e₀ id) ∘ (fun x : ℕ → X ↦ (Preorder.frestrictLe 0 x, x 1)) := by
    ext x <;> rfl
  have hpair_meas : Measurable (fun x : ℕ → X ↦ (Preorder.frestrictLe 0 x, x 1)) :=
    (Preorder.measurable_frestrictLe 0).prodMk (measurable_pi_apply 1)
  have hprod_meas : Measurable (Prod.map (e₀ : (Π _ : Finset.Iic 0, X) → X) (id : X → X)) :=
    e₀.measurable.prodMap measurable_id
  have hstep0 := @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ X) _ _
    M.initState.1 M.initState.2 (M.histStepKernel μ (MarkovAdversary.toHistory τ))
    (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k) 0
  have hP0 : P.map (Preorder.frestrictLe 0) = M.initState.1.map e₀.symm := by
    have h0 : Preorder.frestrictLe (π := fun _ : ℕ ↦ X) 0 = e₀.symm ∘ (fun x ↦ x 0) := by
      ext x i
      have : i = default := Subsingleton.elim _ _
      subst this; simp [e₀, Preorder.frestrictLe_apply]; rfl
    have hP_zero : P.map (fun x ↦ x 0) = M.initState.1 :=
      @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ X) _ _ M.initState.1 M.initState.2
        (M.histStepKernel μ (MarkovAdversary.toHistory τ))
        (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ _ k)
    rw [h0, ← Measure.map_map e₀.symm.measurable (measurable_pi_apply 0), hP_zero]
  let S₀ : Set ((Π _ : Finset.Iic 0, X) × X) := (Prod.map e₀ id) ⁻¹' S
  have hS₀ : MeasurableSet S₀ := hprod_meas hS
  have hstep0' :
      (P.map (Preorder.frestrictLe 0)).univCompProd
        (M.histStepKernel μ (MarkovAdversary.toHistory τ) 0) =
      P.map (fun x ↦ (Preorder.frestrictLe 0 x, x 1)) := hstep0
  change P ((fun x : ℕ → X ↦ (x 0, x 1)) ⁻¹' S) = _
  let g_eval : (Π _ : Finset.Iic 0, X) → ℝ≥0∞ := fun h ↦
    M.histStepKernel μ (MarkovAdversary.toHistory τ) 0 h (Prod.mk h ⁻¹' S₀)
  have hg_eval_univ : @Measurable (Π _ : Finset.Iic 0, X) ℝ≥0∞
      (universallyMeasurable _) inferInstance g_eval :=
    @Kernel.measurable_kernel_prodMk_left (Π _ : Finset.Iic 0, X) X
      (universallyMeasurable _) _ _ _ S₀
      ((sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable _)))
        le_sup_right) _ hS₀)
  rw [hproj_eq, preimage_comp, ← Measure.map_apply hpair_meas hS₀, ← hstep0',
    Measure.univCompProd_apply _ _ hS₀]
  change ∫⁻ a, g_eval a ∂(P.map (Preorder.frestrictLe 0)).toUniversallyMeasurable = _
  rw [lintegral_toUniversallyMeasurable (P.map (Preorder.frestrictLe 0)) hg_eval_univ,
    hP0, MeasureTheory.lintegral_map'
      (aemeasurable_of_measurable_universallyMeasurable hg_eval_univ (M.initState.1.map e₀.symm))
      e₀.symm.measurable.aemeasurable]
  refine lintegral_congr fun x₀ ↦ ?_
  have he₀_idx : e₀.symm x₀ ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = x₀ := rfl
  have hslice_eq : Prod.mk (e₀.symm x₀) ⁻¹' S₀ = {x' : X | (x₀, x') ∈ S} := by
    ext x'
    simp only [S₀, mem_preimage, Prod.map_apply, id_eq, MeasurableEquiv.apply_symm_apply,
      Set.mem_ofPred_eq]
  have hslice_meas : MeasurableSet {x' : X | (x₀, x') ∈ S} := measurable_prodMk_left hS
  dsimp only [g_eval]
  rw [hslice_eq, M.histStepKernel_apply_set μ (MarkovAdversary.toHistory τ) 0 _ hslice_meas,
    he₀_idx, MarkovAdversary.toHistory_apply, he₀_idx]

/-- **One-step Markov-adversary policy refinement on arbitrary Polish PASRs**: without assuming
left-invertibility of `r` or finiteness of `X₂`, for any measurable one-step label event
`oneStepLabelEvent ψ` and any concrete Markov adversary `τ₁`, disintegrating the initial joint
law yields a **Markov adversary** `τ₂` for `M₂` achieving the exact same satisfaction
probability. -/
theorem pasr_policy_refinement_markov_oneStep {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel] (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel] (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁)
    (τ₁ : MarkovAdversary X₁ V₁) [∀ k, IsMarkovKernel (τ₁ k)]
    {ψ : Set (Set L × Set L)} (hψ : MeasurableSet ψ) :
    ∃ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
          {x | M₂.labelTraj x ∈ oneStepLabelEvent ψ} =
        M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
          {x | M₁.labelTraj x ∈ oneStepLabelEvent ψ} := by
  let r : X₁ → X₂ := relFun R hPASR.1
  have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPASR.1
  let μ₁ := MarkovPolicy.deterministic u₁ hu₁
  let μ₂ := MarkovPolicy.deterministic u₂ hu₂
  have : IsProbabilityMeasure M₁.initState.1 := M₁.initState.2
  have : IsProbabilityMeasure M₂.initState.1 := M₂.initState.2
  have hX₁ : Nonempty X₁ := Measure.nonempty_of_neZero M₁.initState.1
  obtain ⟨φ_v, hφ_v_univ, hφ_v_eq⟩ :=
    exists_univMeasurable_pasr_disturb_selector M₁ M₂ hR_meas hPASR u₂ hu₂ u₁ hu₁ hint
  let ρ₀ : Measure (X₂ × X₁) := M₁.initState.1.map (fun x₁ ↦ (r x₁, x₁))
  have hρ₀_proj : Measurable (fun x₁ : X₁ ↦ (r x₁, x₁)) := hr_meas.prodMk measurable_id
  have hρ₀_prob : IsProbabilityMeasure ρ₀ :=
    ⟨by rw [Measure.map_apply hρ₀_proj MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let γ₀ : Kernel X₂ X₁ := @Measure.condKernel X₂ X₁ _ _ _ hX₁ ρ₀ inferInstance
  have hγ₀_markov : IsMarkovKernel γ₀ :=
    @Measure.instIsMarkovKernelCondKernel X₂ X₁ _ _ _ hX₁ ρ₀ inferInstance
  let τ₁_step₀ : Kernel[universallyMeasurable X₁] X₁ (X₁ × V₁) :=
    @Kernel.mapUnivProd X₁ V₁ (X₁ × V₁) _ _ _ (τ₁ 0) _
      (fun p : X₁ × V₁ ↦ p) (measurable_id.mono (le_universallyMeasurable _) le_rfl)
  have hτ₁_step₀_markov : IsMarkovKernel τ₁_step₀ :=
    Kernel.instIsMarkovKernelMapUnivProd (τ₁ 0) _
      (measurable_id.mono (le_universallyMeasurable _) le_rfl)
  let Γ₀ : Kernel[universallyMeasurable X₂] X₂ (X₁ × V₁) :=
    Kernel.compUniv γ₀ τ₁_step₀
  have hΓ₀_markov : IsMarkovKernel Γ₀ :=
    @Kernel.instIsMarkovKernelCompUniv X₂ X₁ (X₁ × V₁) _ _ _ γ₀ hγ₀_markov τ₁_step₀
      hτ₁_step₀_markov
  let τ₂_0 : Kernel[universallyMeasurable X₂] X₂ V₂ :=
    Kernel.mapUnivProd Γ₀ (fun q : X₂ × (X₁ × V₁) ↦ φ_v 0 q.2)
      ((hφ_v_univ 0).comp measurable_snd.universallyMeasurable)
  have hτ₂_0_markov : IsMarkovKernel τ₂_0 :=
    Kernel.instIsMarkovKernelMapUnivProd Γ₀ _ _
  let τ₂ : MarkovAdversary X₂ V₂ := fun _ ↦ τ₂_0
  have hτ₂_markov (k : ℕ) : IsMarkovKernel (τ₂ k) := hτ₂_0_markov
  have hρ₀_fst : ρ₀.fst = M₂.initState.1 := by
    rw [Measure.fst]
    dsimp only [ρ₀]
    rw [Measure.map_map measurable_fst hρ₀_proj]
    exact liftedRel_map_eq hPASR.1 hr_meas hPASR.2.1
  have hdisint : M₂.initState.1 ⊗ₘ γ₀ = ρ₀ := by
    rw [← hρ₀_fst]
    exact @Measure.disintegrate X₂ X₁ _ _ ρ₀ γ₀
      (@Measure.condKernel.instIsCondKernel X₂ X₁ _ _ _ hX₁ ρ₀ inferInstance)
  have hae_r : ∀ᵐ x₂ ∂M₂.initState.1, ∀ᵐ x₁ ∂(γ₀ x₂), r x₁ = x₂ := by
    let E₀ : Set (X₂ × X₁) := {q | r q.2 = q.1}
    have hE₀_meas : MeasurableSet E₀ :=
      measurableSet_diagonal.preimage ((hr_meas.comp measurable_snd).prodMk measurable_fst)
    have hρ₀_Ec : ρ₀ E₀ᶜ = 0 := by
      dsimp only [ρ₀]
      rw [Measure.map_apply hρ₀_proj hE₀_meas.compl]
      have hempty : (fun x₁ : X₁ ↦ (r x₁, x₁)) ⁻¹' E₀ᶜ = ∅ := by
        ext x₁; simp [E₀]
      rw [hempty, measure_empty]
    rw [← hdisint, Measure.compProd_apply hE₀_meas.compl] at hρ₀_Ec
    have hae_zero := (lintegral_eq_zero_iff
      ((γ₀).measurable_kernel_prodMk_left hE₀_meas.compl)).mp hρ₀_Ec
    filter_upwards [hae_zero] with x₂ hx₂
    rw [ae_iff]
    change γ₀ x₂ (Prod.mk x₂ ⁻¹' E₀ᶜ) = 0
    exact hx₂
  let S₁ : Set (X₁ × X₁) := {p | (M₁.label p.1, M₁.label p.2) ∈ ψ}
  let S₂ : Set (X₂ × X₂) := {p | (M₂.label p.1, M₂.label p.2) ∈ ψ}
  have hS₁ : MeasurableSet S₁ :=
    hψ.preimage ((hM₁_label.comp measurable_fst).prodMk (hM₁_label.comp measurable_snd))
  have hS₂ : MeasurableSet S₂ :=
    hψ.preimage ((hM₂_label.comp measurable_fst).prodMk (hM₂_label.comp measurable_snd))
  have hpre_S : ∀ x₁ x'₁ : X₁, ((r x₁, r x'₁) ∈ S₂) ↔ ((x₁, x'₁) ∈ S₁) := by
    intro x₁ x'₁
    have hl1 : M₁.label x₁ = M₂.label (r x₁) :=
      hPASR.2.2.2 x₁ (r x₁) (relFun_mem R hPASR.1 x₁)
    have hl2 : M₁.label x'₁ = M₂.label (r x'₁) :=
      hPASR.2.2.2 x'₁ (r x'₁) (relFun_mem R hPASR.1 x'₁)
    simp only [S₁, S₂, Set.mem_ofPred_eq, hl1, hl2]
  have hev₁ : {x : ℕ → X₁ | M₁.labelTraj x ∈ oneStepLabelEvent ψ} = {x | (x 0, x 1) ∈ S₁} := rfl
  have hev₂ : {x : ℕ → X₂ | M₂.labelTraj x ∈ oneStepLabelEvent ψ} = {x | (x 0, x 1) ∈ S₂} := rfl
  refine ⟨τ₂, hτ₂_markov, ?_⟩
  rw [hev₁, hev₂, RMDP.trajMeasure_pair_zero_one_apply M₁ μ₁ τ₁ hS₁,
    RMDP.trajMeasure_pair_zero_one_apply M₂ μ₂ τ₂ hS₂]
  let g_pair : X₂ × X₁ → ℝ≥0∞ := fun q ↦
    ∫⁻ v₁, M₂.kernel ((q.1, u₂ 0 q.1), φ_v 0 (q.2, v₁)) {y' | (q.1, y') ∈ S₂} ∂(τ₁ 0 q.2)
  have hg_pair_univ : @Measurable (X₂ × X₁) ℝ≥0∞ (universallyMeasurable (X₂ × X₁))
      inferInstance g_pair := by
    let Z := (X₂ × X₁) × V₁
    let g_eval : Z → (X₂ × U₂) × V₂ := fun z ↦ ((z.1.1, u₂ 0 z.1.1), φ_v 0 (z.1.2, z.2))
    have hg_eval_univ : @Measurable Z ((X₂ × U₂) × V₂) (universallyMeasurable Z)
        inferInstance g_eval := by
      have hx₂ : @Measurable Z X₂ (universallyMeasurable Z) inferInstance (fun z ↦ z.1.1) :=
        measurable_fst.fst.mono (le_universallyMeasurable _) le_rfl
      have hu₂_m : @Measurable Z U₂ (universallyMeasurable Z) inferInstance
          (fun z ↦ u₂ 0 z.1.1) :=
        (hu₂ 0).comp (measurable_to_universallyMeasurable_iff.mpr hx₂)
      have hxv : @Measurable Z (X₁ × V₁) (universallyMeasurable Z) inferInstance
          (fun z ↦ (z.1.2, z.2)) :=
        (measurable_fst.snd.mono (le_universallyMeasurable _) le_rfl).prodMk
          (measurable_snd.mono (le_universallyMeasurable _) le_rfl)
      have hv₂_m : @Measurable Z V₂ (universallyMeasurable Z) inferInstance
          (fun z ↦ φ_v 0 (z.1.2, z.2)) :=
        (hφ_v_univ 0).comp (measurable_to_universallyMeasurable_iff.mpr hxv)
      exact (hx₂.prodMk hu₂_m).prodMk hv₂_m
    let κ_det : Kernel[universallyMeasurable Z] Z ((X₂ × U₂) × V₂) :=
      @Kernel.deterministic Z ((X₂ × U₂) × V₂) (universallyMeasurable Z) inferInstance
        g_eval hg_eval_univ
    let η_ker : Kernel (Z × ((X₂ × U₂) × V₂)) X₂ := M₂.kernel.comap Prod.snd measurable_snd
    let K_comp : Kernel[universallyMeasurable Z] Z X₂ := Kernel.univCompKernel κ_det η_ker
    let S_lift : Set (Z × X₂) := {w | (w.1.1.1, w.2) ∈ S₂}
    have hS_lift_meas : MeasurableSet S_lift :=
      hS₂.preimage (measurable_fst.fst.fst.prodMk measurable_snd)
    let inner : Z → ℝ≥0∞ := fun z ↦
      M₂.kernel ((z.1.1, u₂ 0 z.1.1), φ_v 0 (z.1.2, z.2)) {y' | (z.1.1, y') ∈ S₂}
    have hinner_eq : (fun z : Z ↦ K_comp z {y' | (z, y') ∈ S_lift}) = inner := by
      funext z
      dsimp only [K_comp, S_lift]
      rw [Kernel.univCompKernel_apply]
      let η_slice := η_ker.comap (fun p ↦ (z, p)) measurable_prodMk_left
      have hκ_det : κ_det z = Measure.dirac (g_eval z) := rfl
      have hpre_eq : {y' : X₂ | (z, y') ∈ {w : Z × X₂ | (w.1.1.1, w.2) ∈ S₂}} =
          {y' : X₂ | (z.1.1, y') ∈ S₂} := rfl
      change (κ_det z).bind η_slice {y' | (z, y') ∈ S_lift} = inner z
      rw [hpre_eq, hκ_det, Measure.dirac_bind η_slice.measurable]
      simp only [η_slice, η_ker, Kernel.comap_apply, g_eval, inner]
    have hinner_univ : @Measurable Z ℝ≥0∞ (universallyMeasurable Z) inferInstance inner := by
      rw [← hinner_eq]
      exact Kernel.measurable_universallyMeasurable_prodMk_apply K_comp
        hS_lift_meas.universallyMeasurableSet
    let τ₁_base : Kernel[universallyMeasurable (X₂ × X₁)] (X₂ × X₁) V₁ :=
      @Kernel.comap X₁ V₁ (universallyMeasurable X₁) inferInstance
        (X₂ × X₁) (universallyMeasurable _) (τ₁ 0) Prod.snd measurable_snd.universallyMeasurable
    have hτ₁_base_markov : IsMarkovKernel τ₁_base :=
      ⟨fun q ↦ by
        dsimp only [τ₁_base]; rw [Kernel.comap_apply]
        exact (‹∀ k, IsMarkovKernel (τ₁ k)› 0).isProbabilityMeasure q.2⟩
    have hg_pair_eq : (fun q : X₂ × X₁ ↦
        ∫⁻ v₁, inner (q, v₁) ∂(τ₁_base q).toUniversallyMeasurable) = g_pair := by
      funext q
      have hτ_q : τ₁_base q = τ₁ 0 q.2 := by
        dsimp only [τ₁_base]; exact Kernel.comap_apply (τ₁ 0) _ q
      have hτ_um : (τ₁_base q).toUniversallyMeasurable = (τ₁ 0 q.2).toUniversallyMeasurable := by
        refine eq_toUniversallyMeasurable_of_forall_measurableSet fun s hs ↦ ?_
        rw [toUniversallyMeasurable_apply_of_measurableSet _ hs, hτ_q]
      have hinner_slice : @Measurable V₁ ℝ≥0∞ (universallyMeasurable V₁) inferInstance
          (fun v₁ : V₁ ↦ inner (q, v₁)) :=
        hinner_univ.comp
          (@measurable_prodMk_left (X₂ × X₁) V₁ inferInstance inferInstance q).universallyMeasurable
      rw [hτ_um, lintegral_toUniversallyMeasurable (τ₁ 0 q.2) hinner_slice]
    rw [← hg_pair_eq]
    exact Kernel.measurable_lintegral_univ_kernel_univ τ₁_base hinner_univ
  have hRHS_eq :
      (∫⁻ x₁, (∫⁻ p : U₁ × V₁, M₁.kernel ((x₁, p.1), p.2) {x'₁ | (x₁, x'₁) ∈ S₁}
        ∂((μ₁ 0 x₁).prod (τ₁ 0 x₁))) ∂M₁.initState.1) =
      ∫⁻ q, g_pair q ∂ρ₀ := by
    have hstep1 (x₁ : X₁) :
        (∫⁻ p : U₁ × V₁, M₁.kernel ((x₁, p.1), p.2) {x'₁ | (x₁, x'₁) ∈ S₁}
          ∂((μ₁ 0 x₁).prod (τ₁ 0 x₁))) = g_pair (r x₁, x₁) := by
      have hslice₁ : MeasurableSet {x'₁ : X₁ | (x₁, x'₁) ∈ S₁} := measurable_prodMk_left hS₁
      have hmeas_uv : Measurable (fun p : U₁ × V₁ ↦
          M₁.kernel ((x₁, p.1), p.2) {x'₁ | (x₁, x'₁) ∈ S₁}) :=
        (M₁.kernel.measurable_coe hslice₁).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have : SFinite (μ₁ 0 x₁) := inferInstance
      have : IsProbabilityMeasure (τ₁ 0 x₁) :=
        (‹∀ k, IsMarkovKernel (τ₁ k)› 0).isProbabilityMeasure x₁
      have hμ₁_dirac : μ₁ 0 x₁ = Measure.dirac (u₁ 0 x₁) := rfl
      rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable, hμ₁_dirac,
        lintegral_dirac' _ hmeas_uv.lintegral_prod_right']
      refine lintegral_congr fun v₁ ↦ ?_
      have hslice₂ : MeasurableSet {y' : X₂ | (r x₁, y') ∈ S₂} := measurable_prodMk_left hS₂
      have hpre_eq : {x'₁ : X₁ | (x₁, x'₁) ∈ S₁} = r ⁻¹' {y' : X₂ | (r x₁, y') ∈ S₂} := by
        ext x'₁; exact (hpre_S x₁ x'₁).symm
      rw [hpre_eq, ← Measure.map_apply hr_meas hslice₂, hφ_v_eq 0 x₁ v₁]
    simp_rw [hstep1]
    change ∫⁻ x₁, (g_pair ∘ fun x₁ ↦ (r x₁, x₁)) x₁ ∂M₁.initState.1 = _
    dsimp only [ρ₀]
    exact (MeasureTheory.lintegral_map'
      (aemeasurable_of_measurable_universallyMeasurable hg_pair_univ _)
      hρ₀_proj.aemeasurable).symm
  have hLHS_ae :
      (fun x₂ : X₂ ↦ ∫⁻ p : U₂ × V₂, M₂.kernel ((x₂, p.1), p.2) {y' | (x₂, y') ∈ S₂}
        ∂((μ₂ 0 x₂).prod (τ₂ 0 x₂))) =ᵐ[M₂.initState.1]
      fun x₂ ↦ ∫⁻ x₁, g_pair (x₂, x₁) ∂(γ₀ x₂) := by
    filter_upwards [hae_r] with x₂ hx₂
    have hslice₂ : MeasurableSet {y' : X₂ | (x₂, y') ∈ S₂} := measurable_prodMk_left hS₂
    have hmeas_uv : Measurable (fun p : U₂ × V₂ ↦
        M₂.kernel ((x₂, p.1), p.2) {y' | (x₂, y') ∈ S₂}) :=
      (M₂.kernel.measurable_coe hslice₂).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have : SFinite (μ₂ 0 x₂) := inferInstance
    have : IsProbabilityMeasure (τ₂ 0 x₂) := (hτ₂_markov 0).isProbabilityMeasure x₂
    have hμ₂_dirac : μ₂ 0 x₂ = Measure.dirac (u₂ 0 x₂) := rfl
    rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable, hμ₂_dirac,
      lintegral_dirac' _ hmeas_uv.lintegral_prod_right']
    have hker_v₂ : Measurable (fun v₂ : V₂ ↦
        M₂.kernel ((x₂, u₂ 0 x₂), v₂) {y' | (x₂, y') ∈ S₂}) :=
      hmeas_uv.comp measurable_prodMk_left
    change ∫⁻ v₂, M₂.kernel ((x₂, u₂ 0 x₂), v₂) {y' | (x₂, y') ∈ S₂} ∂(τ₂_0 x₂) = _
    dsimp only [τ₂_0]
    rw [Kernel.lintegral_mapUnivProd Γ₀ _ _ x₂ hker_v₂]
    have hcomp_univ : @Measurable (X₁ × V₁) ℝ≥0∞ (universallyMeasurable (X₁ × V₁)) inferInstance
        (fun q : X₁ × V₁ ↦ M₂.kernel ((x₂, u₂ 0 x₂), φ_v 0 q) {y' | (x₂, y') ∈ S₂}) :=
      hker_v₂.comp (hφ_v_univ 0)
    dsimp only [Γ₀]
    rw [Kernel.lintegral_compUniv_univ γ₀ τ₁_step₀ x₂ hcomp_univ]
    have houter_univ : @Measurable X₁ ℝ≥0∞ (universallyMeasurable X₁) inferInstance
        (fun b : X₁ ↦ ∫⁻ c : X₁ × V₁,
          M₂.kernel ((x₂, u₂ 0 x₂), φ_v 0 c) {y' | (x₂, y') ∈ S₂}
            ∂(τ₁_step₀ b).toUniversallyMeasurable) :=
      Kernel.measurable_lintegral_univ_kernel_univ τ₁_step₀
        (g := fun p : X₁ × (X₁ × V₁) ↦
          M₂.kernel ((x₂, u₂ 0 x₂), φ_v 0 p.2) {y' | (x₂, y') ∈ S₂})
        (hcomp_univ.comp measurable_snd.universallyMeasurable)
    refine (lintegral_toUniversallyMeasurable (γ₀ x₂) houter_univ).trans (lintegral_congr_ae ?_)
    filter_upwards [hx₂] with x₁ _
    dsimp only [τ₁_step₀]
    have hcomp_v₁ : @Measurable V₁ ℝ≥0∞ (universallyMeasurable V₁) inferInstance
        (fun v₁ : V₁ ↦ M₂.kernel ((x₂, u₂ 0 x₂), φ_v 0 (x₁, v₁)) {y' | (x₂, y') ∈ S₂}) :=
      hcomp_univ.comp
        ((@measurable_prodMk_left X₁ V₁ inferInstance inferInstance x₁).universallyMeasurable)
    rw [Kernel.lintegral_mapUnivProd_univ (τ₁ 0) _ _ x₁ hcomp_univ,
      lintegral_toUniversallyMeasurable (τ₁ 0 x₁) hcomp_v₁]
  rw [hRHS_eq, ← hdisint, lintegral_congr_ae hLHS_ae]
  have hae_g_pair : AEMeasurable g_pair (M₂.initState.1 ⊗ₘ γ₀) :=
    aemeasurable_of_measurable_universallyMeasurable hg_pair_univ (M₂.initState.1 ⊗ₘ γ₀)
  have hae_slice : ∀ᵐ x₂ ∂M₂.initState.1,
      (fun x₁ ↦ g_pair (x₂, x₁)) =ᵐ[γ₀ x₂] fun x₁ ↦ hae_g_pair.mk g_pair (x₂, x₁) :=
    Measure.ae_ae_of_ae_compProd hae_g_pair.ae_eq_mk
  have h_rhs_ae_mk :
      (fun x₂ ↦ ∫⁻ x₁, hae_g_pair.mk g_pair (x₂, x₁) ∂(γ₀ x₂)) =ᵐ[M₂.initState.1]
        fun x₂ ↦ ∫⁻ x₁, g_pair (x₂, x₁) ∂(γ₀ x₂) := by
    filter_upwards [hae_slice] with x₂ hh₂
    exact lintegral_congr_ae hh₂.symm
  rw [lintegral_congr_ae hae_g_pair.ae_eq_mk,
    Measure.lintegral_compProd hae_g_pair.measurable_mk]
  exact lintegral_congr_ae h_rhs_ae_mk.symm

/-- Worst-case infimum inequality over **Markov adversaries** on both sides for arbitrary
Polish RMDPs and measurable one-step label events `oneStepLabelEvent ψ`. -/
theorem pasr_policy_refinement_markov_oneStep_iInf {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel] (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel] (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁)
    {ψ : Set (Set L × Set L)} (hψ : MeasurableSet ψ) :
    (⨅ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
        {x | M₂.labelTraj x ∈ oneStepLabelEvent ψ}) ≤
    (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
        {x | M₁.labelTraj x ∈ oneStepLabelEvent ψ}) := by
  refine le_iInf₂ fun τ₁ hτ₁ ↦ ?_
  obtain ⟨τ₂, hτ₂, heq⟩ :=
    pasr_policy_refinement_markov_oneStep M₁ hM₁_label M₂ hM₂_label hR_meas hPASR u₂ hu₂ u₁ hu₁
      hint τ₁ hψ
  exact (iInf₂_le τ₂ hτ₂).trans (le_of_eq heq)

private def leftInvEmbed : Bool → Fin 3 :=
  fun b ↦ if b then (1 : Fin 3) else 0

private noncomputable def leftInvInit₁ : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private noncomputable def leftInvInit₂ : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private noncomputable def leftInvStep₁ (p : (Bool × Bool) × Bool) : Measure Bool :=
  if xor p.1.1 (xor p.1.2 p.2) then
    (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
  else
    (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true

private noncomputable def leftInvStep₂ (p : (Fin 3 × Bool) × Bool) : Measure (Fin 3) :=
  if xor (p.1.1 == 1) (xor p.1.2 p.2) then
    (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1
  else
    (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_leftInvInit₁ : IsProbabilityMeasure leftInvInit₁ := by
  refine ⟨?_⟩
  simp only [leftInvInit₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma isProbabilityMeasure_leftInvInit₂ : IsProbabilityMeasure leftInvInit₂ := by
  refine ⟨?_⟩
  simp only [leftInvInit₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma isProbabilityMeasure_leftInvStep₁ (p : (Bool × Bool) × Bool) :
    IsProbabilityMeasure (leftInvStep₁ p) := by
  refine ⟨?_⟩
  unfold leftInvStep₁
  split_ifs <;>
    · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.add_div]
      norm_num1
      exact ENNReal.div_self (a := 4) (by simp) (by simp)

private lemma isProbabilityMeasure_leftInvStep₂ (p : (Fin 3 × Bool) × Bool) :
    IsProbabilityMeasure (leftInvStep₂ p) := by
  refine ⟨?_⟩
  unfold leftInvStep₂
  split_ifs <;>
    · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.add_div]
      norm_num1
      exact ENNReal.div_self (a := 4) (by simp) (by simp)

private lemma leftInvInit₁_map : leftInvInit₁.map leftInvEmbed = leftInvInit₂ := by
  have hm : Measurable leftInvEmbed := measurable_of_countable _
  rw [leftInvInit₁, leftInvInit₂, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac, Measure.map_dirac]
  · rfl
  · exact hm.aemeasurable
  · exact hm.aemeasurable

private lemma leftInvStep₁_map (b u v : Bool) :
    (leftInvStep₁ ((b, u), v)).map leftInvEmbed = leftInvStep₂ ((leftInvEmbed b, u), v) := by
  have hm : Measurable leftInvEmbed := measurable_of_countable _
  have hcond : ((leftInvEmbed b == (1 : Fin 3))) = b := by cases b <;> rfl
  unfold leftInvStep₁ leftInvStep₂
  rw [hcond]
  split_ifs <;>
    · rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac, Measure.map_dirac]
      · rfl
      · exact hm.aemeasurable
      · exact hm.aemeasurable

private noncomputable def leftInvRMDP₁ : RMDP Bool Bool Bool Bool where
  initState := ⟨leftInvInit₁, isProbabilityMeasure_leftInvInit₁⟩
  kernel := ⟨leftInvStep₁, measurable_of_countable _⟩
  label := fun b ↦ {b}

private noncomputable def leftInvRMDP₂ : RMDP (Fin 3) Bool Bool Bool where
  initState := ⟨leftInvInit₂, isProbabilityMeasure_leftInvInit₂⟩
  kernel := ⟨leftInvStep₂, measurable_of_countable _⟩
  label := fun t ↦ {t == 1}

/-- Non-degenerate joint-hypothesis witness for `pasr_policy_refinement_markov_of_leftInverse_iInf`
instantiated on concrete non-singleton Polish Borel RMDPs `M₁ : RMDP Bool Bool Bool Bool` and
`M₂ : RMDP (Fin 3) Bool Bool Bool` related by the non-identity injective relation
`R := {p : Bool × Fin 3 | (if p.1 then (1 : Fin 3) else 0) = p.2}` with Borel left inverse
`g : Fin 3 → Bool := fun t ↦ t == 1`, nontrivial stochastic transition kernels, distinct state
labels, non-constant interface-compatible deterministic policies, and a nontrivial measurable
trajectory event `φ`. -/
theorem pasr_policy_refinement_markov_leftInverse_nonvacuous :
    let R : Set (Bool × Fin 3) := {p | (if p.1 then (1 : Fin 3) else 0) = p.2}
    let g : Fin 3 → Bool := fun t ↦ t == 1
    let u₂ : ℕ → Fin 3 → Bool := fun _ t ↦ t == 1
    let u₁ : ℕ → Bool → Bool := fun _ b ↦ b
    let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
    ∃ (M₁ : RMDP Bool Bool Bool Bool) (_ : IsMarkovKernel M₁.kernel)
      (M₂ : RMDP (Fin 3) Bool Bool Bool) (_ : IsMarkovKernel M₂.kernel)
      (_ : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
      (hu₂ : ∀ k, @Measurable (Fin 3) Bool
        (universallyMeasurable (Fin 3)) inferInstance (u₂ k))
      (hu₁ : ∀ k, @Measurable Bool Bool
        (universallyMeasurable Bool) inferInstance (u₁ k)),
      ¬ Subsingleton Bool ∧ ¬ Subsingleton (Fin 3) ∧
      (false, (0 : Fin 3)) ∈ R ∧ (true, (1 : Fin 3)) ∈ R ∧
      (false, (2 : Fin 3)) ∉ R ∧ (true, (2 : Fin 3)) ∉ R ∧
      M₁.label false = {false} ∧ M₁.label true = {true} ∧
      M₁.label false ≠ M₁.label true ∧
      M₂.label 0 = {false} ∧ M₂.label 1 = {true} ∧ M₂.label 2 = {false} ∧
      M₁.kernel ((false, false), false) {false} = 3 / 4 ∧
      M₁.kernel ((false, false), false) {true} = 1 / 4 ∧
      M₂.kernel ((0, false), false) {0} = 3 / 4 ∧
      M₂.kernel ((0, false), false) {1} = 1 / 4 ∧
      Measurable M₁.label ∧ Measurable M₂.label ∧
      Measurable g ∧ Function.LeftInverse g (relFun R hPASR.1) ∧
      IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁ ∧
      MeasurableSet φ ∧ φ.Nonempty ∧ φ ≠ Set.univ ∧
      (⨅ (τ₂ : MarkovAdversary (Fin 3) Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
          {x | M₂.labelTraj x ∈ φ}) ≤
      (⨅ (τ₁ : MarkovAdversary Bool Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
          {x | M₁.labelTraj x ∈ φ}) := by
  let R : Set (Bool × Fin 3) := {p | (if p.1 then (1 : Fin 3) else 0) = p.2}
  let g : Fin 3 → Bool := fun t ↦ t == 1
  let u₂ : ℕ → Fin 3 → Bool := fun _ t ↦ t == 1
  let u₁ : ℕ → Bool → Bool := fun _ b ↦ b
  let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
  have hM₁_ker : IsMarkovKernel leftInvRMDP₁.kernel :=
    ⟨fun p ↦ isProbabilityMeasure_leftInvStep₁ p⟩
  have hM₂_ker : IsMarkovKernel leftInvRMDP₂.kernel :=
    ⟨fun p ↦ isProbabilityMeasure_leftInvStep₂ p⟩
  have hM₁_label : Measurable leftInvRMDP₁.label := measurable_of_countable _
  have hM₂_label : Measurable leftInvRMDP₂.label := measurable_of_countable _
  have hR_meas : MeasurableSet R := MeasurableSet.of_discrete
  have hsingle : IsSingleValuedRel R := fun b ↦
    ⟨leftInvEmbed b, rfl, fun t ht ↦ ht.symm⟩
  have hrelFun : ∀ b : Bool, relFun R hsingle b = leftInvEmbed b := fun b ↦
    (eq_relFun_of_mem R hsingle (show (b, leftInvEmbed b) ∈ R from rfl)).symm
  have hPASR : IsPASR leftInvRMDP₁ leftInvRMDP₂ R := by
    refine ⟨hsingle, ?_, ?_, ?_⟩
    · have : IsProbabilityMeasure leftInvRMDP₁.initState.1 := leftInvRMDP₁.initState.2
      exact liftedRel_of_map_eq (measurable_of_countable _) leftInvInit₁_map (fun _ ↦ rfl)
    · intro b t hbt u₂'
      have ht : leftInvEmbed b = t := hbt
      subst ht
      refine ⟨u₂', fun v₁ ↦ ⟨v₁, ?_⟩⟩
      have : IsProbabilityMeasure (leftInvRMDP₁.kernel ((b, u₂'), v₁)) :=
        hM₁_ker.isProbabilityMeasure _
      exact liftedRel_of_map_eq (measurable_of_countable _) (leftInvStep₁_map b u₂' v₁)
        (fun _ ↦ rfl)
    · intro b t hbt
      have ht : leftInvEmbed b = t := hbt
      subst ht
      cases b <;> rfl
  have hg_meas : Measurable g := measurable_of_countable _
  have hg_inv : Function.LeftInverse g (relFun R hPASR.1) := by
    intro b
    rw [hrelFun b]
    cases b <;> rfl
  have hu₂ : ∀ k, @Measurable (Fin 3) Bool
      (universallyMeasurable (Fin 3)) inferInstance (u₂ k) :=
    fun k ↦ (measurable_of_countable (u₂ k)).mono (le_universallyMeasurable _) le_rfl
  have hu₁ : ∀ k, @Measurable Bool Bool
      (universallyMeasurable Bool) inferInstance (u₁ k) :=
    fun k ↦ (measurable_of_countable (u₁ k)).mono (le_universallyMeasurable _) le_rfl
  have hint : IsInterfacePolicy leftInvRMDP₁ leftInvRMDP₂ R hPASR.1 u₂ u₁ := by
    intro k b v₁
    rw [hrelFun b]
    have hu_eq : u₂ k (leftInvEmbed b) = u₁ k b := by cases b <;> rfl
    rw [hu_eq]
    refine ⟨v₁, ?_⟩
    have : IsProbabilityMeasure (leftInvRMDP₁.kernel ((b, u₁ k b), v₁)) :=
      hM₁_ker.isProbabilityMeasure _
    exact liftedRel_of_map_eq (measurable_of_countable _) (leftInvStep₁_map b (u₁ k b) v₁)
      (fun _ ↦ rfl)
  have hφ_meas : MeasurableSet φ :=
    (measurableSet_singleton ({true} : Set Bool)).preimage (measurable_pi_apply 1)
  have hφ_ne : φ.Nonempty := ⟨fun _ ↦ {true}, rfl⟩
  have hφ_ne_univ : φ ≠ Set.univ := by
    intro h
    have hmem : (fun _ : ℕ ↦ (∅ : Set Bool)) ∈ φ := by rw [h]; trivial
    have h1 : (∅ : Set Bool) = {true} := hmem
    have ht : true ∈ (∅ : Set Bool) := h1 ▸ mem_singleton true
    exact ht
  refine ⟨leftInvRMDP₁, hM₁_ker, leftInvRMDP₂, hM₂_ker, hR_meas, hPASR, hu₂, hu₁,
    fun h ↦ absurd (@Subsingleton.elim Bool h false true) (by decide),
    fun h ↦ absurd (@Subsingleton.elim (Fin 3) h 0 1) (by decide),
    rfl, rfl, by decide, by decide, rfl, rfl, ?_, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, hM₁_label, hM₂_label, hg_meas, hg_inv, hint,
    hφ_meas, hφ_ne, hφ_ne_univ,
    pasr_policy_refinement_markov_of_leftInverse_iInf leftInvRMDP₁ hM₁_label
      leftInvRMDP₂ hM₂_label hR_meas hPASR g hg_meas hg_inv u₂ hu₂ u₁ hu₁ hint hφ_meas⟩
  · intro h
    have hmem : false ∈ leftInvRMDP₁.label false := rfl
    rw [h] at hmem
    exact Bool.false_ne_true hmem
  · simp [leftInvRMDP₁, leftInvStep₁]
  · simp [leftInvRMDP₁, leftInvStep₁]
  · simp [leftInvRMDP₂, leftInvStep₂]
  · simp [leftInvRMDP₂, leftInvStep₂]

/-- Non-degenerate joint-hypothesis witness for `pasr_policy_refinement_markov_oneStep_iInf`
instantiated on the non-left-invertible state-merging PASR (`example4RMDP₁`, `example4RMDP₂`,
`example4Rel`), nontrivial deterministic policy `u₂ : ℕ → Ex4State₂ → Bool := fun _ _ ↦ true`,
concrete interface policy `u₁ : ℕ → Ex4State₁ → Bool := fun _ _ ↦ true`, and nontrivial
measurable one-step label event `ψ := {(∅, {true})}`. -/
theorem pasr_policy_refinement_markov_oneStep_nonvacuous :
    let u₂ : ℕ → Ex4State₂ → Bool := fun _ _ ↦ true
    let u₁ : ℕ → Ex4State₁ → Bool := fun _ _ ↦ true
    let ψ : Set (Set Bool × Set Bool) := {(∅, {true})}
    ¬ Subsingleton Ex4State₁ ∧ ¬ Subsingleton Ex4State₂ ∧
    (.s0, .t0) ∈ example4Rel ∧ (.sA, .tA) ∈ example4Rel ∧
    (.sA', .tB) ∈ example4Rel ∧ (.sB, .tB) ∈ example4Rel ∧
    example4RMDP₁.label .s0 = ∅ ∧ example4RMDP₁.label .sA = {true} ∧
    example4RMDP₁.label .sB = {false} ∧
    example4RMDP₁.label .sA ≠ example4RMDP₁.label .sB ∧
    ∃ (_ : IsMarkovKernel example4RMDP₁.kernel) (_ : IsMarkovKernel example4RMDP₂.kernel)
      (hu₂ : ∀ k, @Measurable Ex4State₂ Bool
        (universallyMeasurable Ex4State₂) inferInstance (u₂ k))
      (hu₁ : ∀ k, @Measurable Ex4State₁ Bool
        (universallyMeasurable Ex4State₁) inferInstance (u₁ k)),
      Measurable example4RMDP₁.label ∧ Measurable example4RMDP₂.label ∧
      MeasurableSet example4Rel ∧ IsPASR example4RMDP₁ example4RMDP₂ example4Rel ∧
      IsInterfacePolicy example4RMDP₁ example4RMDP₂ example4Rel example_pasr.1 u₂ u₁ ∧
      MeasurableSet ψ ∧ ψ.Nonempty ∧ ψ ≠ Set.univ ∧
      (⨅ (τ₂ : MarkovAdversary Ex4State₂ Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        example4RMDP₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
          {x | example4RMDP₂.labelTraj x ∈ oneStepLabelEvent ψ}) ≤
      (⨅ (τ₁ : MarkovAdversary Ex4State₁ Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        example4RMDP₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
          {x | example4RMDP₁.labelTraj x ∈ oneStepLabelEvent ψ}) := by
  let _ : TopologicalSpace Ex4State₁ := ⊥
  have : DiscreteTopology Ex4State₁ := ⟨rfl⟩
  have : Nonempty Ex4State₁ := ⟨.s0⟩
  let _ : TopologicalSpace Ex4State₂ := ⊥
  have : DiscreteTopology Ex4State₂ := ⟨rfl⟩
  have : Nonempty Ex4State₂ := ⟨.t0⟩
  let u₂ : ℕ → Ex4State₂ → Bool := fun _ _ ↦ true
  let u₁ : ℕ → Ex4State₁ → Bool := fun _ _ ↦ true
  let ψ : Set (Set Bool × Set Bool) := {(∅, {true})}
  have hM₁_ker : IsMarkovKernel example4RMDP₁.kernel := inferInstance
  have hM₂_ker : IsMarkovKernel example4RMDP₂.kernel := inferInstance
  have hM₁_label : Measurable example4RMDP₁.label := measurable_of_countable _
  have hM₂_label : Measurable example4RMDP₂.label := measurable_of_countable _
  have hR_meas : MeasurableSet example4Rel := (Set.toFinite example4Rel).measurableSet
  have hPASR : IsPASR example4RMDP₁ example4RMDP₂ example4Rel := example_pasr
  have hu₂ : ∀ k, @Measurable Ex4State₂ Bool
      (universallyMeasurable Ex4State₂) inferInstance (u₂ k) :=
    fun k ↦ (measurable_of_countable (u₂ k)).mono (le_universallyMeasurable _) le_rfl
  have hu₁ : ∀ k, @Measurable Ex4State₁ Bool
      (universallyMeasurable Ex4State₁) inferInstance (u₁ k) :=
    fun k ↦ (measurable_of_countable (u₁ k)).mono (le_universallyMeasurable _) le_rfl
  have hint : IsInterfacePolicy example4RMDP₁ example4RMDP₂ example4Rel hPASR.1 u₂ u₁ := by
    have hdirac_lift : ∀ s : Ex4State₁,
        LiftedRel example4Rel (Measure.dirac s) (Measure.dirac (relFun example4Rel hPASR.1 s)) :=
      fun s ↦ liftedRel_of_map_eq (measurable_of_countable _)
        (Measure.map_dirac' (measurable_of_countable _) s) (relFun_mem example4Rel hPASR.1)
    intro k s v₁
    cases s with
    | s0 =>
      have hr0 : relFun example4Rel hPASR.1 .s0 = .t0 :=
        (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_s0_t0).symm
      rw [hr0]
      cases v₁ with
      | true =>
        refine ⟨false, ?_⟩
        have hrA : relFun example4Rel hPASR.1 .sA = .tA :=
          (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_sA_tA).symm
        simpa only [example4RMDP₁_kernel, example4RMDP₂_kernel, Kernel.deterministic_apply,
          ex4Next₁_s0_true_true, ex4Next₂_t0_true_false, u₁, u₂, hrA] using hdirac_lift .sA
      | false =>
        refine ⟨true, ?_⟩
        have hrB : relFun example4Rel hPASR.1 .sB = .tB :=
          (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_sB_tB).symm
        simpa only [example4RMDP₁_kernel, example4RMDP₂_kernel, Kernel.deterministic_apply,
          ex4Next₁_s0_true_false, ex4Next₂_t0_true_true, u₁, u₂, hrB] using hdirac_lift .sB
    | sA =>
      have hrA : relFun example4Rel hPASR.1 .sA = .tA :=
        (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_sA_tA).symm
      rw [hrA]
      refine ⟨true, ?_⟩
      simpa only [example4RMDP₁_kernel, example4RMDP₂_kernel, Kernel.deterministic_apply,
        ex4Next₁_sA, ex4Next₂_tA, u₁, u₂, hrA] using hdirac_lift .sA
    | sA' =>
      have hrA' : relFun example4Rel hPASR.1 .sA' = .tB :=
        (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_sA'_tB).symm
      rw [hrA']
      refine ⟨true, ?_⟩
      simpa only [example4RMDP₁_kernel, example4RMDP₂_kernel, Kernel.deterministic_apply,
        ex4Next₁_sA', ex4Next₂_tB, u₁, u₂, hrA'] using hdirac_lift .sA'
    | sB =>
      have hrB : relFun example4Rel hPASR.1 .sB = .tB :=
        (eq_relFun_of_mem example4Rel hPASR.1 example4Rel_sB_tB).symm
      rw [hrB]
      refine ⟨true, ?_⟩
      simpa only [example4RMDP₁_kernel, example4RMDP₂_kernel, Kernel.deterministic_apply,
        ex4Next₁_sB, ex4Next₂_tB, u₁, u₂, hrB] using hdirac_lift .sB
  have hψ_meas : MeasurableSet ψ := MeasurableSet.of_discrete
  have hψ_ne : ψ.Nonempty := ⟨(∅, {true}), rfl⟩
  have hψ_ne_univ : ψ ≠ Set.univ := by
    intro h
    have hmem : (∅, (∅ : Set Bool)) ∈ ψ := by rw [h]; trivial
    have h1 : (∅ : Set Bool) = {true} := (Prod.mk.inj hmem).2
    have ht : true ∈ (∅ : Set Bool) := h1 ▸ mem_singleton true
    exact ht
  refine ⟨fun h ↦ absurd (@Subsingleton.elim Ex4State₁ h .s0 .sA) (by decide),
    fun h ↦ absurd (@Subsingleton.elim Ex4State₂ h .t0 .tA) (by decide),
    example4Rel_s0_t0, example4Rel_sA_tA, example4Rel_sA'_tB, example4Rel_sB_tB,
    by simp, by simp, by simp, ?_,
    hM₁_ker, hM₂_ker, hu₂, hu₁, hM₁_label, hM₂_label, hR_meas, hPASR, hint,
    hψ_meas, hψ_ne, hψ_ne_univ,
    pasr_policy_refinement_markov_oneStep_iInf example4RMDP₁ hM₁_label example4RMDP₂ hM₂_label
      hR_meas hPASR u₂ hu₂ u₁ hu₁ hint hψ_meas⟩
  intro h
  simp only [example4RMDP₁_label, ex4Label₁_sA, ex4Label₁_sB] at h
  have hmem : true ∈ ({false} : Set Bool) := h ▸ mem_singleton true
  exact Bool.false_ne_true hmem.symm

end OneStepMarkovRefinement

end Papers.arxiv_2508_05062

end
