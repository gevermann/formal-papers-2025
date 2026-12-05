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

public import Papers.arxiv_2508_05062.RMDP

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# PASR Interface Selection and History-Adversary Policy Refinement

This module formalizes Section IV.C of Thom Badings and Alessandro Abate, *Probabilistic
Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical Systems*
(`arXiv:2508.05062v1`), providing interface policy selection and trajectory refinement against
history-dependent adversaries under standard Lean axioms:

1. **Measurable interface selection (`exists_univMeasurable_interface_policy_of_countable`)**:
   when the concrete disturbance space $\mathbb{V}_1$ is countable and the single-valued relation
   $\mathcal{R} \subseteq \mathbb{X}_1 \times \mathbb{X}_2$ is Borel measurable, Jankov–von Neumann
   uniformization produces a universally measurable deterministic interface policy $\mu_1$ from any
   universally measurable deterministic abstract policy $\mu_2$.
2. **General trajectory refinement against history-dependent adversaries
   (`pasr_policy_refinement_history`, `pasr_policy_refinement_history_iInf`)**: on arbitrary Polish
   RMDPs $\mathcal{M}_1, \mathcal{M}_2$, for any deterministic policy $\mu_2$ and
   interface-compatible deterministic policy $\mu_1$, every concrete Markov adversary $\tau_1$ is
   matched in trajectory label law by a history-dependent universally measurable adversary
   $\tilde{\tau}_2$ constructed via standard Borel disintegration
   (`MeasureTheory.Measure.condKernel`), yielding the worst-case inequality
   $\inf_{\tau_1} \mathbb{P}_{\mathcal{M}_1}^{\mu_1, \tau_1}(\varphi) \ge
   \inf_{\tau_2} \mathbb{P}_{\mathcal{M}_2}^{\mu_2, \tau_2}(\varphi)$ for all measurable
   trajectory events $\varphi \subseteq (2^{\mathbb{L}})^{\mathbb{N}}$.

See `Papers/arxiv_2508_05062/MarkovRefinement.lean` and `Papers/arxiv_2508_05062/ReachAvoid.lean`
for Markov-adversary policy refinement (left-invertible relations, one-step events, and Section
IV.D reach-avoid synthesis on finite-state abstract RMDPs),
`Papers/arxiv_2508_05062/DubinsVehicle.lean` for the Section V Dubins vehicle case study, and
`Papers/arxiv_2508_05062/Counterexamples.lean` for counterexamples to unamended
`thm:PASR_synthesis`.

## Main declarations

- `Papers.arxiv_2508_05062.IsInterfacePolicy`,
  `Papers.arxiv_2508_05062.isInterfacePolicy_def`,
  `Papers.arxiv_2508_05062.exists_univMeasurable_interface_policy_of_countable`: interface policy
  predicate and automatic Jankov–von Neumann selector existence.
- `Papers.arxiv_2508_05062.pasr_policy_refinement_history`,
  `Papers.arxiv_2508_05062.pasr_policy_refinement_history_iInf`: repaired `thm:PASR_synthesis`
  for arbitrary Polish RMDPs and measurable trajectory events against history-dependent
  adversaries.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Section IV.C Policy refinement and Theorem `\label{thm:PASR_synthesis}` (`lines 436–460`):
    `IsInterfacePolicy`, `exists_univMeasurable_interface_policy_of_countable`,
    `pasr_policy_refinement_history`, `pasr_policy_refinement_history_iInf`.

## Formalization notes

- As stated in `main_CDC.tex` (`lines 444–457`), `thm:PASR_synthesis` quantifies over arbitrary
  policies $\mu_2$ (`def:policy`, randomized) and Markov adversaries $\tau_2$ (`def:adversary`),
  and does not address measurable selection of $\mu_1$. Both randomized $\mu_2$ and Markov $\tau_2$
  on general multi-step events admit counterexamples (formalized in
  `Papers/arxiv_2508_05062/Counterexamples.lean` and documented in
  `Papers/arxiv_2508_05062/README.md`, `## Formalization Notes`). Restricting to deterministic
  policies $\mu_2, \mu_1$ (with universally measurable interface selection) repairs the general
  theorem against history-dependent adversaries $\tau_2$, and recovers Markov-adversary refinement
  in `Papers/arxiv_2508_05062/MarkovRefinement.lean` and `Papers/arxiv_2508_05062/ReachAvoid.lean`.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_05062

attribute [local instance] MeasureTheory.ProbabilityMeasure.instCountablyGenerated
  MeasureTheory.ProbabilityMeasure.instMeasurableEq

/-! ### Interface Policies and Measurable Selection -/

section InterfaceSelection

/-- A deterministic concrete policy $u_1 : \mathbb{N} \to \mathbb{X}_1 \to \mathbb{U}_1$ is an
*interface policy* for $u_2 : \mathbb{N} \to \mathbb{X}_2 \to \mathbb{U}_2$ under single-valued
relation $R$ if $u_{1,k}(x_1) \in I(x_1, r(x_1), u_{2,k}(r(x_1)))$ for all $k, x_1$. -/
def IsInterfacePolicy {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂] [MeasurableSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂))
    (hR : IsSingleValuedRel R) (u₂ : ℕ → X₂ → U₂) (u₁ : ℕ → X₁ → U₁) : Prop :=
  ∀ (k : ℕ) (x₁ : X₁),
    u₁ k x₁ ∈ interfaceSet M₁ M₂ R x₁ (relFun R hR x₁) (u₂ k (relFun R hR x₁))

theorem isInterfacePolicy_def {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁]
    [MeasurableSpace U₁] [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂]
    [MeasurableSpace V₂] (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂))
    (hR : IsSingleValuedRel R) (u₂ : ℕ → X₂ → U₂) (u₁ : ℕ → X₁ → U₁) :
    IsInterfacePolicy M₁ M₂ R hR u₂ u₁ ↔
      ∀ (k : ℕ) (x₁ : X₁),
        u₁ k x₁ ∈ interfaceSet M₁ M₂ R x₁ (relFun R hR x₁) (u₂ k (relFun R hR x₁)) :=
  Iff.rfl

/-- **Automatic universally measurable interface selection**: when $\mathbb{V}_1$ is countable
and $R$ is Borel measurable, Jankov–von Neumann uniformization yields a universally measurable
interface policy $u_1$ for any universally measurable deterministic policy $u_2$. -/
theorem exists_univMeasurable_interface_policy_of_countable {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁] [Countable V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel]
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel]
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k)) :
    ∃ u₁ : ℕ → X₁ → U₁,
      (∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k)) ∧
      IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁ := by
  by_cases hU₂ : Nonempty U₂
  · let r : X₁ → X₂ := relFun R hPASR.1
    have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPASR.1
    have hX₁ : Nonempty X₁ := @Measure.nonempty_of_neZero X₁ _ M₁.initState.1
      (@IsProbabilityMeasure.neZero X₁ _ M₁.initState.1 M₁.initState.2)
    have hU₁ : Nonempty U₁ := by
      obtain ⟨x₁⟩ := hX₁
      obtain ⟨u₂₀⟩ := hU₂
      obtain ⟨u₁₀, _⟩ := hPASR.2.2.1 x₁ (r x₁) (relFun_mem R hPASR.1 x₁) u₂₀
      exact ⟨u₁₀⟩
    let κ₁ : Kernel ((X₁ × U₁) × V₁) X₂ := M₁.kernel.map r
    have : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map M₁.kernel hr_meas
    let f₁ : (((X₁ × U₂) × U₁) × V₁) × V₂ → ProbabilityMeasure X₂ :=
      fun q ↦ ⟨κ₁ ((q.1.1.1.1, q.1.1.2), q.1.2), inferInstance⟩
    let f₂ : (((X₁ × U₂) × U₁) × V₁) × V₂ → ProbabilityMeasure X₂ :=
      fun q ↦ ⟨M₂.kernel ((r q.1.1.1.1, q.1.1.1.2), q.2), inferInstance⟩
    have hf₁ : Measurable f₁ :=
      κ₁.measurable.subtype_mk.comp
        ((measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
    have hf₂ : Measurable f₂ :=
      M₂.kernel.measurable.subtype_mk.comp
        (((hr_meas.comp measurable_fst.fst.fst.fst).prodMk measurable_fst.fst.fst.snd).prodMk
          measurable_snd)
    let B₀ : Set ((((X₁ × U₂) × U₁) × V₁) × V₂) := {q | f₁ q = f₂ q}
    have hB₀_meas : MeasurableSet B₀ :=
      measurableSet_diagonal.preimage (hf₁.prodMk hf₂)
    let A₁ : Set (((X₁ × U₂) × U₁) × V₁) := Prod.fst '' B₀
    have hA₁_ana : AnalyticSet A₁ := hB₀_meas.analyticSet.image_of_continuous continuous_fst
    let G : Set ((X₁ × U₂) × U₁) := {p | ∀ v₁ : V₁, (p, v₁) ∈ A₁}
    have hG_ana : AnalyticSet G := by
      by_cases hV₁ : Nonempty V₁
      · have hG_eq : G = ⋂ v₁ : V₁, (fun p : (X₁ × U₂) × U₁ ↦ (p, v₁)) ⁻¹' A₁ := by
          ext p; simp [G]
        rw [hG_eq]
        exact AnalyticSet.iInter fun v₁ ↦
          hA₁_ana.preimage (continuous_id.prodMk continuous_const)
      · have hG_univ : G = Set.univ := by
          ext p; simp only [G, mem_univ, iff_true, Set.mem_ofPred_eq]
          intro v₁; exact False.elim (hV₁ ⟨v₁⟩)
        rw [hG_univ]
        exact MeasurableSet.univ.analyticSet
    obtain ⟨σ, hσ_univ, hσG⟩ :=
      @AnalyticSet.exists_universallyMeasurable_uniformization (X₁ × U₂) U₁ _ _ _ _ _ _ _ hU₁
        G hG_ana
    let u₁ : ℕ → X₁ → U₁ := fun k x₁ ↦ σ (x₁, u₂ k (r x₁))
    refine ⟨u₁, fun k ↦ ?_, fun k x₁ v₁ ↦ ?_⟩
    · have hpair : @Measurable X₁ (X₁ × U₂) (universallyMeasurable X₁) inferInstance
          (fun x₁ ↦ (x₁, u₂ k (r x₁))) := by
        have h1 : @Measurable X₁ X₁ (universallyMeasurable X₁) inferInstance id :=
          measurable_id.mono (le_universallyMeasurable X₁) le_rfl
        have h2 : @Measurable X₁ U₂ (universallyMeasurable X₁) inferInstance
            (fun x₁ ↦ u₂ k (r x₁)) :=
          (hu₂ k).comp hr_meas.universallyMeasurable
        exact h1.prodMk h2
      exact hσ_univ.comp (measurable_to_universallyMeasurable_iff.mpr hpair)
    · have hex : (x₁, u₂ k (r x₁)) ∈ Prod.fst '' G := by
        obtain ⟨u₁₀, hu₁₀⟩ :=
          hPASR.2.2.1 x₁ (r x₁) (relFun_mem R hPASR.1 x₁) (u₂ k (r x₁))
        refine ⟨((x₁, u₂ k (r x₁)), u₁₀), fun v ↦ ?_, rfl⟩
        obtain ⟨v₂, hv₂⟩ := hu₁₀ v
        refine ⟨((((x₁, u₂ k (r x₁)), u₁₀), v), v₂), ?_, rfl⟩
        simp only [B₀, Set.mem_ofPred_eq]
        apply Subtype.ext
        simp only [f₁, f₂, κ₁, Kernel.map_apply _ hr_meas]
        exact liftedRel_map_eq hPASR.1 hr_meas hv₂
      have hmem := hσG (x₁, u₂ k (r x₁)) hex v₁
      obtain ⟨⟨⟨p, v₁'⟩, v₂⟩, hB₀, heq⟩ := hmem
      have hp : p = ((x₁, u₂ k (r x₁)), u₁ k x₁) := (Prod.mk.inj heq).1
      have hv : v₁' = v₁ := (Prod.mk.inj heq).2
      rw [hp, hv] at hB₀
      simp only [B₀, Set.mem_ofPred_eq] at hB₀
      have hmap : (M₁.kernel ((x₁, u₁ k x₁), v₁)).map r =
          M₂.kernel ((r x₁, u₂ k (r x₁)), v₂) := by
        have hval := congrArg Subtype.val hB₀
        simpa only [f₁, f₂, κ₁, Kernel.map_apply _ hr_meas] using hval
      have : IsProbabilityMeasure (M₁.kernel ((x₁, u₁ k x₁), v₁)) := inferInstance
      exact ⟨v₂, liftedRel_of_map_eq hr_meas hmap (relFun_mem R hPASR.1)⟩
  · obtain ⟨x₁₀⟩ : Nonempty X₁ := @Measure.nonempty_of_neZero X₁ _ M₁.initState.1
      (@IsProbabilityMeasure.neZero X₁ _ M₁.initState.1 M₁.initState.2)
    exact False.elim (hU₂ ⟨u₂ 0 (relFun R hPASR.1 x₁₀)⟩)

end InterfaceSelection

/-! ### General Policy Refinement Against History-Dependent Adversaries -/

section HistoryAdversaryRefinement

/-- **Measurable disturbance matching selector**: for a Borel measurable single-valued PASR `R`
and interface-compatible deterministic policies `u₂, u₁`, Jankov–von Neumann uniformization
yields a universally measurable map `φ k : X₁ × V₁ → V₂` matching the lifted transition kernels
pointwise for every `(k, x₁, v₁)`. -/
theorem exists_univMeasurable_pasr_disturb_selector {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel]
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel]
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁) :
    ∃ φ : ℕ → X₁ × V₁ → V₂,
      (∀ k, @Measurable (X₁ × V₁) V₂ (universallyMeasurable (X₁ × V₁)) inferInstance (φ k)) ∧
      ∀ k x₁ v₁,
        (M₁.kernel ((x₁, u₁ k x₁), v₁)).map (relFun R hPASR.1) =
          M₂.kernel ((relFun R hPASR.1 x₁, u₂ k (relFun R hPASR.1 x₁)), φ k (x₁, v₁)) := by
  by_cases hV₁ : Nonempty V₁
  · let r : X₁ → X₂ := relFun R hPASR.1
    have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPASR.1
    have hX₁ : Nonempty X₁ := @Measure.nonempty_of_neZero X₁ _ M₁.initState.1
      (@IsProbabilityMeasure.neZero X₁ _ M₁.initState.1 M₁.initState.2)
    have hV₂ : Nonempty V₂ := by
      obtain ⟨x₁⟩ := hX₁
      obtain ⟨v₁⟩ := hV₁
      obtain ⟨v₂, _⟩ := hint 0 x₁ v₁
      exact ⟨v₂⟩
    let κ₁ : Kernel ((X₁ × U₁) × V₁) X₂ := M₁.kernel.map r
    have : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map M₁.kernel hr_meas
    let f₁ : (((X₁ × U₂) × U₁) × V₁) × V₂ → ProbabilityMeasure X₂ :=
      fun q ↦ ⟨κ₁ ((q.1.1.1.1, q.1.1.2), q.1.2), inferInstance⟩
    let f₂ : (((X₁ × U₂) × U₁) × V₁) × V₂ → ProbabilityMeasure X₂ :=
      fun q ↦ ⟨M₂.kernel ((r q.1.1.1.1, q.1.1.1.2), q.2), inferInstance⟩
    have hf₁ : Measurable f₁ :=
      κ₁.measurable.subtype_mk.comp
        ((measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
    have hf₂ : Measurable f₂ :=
      M₂.kernel.measurable.subtype_mk.comp
        (((hr_meas.comp measurable_fst.fst.fst.fst).prodMk measurable_fst.fst.fst.snd).prodMk
          measurable_snd)
    let B₀ : Set ((((X₁ × U₂) × U₁) × V₁) × V₂) := {q | f₁ q = f₂ q}
    have hB₀_meas : MeasurableSet B₀ :=
      measurableSet_diagonal.preimage (hf₁.prodMk hf₂)
    obtain ⟨ψ, hψ_univ, hψB₀⟩ :=
      @AnalyticSet.exists_universallyMeasurable_uniformization (((X₁ × U₂) × U₁) × V₁) V₂
        _ _ _ _ _ _ _ hV₂ B₀ hB₀_meas.analyticSet
    let g : ℕ → X₁ × V₁ → ((X₁ × U₂) × U₁) × V₁ :=
      fun k p ↦ (((p.1, u₂ k (r p.1)), u₁ k p.1), p.2)
    refine ⟨fun k p ↦ ψ (g k p), fun k ↦ ?_, fun k x₁ v₁ ↦ ?_⟩
    · have hg_meas : @Measurable (X₁ × V₁) (((X₁ × U₂) × U₁) × V₁)
          (universallyMeasurable (X₁ × V₁)) inferInstance (g k) := by
        have hx : @Measurable (X₁ × V₁) X₁ (universallyMeasurable (X₁ × V₁)) inferInstance
            (fun p ↦ p.1) :=
          measurable_fst.mono (le_universallyMeasurable _) le_rfl
        have hu₂_m : @Measurable (X₁ × V₁) U₂ (universallyMeasurable (X₁ × V₁)) inferInstance
            (fun p ↦ u₂ k (r p.1)) :=
          (hu₂ k).comp ((hr_meas.comp measurable_fst).universallyMeasurable)
        have hu₁_m : @Measurable (X₁ × V₁) U₁ (universallyMeasurable (X₁ × V₁)) inferInstance
            (fun p ↦ u₁ k p.1) :=
          (hu₁ k).comp measurable_fst.universallyMeasurable
        have hv : @Measurable (X₁ × V₁) V₁ (universallyMeasurable (X₁ × V₁)) inferInstance
            (fun p ↦ p.2) :=
          measurable_snd.mono (le_universallyMeasurable _) le_rfl
        exact ((hx.prodMk hu₂_m).prodMk hu₁_m).prodMk hv
      exact hψ_univ.comp (measurable_to_universallyMeasurable_iff.mpr hg_meas)
    · have hex : g k (x₁, v₁) ∈ Prod.fst '' B₀ := by
        obtain ⟨v₂, hv₂⟩ := hint k x₁ v₁
        refine ⟨(g k (x₁, v₁), v₂), ?_, rfl⟩
        simp only [B₀, Set.mem_ofPred_eq]
        apply Subtype.ext
        simp only [f₁, f₂, κ₁, g, Kernel.map_apply _ hr_meas]
        exact liftedRel_map_eq hPASR.1 hr_meas hv₂
      have hmem := hψB₀ (g k (x₁, v₁)) hex
      simp only [B₀, Set.mem_ofPred_eq] at hmem
      have hval := congrArg Subtype.val hmem
      simpa only [f₁, f₂, κ₁, g, Kernel.map_apply _ hr_meas] using hval
  · refine ⟨fun _ p ↦ False.elim (hV₁ ⟨p.2⟩), fun k s _ ↦ ?_,
      fun _ _ v₁ ↦ False.elim (hV₁ ⟨v₁⟩)⟩
    have hempty : (fun p : X₁ × V₁ ↦ False.elim (C := V₂) (hV₁ ⟨p.2⟩)) ⁻¹' s = ∅ := by
      ext p; exact False.elim (hV₁ ⟨p.2⟩)
    rw [hempty]
    exact @MeasurableSet.empty (X₁ × V₁) (universallyMeasurable _)

/-- **PASR Policy Refinement against History-Dependent Adversaries** (repaired
`thm:PASR_synthesis`): if $\mathcal{M}_2 \preceq_{\mathrm{alt}} \mathcal{M}_1$ via a Borel
measurable single-valued relation $R$, $u_2$ and $u_1$ are universally measurable deterministic
policies satisfying $u_{1,k}(x_1) \in I(x_1, r(x_1), u_{2,k}(r(x_1)))$, and $\tau_1$ is any
concrete Markov adversary, then there exists a history-dependent universally measurable adversary
$\tilde{\tau}_2$ for $\mathcal{M}_2$ inducing the exact same trajectory distribution over label
sequences. Consequently, the worst-case satisfaction probability of any measurable trajectory event
$\varphi$ in $\mathcal{M}_1$ over Markov adversaries is at least the worst-case satisfaction
probability in $\mathcal{M}_2$ over history-dependent adversaries. -/
theorem pasr_policy_refinement_history {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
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
    (τ₁ : MarkovAdversary X₁ V₁) [∀ k, IsMarkovKernel (τ₁ k)] :
    ∃ (τ₂ : HistoryAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₁.labelTrajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ =
        M₂.histLabelTrajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ ∧
      ∀ φ : Set (ℕ → Set L), MeasurableSet φ →
        M₂.histTrajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
            {x | M₂.labelTraj x ∈ φ} =
          M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
            {x | M₁.labelTraj x ∈ φ} := by
  let r : X₁ → X₂ := relFun R hPASR.1
  have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPASR.1
  let μ₁ := MarkovPolicy.deterministic u₁ hu₁
  let μ₂ := MarkovPolicy.deterministic u₂ hu₂
  let P₁ : Measure (ℕ → X₁) := M₁.trajMeasure μ₁ τ₁
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    RMDP.instIsProbabilityMeasureTrajMeasure M₁ μ₁ τ₁
  have hX₁ : Nonempty X₁ := @Measure.nonempty_of_neZero X₁ _ M₁.initState.1
    (@IsProbabilityMeasure.neZero X₁ _ M₁.initState.1 M₁.initState.2)
  obtain ⟨φ_v, hφ_v_univ, hφ_v_eq⟩ :=
    exists_univMeasurable_pasr_disturb_selector M₁ M₂ hR_meas hPASR u₂ hu₂ u₁ hu₁ hint
  let R_hist : (k : ℕ) → (Π _ : Finset.Iic k, X₁) → (Π _ : Finset.Iic k, X₂) :=
    fun _ h i ↦ r (h i)
  have hR_hist_meas (k : ℕ) : Measurable (R_hist k) :=
    measurable_pi_iff.mpr fun i ↦ hr_meas.comp (measurable_pi_apply i)
  let ρ : (k : ℕ) → Measure ((Π _ : Finset.Iic k, X₂) × X₁) := fun k ↦
    (P₁.map (Preorder.frestrictLe k)).map
      (fun h ↦ (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩))
  have hρ_proj_meas (k : ℕ) :
      Measurable (fun h : Π _ : Finset.Iic k, X₁ ↦
        (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) :=
    (hR_hist_meas k).prodMk (measurable_pi_apply _)
  have hρ_prob (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    ⟨by rw [Measure.map_apply (hρ_proj_meas k) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let γ : (k : ℕ) → Kernel (Π _ : Finset.Iic k, X₂) X₁ := fun k ↦
    @Measure.condKernel (Π _ : Finset.Iic k, X₂) X₁ _ _ _ hX₁ (ρ k) inferInstance
  have hγ_markov (k : ℕ) : IsMarkovKernel (γ k) :=
    @Measure.instIsMarkovKernelCondKernel (Π _ : Finset.Iic k, X₂) X₁ _ _ _ hX₁ (ρ k) inferInstance
  let τ₁_step : (k : ℕ) → Kernel[universallyMeasurable X₁] X₁ (X₁ × V₁) := fun k ↦
    @Kernel.mapUnivProd X₁ V₁ (X₁ × V₁) _ _ _ (τ₁ k) _
      (fun p : X₁ × V₁ ↦ p) (measurable_id.mono (le_universallyMeasurable _) le_rfl)
  have hτ₁_step_markov (k : ℕ) : IsMarkovKernel (τ₁_step k) :=
    Kernel.instIsMarkovKernelMapUnivProd (τ₁ k) _
      (measurable_id.mono (le_universallyMeasurable _) le_rfl)
  let Γ : (k : ℕ) → Kernel[universallyMeasurable (Π _ : Finset.Iic k, X₂)]
      (Π _ : Finset.Iic k, X₂) (X₁ × V₁) := fun k ↦
    Kernel.compUniv (γ k) (τ₁_step k)
  have hΓ_markov (k : ℕ) : IsMarkovKernel (Γ k) :=
    @Kernel.instIsMarkovKernelCompUniv (Π _ : Finset.Iic k, X₂) X₁ (X₁ × V₁) _ _ _
      (γ k) (hγ_markov k) (τ₁_step k) (hτ₁_step_markov k)
  let τ₂ : HistoryAdversary X₂ V₂ := fun k ↦
    Kernel.mapUnivProd (Γ k) (fun q : (Π _ : Finset.Iic k, X₂) × (X₁ × V₁) ↦ φ_v k q.2)
      ((hφ_v_univ k).comp measurable_snd.universallyMeasurable)
  have hτ₂_markov (k : ℕ) : IsMarkovKernel (τ₂ k) :=
    @Kernel.instIsMarkovKernelMapUnivProd (Π _ : Finset.Iic k, X₂) (X₁ × V₁) V₂ _ _ _
      (Γ k) (hΓ_markov k) _ _
  let mapR : (ℕ → X₁) → (ℕ → X₂) := fun x n ↦ r (x n)
  have hmapR : Measurable mapR :=
    measurable_pi_iff.mpr fun n ↦ hr_meas.comp (measurable_pi_apply n)
  let Q : Measure (ℕ → X₂) := P₁.map mapR
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hmapR MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hQ0 : Q.map (fun y ↦ y 0) = M₂.initState.1 := by
    rw [Measure.map_map (measurable_pi_apply 0) hmapR]
    have hcomp : ((fun y : ℕ → X₂ ↦ y 0) ∘ mapR) = r ∘ (fun x : ℕ → X₁ ↦ x 0) := rfl
    rw [hcomp, ← Measure.map_map hr_meas (measurable_pi_apply 0)]
    have hP₁0 : P₁.map (fun x ↦ x 0) = M₁.initState.1 :=
      @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ X₁) _ _ M₁.initState.1 M₁.initState.2
        (M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁))
        (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M₁ μ₁ _ k)
    rw [hP₁0]
    exact liftedRel_map_eq hPASR.1 hr_meas hPASR.2.1
  have hQ_step : ∀ k : ℕ,
      Q.map (fun y ↦ (Preorder.frestrictLe k y, y (k + 1))) =
        (Q.map (Preorder.frestrictLe k)).univCompProd (M₂.histStepKernel μ₂ τ₂ k) := by
    intro k
    let P₁_k := P₁.map (Preorder.frestrictLe k)
    let Q_k := Q.map (Preorder.frestrictLe k)
    have hQk_eq : Q_k = P₁_k.map (R_hist k) := by
      dsimp only [Q_k, Q, P₁_k]
      rw [Measure.map_map (Preorder.measurable_frestrictLe k) hmapR,
        Measure.map_map (hR_hist_meas k) (Preorder.measurable_frestrictLe k)]
      rfl
    have hρ_fst : (ρ k).fst = Q_k := by
      rw [hQk_eq, Measure.fst]
      dsimp only [ρ]
      rw [Measure.map_map measurable_fst (hρ_proj_meas k)]
      rfl
    have hdisint : Q_k ⊗ₘ γ k = ρ k := by
      rw [← hρ_fst]
      exact @Measure.disintegrate (Π _ : Finset.Iic k, X₂) X₁ _ _ (ρ k) (γ k)
        (@Measure.condKernel.instIsCondKernel (Π _ : Finset.Iic k, X₂) X₁ _ _ _ hX₁ (ρ k)
          inferInstance)
    have hae_r : ∀ᵐ h' ∂Q_k, ∀ᵐ x₁ ∂(γ k h'), r x₁ = h' ⟨k, Finset.mem_Iic.mpr le_rfl⟩ := by
      let E : Set ((Π _ : Finset.Iic k, X₂) × X₁) :=
        {q | r q.2 = q.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩}
      have hE_meas : MeasurableSet E :=
        measurableSet_diagonal.preimage
          ((hr_meas.comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_fst))
      have hρ_Ec : ρ k Eᶜ = 0 := by
        dsimp only [ρ]
        rw [Measure.map_apply (hρ_proj_meas k) hE_meas.compl]
        have hempty : (fun h : Π _ : Finset.Iic k, X₁ ↦
            (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) ⁻¹' Eᶜ = ∅ := by
          ext h
          simp [E, R_hist]
        rw [hempty, measure_empty]
      rw [← hdisint, Measure.compProd_apply hE_meas.compl] at hρ_Ec
      have hmeas_g : Measurable (fun h' : Π _ : Finset.Iic k, X₂ ↦
          γ k h' (Prod.mk h' ⁻¹' Eᶜ)) :=
        (γ k).measurable_kernel_prodMk_left hE_meas.compl
      have hae_zero := (lintegral_eq_zero_iff hmeas_g).mp hρ_Ec
      filter_upwards [hae_zero] with h' hh'
      rw [ae_iff]
      change γ k h' (Prod.mk h' ⁻¹' Eᶜ) = 0
      exact hh'
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.univCompProd_apply Q_k (M₂.histStepKernel μ₂ τ₂ k) hS]
    have hLHS : Q.map (fun y ↦ (Preorder.frestrictLe k y, y (k + 1))) S =
        ∫⁻ h, M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁) k h
          {x'₁ | (R_hist k h, r x'₁) ∈ S} ∂P₁_k.toUniversallyMeasurable := by
      dsimp only [Q]
      have hpair_meas : Measurable (fun y : ℕ → X₂ ↦ (Preorder.frestrictLe k y, y (k + 1))) :=
        (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      rw [Measure.map_apply hpair_meas hS, Measure.map_apply hmapR (hpair_meas hS)]
      have hstep1 := @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ X₁) _ _
        M₁.initState.1 M₁.initState.2 (M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁))
        (fun j ↦ RMDP.instIsMarkovKernelHistStepKernel M₁ μ₁ _ j) k
      let S₁ : Set ((Π _ : Finset.Iic k, X₁) × X₁) :=
        {q | (R_hist k q.1, r q.2) ∈ S}
      have hS₁ : MeasurableSet S₁ :=
        hS.preimage (((hR_hist_meas k).comp measurable_fst).prodMk (hr_meas.comp measurable_snd))
      have hpre_eq :
          mapR ⁻¹' ((fun y : ℕ → X₂ ↦ (Preorder.frestrictLe k y, y (k + 1))) ⁻¹' S) =
            (fun x : ℕ → X₁ ↦ (Preorder.frestrictLe k x, x (k + 1))) ⁻¹' S₁ := rfl
      have hpair_meas₁ :
          Measurable (fun x : ℕ → X₁ ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
        (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      rw [hpre_eq, ← Measure.map_apply hpair_meas₁ hS₁]
      have hstep1' :
          P₁_k.univCompProd (M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁) k) =
            P₁.map (fun x ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
        hstep1
      rw [← hstep1', Measure.univCompProd_apply _ _ hS₁]
      rfl
    rw [hLHS]
    let eval₂ : (Π _ : Finset.Iic k, X₂) → X₁ × V₁ → ℝ≥0∞ :=
      fun h' q ↦ M₂.kernel ((h' ⟨k, Finset.mem_Iic.mpr le_rfl⟩,
        u₂ k (h' ⟨k, Finset.mem_Iic.mpr le_rfl⟩)), φ_v k q) {y' | (h', y') ∈ S}
    have hRHS_ae :
        (fun h' : Π _ : Finset.Iic k, X₂ ↦
          M₂.histStepKernel μ₂ τ₂ k h' (Prod.mk h' ⁻¹' S)) =ᵐ[Q_k.toUniversallyMeasurable]
        fun h' ↦ ∫⁻ x₁, ∫⁻ v₁, eval₂ h' (x₁, v₁) ∂(τ₁ k x₁) ∂(γ k h') := by
      rw [ae_eq_toUniversallyMeasurable_iff]
      filter_upwards [hae_r] with h' hh'
      have hslice_S : MeasurableSet (Prod.mk h' ⁻¹' S) := measurable_prodMk_left hS
      rw [M₂.histStepKernel_apply_set μ₂ τ₂ k h' hslice_S]
      let x₂ : X₂ := h' ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      have hμ₂_dirac : μ₂ k x₂ = Measure.dirac (u₂ k x₂) := rfl
      have hmeas_uv :
          Measurable (fun p : U₂ × V₂ ↦ M₂.kernel ((x₂, p.1), p.2) (Prod.mk h' ⁻¹' S)) :=
        (M₂.kernel.measurable_coe hslice_S).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have : SFinite (μ₂ k x₂) := inferInstance
      have : IsProbabilityMeasure (τ₂ k h') := (hτ₂_markov k).isProbabilityMeasure h'
      have hmeas_int_u : Measurable (fun u : U₂ ↦
          ∫⁻ v : V₂, M₂.kernel ((x₂, u), v) (Prod.mk h' ⁻¹' S) ∂(τ₂ k h')) :=
        hmeas_uv.lintegral_prod_right'
      rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable, hμ₂_dirac,
        lintegral_dirac' _ hmeas_int_u]
      have hker_v₂ :
          Measurable (fun v₂ : V₂ ↦ M₂.kernel ((x₂, u₂ k x₂), v₂) (Prod.mk h' ⁻¹' S)) :=
        hmeas_uv.comp measurable_prodMk_left
      dsimp only [τ₂]
      rw [Kernel.lintegral_mapUnivProd (Γ k) _ _ h' hker_v₂]
      have hcomp_univ : @Measurable (X₁ × V₁) ℝ≥0∞ (universallyMeasurable (X₁ × V₁)) inferInstance
          (fun q : X₁ × V₁ ↦ M₂.kernel ((x₂, u₂ k x₂), φ_v k q) (Prod.mk h' ⁻¹' S)) :=
        hker_v₂.comp (hφ_v_univ k)
      dsimp only [Γ]
      rw [Kernel.lintegral_compUniv_univ (γ k) (τ₁_step k) h' hcomp_univ]
      have houter_univ : @Measurable X₁ ℝ≥0∞ (universallyMeasurable X₁) inferInstance
          (fun b : X₁ ↦ ∫⁻ c : X₁ × V₁,
            M₂.kernel ((x₂, u₂ k x₂), φ_v k c) (Prod.mk h' ⁻¹' S)
              ∂(τ₁_step k b).toUniversallyMeasurable) :=
        Kernel.measurable_lintegral_univ_kernel_univ (τ₁_step k)
          (g := fun p : X₁ × (X₁ × V₁) ↦
            M₂.kernel ((x₂, u₂ k x₂), φ_v k p.2) (Prod.mk h' ⁻¹' S))
          (hcomp_univ.comp measurable_snd.universallyMeasurable)
      refine (lintegral_toUniversallyMeasurable (γ k h') houter_univ).trans (lintegral_congr_ae ?_)
      filter_upwards [hh'] with x₁ hx₁
      dsimp only [τ₁_step]
      have hcomp_v₁ : @Measurable V₁ ℝ≥0∞ (universallyMeasurable V₁) inferInstance
          (fun v₁ : V₁ ↦ M₂.kernel ((x₂, u₂ k x₂), φ_v k (x₁, v₁)) (Prod.mk h' ⁻¹' S)) :=
        hcomp_univ.comp
          ((@measurable_prodMk_left X₁ V₁ inferInstance inferInstance x₁).universallyMeasurable)
      rw [Kernel.lintegral_mapUnivProd_univ (τ₁ k) _ _ x₁ hcomp_univ,
        lintegral_toUniversallyMeasurable (τ₁ k x₁) hcomp_v₁]
      rfl
    have hLHS_eq :
        (∫⁻ h, M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁) k h
          {x'₁ | (R_hist k h, r x'₁) ∈ S} ∂P₁_k.toUniversallyMeasurable) =
        ∫⁻ h', (∫⁻ x₁, ∫⁻ v₁, eval₂ h' (x₁, v₁) ∂(τ₁ k x₁) ∂(γ k h'))
          ∂Q_k.toUniversallyMeasurable := by
      let Z := ((Π _ : Finset.Iic k, X₂) × X₁) × V₁
      let g_eval : Z → (X₂ × U₂) × V₂ := fun z ↦
        ((z.1.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩,
          u₂ k (z.1.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩)), φ_v k (z.1.2, z.2))
      have hg_eval_univ : @Measurable Z ((X₂ × U₂) × V₂) (universallyMeasurable Z) inferInstance
          g_eval := by
        have hpr1 : @Measurable Z (Π _ : Finset.Iic k, X₂) (universallyMeasurable Z) inferInstance
            (fun z ↦ z.1.1) :=
          measurable_fst.fst.mono (le_universallyMeasurable _) le_rfl
        have hprx2 : @Measurable Z X₂ (universallyMeasurable Z) inferInstance
            (fun z ↦ z.1.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩) :=
          (measurable_pi_apply _).comp hpr1
        have hpru2 : @Measurable Z U₂ (universallyMeasurable Z) inferInstance
            (fun z ↦ u₂ k (z.1.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) :=
          (hu₂ k).comp (measurable_to_universallyMeasurable_iff.mpr hprx2)
        have hprxv : @Measurable Z (X₁ × V₁) (universallyMeasurable Z) inferInstance
            (fun z ↦ (z.1.2, z.2)) :=
          (measurable_fst.snd.mono (le_universallyMeasurable _) le_rfl).prodMk
            (measurable_snd.mono (le_universallyMeasurable _) le_rfl)
        have hprv2 : @Measurable Z V₂ (universallyMeasurable Z) inferInstance
            (fun z ↦ φ_v k (z.1.2, z.2)) :=
          (hφ_v_univ k).comp (measurable_to_universallyMeasurable_iff.mpr hprxv)
        exact (hprx2.prodMk hpru2).prodMk hprv2
      let κ_det : Kernel[universallyMeasurable Z] Z ((X₂ × U₂) × V₂) :=
        @Kernel.deterministic Z ((X₂ × U₂) × V₂) (universallyMeasurable Z) inferInstance
          g_eval hg_eval_univ
      let η_ker : Kernel (Z × ((X₂ × U₂) × V₂)) X₂ :=
        M₂.kernel.comap Prod.snd measurable_snd
      let K_comp : Kernel[universallyMeasurable Z] Z X₂ :=
        Kernel.univCompKernel κ_det η_ker
      let S_lift : Set (Z × X₂) := {q | (q.1.1.1, q.2) ∈ S}
      have hS_lift_meas : MeasurableSet S_lift :=
        hS.preimage (measurable_fst.fst.fst.prodMk measurable_snd)
      let inner : ((Π _ : Finset.Iic k, X₂) × X₁) × V₁ → ℝ≥0∞ :=
        fun z ↦ eval₂ z.1.1 (z.1.2, z.2)
      have hinner_eq : (fun z : Z ↦ K_comp z {y' | (z, y') ∈ S_lift}) = inner := by
        funext z
        dsimp only [K_comp, S_lift]
        rw [Kernel.univCompKernel_apply]
        let η_slice := η_ker.comap (fun p ↦ (z, p)) measurable_prodMk_left
        have hκ_det : κ_det z = Measure.dirac (g_eval z) := rfl
        have hpre_eq : {y' : X₂ | (z, y') ∈ {q : Z × X₂ | (q.1.1.1, q.2) ∈ S}} =
            {y' : X₂ | (z.1.1, y') ∈ S} := rfl
        change (κ_det z).bind η_slice {y' | (z, y') ∈ S_lift} = inner z
        rw [hpre_eq, hκ_det, Measure.dirac_bind η_slice.measurable]
        simp only [η_slice, η_ker, Kernel.comap_apply, g_eval, inner, eval₂]
      have hinner_univ : @Measurable (((Π _ : Finset.Iic k, X₂) × X₁) × V₁) ℝ≥0∞
          (universallyMeasurable _) inferInstance inner := by
        rw [← hinner_eq]
        exact Kernel.measurable_universallyMeasurable_prodMk_apply K_comp
          hS_lift_meas.universallyMeasurableSet
      let τ₁_base : Kernel[universallyMeasurable ((Π _ : Finset.Iic k, X₂) × X₁)]
          ((Π _ : Finset.Iic k, X₂) × X₁) V₁ :=
        @Kernel.comap X₁ V₁ (universallyMeasurable X₁) inferInstance
          ((Π _ : Finset.Iic k, X₂) × X₁) (universallyMeasurable _) (τ₁ k)
          Prod.snd measurable_snd.universallyMeasurable
      have hτ₁_base_markov : IsMarkovKernel τ₁_base :=
        ⟨fun q ↦ by
          dsimp only [τ₁_base]; rw [Kernel.comap_apply]
          exact (‹∀ k, IsMarkovKernel (τ₁ k)› k).isProbabilityMeasure q.2⟩
      let g_pair : (Π _ : Finset.Iic k, X₂) × X₁ → ℝ≥0∞ :=
        fun q ↦ ∫⁻ v₁, eval₂ q.1 (q.2, v₁) ∂(τ₁ k q.2)
      have hg_pair_eq :
          (fun q : (Π _ : Finset.Iic k, X₂) × X₁ ↦
            ∫⁻ v₁, inner (q, v₁) ∂(τ₁_base q).toUniversallyMeasurable) = g_pair := by
        funext q
        have hτ_q : τ₁_base q = τ₁ k q.2 := by
          dsimp only [τ₁_base]; exact Kernel.comap_apply (τ₁ k) _ q
        have hinner_slice : @Measurable V₁ ℝ≥0∞ (universallyMeasurable V₁) inferInstance
            (fun v₁ : V₁ ↦ inner (q, v₁)) :=
          hinner_univ.comp
            ((@measurable_prodMk_left ((Π _ : Finset.Iic k, X₂) × X₁) V₁ inferInstance
              inferInstance q).universallyMeasurable)
        have hτ_um : (τ₁_base q).toUniversallyMeasurable =
            (τ₁ k q.2).toUniversallyMeasurable := by
          refine eq_toUniversallyMeasurable_of_forall_measurableSet fun s hs ↦ ?_
          rw [toUniversallyMeasurable_apply_of_measurableSet _ hs, hτ_q]
        rw [hτ_um, lintegral_toUniversallyMeasurable (τ₁ k q.2) hinner_slice]
      have hg_pair_univ : @Measurable ((Π _ : Finset.Iic k, X₂) × X₁) ℝ≥0∞
          (universallyMeasurable _) inferInstance g_pair := by
        rw [← hg_pair_eq]
        exact Kernel.measurable_lintegral_univ_kernel_univ τ₁_base hinner_univ
      have hker_step_eq (h : Π _ : Finset.Iic k, X₁) :
          M₁.histStepKernel μ₁ (MarkovAdversary.toHistory τ₁) k h
            {x'₁ | (R_hist k h, r x'₁) ∈ S} =
              g_pair (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) := by
        let A₁ : Set X₁ := {x'₁ | (R_hist k h, r x'₁) ∈ S}
        have hA₁ : MeasurableSet A₁ :=
          (hS.preimage (measurable_const.prodMk measurable_id)).preimage hr_meas
        rw [M₁.histStepKernel_apply_set μ₁ (MarkovAdversary.toHistory τ₁) k h hA₁]
        let x₁ : X₁ := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        have hμ₁_dirac : μ₁ k x₁ = Measure.dirac (u₁ k x₁) := rfl
        have hmeas_uv : Measurable (fun p : U₁ × V₁ ↦ M₁.kernel ((x₁, p.1), p.2) A₁) :=
          (M₁.kernel.measurable_coe hA₁).comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        have : SFinite (μ₁ k x₁) := inferInstance
        have : IsProbabilityMeasure (MarkovAdversary.toHistory τ₁ k h) :=
          (instIsMarkovKernelMarkovAdversaryToHistory τ₁ k).isProbabilityMeasure h
        have hmeas_int_u₁ : Measurable (fun u : U₁ ↦
            ∫⁻ v : V₁, M₁.kernel ((x₁, u), v) A₁ ∂(MarkovAdversary.toHistory τ₁ k h)) :=
          hmeas_uv.lintegral_prod_right'
        rw [MeasureTheory.lintegral_prod _ hmeas_uv.aemeasurable, hμ₁_dirac,
          lintegral_dirac' _ hmeas_int_u₁, MarkovAdversary.toHistory_apply]
        refine lintegral_congr fun v₁ ↦ ?_
        have hmap_v₁ := hφ_v_eq k x₁ v₁
        have hslice_S : MeasurableSet {y' : X₂ | (R_hist k h, y') ∈ S} :=
          hS.preimage (measurable_const.prodMk measurable_id)
        have hpre_A₁ : A₁ = r ⁻¹' {y' : X₂ | (R_hist k h, y') ∈ S} := rfl
        rw [hpre_A₁, ← Measure.map_apply hr_meas hslice_S, hmap_v₁]
      simp_rw [hker_step_eq]
      refine (lintegral_toUniversallyMeasurable P₁_k
        (hg_pair_univ.comp
          ((hR_hist_meas k).prodMk (measurable_pi_apply _)).universallyMeasurable)).trans ?_
      have hρ_int : ∫⁻ h, g_pair (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) ∂P₁_k =
          ∫⁻ q, g_pair q ∂(ρ k) := by
        dsimp only [ρ]
        rw [MeasureTheory.lintegral_map'
          (aemeasurable_of_measurable_universallyMeasurable hg_pair_univ (ρ k))
          (hρ_proj_meas k).aemeasurable]
      change ∫⁻ h, g_pair (R_hist k h, h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) ∂P₁_k = _
      rw [hρ_int, ← hdisint]
      have hae_g_pair : AEMeasurable g_pair (Q_k ⊗ₘ γ k) :=
        aemeasurable_of_measurable_universallyMeasurable hg_pair_univ (Q_k ⊗ₘ γ k)
      have hae_slice : ∀ᵐ h' ∂Q_k,
          (fun x₁ ↦ g_pair (h', x₁)) =ᵐ[γ k h'] fun x₁ ↦ hae_g_pair.mk g_pair (h', x₁) :=
        Measure.ae_ae_of_ae_compProd hae_g_pair.ae_eq_mk
      have h_rhs_ae_mk :
          (fun h' ↦ ∫⁻ x₁, hae_g_pair.mk g_pair (h', x₁) ∂(γ k h')) =ᵐ[Q_k]
            fun h' ↦ ∫⁻ x₁, g_pair (h', x₁) ∂(γ k h') := by
        filter_upwards [hae_slice] with h' hh'
        exact lintegral_congr_ae hh'.symm
      rw [lintegral_congr_ae hae_g_pair.ae_eq_mk,
        Measure.lintegral_compProd hae_g_pair.measurable_mk,
        lintegral_toUniversallyMeasurable_of_aemeasurable Q_k
          ((Measurable.lintegral_kernel_prod_right
            (f := fun a b ↦ hae_g_pair.mk g_pair (a, b))
            hae_g_pair.measurable_mk).aemeasurable.congr h_rhs_ae_mk)]
      exact lintegral_congr_ae h_rhs_ae_mk
    rw [hLHS_eq, lintegral_congr_ae hRHS_ae]
  have hQ_traj : Q = M₂.histTrajMeasure μ₂ τ₂ :=
    @Kernel.univTrajMeasure_eq_of_forall_map_univCompProd (fun _ : ℕ ↦ X₂) _ _
      M₂.initState.1 M₂.initState.2 (M₂.histStepKernel μ₂ τ₂)
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M₂ μ₂ τ₂ k) Q hQ_prob hQ0 hQ_step
  have hlabel_comp : M₁.labelTraj = M₂.labelTraj ∘ mapR := by
    funext x m
    exact hPASR.2.2.2 (x m) (r (x m)) (relFun_mem R hPASR.1 (x m))
  have hlabel_eq : M₁.labelTrajMeasure μ₁ τ₁ = M₂.histLabelTrajMeasure μ₂ τ₂ := by
    rw [RMDP.labelTrajMeasure_def, RMDP.histLabelTrajMeasure_def, hlabel_comp,
      ← Measure.map_map (M₂.measurable_labelTraj hM₂_label) hmapR]
    exact congrArg (Measure.map M₂.labelTraj) hQ_traj
  refine ⟨τ₂, hτ₂_markov, hlabel_eq, fun φ hφ ↦ ?_⟩
  rw [← M₁.labelTrajMeasure_apply μ₁ τ₁ hM₁_label hφ,
    ← M₂.histLabelTrajMeasure_apply μ₂ τ₂ hM₂_label hφ, hlabel_eq]

/-- Worst-case infimum inequality (`eq:PASR_synthesis`) against history-dependent adversaries:
for any universally measurable deterministic policy `u₂`, interface-compatible policy `u₁`, and
measurable label-trajectory event `φ`, the worst-case satisfaction probability in `M₂` over
history-dependent adversaries is at most the worst-case satisfaction probability in `M₁` over
Markov adversaries. -/
theorem pasr_policy_refinement_history_iInf {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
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
    {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    (⨅ (τ₂ : HistoryAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₂.histTrajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ {x | M₂.labelTraj x ∈ φ}) ≤
    (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ {x | M₁.labelTraj x ∈ φ}) := by
  refine le_iInf₂ fun τ₁ hτ₁ ↦ ?_
  obtain ⟨τ₂, hτ₂, _, heq⟩ :=
    pasr_policy_refinement_history M₁ hM₁_label M₂ hM₂_label hR_meas hPASR u₂ hu₂ u₁ hu₁ hint τ₁
  exact (iInf₂_le τ₂ hτ₂).trans (le_of_eq (heq φ hφ))

/-- Combined existential interface selection and history-adversary policy refinement: when
$\mathbb{V}_1$ is countable and $R$ is Borel measurable, any universally measurable deterministic
abstract policy $u_2$ admits a universally measurable deterministic concrete interface policy $u_1$
achieving the worst-case satisfaction probability inequality against history-dependent abstract
adversaries (`eq:PASR_synthesis`). -/
theorem exists_pasr_policy_refinement_history_of_countable {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁] [Countable V₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [TopologicalSpace V₂] [PolishSpace V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) [IsMarkovKernel M₁.kernel] (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) [IsMarkovKernel M₂.kernel] (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    ∃ (u₁ : ℕ → X₁ → U₁)
      (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k)),
      IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁ ∧
      (⨅ (τ₂ : HistoryAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        M₂.histTrajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂ {x | M₂.labelTraj x ∈ φ}) ≤
      (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁ {x | M₁.labelTraj x ∈ φ}) := by
  obtain ⟨u₁, hu₁, hint⟩ :=
    exists_univMeasurable_interface_policy_of_countable M₁ M₂ hR_meas hPASR u₂ hu₂
  exact ⟨u₁, hu₁, hint,
    pasr_policy_refinement_history_iInf M₁ hM₁_label M₂ hM₂_label hR_meas hPASR
      u₂ hu₂ u₁ hu₁ hint hφ⟩

/-- Non-degenerate joint-hypothesis witness for
`exists_pasr_policy_refinement_history_of_countable` instantiated on the 4-state / 3-state
alternating-game PASR (`example4RMDP₁`, `example4RMDP₂`, `example4Rel`), a nontrivial measurable
one-step label event `φ`, and any abstract deterministic policy `u₂ : ℕ → Ex4State₂ → Bool`. -/
theorem pasr_policy_refinement_history_nonvacuous (u₂ : ℕ → Ex4State₂ → Bool) :
    let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
    ¬ Subsingleton Ex4State₁ ∧ ¬ Subsingleton Ex4State₂ ∧
    ∃ (_ : IsMarkovKernel example4RMDP₁.kernel) (_ : IsMarkovKernel example4RMDP₂.kernel),
      Measurable example4RMDP₁.label ∧ Measurable example4RMDP₂.label ∧
      MeasurableSet example4Rel ∧ IsPASR example4RMDP₁ example4RMDP₂ example4Rel ∧
      MeasurableSet φ ∧ φ.Nonempty ∧ φ ≠ Set.univ ∧
      ∃ (u₁ : ℕ → Ex4State₁ → Bool)
        (hu₁ : ∀ k, @Measurable Ex4State₁ Bool
          (universallyMeasurable Ex4State₁) inferInstance (u₁ k)),
        IsInterfacePolicy example4RMDP₁ example4RMDP₂ example4Rel example_pasr.1 u₂ u₁ ∧
        (⨅ (τ₂ : HistoryAdversary Ex4State₂ Bool) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
          example4RMDP₂.histTrajMeasure
            (MarkovPolicy.deterministic u₂
              (fun k ↦ (measurable_of_countable (u₂ k)).mono (le_universallyMeasurable _) le_rfl))
            τ₂ {x | example4RMDP₂.labelTraj x ∈ φ}) ≤
        (⨅ (τ₁ : MarkovAdversary Ex4State₁ Bool) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
          example4RMDP₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
            {x | example4RMDP₁.labelTraj x ∈ φ}) := by
  let _ : TopologicalSpace Ex4State₁ := ⊥
  have : DiscreteTopology Ex4State₁ := ⟨rfl⟩
  have : Nonempty Ex4State₁ := ⟨.s0⟩
  let _ : TopologicalSpace Ex4State₂ := ⊥
  have : DiscreteTopology Ex4State₂ := ⟨rfl⟩
  have : Nonempty Ex4State₂ := ⟨.t0⟩
  let φ : Set (ℕ → Set Bool) := {ω | ω 1 = {true}}
  have hM₁_ker : IsMarkovKernel example4RMDP₁.kernel := inferInstance
  have hM₂_ker : IsMarkovKernel example4RMDP₂.kernel := inferInstance
  have hM₁_label : Measurable example4RMDP₁.label := measurable_of_countable _
  have hM₂_label : Measurable example4RMDP₂.label := measurable_of_countable _
  have hR_meas : MeasurableSet example4Rel := (Set.toFinite example4Rel).measurableSet
  have hPASR : IsPASR example4RMDP₁ example4RMDP₂ example4Rel := example_pasr
  have hφ_meas : MeasurableSet φ :=
    (measurableSet_singleton ({true} : Set Bool)).preimage (measurable_pi_apply 1)
  have hφ_ne : φ.Nonempty := ⟨fun _ ↦ {true}, rfl⟩
  have hφ_ne_univ : φ ≠ Set.univ := by
    intro h
    have hmem : (fun _ : ℕ ↦ (∅ : Set Bool)) ∈ φ := by rw [h]; trivial
    have h1 : (∅ : Set Bool) = {true} := hmem
    have ht : true ∈ (∅ : Set Bool) := h1 ▸ mem_singleton true
    exact ht
  have hu₂ : ∀ k, @Measurable Ex4State₂ Bool
      (universallyMeasurable Ex4State₂) inferInstance (u₂ k) :=
    fun k ↦ (measurable_of_countable (u₂ k)).mono (le_universallyMeasurable _) le_rfl
  refine ⟨fun h ↦ absurd (@Subsingleton.elim Ex4State₁ h .s0 .sA) (by decide),
    fun h ↦ absurd (@Subsingleton.elim Ex4State₂ h .t0 .tA) (by decide),
    hM₁_ker, hM₂_ker, hM₁_label, hM₂_label, hR_meas, hPASR, hφ_meas, hφ_ne, hφ_ne_univ,
    exists_pasr_policy_refinement_history_of_countable example4RMDP₁ hM₁_label
      example4RMDP₂ hM₂_label hR_meas hPASR u₂ hu₂ hφ_meas⟩

end HistoryAdversaryRefinement

end Papers.arxiv_2508_05062

end
