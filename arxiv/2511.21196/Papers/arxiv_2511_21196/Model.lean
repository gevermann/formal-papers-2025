module

public import PaperLib.Probability.ConvexOrder.Dilation
public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
public import TauCeti.Probability.Kernel.ProbabilityMeasure

public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Privacy-Constrained Signals: Model, Blackwell Order, and Permissible Sets

This module formalizes Section 2 (`\label{sec:model}`) of Zhang Xu and Wei Zhao,
*Privacy-Constrained Signals* (`arXiv:2511.21196v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` measure-theoretic and decision-theoretic carriers (`MeasureTheory.ProbabilityMeasure`,
`ProbabilityTheory.Kernel`, `ProbabilityTheory.posterior`, `TauCeti.Probability.samplingKernel`,
`ProbabilityTheory.IsDilationKernel`, `ProbabilityTheory.ConvexOrder`, and
`ProbabilityTheory.IsBlackwellSufficient`).

## Main declarations

* `Papers.«arxiv-2511.21196».Signal`: randomized information structure
  $\pi : \Omega \times [0, 1] \to S$ on a measurable state space $\Omega$ and measurable signal
  space $S$.
* `Papers.«arxiv-2511.21196».Signal.kernel`, `Papers.«arxiv-2511.21196».Signal.dist`,
  `Papers.«arxiv-2511.21196».Signal.posteriorKernel`,
  `Papers.«arxiv-2511.21196».Signal.posteriorBelief`,
  `Papers.«arxiv-2511.21196».Signal.beliefDist`: induced Markov experiment $p_\omega^\pi$, signal
  distribution $p^\pi$, regular conditional posterior kernel $\mu_s$, and belief distribution
  $\langle \pi \rangle \in \Delta(\Delta(\Omega))$.
* `Papers.«arxiv-2511.21196».marginalize`, `Papers.«arxiv-2511.21196».marginalizeBeliefDist`,
  `Papers.«arxiv-2511.21196».Signal.privacyBeliefDist`: marginalization $(\cdot)^\theta$ from
  $\Delta(\Omega)$ and $\Delta(\Delta(\Omega))$ to $\Delta(\Theta)$ and $\Delta(\Delta(\Theta))$,
  giving $\mu^\theta$, $\tau^\theta$, and $\langle \pi \rangle^\theta$.
* `Papers.«arxiv-2511.21196».IsBayesianPlausible`, `Papers.«arxiv-2511.21196».IsDilation`,
  `Papers.«arxiv-2511.21196».BlackwellDom`, `Papers.«arxiv-2511.21196».StrictBlackwellDom`,
  `Papers.«arxiv-2511.21196».BlackwellEquiv`, `Papers.«arxiv-2511.21196».SignalBlackwellDom`,
  `Papers.«arxiv-2511.21196».SignalPrivacyBlackwellDom`: Bayesian-plausible belief sets
  $\mathcal{T}$ and $\Gamma$, dilation kernels, and Blackwell dominance orders $\succeq$, $\succ$,
  $\sim$, and $\succeq_\theta$.
* `Papers.«arxiv-2511.21196».IsBlackwellLowerSet`, `Papers.«arxiv-2511.21196».IsSeqClosedBeliefSet`,
  `Papers.«arxiv-2511.21196».frontier`, `Papers.«arxiv-2511.21196».IsPrivacyConstrained`,
  `Papers.«arxiv-2511.21196».signalFrontier`: Assumptions 1–2 (`\label{ass:blackwell_closeness}`,
  `\label{ass:closed_set}`), the Blackwell frontier $\overline{\mathcal{P}}$,
  $\mathcal{P}$-privacy-constrained signals $\Pi_{\mathcal{P}}$, and their frontier
  $\overline{\Pi}_{\mathcal{P}}$.
* `Papers.«arxiv-2511.21196».privacyPreservingSet`, `Papers.«arxiv-2511.21196».singleBoundSet`:
  Examples 1–2 (`\label{eg:single_bound}`), verified to satisfy Assumptions 1–2.

## Source correspondence

* Section 2 (`\label{sec:model}`): `Signal`, `Signal.kernel`, `Signal.dist`,
  `Signal.posteriorKernel`, `Signal.posteriorBelief`, `Signal.beliefDist`, `marginalize`,
  `marginalizeBeliefDist`, `Signal.privacyBeliefDist`, `IsBayesianPlausible`, `IsDilation`,
  `BlackwellDom`, `StrictBlackwellDom`, `BlackwellEquiv`, `SignalBlackwellDom`,
  `SignalPrivacyBlackwellDom`.
* Assumption 1 (`\label{ass:blackwell_closeness}`): `IsBlackwellLowerSet`.
* Assumption 2 (`\label{ass:closed_set}`): `IsSeqClosedBeliefSet`.
* Blackwell frontier $\overline{\mathcal{P}}$: `frontier`, `mem_frontier_iff`.
* Definition 1 (Privacy-constrained signal): `IsPrivacyConstrained`, `isPrivacyConstrained_iff`.
* Example 1 (Privacy-preserving signals): `privacyPreservingSet`.
* Example 2 (`\label{eg:single_bound}`, Single-bound privacy): `singleBoundSet`,
  `isBlackwellLowerSet_singleBoundSet`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2511_21196

/-! ### Canonical carrier helpers and marginalization maps -/

section Marginalization

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- Marginalization of a probability belief `μ : ProbabilityMeasure Ω` along a measurable privacy
variable `θ : Ω → Θ`, sending `μ` to `μ^θ = μ.map θ : ProbabilityMeasure Θ`. -/
def marginalize (θ : Ω → Θ) (μ : ProbabilityMeasure Ω) : ProbabilityMeasure Θ :=
  μ.map θ

/-- Definitional unfolding of `marginalize`. -/
lemma marginalize_def (θ : Ω → Θ) (μ : ProbabilityMeasure Ω) :
    marginalize θ μ = μ.map θ := by rfl

/-- Underlying measure of `marginalize θ μ` is `(μ : Measure Ω).map θ`. -/
@[simp, grind =]
lemma toMeasure_marginalize (θ : Ω → Θ) (μ : ProbabilityMeasure Ω) :
    (marginalize θ μ : Measure Θ) = (μ : Measure Ω).map θ := by
  simp [marginalize_def]

/-- Evaluation of `marginalize θ μ` on a measurable set `B ⊆ Θ`. -/
lemma marginalize_apply {θ : Ω → Θ} (hθ : Measurable θ) (μ : ProbabilityMeasure Ω)
    {B : Set Θ} (hB : MeasurableSet B) :
    (marginalize θ μ : Measure Θ) B = (μ : Measure Ω) (θ ⁻¹' B) := by
  rw [toMeasure_marginalize, Measure.map_apply hθ hB]

/-- Marginalization `μ ↦ μ^θ` is measurable with respect to the Giry σ-algebras on
`ProbabilityMeasure Ω` and `ProbabilityMeasure Θ`. -/
@[fun_prop]
theorem measurable_marginalize {θ : Ω → Θ} (hθ : Measurable θ) :
    Measurable (marginalize θ) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hfun : (fun μ : ProbabilityMeasure Ω ↦ (Measure.map θ (μ : Measure Ω)) B) =
      fun μ : ProbabilityMeasure Ω ↦ (μ : Measure Ω) (θ ⁻¹' B) := by
    ext μ
    exact Measure.map_apply hθ hB
  rw [hfun]
  exact (Measure.measurable_coe (hθ hB)).comp measurable_subtype_coe

/-- Marginalization of a distribution over state beliefs
`τ : ProbabilityMeasure (ProbabilityMeasure Ω)` along `θ : Ω → Θ`, producing
`τ^θ = τ.map (marginalize θ) : ProbabilityMeasure (ProbabilityMeasure Θ)`. -/
def marginalizeBeliefDist (θ : Ω → Θ) (τ : ProbabilityMeasure (ProbabilityMeasure Ω)) :
    ProbabilityMeasure (ProbabilityMeasure Θ) :=
  τ.map (marginalize θ)

/-- Definitional unfolding of `marginalizeBeliefDist`. -/
lemma marginalizeBeliefDist_def (θ : Ω → Θ) (τ : ProbabilityMeasure (ProbabilityMeasure Ω)) :
    marginalizeBeliefDist θ τ = τ.map (marginalize θ) := by rfl

/-- Underlying measure of `marginalizeBeliefDist θ τ`. -/
@[simp, grind =]
lemma toMeasure_marginalizeBeliefDist (θ : Ω → Θ)
    (τ : ProbabilityMeasure (ProbabilityMeasure Ω)) :
    (marginalizeBeliefDist θ τ : Measure (ProbabilityMeasure Θ)) =
      (τ : Measure (ProbabilityMeasure Ω)).map (marginalize θ) := by
  simp [marginalizeBeliefDist_def]

/-- Pushing the tautological sampling kernel `TauCeti.Probability.samplingKernel Θ` against
`marginalizeBeliefDist θ τ` recovers `(samplingKernel Ω ∘ₘ τ).map θ`. -/
theorem samplingKernel_comp_marginalizeBeliefDist {θ : Ω → Θ} (hθ : Measurable θ)
    (τ : ProbabilityMeasure (ProbabilityMeasure Ω)) :
    TauCeti.Probability.samplingKernel Θ ∘ₘ (marginalizeBeliefDist θ τ :
      Measure (ProbabilityMeasure Θ)) =
      (TauCeti.Probability.samplingKernel Ω ∘ₘ (τ : Measure (ProbabilityMeasure Ω))).map θ := by
  ext B hB
  rw [toMeasure_marginalizeBeliefDist, Measure.bind_apply hB
    (TauCeti.Probability.samplingKernel Θ).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_marginalize hθ),
    Measure.map_apply hθ hB,
    Measure.bind_apply (hθ hB) (TauCeti.Probability.samplingKernel Ω).aemeasurable]
  refine lintegral_congr fun μ ↦ ?_
  simp only [TauCeti.Probability.samplingKernel_apply]
  exact marginalize_apply hθ μ hB

end Marginalization

/-! ### Signals, posterior kernels, and belief distributions -/

section Signals

/-- Canonical uniform randomization measure on `[0, 1]` (`unitInterval`). -/
def unitUniformMeasure : Measure I :=
  volume

/-- `unitUniformMeasure` on `I = Set.Icc (0 : ℝ) 1` is a probability measure. -/
instance isProbabilityMeasure_unitUniformMeasure : IsProbabilityMeasure unitUniformMeasure := by
  unfold unitUniformMeasure
  infer_instance

/-- A **signal** (randomized information structure) on a measurable state space `Ω` with
realizations in a measurable signal space `S`, represented by a measurable map
`π : Ω × I → S` using an auxiliary uniform randomizer `r ∈ I = [0, 1]`. -/
@[ext]
structure Signal (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] where
  /-- Underlying measurable signal map `π : Ω × [0, 1] → S`. -/
  toFun : Ω × I → S
  /-- Joint measurability of `π` on `Ω × [0, 1]`. -/
  measurable_toFun : Measurable toFun

namespace Signal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Conditional probability kernel `p_ω^π(·) = P(π ∈ · | ω)` induced by a signal `π`, mapping each
state `ω : Ω` to the pushforward of `unitUniformMeasure` along `r ↦ π (ω, r)`. -/
def kernel (π : Signal Ω S) : Kernel Ω S :=
  ((Kernel.const Ω unitUniformMeasure) ⊗ₖ Kernel.deterministic π.toFun π.measurable_toFun).snd

/-- Evaluation of `π.kernel ω` on a measurable event `B ⊆ S`. -/
lemma kernel_apply (π : Signal Ω S) (ω : Ω) {B : Set S} (hB : MeasurableSet B) :
    π.kernel ω B = unitUniformMeasure {r : I | π.toFun (ω, r) ∈ B} := by
  rw [kernel, Kernel.snd_apply' _ _ hB,
    Kernel.compProd_apply (measurable_snd hB), Kernel.const_apply]
  simp_rw [Kernel.deterministic_apply' π.measurable_toFun _
    (measurable_prodMk_left (measurable_snd hB))]
  exact lintegral_indicator_one (π.measurable_toFun.comp measurable_prodMk_left hB)

/-- Every signal kernel `π.kernel : Kernel Ω S` is a Markov kernel. -/
instance isMarkovKernel_kernel (π : Signal Ω S) : IsMarkovKernel π.kernel := by
  unfold kernel
  infer_instance

/-- Unconditional signal distribution `p^π = π.kernel ∘ₘ μ₀` induced by prior `μ₀` on `Ω`. -/
def dist (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) : ProbabilityMeasure S :=
  ⟨π.kernel ∘ₘ (μ₀ : Measure Ω), inferInstance⟩

/-- Underlying measure of `π.dist μ₀` is `π.kernel ∘ₘ (μ₀ : Measure Ω)`. -/
@[simp, grind =]
lemma toMeasure_dist (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    (π.dist μ₀ : Measure S) = π.kernel ∘ₘ (μ₀ : Measure Ω) := by rfl

/-- Joint distribution `(μ₀ : Measure Ω) ⊗ₘ π.kernel` coincides with the pushforward of
`(μ₀ : Measure Ω).prod unitUniformMeasure` under `(ω, r) ↦ (ω, π (ω, r))`. -/
theorem compProd_kernel_eq_map (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    (μ₀ : Measure Ω) ⊗ₘ π.kernel =
      ((μ₀ : Measure Ω).prod unitUniformMeasure).map fun p : Ω × I ↦ (p.1, π.toFun p) := by
  ext E hE
  rw [Measure.compProd_apply hE,
    Measure.map_apply (measurable_fst.prodMk π.measurable_toFun) hE,
    Measure.prod_apply (measurable_fst.prodMk π.measurable_toFun hE)]
  refine lintegral_congr fun ω ↦ ?_
  rw [π.kernel_apply ω (measurable_prodMk_left hE)]
  rfl

/-- Unconditional signal distribution `(π.dist μ₀ : Measure S)` equals the pushforward of the
product measure `(μ₀ : Measure Ω).prod unitUniformMeasure` along `π`. -/
theorem toMeasure_dist_eq_map_prod (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    (π.dist μ₀ : Measure S) = ((μ₀ : Measure Ω).prod unitUniformMeasure).map π.toFun := by
  rw [toMeasure_dist, ← Measure.snd_compProd, compProd_kernel_eq_map]
  ext B hB
  rw [Measure.snd_apply hB, Measure.map_apply (measurable_fst.prodMk π.measurable_toFun)
    (measurable_snd hB), Measure.map_apply π.measurable_toFun hB]
  rfl

section Posterior

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Regular conditional posterior kernel `s ↦ μ_s` (`π.kernel † (μ₀ : Measure Ω)`) on a standard
Borel state space `Ω`. -/
def posteriorKernel (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) : Kernel S Ω :=
  π.kernel † (μ₀ : Measure Ω)

/-- Definitional unfolding of `Signal.posteriorKernel`. -/
lemma posteriorKernel_def (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    π.posteriorKernel μ₀ = π.kernel † (μ₀ : Measure Ω) := by rfl

/-- `π.posteriorKernel μ₀` is a Markov kernel. -/
instance isMarkovKernel_posteriorKernel (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    IsMarkovKernel (π.posteriorKernel μ₀) := by
  unfold posteriorKernel
  infer_instance

/-- Bundled posterior belief map `s ↦ μ_s : S → ProbabilityMeasure Ω`. -/
def posteriorBelief (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) (s : S) :
    ProbabilityMeasure Ω :=
  (π.posteriorKernel μ₀).probabilityMeasure s

/-- Underlying measure of `π.posteriorBelief μ₀ s` is `π.posteriorKernel μ₀ s`. -/
@[simp, grind =]
lemma toMeasure_posteriorBelief (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) (s : S) :
    (π.posteriorBelief μ₀ s : Measure Ω) = π.posteriorKernel μ₀ s := by
  simp [posteriorBelief]

/-- Measurability of the posterior belief map `s ↦ μ_s : S → ProbabilityMeasure Ω`. -/
@[fun_prop]
theorem measurable_posteriorBelief (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    Measurable (π.posteriorBelief μ₀) :=
  Kernel.measurable_probabilityMeasure _

/-- Distribution of posterior beliefs `⟨π⟩ ∈ Δ(Δ(Ω))` induced by `π` under prior `μ₀`. -/
def beliefDist (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    ProbabilityMeasure (ProbabilityMeasure Ω) :=
  (π.dist μ₀).map (π.posteriorBelief μ₀)

/-- Underlying measure of `π.beliefDist μ₀`. -/
@[simp, grind =]
lemma toMeasure_beliefDist (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    (π.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) =
      (π.dist μ₀ : Measure S).map (π.posteriorBelief μ₀) := by
  simp [beliefDist]

/-- **Bayesian plausibility of `⟨π⟩`**: the expectation of posterior beliefs under `⟨π⟩` equals
the prior `μ₀` (`samplingKernel Ω ∘ₘ ⟨π⟩ = μ₀`). -/
theorem samplingKernel_comp_beliefDist (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    TauCeti.Probability.samplingKernel Ω ∘ₘ
      (π.beliefDist μ₀ : Measure (ProbabilityMeasure Ω)) = (μ₀ : Measure Ω) := by
  ext A hA
  rw [toMeasure_beliefDist,
    Measure.bind_apply hA (TauCeti.Probability.samplingKernel Ω).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hA) (measurable_posteriorBelief π μ₀)]
  have hcomp := posterior_comp_self (κ := π.kernel) (μ := (μ₀ : Measure Ω))
  have heval := congrFun (congrArg (fun m : Measure Ω ↦ (m : Set Ω → ℝ≥0∞)) hcomp) A
  rw [Measure.bind_apply hA (posterior π.kernel (μ₀ : Measure Ω)).aemeasurable] at heval
  simpa [posteriorKernel, toMeasure_posteriorBelief] using heval

/-- Distribution of posterior beliefs about privacy `⟨π⟩^θ ∈ Δ(Δ(Θ))` induced by `π` along a
measurable privacy variable `θ : Ω → Θ`. -/
def privacyBeliefDist {Θ : Type*} [MeasurableSpace Θ] (θ : Ω → Θ) (π : Signal Ω S)
    (μ₀ : ProbabilityMeasure Ω) : ProbabilityMeasure (ProbabilityMeasure Θ) :=
  marginalizeBeliefDist θ (π.beliefDist μ₀)

/-- Definitional unfolding of `Signal.privacyBeliefDist`. -/
lemma privacyBeliefDist_def {Θ : Type*} [MeasurableSpace Θ] (θ : Ω → Θ) (π : Signal Ω S)
    (μ₀ : ProbabilityMeasure Ω) :
    π.privacyBeliefDist θ μ₀ = marginalizeBeliefDist θ (π.beliefDist μ₀) := by rfl

/-- Bayesian plausibility of `⟨π⟩^θ`: its barycenter equals `μ₀^θ`. -/
theorem samplingKernel_comp_privacyBeliefDist {Θ : Type*} [MeasurableSpace Θ] {θ : Ω → Θ}
    (hθ : Measurable θ) (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    TauCeti.Probability.samplingKernel Θ ∘ₘ
      (π.privacyBeliefDist θ μ₀ : Measure (ProbabilityMeasure Θ)) =
      (marginalize θ μ₀ : Measure Θ) := by
  rw [privacyBeliefDist, samplingKernel_comp_marginalizeBeliefDist hθ,
    samplingKernel_comp_beliefDist, toMeasure_marginalize]

end Posterior

/-- **Join of two signals** `(π₁ ∨ π₂)(ω, r) = (π₁(ω, r), π₂(ω, r))` into `S₁ × S₂`. -/
def join {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) : Signal Ω (S₁ × S₂) where
  toFun p := (π₁.toFun p, π₂.toFun p)
  measurable_toFun := π₁.measurable_toFun.prodMk π₂.measurable_toFun

/-- Evaluation of `π₁.join π₂`. -/
@[simp, grind =]
lemma join_apply {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) (p : Ω × I) :
    (π₁.join π₂).toFun p = (π₁.toFun p, π₂.toFun p) := by rfl

/-- A signal `π₂ : Signal Ω S₂` is **conditionally privacy-preserving given `π₁ : Signal Ω S₁`**
(with respect to prior `μ₀` and privacy variable `θ : Ω → Θ`) if for `(π₁ ∨ π₂)`-almost every
realization `(s₁, s₂)`, the marginal posterior about `θ` given `(s₁, s₂)` agrees with the
marginal posterior about `θ` given `s₁` alone: `μ_{(s₁, s₂)}^θ = μ_{s₁}^θ`. -/
def IsCondPrivacyPreserving [StandardBorelSpace Ω] [Nonempty Ω]
    {Θ S₁ S₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ) (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) : Prop :=
  ∀ᵐ p ∂((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)),
    marginalize θ ((π₁.join π₂).posteriorBelief μ₀ p) =
      marginalize θ (π₁.posteriorBelief μ₀ p.1)

/-- Definitional unfolding of `Signal.IsCondPrivacyPreserving`. -/
lemma isCondPrivacyPreserving_def [StandardBorelSpace Ω] [Nonempty Ω]
    {Θ S₁ S₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ) (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) :
    IsCondPrivacyPreserving μ₀ θ π₁ π₂ =
      (∀ᵐ p ∂((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)),
        marginalize θ ((π₁.join π₂).posteriorBelief μ₀ p) =
          marginalize θ (π₁.posteriorBelief μ₀ p.1)) := by rfl

/-- Characterization of `Signal.IsCondPrivacyPreserving`. -/
@[simp, grind =]
lemma isCondPrivacyPreserving_iff [StandardBorelSpace Ω] [Nonempty Ω]
    {Θ S₁ S₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} {π₁ : Signal Ω S₁} {π₂ : Signal Ω S₂} :
    IsCondPrivacyPreserving μ₀ θ π₁ π₂ ↔
      ∀ᵐ p ∂((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)),
        marginalize θ ((π₁.join π₂).posteriorBelief μ₀ p) =
          marginalize θ (π₁.posteriorBelief μ₀ p.1) := by rfl

/-- If `π₂` is conditionally privacy-preserving given `π₁`, then the joint signal `π₁ ∨ π₂`
induces the exact same distribution of privacy posteriors as `π₁`: `⟨π₁ ∨ π₂⟩^θ = ⟨π₁⟩^θ`. -/
theorem privacyBeliefDist_join_eq_of_isCondPrivacyPreserving [StandardBorelSpace Ω] [Nonempty Ω]
    {Θ S₁ S₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ} (hθ : Measurable θ)
    {π₁ : Signal Ω S₁} {π₂ : Signal Ω S₂}
    (hcond : IsCondPrivacyPreserving μ₀ θ π₁ π₂) :
    (π₁.join π₂).privacyBeliefDist θ μ₀ = π₁.privacyBeliefDist θ μ₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hfst : ((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)).map Prod.fst =
      (π₁.dist μ₀ : Measure S₁) := by
    rw [toMeasure_dist_eq_map_prod, toMeasure_dist_eq_map_prod,
      Measure.map_map measurable_fst (π₁.join π₂).measurable_toFun]
    rfl
  rw [privacyBeliefDist, toMeasure_marginalizeBeliefDist, toMeasure_beliefDist,
    Measure.map_map (measurable_marginalize hθ) (measurable_posteriorBelief _ _)]
  change Measure.map (fun p : S₁ × S₂ ↦
      marginalize θ ((π₁.join π₂).posteriorBelief μ₀ p))
      ((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)) = _
  rw [Measure.map_congr hcond]
  change Measure.map ((marginalize θ ∘ π₁.posteriorBelief μ₀) ∘ Prod.fst)
      ((π₁.join π₂).dist μ₀ : Measure (S₁ × S₂)) = _
  rw [← Measure.map_map ((measurable_marginalize hθ).comp (measurable_posteriorBelief π₁ μ₀))
      measurable_fst,
    hfst, privacyBeliefDist, toMeasure_marginalizeBeliefDist, toMeasure_beliefDist,
    Measure.map_map (measurable_marginalize hθ) (measurable_posteriorBelief π₁ μ₀)]

end Signal

end Signals

/-! ### Bayesian plausibility, dilations, and Blackwell dominance -/

section BlackwellOrder

variable {α : Type*} [MeasurableSpace α]

/-- A distribution over beliefs `τ : ProbabilityMeasure (ProbabilityMeasure α)` is
**Bayesian-plausible** for a prior `μ₀ : ProbabilityMeasure α` if its barycenter equals `μ₀`:
`samplingKernel α ∘ₘ τ = μ₀`. This defines the sets `𝒯` (on `Ω`) and `Γ` (on `Θ`). -/
def IsBayesianPlausible (μ₀ : ProbabilityMeasure α)
    (τ : ProbabilityMeasure (ProbabilityMeasure α)) : Prop :=
  TauCeti.Probability.samplingKernel α ∘ₘ (τ : Measure (ProbabilityMeasure α)) =
    (μ₀ : Measure α)

/-- Definitional unfolding of `IsBayesianPlausible`. -/
lemma isBayesianPlausible_def (μ₀ : ProbabilityMeasure α)
    (τ : ProbabilityMeasure (ProbabilityMeasure α)) :
    IsBayesianPlausible μ₀ τ =
      (TauCeti.Probability.samplingKernel α ∘ₘ (τ : Measure (ProbabilityMeasure α)) =
        (μ₀ : Measure α)) := by rfl

/-- Characterization of `IsBayesianPlausible`. -/
@[simp, grind =]
lemma isBayesianPlausible_iff {μ₀ : ProbabilityMeasure α}
    {τ : ProbabilityMeasure (ProbabilityMeasure α)} :
    IsBayesianPlausible μ₀ τ ↔
      TauCeti.Probability.samplingKernel α ∘ₘ (τ : Measure (ProbabilityMeasure α)) =
        (μ₀ : Measure α) := by rfl

/-- The set of all Bayesian-plausible distributions over beliefs for prior `μ₀`. -/
def bayesianPlausibleSet (μ₀ : ProbabilityMeasure α) :
    Set (ProbabilityMeasure (ProbabilityMeasure α)) :=
  {τ | IsBayesianPlausible μ₀ τ}

/-- Membership in `bayesianPlausibleSet μ₀`. -/
@[simp, grind =]
lemma mem_bayesianPlausibleSet_iff {μ₀ : ProbabilityMeasure α}
    {τ : ProbabilityMeasure (ProbabilityMeasure α)} :
    τ ∈ bayesianPlausibleSet μ₀ ↔ IsBayesianPlausible μ₀ τ := by rfl

/-- Every signal induces a Bayesian-plausible belief distribution `⟨π⟩ ∈ 𝒯`. -/
theorem Signal.isBayesianPlausible_beliefDist {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S]
    (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    IsBayesianPlausible μ₀ (π.beliefDist μ₀) :=
  π.samplingKernel_comp_beliefDist μ₀

/-- Every signal induces a Bayesian-plausible privacy belief distribution `⟨π⟩^θ ∈ Γ`. -/
theorem Signal.isBayesianPlausible_privacyBeliefDist {Ω Θ S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Θ] [MeasurableSpace S]
    {θ : Ω → Θ} (hθ : Measurable θ) (π : Signal Ω S) (μ₀ : ProbabilityMeasure Ω) :
    IsBayesianPlausible (marginalize θ μ₀) (π.privacyBeliefDist θ μ₀) :=
  π.samplingKernel_comp_privacyBeliefDist hθ μ₀

/-- A Markov kernel `K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α)` is a **dilation**
relative to `τ' : ProbabilityMeasure (ProbabilityMeasure α)` (Footnote 3,
`\label{footnote:dilation}`) if for `τ'`-almost every belief `μ'`, the barycenter of `K μ'`
equals `μ'`: `samplingKernel α ∘ₘ K μ' = μ'`. -/
def IsDilation (K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α))
    (τ' : ProbabilityMeasure (ProbabilityMeasure α)) : Prop :=
  IsMarkovKernel K ∧
    ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure α)),
      TauCeti.Probability.samplingKernel α ∘ₘ K μ' = (μ' : Measure α)

/-- Definitional unfolding of `IsDilation`. -/
lemma isDilation_def (K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α))
    (τ' : ProbabilityMeasure (ProbabilityMeasure α)) :
    IsDilation K τ' =
      (IsMarkovKernel K ∧
        ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure α)),
          TauCeti.Probability.samplingKernel α ∘ₘ K μ' = (μ' : Measure α)) := by rfl

/-- Characterization of `IsDilation`. -/
@[simp, grind =]
lemma isDilation_iff {K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α)}
    {τ' : ProbabilityMeasure (ProbabilityMeasure α)} :
    IsDilation K τ' ↔
      IsMarkovKernel K ∧
        ∀ᵐ μ' ∂(τ' : Measure (ProbabilityMeasure α)),
          TauCeti.Probability.samplingKernel α ∘ₘ K μ' = (μ' : Measure α) := by rfl

/-- `τ` is a **mean-preserving spread** (Blackwell dominates) `τ'` (`τ ⪰ τ'`) if there exists a
dilation `K` relative to `τ'` such that `τ = K ∘ₘ τ'`. -/
def BlackwellDom (τ τ' : ProbabilityMeasure (ProbabilityMeasure α)) : Prop :=
  ∃ K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α),
    IsDilation K τ' ∧ (τ : Measure (ProbabilityMeasure α)) =
      K ∘ₘ (τ' : Measure (ProbabilityMeasure α))

/-- Definitional unfolding of `BlackwellDom`. -/
lemma blackwellDom_def (τ τ' : ProbabilityMeasure (ProbabilityMeasure α)) :
    BlackwellDom τ τ' =
      (∃ K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α),
        IsDilation K τ' ∧ (τ : Measure (ProbabilityMeasure α)) =
          K ∘ₘ (τ' : Measure (ProbabilityMeasure α))) := by rfl

/-- Characterization of `BlackwellDom`. -/
@[simp, grind =]
lemma blackwellDom_iff {τ τ' : ProbabilityMeasure (ProbabilityMeasure α)} :
    BlackwellDom τ τ' ↔
      ∃ K : Kernel (ProbabilityMeasure α) (ProbabilityMeasure α),
        IsDilation K τ' ∧ (τ : Measure (ProbabilityMeasure α)) =
          K ∘ₘ (τ' : Measure (ProbabilityMeasure α)) := by rfl

/-- **Strict Blackwell dominance** `τ ≻ τ'`: `τ ⪰ τ'` and `¬ (τ' ⪰ τ)`. -/
def StrictBlackwellDom (τ τ' : ProbabilityMeasure (ProbabilityMeasure α)) : Prop :=
  BlackwellDom τ τ' ∧ ¬ BlackwellDom τ' τ

/-- **Blackwell equivalence** `τ ~ τ'`: `τ ⪰ τ'` and `τ' ⪰ τ`. -/
def BlackwellEquiv (τ τ' : ProbabilityMeasure (ProbabilityMeasure α)) : Prop :=
  BlackwellDom τ τ' ∧ BlackwellDom τ' τ

/-- Definitional unfolding of `BlackwellEquiv`. -/
lemma blackwellEquiv_def (τ τ' : ProbabilityMeasure (ProbabilityMeasure α)) :
    BlackwellEquiv τ τ' = (BlackwellDom τ τ' ∧ BlackwellDom τ' τ) := by rfl

/-- `BlackwellDom` is reflexive via the identity Markov kernel `Kernel.id`. -/
theorem BlackwellDom.refl (τ : ProbabilityMeasure (ProbabilityMeasure α)) :
    BlackwellDom τ τ := by
  refine ⟨Kernel.id, ⟨inferInstance, ae_of_all _ fun μ' ↦ ?_⟩, Measure.id_comp.symm⟩
  rw [Kernel.id_apply, Measure.dirac_bind (Kernel.measurable _),
    TauCeti.Probability.samplingKernel_apply]

/-- `BlackwellDom` is transitive via Markov kernel composition `K₂ ∘ₖ K₁` on any countably
generated measurable space `α` (in particular, every standard Borel space). -/
theorem BlackwellDom.trans [MeasurableSpace.CountablyGenerated α]
    {τ₁ τ₂ τ₃ : ProbabilityMeasure (ProbabilityMeasure α)}
    (h₂₁ : BlackwellDom τ₂ τ₁) (h₃₂ : BlackwellDom τ₃ τ₂) :
    BlackwellDom τ₃ τ₁ := by
  rcases h₂₁ with ⟨K₁, ⟨hK₁_markov, hK₁_mean⟩, hτ₂⟩
  rcases h₃₂ with ⟨K₂, ⟨hK₂_markov, hK₂_mean⟩, hτ₃⟩
  refine ⟨K₂ ∘ₖ K₁, ⟨inferInstance, ?_⟩, ?_⟩
  · let lhs : ProbabilityMeasure α → ProbabilityMeasure α :=
      (TauCeti.Probability.samplingKernel α ∘ₖ (K₂ ∘ₖ K₁)).probabilityMeasure
    have hae : lhs =ᵐ[(τ₁ : Measure (ProbabilityMeasure α))] id := by
      refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq fun A hA ↦ ?_
      let bad : Set (ProbabilityMeasure α) :=
        {μ'' | ∫⁻ μ''' : ProbabilityMeasure α,
          (TauCeti.Probability.samplingKernel α μ''') A ∂(K₂ μ'') ≠ (μ'' : Measure α) A}
      have hbad_meas : MeasurableSet bad := by
        have hm1 : Measurable (fun μ'' : ProbabilityMeasure α ↦
            ∫⁻ μ''' : ProbabilityMeasure α,
              (TauCeti.Probability.samplingKernel α μ''') A ∂(K₂ μ'')) :=
          (Kernel.measurable_coe _ hA).lintegral_kernel
        have hm2 : Measurable (fun μ'' : ProbabilityMeasure α ↦ (μ'' : Measure α) A) :=
          (Measure.measurable_coe hA).comp measurable_subtype_coe
        exact (measurableSet_eq_fun hm1 hm2).compl
      have hK₂_bad : (τ₂ : Measure (ProbabilityMeasure α)) bad = 0 := by
        rw [ae_iff] at hK₂_mean
        refine measure_mono_null (fun μ'' hμ'' ↦ ?_) hK₂_mean
        intro heq
        apply hμ''
        have hev := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) heq) A
        rwa [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable] at hev
      rw [hτ₂, Measure.bind_apply hbad_meas K₁.aemeasurable] at hK₂_bad
      have hK₁_ae := (lintegral_eq_zero_iff (K₁.measurable_coe hbad_meas)).mp hK₂_bad
      filter_upwards [hK₁_mean, hK₁_ae] with μ' h1 h2
      dsimp only [lhs, id]
      rw [Kernel.probabilityMeasure_toMeasure, Kernel.comp_apply,
        Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable,
        Kernel.comp_apply,
        Measure.lintegral_bind K₂.aemeasurable (Kernel.measurable_coe _ hA).aemeasurable]
      have h2' : ∀ᵐ μ'' ∂(K₁ μ'),
          ∫⁻ μ''' : ProbabilityMeasure α,
            (TauCeti.Probability.samplingKernel α μ''') A ∂(K₂ μ'') = (μ'' : Measure α) A := by
        rw [ae_iff]
        exact h2
      rw [lintegral_congr_ae h2']
      have hev1 := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) h1) A
      rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable] at hev1
      simpa only [TauCeti.Probability.samplingKernel_apply] using hev1
    filter_upwards [hae] with μ' hμ'
    have hmeas := congrArg (fun P : ProbabilityMeasure α ↦ (P : Measure α)) hμ'
    simpa [lhs, Kernel.comp_apply] using hmeas
  · rw [hτ₃, hτ₂, Measure.comp_assoc]

/-- Mean-preserving spread preserves Bayesian plausibility: if `τ ⪰ τ'` and `τ'` is
Bayesian-plausible for `μ₀`, then `τ` is Bayesian-plausible for `μ₀`. -/
theorem BlackwellDom.isBayesianPlausible {μ₀ : ProbabilityMeasure α}
    {τ τ' : ProbabilityMeasure (ProbabilityMeasure α)}
    (hdom : BlackwellDom τ τ') (hplaus : IsBayesianPlausible μ₀ τ') :
    IsBayesianPlausible μ₀ τ := by
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hτ⟩
  rw [isBayesianPlausible_iff, hτ]
  ext A hA
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable,
    Measure.lintegral_bind K.aemeasurable (Kernel.measurable_coe _ hA).aemeasurable]
  have hcongr : (fun μ' : ProbabilityMeasure α ↦
      ∫⁻ μ'' : ProbabilityMeasure α, TauCeti.Probability.samplingKernel α μ'' A ∂(K μ')) =ᵐ[
      (τ' : Measure (ProbabilityMeasure α))]
      fun μ' : ProbabilityMeasure α ↦ (μ' : Measure α) A := by
    filter_upwards [hK_mean] with μ' hμ'
    have hev := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) hμ') A
    rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable] at hev
    exact hev
  rw [lintegral_congr_ae hcongr]
  have hp := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) hplaus) A
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable] at hp
  simpa only [TauCeti.Probability.samplingKernel_apply] using hp

/-- Mean-preserving contraction preserves Bayesian plausibility: if `τ ⪰ τ'` and `τ` is
Bayesian-plausible for `μ₀`, then `τ'` is Bayesian-plausible for `μ₀`. -/
theorem BlackwellDom.isBayesianPlausible_right {μ₀ : ProbabilityMeasure α}
    {τ τ' : ProbabilityMeasure (ProbabilityMeasure α)}
    (hdom : BlackwellDom τ τ') (hplaus : IsBayesianPlausible μ₀ τ) :
    IsBayesianPlausible μ₀ τ' := by
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hτ⟩
  rw [isBayesianPlausible_iff] at hplaus ⊢
  rw [hτ] at hplaus
  ext A hA
  have hp := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) hplaus) A
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable,
    Measure.lintegral_bind K.aemeasurable (Kernel.measurable_coe _ hA).aemeasurable] at hp
  have hcongr : (fun μ' : ProbabilityMeasure α ↦
      ∫⁻ μ'' : ProbabilityMeasure α, TauCeti.Probability.samplingKernel α μ'' A ∂(K μ')) =ᵐ[
      (τ' : Measure (ProbabilityMeasure α))]
      fun μ' : ProbabilityMeasure α ↦ (μ' : Measure α) A := by
    filter_upwards [hK_mean] with μ' hμ'
    have hev := congrFun (congrArg (fun m : Measure α ↦ (m : Set α → ℝ≥0∞)) hμ') A
    rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable] at hev
    exact hev
  rw [lintegral_congr_ae hcongr] at hp
  rw [Measure.bind_apply hA (TauCeti.Probability.samplingKernel α).aemeasurable]
  simpa only [TauCeti.Probability.samplingKernel_apply] using hp

/-- Signal Blackwell dominance `π ⪰ π'` (`⟨π⟩ ⪰ ⟨π'⟩`). -/
def SignalBlackwellDom {Ω S₁ S₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace S₁] [MeasurableSpace S₂] (μ₀ : ProbabilityMeasure Ω)
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) : Prop :=
  BlackwellDom (π₁.beliefDist μ₀) (π₂.beliefDist μ₀)

/-- Definitional unfolding of `SignalBlackwellDom`. -/
lemma signalBlackwellDom_def {Ω S₁ S₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace S₁] [MeasurableSpace S₂] (μ₀ : ProbabilityMeasure Ω)
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) :
    SignalBlackwellDom μ₀ π₁ π₂ = BlackwellDom (π₁.beliefDist μ₀) (π₂.beliefDist μ₀) := by rfl

/-- Signal Blackwell equivalence `π ~ π'` (`⟨π⟩ ~ ⟨π'⟩`). -/
def SignalBlackwellEquiv {Ω S₁ S₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace S₁] [MeasurableSpace S₂] (μ₀ : ProbabilityMeasure Ω)
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) : Prop :=
  BlackwellEquiv (π₁.beliefDist μ₀) (π₂.beliefDist μ₀)

/-- Definitional unfolding of `SignalBlackwellEquiv`. -/
lemma signalBlackwellEquiv_def {Ω S₁ S₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace S₁] [MeasurableSpace S₂] (μ₀ : ProbabilityMeasure Ω)
    (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) :
    SignalBlackwellEquiv μ₀ π₁ π₂ =
      BlackwellEquiv (π₁.beliefDist μ₀) (π₂.beliefDist μ₀) := by rfl

/-- Signal Blackwell dominance in terms of privacy `π ⪰_θ π'` (`⟨π⟩^θ ⪰ ⟨π'⟩^θ`). -/
def SignalPrivacyBlackwellDom {Ω Θ S₁ S₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Θ] [MeasurableSpace S₁] [MeasurableSpace S₂]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ) (π₁ : Signal Ω S₁) (π₂ : Signal Ω S₂) : Prop :=
  BlackwellDom (π₁.privacyBeliefDist θ μ₀) (π₂.privacyBeliefDist θ μ₀)

end BlackwellOrder

/-! ### Privacy-permissible sets, Assumptions 1–2, and Blackwell frontiers -/

section PrivacyPermissibleSet

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- **Assumption 1 (`\label{ass:blackwell_closeness}`)**: a privacy-permissible set
`P ⊆ ProbabilityMeasure (ProbabilityMeasure Θ)` is a lower set with respect to the Blackwell
order (`γ ∈ P ∧ γ' ⪯ γ → γ' ∈ P`). -/
def IsBlackwellLowerSet (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) : Prop :=
  ∀ ⦃γ γ' : ProbabilityMeasure (ProbabilityMeasure Θ)⦄,
    γ ∈ P → BlackwellDom γ γ' → γ' ∈ P

/-- **Assumption 2 (`\label{ass:closed_set}`)**: a privacy-permissible set
`P ⊆ ProbabilityMeasure (ProbabilityMeasure Θ)` is closed under weak convergence of sequences
(when `ProbabilityMeasure Θ` carries the weak topology as a Borel space). -/
def IsSeqClosedBeliefSet [TopologicalSpace Θ] [HasOuterApproxClosed Θ] [BorelSpace Θ]
    [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) : Prop :=
  ∀ ⦃u : ℕ → ProbabilityMeasure (ProbabilityMeasure Θ)⦄
    ⦃γ : ProbabilityMeasure (ProbabilityMeasure Θ)⦄,
    (∀ t, u t ∈ P) → Tendsto u atTop (𝓝 γ) → γ ∈ P

/-- Every weakly closed set `P` satisfies `IsSeqClosedBeliefSet P`. -/
theorem IsClosed.isSeqClosedBeliefSet [TopologicalSpace Θ] [HasOuterApproxClosed Θ] [BorelSpace Θ]
    [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))} (hP : IsClosed P) :
    IsSeqClosedBeliefSet P :=
  fun _ _ hu htend ↦ hP.mem_of_tendsto htend (Eventually.of_forall hu)

/-- **Blackwell frontier** `overline{P} := {γ ∈ P : ¬ ∃ γ' ∈ P, γ' ≻ γ}` of a set `P` of
distributions over posteriors. -/
def frontier (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {γ ∈ P | ¬ ∃ γ' ∈ P, StrictBlackwellDom γ' γ}

/-- Membership characterization for `frontier P`. -/
@[simp, grind =]
lemma mem_frontier_iff {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)} :
    γ ∈ frontier P ↔ γ ∈ P ∧ ¬ ∃ γ' ∈ P, StrictBlackwellDom γ' γ := by rfl

/-- **Definition 1**: a signal `π : Signal Ω S` is **`P`-privacy-constrained** (with respect to
prior `μ₀` and privacy variable `θ`) if `⟨π⟩^θ ∈ P`. -/
def IsPrivacyConstrained [StandardBorelSpace Ω] [Nonempty Ω]
    {S : Type*} [MeasurableSpace S]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) (π : Signal Ω S) : Prop :=
  π.privacyBeliefDist θ μ₀ ∈ P

/-- Definitional unfolding of `IsPrivacyConstrained`. -/
lemma isPrivacyConstrained_def [StandardBorelSpace Ω] [Nonempty Ω]
    {S : Type*} [MeasurableSpace S]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) (π : Signal Ω S) :
    IsPrivacyConstrained μ₀ θ P π = (π.privacyBeliefDist θ μ₀ ∈ P) := by rfl

/-- Characterization of `IsPrivacyConstrained`. -/
@[simp, grind =]
lemma isPrivacyConstrained_iff [StandardBorelSpace Ω] [Nonempty Ω]
    {S : Type*} [MeasurableSpace S]
    {μ₀ : ProbabilityMeasure Ω} {θ : Ω → Θ}
    {P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))} {π : Signal Ω S} :
    IsPrivacyConstrained μ₀ θ P π ↔ π.privacyBeliefDist θ μ₀ ∈ P := by rfl

/-- **Blackwell frontier of `P`-privacy-constrained signals** `overline{Π}_P` across a fixed
standard Borel signal space `S`. -/
def signalFrontier [StandardBorelSpace Ω] [Nonempty Ω]
    (S : Type*) [MeasurableSpace S]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (P : Set (ProbabilityMeasure (ProbabilityMeasure Θ))) : Set (Signal Ω S) :=
  {π | IsPrivacyConstrained μ₀ θ P π ∧
    ¬ ∃ π' : Signal Ω S, IsPrivacyConstrained μ₀ θ P π' ∧
      StrictBlackwellDom (π'.beliefDist μ₀) (π.beliefDist μ₀)}

/-- **Example 1 (Privacy-Preserving Signals)**: `P = {δ_{μ₀^θ}}`, allowing only signals that reveal
zero information about `θ`. -/
def privacyPreservingSet (μ₀θ : ProbabilityMeasure Θ) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {diracProba μ₀θ}

/-- **Example 2 (`\label{eg:single_bound}`, Single-Bound Privacy)**:
`P = {γ ∈ Γ : γ ⪯ overline{γ}}` for a single upper-bound belief distribution `overline{γ} ∈ Γ`. -/
def singleBoundSet (μ₀θ : ProbabilityMeasure Θ)
    (γbar : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {γ ∈ bayesianPlausibleSet μ₀θ | BlackwellDom γbar γ}

/-- Single-bound privacy (`singleBoundSet μ₀θ γbar`) satisfies Assumption 1 (`IsBlackwellLowerSet`)
by transitivity of `BlackwellDom`. -/
theorem isBlackwellLowerSet_singleBoundSet [MeasurableSpace.CountablyGenerated Θ]
    (μ₀θ : ProbabilityMeasure Θ) (γbar : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    IsBlackwellLowerSet (singleBoundSet μ₀θ γbar) := by
  rintro γ γ' ⟨hplaus, hγ⟩ hγγ'
  exact ⟨hγγ'.isBayesianPlausible_right hplaus, hγγ'.trans hγ⟩

end PrivacyPermissibleSet

end Papers.arxiv_2511_21196
