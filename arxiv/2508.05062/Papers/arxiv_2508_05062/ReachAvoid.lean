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
# Reach-Avoid Specifications and Finite-Abstraction PASR Synthesis

This module formalizes Section IV.D and the finite-abstraction Markov-adversary optimality result
underlying Section V of Thom Badings and Alessandro Abate, *Probabilistic Alternating Simulations
for Policy Synthesis in Uncertain Stochastic Dynamical Systems* (`arXiv:2508.05062v1`), proved
under standard Lean axioms:

1. **Section IV.D Reach-avoid specifications (`ReachAvoidLabel`, `reachAvoidLabeling`,
   `boundedReachAvoidEvent`, `reachAvoidEvent`)**: formalizes goal/unsafe state labelling and
   bounded/unbounded reach-avoid trajectory events $\varphi_{\mathrm{rwa}}$ (`equ:RwA`).
2. **Finite-state abstract RMDP Markov-adversary optimality and PASR reach-avoid synthesis
   (`exists_deterministic_markov_adversary_le_history_boundedReachAvoid`,
   `exists_deterministic_markov_adversary_le_history_reachAvoid`,
   `iInf_markov_eq_iInf_history_reachAvoid`, `pasr_reachAvoid_refinement_markov`)**: proves via
   finite-horizon backward dynamic programming and product compactness that on finite-state,
   finite-disturbance abstract RMDPs, deterministic Markov adversaries achieve the
   history-dependent worst-case reach-avoid infimum, yielding Markov-adversary reach-avoid PASR
   policy refinement.

## Main declarations

- `Papers.arxiv_2508_05062.ReachAvoidLabel`, `Papers.arxiv_2508_05062.reachAvoidLabeling`,
  `Papers.arxiv_2508_05062.boundedReachAvoidEvent`, `Papers.arxiv_2508_05062.reachAvoidEvent`:
  Section IV.D reach-avoid specification (`equ:RwA`).
- `Papers.arxiv_2508_05062.exists_deterministic_markov_adversary_le_history_boundedReachAvoid`,
  `Papers.arxiv_2508_05062.exists_deterministic_markov_adversary_le_history_reachAvoid`,
  `Papers.arxiv_2508_05062.iInf_markov_eq_iInf_history_reachAvoid`,
  `Papers.arxiv_2508_05062.pasr_reachAvoid_refinement_markov`: finite-state Markov-adversary
  optimality and full Markov-adversary reach-avoid PASR synthesis.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Theorem `\label{thm:PASR_synthesis}` (`lines 444–457`): `pasr_reachAvoid_refinement_markov`.
  - Section IV.D Reach-avoid specification (`lines 489–503`):
    `ReachAvoidLabel`, `reachAvoidLabeling`, `boundedReachAvoidEvent`, `reachAvoidEvent`.
  - Section V Finite-state abstract RMDP synthesis (`lines 527–566`):
    `exists_deterministic_markov_adversary_le_history_boundedReachAvoid`,
    `exists_deterministic_markov_adversary_le_history_reachAvoid`,
    `iInf_markov_eq_iInf_history_reachAvoid`, `pasr_reachAvoid_refinement_markov`.
-/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_05062

attribute [local instance] MeasureTheory.ProbabilityMeasure.instCountablyGenerated
  MeasureTheory.ProbabilityMeasure.instMeasurableEq

/-! ### Section IV.D Reach-Avoid Specifications -/

section ReachAvoidSpecification

/-- Atomic propositions for reach-avoid synthesis (`Section IV.D`, `lines 490–495`):
$\mathbb{L} = \{\mathrm{goal}, \mathrm{unsafe}\}$. -/
inductive ReachAvoidLabel where
  | goal
  | avoid
  deriving DecidableEq

instance : Fintype ReachAvoidLabel :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .goal else .avoid
      invFun := fun l ↦ match l with | .goal => true | .avoid => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

instance : MeasurableSpace ReachAvoidLabel := ⊤
instance : MeasurableSingletonClass ReachAvoidLabel := ⟨fun _ ↦ trivial⟩

/-- Reach-avoid state labelling map $h : \mathbb{X} \to 2^{\mathbb{L}}$ (`lines 491–495`),
assigning $\mathrm{goal} \in h(x) \iff x \in \mathcal{X}_G$ and
$\mathrm{unsafe} \in h(x) \iff x \in \mathcal{X}_U$. -/
@[expose]
def reachAvoidLabeling {X : Type*} (X_G X_U : Set X) (x : X) : Set ReachAvoidLabel :=
  {l | (l = .goal ∧ x ∈ X_G) ∨ (l = .avoid ∧ x ∈ X_U)}

theorem reachAvoidLabeling_def {X : Type*} (X_G X_U : Set X) (x : X) :
    reachAvoidLabeling X_G X_U x = {l | (l = .goal ∧ x ∈ X_G) ∨ (l = .avoid ∧ x ∈ X_U)} := rfl

@[simp]
theorem goal_mem_reachAvoidLabeling_iff {X : Type*} (X_G X_U : Set X) (x : X) :
    ReachAvoidLabel.goal ∈ reachAvoidLabeling X_G X_U x ↔ x ∈ X_G := by simp [reachAvoidLabeling]

@[simp]
theorem unsafe_mem_reachAvoidLabeling_iff {X : Type*} (X_G X_U : Set X) (x : X) :
    ReachAvoidLabel.avoid ∈ reachAvoidLabeling X_G X_U x ↔ x ∈ X_U := by simp [reachAvoidLabeling]

theorem measurable_reachAvoidLabeling {X : Type*} [MeasurableSpace X] {X_G X_U : Set X}
    (hG : MeasurableSet X_G) (hU : MeasurableSet X_U) :
    Measurable (reachAvoidLabeling X_G X_U) := by
  classical
  have heq : reachAvoidLabeling X_G X_U = fun x ↦
      if x ∈ X_G then (if x ∈ X_U then {.goal, .avoid} else {.goal})
      else (if x ∈ X_U then {.avoid} else ∅) := by
    ext x l
    cases l <;> by_cases hxG : x ∈ X_G <;> by_cases hxU : x ∈ X_U <;>
      simp [reachAvoidLabeling, hxG, hxU]
  rw [heq]
  exact Measurable.ite hG (Measurable.ite hU measurable_const measurable_const)
    (Measurable.ite hU measurable_const measurable_const)

/-- Finite-horizon reach-avoid event within `N` steps: there exists `k ≤ N` with
$\mathrm{goal} \in \omega_k$ and $\mathrm{unsafe} \notin \omega_{k'}$ for all `k' ≤ k`. -/
@[expose]
def boundedReachAvoidEvent (N : ℕ) : Set (ℕ → Set ReachAvoidLabel) :=
  {ω | ∃ k ≤ N, ReachAvoidLabel.goal ∈ ω k ∧ ∀ k' ≤ k, ReachAvoidLabel.avoid ∉ ω k'}

/-- Unbounded reach-avoid event $\varphi_{\mathrm{rwa}}$ (`equ:RwA`, `lines 498–502`):
$\exists k \in \mathbb{N},\; \mathrm{goal} \in \omega_k \wedge
\forall k' \le k,\; \mathrm{unsafe} \notin \omega_{k'}$. -/
@[expose]
def reachAvoidEvent : Set (ℕ → Set ReachAvoidLabel) :=
  {ω | ∃ k : ℕ, ReachAvoidLabel.goal ∈ ω k ∧ ∀ k' ≤ k, ReachAvoidLabel.avoid ∉ ω k'}

theorem boundedReachAvoidEvent_def (N : ℕ) :
    boundedReachAvoidEvent N =
      {ω | ∃ k ≤ N, ReachAvoidLabel.goal ∈ ω k ∧ ∀ k' ≤ k, ReachAvoidLabel.avoid ∉ ω k'} := rfl

theorem reachAvoidEvent_def :
    reachAvoidEvent =
      {ω | ∃ k : ℕ, ReachAvoidLabel.goal ∈ ω k ∧ ∀ k' ≤ k, ReachAvoidLabel.avoid ∉ ω k'} := rfl

private lemma measurableSet_label_mem (k : ℕ) (l : ReachAvoidLabel) :
    MeasurableSet {ω : ℕ → Set ReachAvoidLabel | l ∈ ω k} := by
  have hs : MeasurableSet {S : Set ReachAvoidLabel | l ∈ S} := (Set.toFinite _).measurableSet
  exact hs.preimage (measurable_pi_apply k)

theorem measurableSet_boundedReachAvoidEvent (N : ℕ) :
    MeasurableSet (boundedReachAvoidEvent N) := by
  have heq : boundedReachAvoidEvent N =
      ⋃ k ∈ Finset.range (N + 1),
        ({ω : ℕ → Set ReachAvoidLabel | ReachAvoidLabel.goal ∈ ω k} ∩
          ⋂ k' ∈ Finset.range (k + 1),
            {ω : ℕ → Set ReachAvoidLabel | ReachAvoidLabel.avoid ∉ ω k'}) := by
    ext ω
    simp only [boundedReachAvoidEvent, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, mem_inter_iff, mem_iInter, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ (measurableSet_label_mem k .goal).inter
    (Finset.measurableSet_biInter _ fun k' _ ↦ (measurableSet_label_mem k' .avoid).compl)

theorem measurableSet_reachAvoidEvent : MeasurableSet reachAvoidEvent := by
  have heq : reachAvoidEvent = ⋃ N : ℕ, boundedReachAvoidEvent N := by
    ext ω
    simp only [reachAvoidEvent, boundedReachAvoidEvent, Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨k, hg, hu⟩ ↦ ⟨k, k, le_rfl, hg, hu⟩, fun ⟨_, k, _, hg, hu⟩ ↦ ⟨k, hg, hu⟩⟩
  rw [heq]; exact MeasurableSet.iUnion measurableSet_boundedReachAvoidEvent

theorem boundedReachAvoidEvent_mono : Monotone boundedReachAvoidEvent :=
  fun _ _ hmn _ ⟨k, hk, hg, hu⟩ ↦ ⟨k, hk.trans hmn, hg, hu⟩

theorem iUnion_boundedReachAvoidEvent :
    (⋃ N : ℕ, boundedReachAvoidEvent N) = reachAvoidEvent := by
  ext ω
  simp only [reachAvoidEvent, boundedReachAvoidEvent, Set.mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨_, k, _, hg, hu⟩ ↦ ⟨k, hg, hu⟩, fun ⟨k, hg, hu⟩ ↦ ⟨k, k, le_rfl, hg, hu⟩⟩

theorem iSup_measure_boundedReachAvoidEvent (P : Measure (ℕ → Set ReachAvoidLabel)) :
    (⨆ N : ℕ, P (boundedReachAvoidEvent N)) = P reachAvoidEvent := by
  rw [← iUnion_boundedReachAvoidEvent, boundedReachAvoidEvent_mono.measure_iUnion]

end ReachAvoidSpecification

/-! ### Finite-State Abstract RMDP Optimality and PASR Reach-Avoid Synthesis -/

section FiniteStateReachAvoid

section BackwardDP

variable {X U V L : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Finite V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace U]

private noncomputable def dpStepProb (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (k : ℕ) (x : X) (v : V) (x' : X) : ℝ≥0∞ :=
  ∫⁻ u, M.kernel ((x, u), v) {x'} ∂(μ k x)

private noncomputable def dpBellman (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) :
    (m : ℕ) → (k : ℕ) → X → ℝ≥0∞ × V
  | 0, _, x => (if isUnsafe x then 0 else if isGoal x then 1 else 0, Classical.arbitrary V)
  | m + 1, k, x =>
      if isUnsafe x then (0, Classical.arbitrary V)
      else if isGoal x then (1, Classical.arbitrary V)
      else
        let _ : Fintype X := Fintype.ofFinite X
        let _ : Fintype V := Fintype.ofFinite V
        let q : V → ℝ≥0∞ := fun v ↦
          ∑ x' : X, (dpBellman M μ isGoal isUnsafe m (k + 1) x').1 * dpStepProb M μ k x v x'
        let hmin := Finset.univ.exists_min_image q Finset.univ_nonempty
        (q hmin.choose, hmin.choose)

private noncomputable def dpVal (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (x : X) : ℝ≥0∞ :=
  (dpBellman M μ isGoal isUnsafe m k x).1

private noncomputable def dpAct (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (x : X) : V :=
  (dpBellman M μ isGoal isUnsafe m k x).2

omit [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace V] in
private lemma dpVal_succ_of_unsafe (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) {x : X}
    (hu : isUnsafe x = true) : dpVal M μ isGoal isUnsafe (m + 1) k x = 0 := by
  simp [dpVal, dpBellman, hu]

omit [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace V] in
private lemma dpVal_succ_of_goal (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) {x : X}
    (hu : isUnsafe x = false) (hg : isGoal x = true) :
    dpVal M μ isGoal isUnsafe (m + 1) k x = 1 := by
  simp [dpVal, dpBellman, hu, hg]

omit [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace V] in
private lemma dpVal_succ_of_cont (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) {x : X}
    (hu : isUnsafe x = false) (hg : isGoal x = false) :
    let _ : Fintype X := Fintype.ofFinite X
    dpVal M μ isGoal isUnsafe (m + 1) k x =
      ∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' *
        dpStepProb M μ k x (dpAct M μ isGoal isUnsafe (m + 1) k x) x' := by
  intro _
  simp only [dpVal, dpAct, dpBellman, hu, hg, Bool.false_eq_true, ↓reduceIte]

omit [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace V] in
private lemma dpVal_succ_le_of_cont (M : RMDP X U V L) (μ : MarkovPolicy X U)
    (isGoal isUnsafe : X → Bool) (m k : ℕ) {x : X}
    (hu : isUnsafe x = false) (hg : isGoal x = false) (v : V) :
    let _ : Fintype X := Fintype.ofFinite X
    dpVal M μ isGoal isUnsafe (m + 1) k x ≤
      ∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' * dpStepProb M μ k x v x' := by
  intro _
  let _ : Fintype V := Fintype.ofFinite V
  let q : V → ℝ≥0∞ := fun w ↦
    ∑ x' : X, (dpBellman M μ isGoal isUnsafe m (k + 1) x').1 * dpStepProb M μ k x w x'
  have hmin := Finset.univ.exists_min_image q Finset.univ_nonempty
  have hle : q hmin.choose ≤ q v := hmin.choose_spec.2 v (Finset.mem_univ v)
  simp only [dpVal, dpBellman, hu, hg, Bool.false_eq_true, ↓reduceIte]
  convert hle

private noncomputable def extendPrefix (k : ℕ) (h : Π _ : Finset.Iic k, X) (x' : X) :
    Π _ : Finset.Iic (k + 1), X :=
  fun i ↦ if hi : i.1 ≤ k then h ⟨i.1, Finset.mem_Iic.mpr hi⟩ else x'

omit [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma extendPrefix_frestrictLe (k : ℕ) (x : ℕ → X) :
    extendPrefix k (Preorder.frestrictLe k x) (x (k + 1)) = Preorder.frestrictLe (k + 1) x := by
  ext ⟨i, hi⟩
  simp only [extendPrefix, Preorder.frestrictLe_apply]
  split_ifs with hik
  · rfl
  · have hi_eq : i = k + 1 := by have := Finset.mem_Iic.mp hi; omega
    subst hi_eq; rfl

private noncomputable def histReachAvoidVal (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) :
    (m : ℕ) → (k : ℕ) → (Π _ : Finset.Iic k, X) → ℝ≥0∞
  | 0, k, h =>
      let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      if isUnsafe x then 0 else if isGoal x then 1 else 0
  | m + 1, k, h =>
      let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      if isUnsafe x then 0 else if isGoal x then 1
      else
        let _ : Fintype X := Fintype.ofFinite X
        ∑ x' : X,
          histReachAvoidVal M μ τ isGoal isUnsafe m (k + 1) (extendPrefix k h x') *
            M.histStepKernel μ τ k h {x'}

omit [DiscreteMeasurableSpace X] [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histReachAvoidVal_succ_of_unsafe (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (h : Π _ : Finset.Iic k, X)
    (hu : isUnsafe (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = true) :
    histReachAvoidVal M μ τ isGoal isUnsafe (m + 1) k h = 0 := by
  simp only [histReachAvoidVal, hu, ↓reduceIte]

omit [DiscreteMeasurableSpace X] [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histReachAvoidVal_succ_of_goal (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (h : Π _ : Finset.Iic k, X)
    (hu : isUnsafe (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false)
    (hg : isGoal (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = true) :
    histReachAvoidVal M μ τ isGoal isUnsafe (m + 1) k h = 1 := by
  simp only [histReachAvoidVal, hu, hg, Bool.false_eq_true, ↓reduceIte]

omit [DiscreteMeasurableSpace X] [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histReachAvoidVal_succ_of_cont (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (h : Π _ : Finset.Iic k, X)
    (hu : isUnsafe (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false)
    (hg : isGoal (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false) :
    let _ : Fintype X := Fintype.ofFinite X
    histReachAvoidVal M μ τ isGoal isUnsafe (m + 1) k h =
      ∑ x' : X,
        histReachAvoidVal M μ τ isGoal isUnsafe m (k + 1) (extendPrefix k h x') *
          M.histStepKernel μ τ k h {x'} := by
  intro _
  simp only [histReachAvoidVal, hu, hg, Bool.false_eq_true, ↓reduceIte]

omit [Finite X] [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histStepKernel_singleton_eq (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) (h : Π _ : Finset.Iic k, X) (x' : X) :
    M.histStepKernel μ τ k h {x'} =
      ∫⁻ v : V, dpStepProb M μ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) v x' ∂(τ k h) := by
  rw [M.histStepKernel_apply_set μ τ k h (measurableSet_singleton x')]
  let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  have hmeas : Measurable (fun p : U × V ↦ M.kernel ((x, p.1), p.2) {x'}) :=
    (M.kernel.measurable_coe (measurableSet_singleton x')).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have : SFinite (μ k x) := inferInstance
  have : IsProbabilityMeasure (τ k h) := (‹∀ j, IsMarkovKernel (τ j)› k).isProbabilityMeasure h
  rw [MeasureTheory.lintegral_prod_symm _ hmeas.aemeasurable]
  rfl

private lemma dpVal_le_histReachAvoidVal (M : RMDP X U V L)
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) (m k : ℕ) (h : Π _ : Finset.Iic k, X) :
    dpVal M μ isGoal isUnsafe m k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) ≤
      histReachAvoidVal M μ τ isGoal isUnsafe m k h := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype V := Fintype.ofFinite V
  classical
  induction m generalizing k h with
  | zero => rfl
  | succ m ih =>
    let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    by_cases hu : isUnsafe x = true
    · rw [dpVal_succ_of_unsafe M μ isGoal isUnsafe m k hu,
        histReachAvoidVal_succ_of_unsafe M μ τ isGoal isUnsafe m k h hu]
    · have huf : isUnsafe x = false := Bool.eq_false_iff.mpr hu
      by_cases hg : isGoal x = true
      · rw [dpVal_succ_of_goal M μ isGoal isUnsafe m k huf hg,
          histReachAvoidVal_succ_of_goal M μ τ isGoal isUnsafe m k h huf hg]
      · have hgf : isGoal x = false := Bool.eq_false_iff.mpr hg
        rw [histReachAvoidVal_succ_of_cont M μ τ isGoal isUnsafe m k h huf hgf]
        have hstep_le :
            (∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' *
              M.histStepKernel μ τ k h {x'}) ≤
            ∑ x' : X, histReachAvoidVal M μ τ isGoal isUnsafe m (k + 1) (extendPrefix k h x') *
              M.histStepKernel μ τ k h {x'} := by
          refine Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right ?_ zero_le
          have hidx : extendPrefix k h x' ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ = x' := by
            simp [extendPrefix]
          simpa only [hidx] using ih (k + 1) (extendPrefix k h x')
        refine le_trans ?_ (by convert hstep_le)
        have hsum_int : ∀ s : Finset X,
            (∫⁻ v : V, ∑ x' ∈ s, dpVal M μ isGoal isUnsafe m (k + 1) x' *
              dpStepProb M μ k x v x' ∂(τ k h)) =
            ∑ x' ∈ s, ∫⁻ v : V, dpVal M μ isGoal isUnsafe m (k + 1) x' *
              dpStepProb M μ k x v x' ∂(τ k h) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs =>
            simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left (measurable_of_finite _), ihs]
        have h_int_eq :
            (∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' *
              M.histStepKernel μ τ k h {x'}) =
            ∫⁻ v : V, (∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' *
              dpStepProb M μ k x v x') ∂(τ k h) := by
          simp_rw [histStepKernel_singleton_eq M μ τ k h,
            ← lintegral_const_mul _ (measurable_of_finite _)]
          rw [← hsum_int Finset.univ]
        rw [h_int_eq]
        have : IsProbabilityMeasure (τ k h) :=
          (‹∀ j, IsMarkovKernel (τ j)› k).isProbabilityMeasure h
        calc
          dpVal M μ isGoal isUnsafe (m + 1) k x
              = ∫⁻ _, dpVal M μ isGoal isUnsafe (m + 1) k x ∂(τ k h) := by
                rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ v : V, (∑ x' : X, dpVal M μ isGoal isUnsafe m (k + 1) x' *
                dpStepProb M μ k x v x') ∂(τ k h) := by
              refine lintegral_mono fun v ↦ ?_
              have hle := dpVal_succ_le_of_cont M μ isGoal isUnsafe m k huf hgf v
              convert hle

private lemma dpVal_eq_histReachAvoidVal_opt (M : RMDP X U V L)
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (isGoal isUnsafe : X → Bool) (N : ℕ) (d : ℕ → X → V)
    (hd : ∀ k ≤ N, d k = dpAct M μ isGoal isUnsafe (N - k) k) :
    ∀ (m k : ℕ), k + m = N → ∀ (h : Π _ : Finset.Iic k, X),
      histReachAvoidVal M μ
        (MarkovAdversary.toHistory
          (MarkovAdversary.deterministic d
            (fun _ ↦ (measurable_of_finite _).mono (le_universallyMeasurable X) le_rfl)))
        isGoal isUnsafe m k h =
      dpVal M μ isGoal isUnsafe m k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) := by
  intro m
  induction m with
  | zero => intro k _ h; rfl
  | succ m ih =>
    intro k hkm h
    let _ : Fintype X := Fintype.ofFinite X
    let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    by_cases hu : isUnsafe x = true
    · rw [histReachAvoidVal_succ_of_unsafe M μ _ isGoal isUnsafe m k h hu,
        dpVal_succ_of_unsafe M μ isGoal isUnsafe m k hu]
    · have huf : isUnsafe x = false := Bool.eq_false_iff.mpr hu
      by_cases hg : isGoal x = true
      · rw [histReachAvoidVal_succ_of_goal M μ _ isGoal isUnsafe m k h huf hg,
          dpVal_succ_of_goal M μ isGoal isUnsafe m k huf hg]
      · have hgf : isGoal x = false := Bool.eq_false_iff.mpr hg
        have hdk : d k x = dpAct M μ isGoal isUnsafe (m + 1) k x := by
          rw [hd k (by omega), show N - k = m + 1 by omega]
        rw [histReachAvoidVal_succ_of_cont M μ _ isGoal isUnsafe m k h huf hgf,
          dpVal_succ_of_cont M μ isGoal isUnsafe m k huf hgf]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hidx : extendPrefix k h x' ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ = x' := by
          simp [extendPrefix]
        have hih := ih (k + 1) (by omega) (extendPrefix k h x')
        rw [hidx] at hih
        rw [hih, histStepKernel_singleton_eq, MarkovAdversary.toHistory_apply,
          MarkovAdversary.deterministic_apply, lintegral_dirac' _ (measurable_of_finite _), hdk]

omit [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histReachAvoidVal_indep_prefix (M : RMDP X U V L)
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ₁ τ₂ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ₁ k)] [∀ k, IsMarkovKernel (τ₂ k)]
    (isGoal isUnsafe : X → Bool) :
    ∀ (m k : ℕ), (∀ j, k ≤ j → j < k + m → τ₁ j = τ₂ j) →
      ∀ (h : Π _ : Finset.Iic k, X),
        histReachAvoidVal M μ τ₁ isGoal isUnsafe m k h =
          histReachAvoidVal M μ τ₂ isGoal isUnsafe m k h := by
  intro m
  induction m with
  | zero => intro k _ h; rfl
  | succ m ih =>
    intro k hτ h
    let _ : Fintype X := Fintype.ofFinite X
    let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    by_cases hu : isUnsafe x = true
    · rw [histReachAvoidVal_succ_of_unsafe M μ τ₁ isGoal isUnsafe m k h hu,
        histReachAvoidVal_succ_of_unsafe M μ τ₂ isGoal isUnsafe m k h hu]
    · have huf : isUnsafe x = false := Bool.eq_false_iff.mpr hu
      by_cases hg : isGoal x = true
      · rw [histReachAvoidVal_succ_of_goal M μ τ₁ isGoal isUnsafe m k h huf hg,
          histReachAvoidVal_succ_of_goal M μ τ₂ isGoal isUnsafe m k h huf hg]
      · have hgf : isGoal x = false := Bool.eq_false_iff.mpr hg
        rw [histReachAvoidVal_succ_of_cont M μ τ₁ isGoal isUnsafe m k h huf hgf,
          histReachAvoidVal_succ_of_cont M μ τ₂ isGoal isUnsafe m k h huf hgf]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hih := ih (k + 1) (fun j hj1 hj2 ↦ hτ j (by omega) (by omega)) (extendPrefix k h x')
        have hτk : τ₁ k = τ₂ k := hτ k le_rfl (by omega)
        rw [hih, histStepKernel_singleton_eq, histStepKernel_singleton_eq, hτk]

private def reachAvoidSuffixPred (isGoal isUnsafe : X → Bool) (k m : ℕ) (x : ℕ → X) : Prop :=
  ∃ j, k ≤ j ∧ j ≤ k + m ∧ isGoal (x j) = true ∧ ∀ j', k ≤ j' → j' ≤ j → isUnsafe (x j') = false

omit [Finite X] in
private lemma measurableSet_reachAvoidSuffixPred (isGoal isUnsafe : X → Bool) (k m : ℕ) :
    MeasurableSet {x : ℕ → X | reachAvoidSuffixPred isGoal isUnsafe k m x} := by
  have heq : {x : ℕ → X | reachAvoidSuffixPred isGoal isUnsafe k m x} =
      ⋃ j ∈ Finset.Icc k (k + m),
        ({x : ℕ → X | isGoal (x j) = true} ∩
          ⋂ j' ∈ Finset.Icc k j, {x : ℕ → X | isUnsafe (x j') = false}) := by
    ext x
    simp only [reachAvoidSuffixPred, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Icc,
      mem_inter_iff, mem_iInter, exists_prop]
    exact ⟨fun ⟨j, hjk, hjm, hjg, hju⟩ ↦ ⟨j, ⟨hjk, hjm⟩, hjg, fun j' hj' ↦ hju j' hj'.1 hj'.2⟩,
      fun ⟨j, ⟨hjk, hjm⟩, hjg, hju⟩ ↦ ⟨j, hjk, hjm, hjg, fun j' h1 h2 ↦ hju j' ⟨h1, h2⟩⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  have hg : MeasurableSet {y : X | isGoal y = true} := MeasurableSet.of_discrete
  have hu : MeasurableSet {y : X | isUnsafe y = false} := MeasurableSet.of_discrete
  exact (hg.preimage (measurable_pi_apply j)).inter
    (Finset.measurableSet_biInter _ fun j' _ ↦ hu.preimage (measurable_pi_apply j'))

omit [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma lintegral_histReachAvoidVal_eq (M : RMDP X U V L) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (isGoal isUnsafe : X → Bool) :
    ∀ (m k : ℕ) (H : Set (Π _ : Finset.Iic k, X)),
      (∫⁻ h, H.indicator (histReachAvoidVal M μ τ isGoal isUnsafe m k) h
        ∂((M.histTrajMeasure μ τ).map (Preorder.frestrictLe k))) =
      M.histTrajMeasure μ τ
        {x | Preorder.frestrictLe k x ∈ H ∧ reachAvoidSuffixPred isGoal isUnsafe k m x} := by
  intro m
  induction m with
  | zero =>
    intro k H
    let P := M.histTrajMeasure μ τ
    have hP_prob : IsProbabilityMeasure P := RMDP.instIsProbabilityMeasureHistTrajMeasure M μ τ
    let E := {x : ℕ → X | Preorder.frestrictLe k x ∈ H ∧ reachAvoidSuffixPred isGoal isUnsafe k 0 x}
    have hE_meas : MeasurableSet E :=
      ((MeasurableSet.of_discrete (s := H)).preimage (Preorder.measurable_frestrictLe k)).inter
        (measurableSet_reachAvoidSuffixPred isGoal isUnsafe k 0)
    have hind_eq : ∀ x : ℕ → X,
        H.indicator (histReachAvoidVal M μ τ isGoal isUnsafe 0 k) (Preorder.frestrictLe k x) =
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hxH : Preorder.frestrictLe k x ∈ H
      · rw [Set.indicator_of_mem hxH]
        have hx_k : Preorder.frestrictLe k x ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = x k := rfl
        simp only [histReachAvoidVal, hx_k]
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE]
          obtain ⟨_, j, hjk, hjk0, hjg, hju⟩ := hxE
          have hjeq : j = k := by omega
          subst hjeq; simp [hju j le_rfl le_rfl, hjg]
        · rw [Set.indicator_of_notMem hxE]
          by_cases hu : isUnsafe (x k) = true
          · simp [hu]
          · have huf : isUnsafe (x k) = false := Bool.eq_false_iff.mpr hu
            by_cases hg : isGoal (x k) = true
            · exact False.elim (hxE ⟨hxH, k, le_rfl, le_rfl, hg, fun j' h1 h2 ↦ by
                have : j' = k := by omega
                subst this; exact huf⟩)
            · simp [huf, Bool.eq_false_iff.mpr hg]
      · rw [Set.indicator_of_notMem hxH,
          Set.indicator_of_notMem (show x ∉ E from fun h ↦ hxH h.1)]
    rw [MeasureTheory.lintegral_map (measurable_of_finite _) (Preorder.measurable_frestrictLe k)]
    simp_rw [hind_eq]
    rw [lintegral_indicator hE_meas, MeasureTheory.setLIntegral_const, one_mul]
  | succ m ih =>
    intro k H
    let _ : Fintype X := Fintype.ofFinite X
    let P := M.histTrajMeasure μ τ
    have hP_prob : IsProbabilityMeasure P := RMDP.instIsProbabilityMeasureHistTrajMeasure M μ τ
    let P_k := P.map (Preorder.frestrictLe k)
    let P_k1 := P.map (Preorder.frestrictLe (k + 1))
    let f_next : (Π _ : Finset.Iic (k + 1), X) → ℝ≥0∞ :=
      histReachAvoidVal M μ τ isGoal isUnsafe m (k + 1)
    let H_goal : Set (Π _ : Finset.Iic k, X) :=
      H ∩ {h | isUnsafe (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false ∧
        isGoal (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = true}
    let H_cont : Set (Π _ : Finset.Iic k, X) :=
      H ∩ {h | isUnsafe (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false ∧
        isGoal (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) = false}
    have hH_goal : MeasurableSet H_goal := MeasurableSet.of_discrete
    have hH_cont : MeasurableSet H_cont := MeasurableSet.of_discrete
    have hval_split : ∀ h : Π _ : Finset.Iic k, X,
        H.indicator (histReachAvoidVal M μ τ isGoal isUnsafe (m + 1) k) h =
          H_goal.indicator (fun _ ↦ (1 : ℝ≥0∞)) h +
            H_cont.indicator (fun h₀ ↦
              ∑ x' : X, f_next (extendPrefix k h₀ x') * M.histStepKernel μ τ k h₀ {x'}) h := by
      intro h
      by_cases hxH : h ∈ H
      · rw [Set.indicator_of_mem hxH]
        let x := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
        simp only [histReachAvoidVal, f_next]
        by_cases hu : isUnsafe x = true
        · have h1 : h ∉ H_goal := fun hg ↦ Bool.noConfusion (hu ▸ hg.2.1)
          have h2 : h ∉ H_cont := fun hc ↦ Bool.noConfusion (hu ▸ hc.2.1)
          simp [x, hu, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        · have huf : isUnsafe x = false := Bool.eq_false_iff.mpr hu
          by_cases hg : isGoal x = true
          · have h1 : h ∈ H_goal := ⟨hxH, huf, hg⟩
            have h2 : h ∉ H_cont := fun hc ↦ Bool.noConfusion (hg ▸ hc.2.2)
            simp [x, huf, hg, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
          · have hgf : isGoal x = false := Bool.eq_false_iff.mpr hg
            have h1 : h ∉ H_goal := fun hg' ↦ Bool.noConfusion (hgf ▸ hg'.2.2)
            have h2 : h ∈ H_cont := ⟨hxH, huf, hgf⟩
            simp only [x, huf, hgf, Bool.false_eq_true, ↓reduceIte,
              Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
      · rw [Set.indicator_of_notMem hxH,
          Set.indicator_of_notMem (fun hg ↦ hxH (Set.mem_of_mem_inter_left hg)),
          Set.indicator_of_notMem (fun hc ↦ hxH (Set.mem_of_mem_inter_left hc)), add_zero]
    simp_rw [hval_split]
    rw [lintegral_add_left (measurable_of_finite _)]
    have h_goal_term :
        (∫⁻ h, H_goal.indicator (fun _ ↦ (1 : ℝ≥0∞)) h ∂P_k) =
          P {x | Preorder.frestrictLe k x ∈ H_goal} := by
      rw [lintegral_indicator hH_goal, MeasureTheory.setLIntegral_const, one_mul]
      dsimp only [P_k]
      rw [Measure.map_apply (Preorder.measurable_frestrictLe k) hH_goal]; rfl
    let π_k : (Π _ : Finset.Iic (k + 1), X) → (Π _ : Finset.Iic k, X) :=
      Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ X) (Nat.le_succ k)
    let H_cont1 : Set (Π _ : Finset.Iic (k + 1), X) := π_k ⁻¹' H_cont
    have hH_cont1 : MeasurableSet H_cont1 := MeasurableSet.of_discrete
    have hstep_prod :
        P_k.univCompProd (M.histStepKernel μ τ k) =
          P.map (fun x ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
      @Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ X) _ _
        M.initState.1 M.initState.2 (M.histStepKernel μ τ)
        (fun j ↦ RMDP.instIsMarkovKernelHistStepKernel M μ τ j) k
    have h_cont_term :
        (∫⁻ h, H_cont.indicator (fun h₀ ↦
          ∑ x' : X, f_next (extendPrefix k h₀ x') * M.histStepKernel μ τ k h₀ {x'}) h ∂P_k) =
          ∫⁻ h', H_cont1.indicator f_next h' ∂P_k1 := by
      have hglue_eq : (fun x : ℕ → X ↦ extendPrefix k (Preorder.frestrictLe k x) (x (k + 1))) =
          Preorder.frestrictLe (k + 1) := by
        funext x; exact extendPrefix_frestrictLe k x
      have hglue_meas : Measurable (fun q : (Π _ : Finset.Iic k, X) × X ↦
          extendPrefix k q.1 q.2) := measurable_of_finite _
      have hpair_meas : Measurable (fun x : ℕ → X ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
        (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      have hmap_comp : P_k1 =
          (P.map (fun x ↦ (Preorder.frestrictLe k x, x (k + 1)))).map
            (fun q : (Π _ : Finset.Iic k, X) × X ↦ extendPrefix k q.1 q.2) := by
        dsimp only [P_k1]
        rw [Measure.map_map hglue_meas hpair_meas]
        exact congrArg (fun f ↦ Measure.map f P) hglue_eq.symm
      rw [hmap_comp, ← hstep_prod, MeasureTheory.lintegral_map (measurable_of_finite _) hglue_meas]
      let g_pair : (Π _ : Finset.Iic k, X) × X → ℝ≥0∞ :=
        fun q ↦ H_cont1.indicator f_next (extendPrefix k q.1 q.2)
      have hg_pair_meas : Measurable g_pair := measurable_of_finite _
      have huniv_eq : (∫⁻ q, g_pair q ∂(P_k.univCompProd (M.histStepKernel μ τ k))) =
          ∫⁻ h, (∫⁻ x', g_pair (h, x') ∂(M.histStepKernel μ τ k h))
            ∂P_k.toUniversallyMeasurable := by
        rw [MeasureTheory.Measure.univCompProd_def,
          lintegral_trim (sup_le
            (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable _)))
            le_sup_right) hg_pair_meas]
        exact @Measure.lintegral_compProd (Π _ : Finset.Iic k, X) X
          (universallyMeasurable _) _ P_k.toUniversallyMeasurable (M.histStepKernel μ τ k)
          _ _ _ (hg_pair_meas.mono (MeasurableSpace.prod_mono (le_universallyMeasurable _) le_rfl)
            le_rfl)
      have hmeas_pi : @Measurable (Π _ : Finset.Iic k, X) ℝ≥0∞ MeasurableSpace.pi _
          (fun h ↦ ∫⁻ x', g_pair (h, x') ∂(M.histStepKernel μ τ k h)) := measurable_of_finite _
      rw [huniv_eq, lintegral_toUniversallyMeasurable P_k
        (hmeas_pi.mono (le_universallyMeasurable _) le_rfl)]
      refine lintegral_congr fun h ↦ ?_
      have hπ_ext (x' : X) : π_k (extendPrefix k h x') = h := by
        ext ⟨i, hi⟩
        simp [π_k, Preorder.frestrictLe₂_apply, extendPrefix, Finset.mem_Iic.mp hi]
      by_cases hh : h ∈ H_cont
      · rw [Set.indicator_of_mem hh, lintegral_fintype]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hx' : extendPrefix k h x' ∈ H_cont1 := by
          simp only [H_cont1, mem_preimage, hπ_ext x', hh]
        dsimp only [g_pair]
        rw [Set.indicator_of_mem hx', mul_comm]
      · rw [Set.indicator_of_notMem hh]
        have hzero : ∀ x' : X, g_pair (h, x') = 0 := fun x' ↦ by
          have hx' : extendPrefix k h x' ∉ H_cont1 := by
            simp only [H_cont1, mem_preimage, hπ_ext x', hh, not_false_eq_true]
          dsimp only [g_pair]
          rw [Set.indicator_of_notMem hx']
        simp_rw [hzero]; simp
    rw [h_goal_term, h_cont_term, ih (k + 1) H_cont1]
    let A₁ : Set (ℕ → X) := {x | Preorder.frestrictLe k x ∈ H_goal}
    let A₂ : Set (ℕ → X) :=
      {x | Preorder.frestrictLe (k + 1) x ∈ H_cont1 ∧
        reachAvoidSuffixPred isGoal isUnsafe (k + 1) m x}
    let A : Set (ℕ → X) :=
      {x | Preorder.frestrictLe k x ∈ H ∧ reachAvoidSuffixPred isGoal isUnsafe k (m + 1) x}
    have hA₂_meas : MeasurableSet A₂ :=
      (hH_cont1.preimage (Preorder.measurable_frestrictLe (k + 1))).inter
        (measurableSet_reachAvoidSuffixPred isGoal isUnsafe (k + 1) m)
    have hdisj : Disjoint A₁ A₂ := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hπx : π_k (Preorder.frestrictLe (k + 1) x) = Preorder.frestrictLe k x := by
        ext ⟨i, hi⟩; rfl
      have hc := hx₂.1
      simp only [H_cont1, mem_preimage, hπx] at hc
      exact Bool.noConfusion (hx₁.2.2 ▸ hc.2.2)
    have hunion : A₁ ∪ A₂ = A := by
      ext x
      have hπx : π_k (Preorder.frestrictLe (k + 1) x) = Preorder.frestrictLe k x := by
        ext ⟨i, hi⟩; rfl
      simp only [A₁, A₂, A, H_goal, H_cont1, H_cont, mem_union, Set.mem_ofPred_eq, mem_inter_iff,
        mem_preimage, hπx, Preorder.frestrictLe_apply]
      constructor
      · rintro (⟨hxH, huf, hg⟩ | ⟨⟨hxH, huf, _⟩, j, hjk1, hjm, hjg, hju⟩)
        · exact ⟨hxH, k, le_rfl, by omega, hg, fun j' h1 h2 ↦ by
            have : j' = k := by omega
            subst this; exact huf⟩
        · refine ⟨hxH, j, by omega, by omega, hjg, fun j' h1 h2 ↦ ?_⟩
          by_cases hjk' : j' = k
          · subst hjk'; exact huf
          · exact hju j' (by omega) h2
      · rintro ⟨hxH, j, hjk, hjm, hjg, hju⟩
        by_cases hu : isUnsafe (x k) = true
        · exact Bool.noConfusion (hu ▸ hju k le_rfl hjk)
        · have huf : isUnsafe (x k) = false := Bool.eq_false_iff.mpr hu
          by_cases hg : isGoal (x k) = true
          · exact Or.inl ⟨hxH, huf, hg⟩
          · have hgf : isGoal (x k) = false := Bool.eq_false_iff.mpr hg
            have hjne : j ≠ k := fun hje ↦ hg (hje ▸ hjg)
            exact Or.inr ⟨⟨hxH, huf, hgf⟩, j, by omega, by omega, hjg,
              fun j' h1 h2 ↦ hju j' (by omega) h2⟩
    change P A₁ + P A₂ = P A
    rw [← hunion, measure_union hdisj hA₂_meas]

omit [Finite V] [Nonempty V] [DiscreteMeasurableSpace V] in
private lemma histTrajMeasure_boundedReachAvoid_eq_lintegral
    (M : RMDP X U V ReachAvoidLabel) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] (N : ℕ) :
    M.histTrajMeasure μ τ {x | M.labelTraj x ∈ boundedReachAvoidEvent N} =
      ∫⁻ x₀, histReachAvoidVal M μ τ
        (fun x ↦ @decide (ReachAvoidLabel.goal ∈ M.label x) (Classical.propDecidable _))
        (fun x ↦ @decide (ReachAvoidLabel.avoid ∈ M.label x) (Classical.propDecidable _))
        N 0 ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X)).symm x₀)
        ∂M.initState.1 := by
  classical
  let isGoal : X → Bool := fun x ↦ decide (ReachAvoidLabel.goal ∈ M.label x)
  let isUnsafe : X → Bool := fun x ↦ decide (ReachAvoidLabel.avoid ∈ M.label x)
  have hev : {x : ℕ → X | M.labelTraj x ∈ boundedReachAvoidEvent N} =
      {x | Preorder.frestrictLe 0 x ∈ Set.univ ∧ reachAvoidSuffixPred isGoal isUnsafe 0 N x} := by
    ext x
    change (∃ k ≤ N, ReachAvoidLabel.goal ∈ M.label (x k) ∧
        ∀ k' ≤ k, ReachAvoidLabel.avoid ∉ M.label (x k')) ↔
      Preorder.frestrictLe 0 x ∈ Set.univ ∧
        ∃ j, 0 ≤ j ∧ j ≤ 0 + N ∧ isGoal (x j) = true ∧
          ∀ j', 0 ≤ j' → j' ≤ j → isUnsafe (x j') = false
    simp only [isGoal, isUnsafe, mem_univ, true_and, Nat.zero_le, zero_add, true_imp_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
  have huniv : ∀ h : Π _ : Finset.Iic 0, X,
      (Set.univ : Set (Π _ : Finset.Iic 0, X)).indicator
        (histReachAvoidVal M μ τ isGoal isUnsafe N 0) h =
      histReachAvoidVal M μ τ isGoal isUnsafe N 0 h :=
    fun h ↦ Set.indicator_of_mem (Set.mem_univ h) _
  rw [hev, ← lintegral_histReachAvoidVal_eq M μ τ isGoal isUnsafe N 0 Set.univ]
  simp_rw [huniv]
  let e₀ : (Π _ : Finset.Iic 0, X) ≃ᵐ X := MeasurableEquiv.piUnique _
  have hP0 : (M.histTrajMeasure μ τ).map (Preorder.frestrictLe 0) = M.initState.1.map e₀.symm := by
    have h0 : Preorder.frestrictLe (π := fun _ : ℕ ↦ X) 0 = e₀.symm ∘ (fun x ↦ x 0) := by
      ext x i
      have : i = default := Subsingleton.elim _ _
      subst this; simp [e₀, Preorder.frestrictLe_apply]; rfl
    have hP_zero : (M.histTrajMeasure μ τ).map (fun x ↦ x 0) = M.initState.1 :=
      @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ X) _ _ M.initState.1 M.initState.2
        (M.histStepKernel μ τ) (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel M μ τ k)
    rw [h0, ← Measure.map_map e₀.symm.measurable (measurable_pi_apply 0), hP_zero]
  rw [hP0, MeasureTheory.lintegral_map (measurable_of_finite _) e₀.symm.measurable]

/-- **Finite-horizon backward dynamic programming optimality**: on a finite-state RMDP `M` with
finite nonempty disturbance space `V`, for every horizon `N : ℕ`, there exists a deterministic
Markov adversary achieving at most the bounded reach-avoid satisfaction probability of every
history-dependent adversary `τ`. -/
theorem exists_deterministic_markov_adversary_le_history_boundedReachAvoid
    (M : RMDP X U V ReachAvoidLabel) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (N : ℕ) :
    ∃ (v : ℕ → X → V) (hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k)),
      ∀ (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)],
        M.trajMeasure μ (MarkovAdversary.deterministic v hv)
            {x | M.labelTraj x ∈ boundedReachAvoidEvent N} ≤
          M.histTrajMeasure μ τ
            {x | M.labelTraj x ∈ boundedReachAvoidEvent N} := by
  classical
  let isGoal : X → Bool := fun x ↦ decide (ReachAvoidLabel.goal ∈ M.label x)
  let isUnsafe : X → Bool := fun x ↦ decide (ReachAvoidLabel.avoid ∈ M.label x)
  let v : ℕ → X → V := fun k x ↦
    if hk : k ≤ N then dpAct M μ isGoal isUnsafe (N - k) k x else Classical.arbitrary V
  have hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k) :=
    fun k ↦ (measurable_of_finite _).mono (le_universallyMeasurable X) le_rfl
  refine ⟨v, hv, fun τ _ ↦ ?_⟩
  rw [RMDP.trajMeasure_def, histTrajMeasure_boundedReachAvoid_eq_lintegral M μ _ N,
    histTrajMeasure_boundedReachAvoid_eq_lintegral M μ τ N]
  refine lintegral_mono fun x₀ ↦ ?_
  have hopt := dpVal_eq_histReachAvoidVal_opt M μ isGoal isUnsafe N v
    (fun k hk ↦ by simp [v, hk]) N 0 (zero_add N)
    ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X)).symm x₀)
  rw [hopt]
  exact dpVal_le_histReachAvoidVal M μ τ isGoal isUnsafe N 0
    ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X)).symm x₀)

/-- **Infinite-horizon Markov-adversary optimality on finite-state abstract RMDPs**: on a
finite-state RMDP `M` with finite nonempty disturbance space `V`, compactness of the product
policy space `ℕ → X → V` yields a single deterministic Markov adversary minimizing the unbounded
reach-avoid satisfaction probability across all history-dependent adversaries `τ`. -/
theorem exists_deterministic_markov_adversary_le_history_reachAvoid
    (M : RMDP X U V ReachAvoidLabel) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] :
    ∃ (v : ℕ → X → V) (hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k)),
      ∀ (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)],
        M.trajMeasure μ (MarkovAdversary.deterministic v hv)
            {x | M.labelTraj x ∈ reachAvoidEvent} ≤
          M.histTrajMeasure μ τ
            {x | M.labelTraj x ∈ reachAvoidEvent} := by
  let _ : TopologicalSpace X := ⊥; have : DiscreteTopology X := ⟨rfl⟩
  let _ : TopologicalSpace V := ⊥; have : DiscreteTopology V := ⟨rfl⟩
  let D := ℕ → X → V
  let f : ℕ → D → ℝ≥0∞ := fun N d ↦
    M.trajMeasure μ
      (MarkovAdversary.deterministic d
        (fun _ ↦ (measurable_of_finite _).mono (le_universallyMeasurable X) le_rfl))
      {x | M.labelTraj x ∈ boundedReachAvoidEvent N}
  let c : ℝ≥0∞ :=
    ⨅ (τ : HistoryAdversary X V) (_ : ∀ k, IsMarkovKernel (τ k)),
      M.histTrajMeasure μ τ {x | M.labelTraj x ∈ reachAvoidEvent}
  have hf_local : ∀ (N : ℕ) (d₁ d₂ : D), (∀ k < N, d₁ k = d₂ k) → f N d₁ = f N d₂ := by
    intro N d₁ d₂ hd
    dsimp only [f]
    rw [RMDP.trajMeasure_def, RMDP.trajMeasure_def,
      histTrajMeasure_boundedReachAvoid_eq_lintegral M μ _ N,
      histTrajMeasure_boundedReachAvoid_eq_lintegral M μ _ N]
    refine lintegral_congr fun x₀ ↦ histReachAvoidVal_indep_prefix M μ _ _ _ _ N 0
      (fun j _ hj ↦ Kernel.ext fun h ↦ ?_) _
    rw [MarkovAdversary.toHistory_apply, MarkovAdversary.toHistory_apply,
      MarkovAdversary.deterministic_apply, MarkovAdversary.deterministic_apply, hd j (by omega)]
  have hf_cont : ∀ N : ℕ, Continuous (f N) := fun N ↦ continuous_iff_continuousAt.mpr fun d ↦ by
    let U_nbhd : Set D := {d' : D | ∀ k < N, d' k = d k}
    have hU_open : IsOpen U_nbhd := by
      have heq : U_nbhd = ⋂ k ∈ Finset.range N, (fun d' : D ↦ d' k) ⁻¹' {d k} := by
        ext d'; simp only [U_nbhd, Set.mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage,
          mem_singleton_iff]
      rw [heq]
      exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete {d k}).preimage (continuous_apply k)
    exact continuousAt_const.congr
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds hU_open fun _ _ ↦ rfl) fun d' hd' ↦
        (hf_local N d' d hd').symm)
  let K : ℕ → Set D := fun N ↦ {d : D | f N d ≤ c}
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦ isClosed_le (hf_cont N) continuous_const
  have hK_mono : Antitone K := by
    intro m n hmn d hd
    have hle : f m d ≤ f n d :=
      measure_mono fun _ hx ↦ boundedReachAvoidEvent_mono hmn hx
    exact hle.trans hd
  have hK_nonempty : ∀ N : ℕ, (K N).Nonempty := fun N ↦ by
    obtain ⟨v_N, hv_N, hle_N⟩ :=
      exists_deterministic_markov_adversary_le_history_boundedReachAvoid M μ N
    refine ⟨v_N, Set.mem_ofPred_eq.mpr (le_iInf₂ fun τ _ ↦ ?_)⟩
    calc
      f N v_N
          = M.trajMeasure μ (MarkovAdversary.deterministic v_N hv_N)
              {x | M.labelTraj x ∈ boundedReachAvoidEvent N} := rfl
      _ ≤ M.histTrajMeasure μ τ {x | M.labelTraj x ∈ boundedReachAvoidEvent N} := hle_N τ
      _ ≤ M.histTrajMeasure μ τ {x | M.labelTraj x ∈ reachAvoidEvent} :=
          measure_mono fun _ hx ↦ iUnion_boundedReachAvoidEvent ▸ mem_iUnion.mpr ⟨N, hx⟩
  obtain ⟨d_star, hd_star⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun i ↦ hK_mono (Nat.le_succ i)) hK_nonempty (hK_closed 0).isCompact hK_closed
  refine ⟨d_star, fun _ ↦ (measurable_of_finite _).mono (le_universallyMeasurable X) le_rfl,
    fun τ hτ ↦ ?_⟩
  have h_iUnion :
      {x : ℕ → X | M.labelTraj x ∈ reachAvoidEvent} =
        ⋃ N : ℕ, {x : ℕ → X | M.labelTraj x ∈ boundedReachAvoidEvent N} := by
    ext x; simp only [← iUnion_boundedReachAvoidEvent, Set.mem_ofPred_eq, mem_iUnion]
  rw [h_iUnion]
  have hmono_set : Monotone fun N : ℕ ↦ {x : ℕ → X | M.labelTraj x ∈ boundedReachAvoidEvent N} :=
    fun _ _ hmn _ hx ↦ boundedReachAvoidEvent_mono hmn hx
  rw [hmono_set.measure_iUnion]
  have hsup_le : (⨆ N : ℕ, f N d_star) ≤ c := iSup_le fun N ↦ mem_iInter.mp hd_star N
  have hc_le :
      c ≤ M.histTrajMeasure μ τ (⋃ N : ℕ, {x | M.labelTraj x ∈ boundedReachAvoidEvent N}) := by
    rw [← h_iUnion]; exact iInf₂_le τ hτ
  exact hsup_le.trans hc_le

/-- On a finite-state RMDP `M` with finite nonempty disturbance space `V`, the worst-case
reach-avoid satisfaction probability over Markov adversaries equals the worst-case satisfaction
probability over history-dependent adversaries. -/
theorem iInf_markov_eq_iInf_history_reachAvoid
    (M : RMDP X U V ReachAvoidLabel) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] :
    (⨅ (τ : MarkovAdversary X V) (_ : ∀ k, IsMarkovKernel (τ k)),
      M.trajMeasure μ τ {x | M.labelTraj x ∈ reachAvoidEvent}) =
    (⨅ (τ : HistoryAdversary X V) (_ : ∀ k, IsMarkovKernel (τ k)),
      M.histTrajMeasure μ τ {x | M.labelTraj x ∈ reachAvoidEvent}) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, hle⟩ := exists_deterministic_markov_adversary_le_history_reachAvoid M μ
    refine le_iInf₂ fun τ _ ↦ ?_
    exact (iInf₂_le (MarkovAdversary.deterministic v hv)
      (instIsMarkovKernelMarkovAdversaryDeterministic v hv)).trans (hle τ)
  · refine le_iInf₂ fun τ _ ↦ ?_
    rw [RMDP.trajMeasure_def]
    exact iInf₂_le (MarkovAdversary.toHistory τ)
      (instIsMarkovKernelMarkovAdversaryToHistory τ)

end BackwardDP

/-- **Markov-adversary reach-avoid PASR synthesis** (`Section IV.D` + `Section V`): if
$\mathcal{M}_2 \preceq_{\mathrm{alt}} \mathcal{M}_1$ via a Borel measurable single-valued
relation $R$ into a finite-state, finite-disturbance abstract RMDP $\mathcal{M}_2$, and
$u_2, u_1$ are interface-compatible universally measurable deterministic policies, then the
worst-case reach-avoid satisfaction probability in $\mathcal{M}_1$ over Markov adversaries is at
least the worst-case reach-avoid satisfaction probability in $\mathcal{M}_2$ over **Markov
adversaries**. -/
theorem pasr_reachAvoid_refinement_markov {X₁ U₁ V₁ X₂ U₂ V₂ : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [Finite X₂] [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [Finite V₂] [Nonempty V₂] [TopologicalSpace V₂] [PolishSpace V₂]
    [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ ReachAvoidLabel) [IsMarkovKernel M₁.kernel]
    (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ ReachAvoidLabel) [IsMarkovKernel M₂.kernel]
    (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k))
    (u₁ : ℕ → X₁ → U₁)
    (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k))
    (hint : IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁) :
    (⨅ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
      M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
        {x | M₂.labelTraj x ∈ reachAvoidEvent}) ≤
    (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
      M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
        {x | M₁.labelTraj x ∈ reachAvoidEvent}) := by
  rw [iInf_markov_eq_iInf_history_reachAvoid M₂ (MarkovPolicy.deterministic u₂ hu₂)]
  exact pasr_policy_refinement_history_iInf M₁ hM₁_label M₂ hM₂_label hR_meas hPASR
    u₂ hu₂ u₁ hu₁ hint measurableSet_reachAvoidEvent

/-- Combined existential interface selection and Markov-adversary reach-avoid PASR synthesis
(`Section IV.D` + `Section V`): when $\mathbb{V}_1$ is countable and $R$ is Borel measurable,
any universally measurable deterministic abstract policy $u_2$ admits a universally measurable
deterministic concrete interface policy $u_1$ achieving the Markov-adversary reach-avoid
satisfaction probability inequality. -/
theorem exists_pasr_reachAvoid_refinement_markov_of_countable {X₁ U₁ V₁ X₂ U₂ V₂ : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace V₁] [PolishSpace V₁] [MeasurableSpace V₁] [BorelSpace V₁] [Countable V₁]
    [Finite X₂] [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    [Finite V₂] [Nonempty V₂] [TopologicalSpace V₂] [PolishSpace V₂]
    [MeasurableSpace V₂] [BorelSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ ReachAvoidLabel) [IsMarkovKernel M₁.kernel]
    (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ ReachAvoidLabel) [IsMarkovKernel M₂.kernel]
    (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPASR : IsPASR M₁ M₂ R)
    (u₂ : ℕ → X₂ → U₂)
    (hu₂ : ∀ k, @Measurable X₂ U₂ (universallyMeasurable X₂) inferInstance (u₂ k)) :
    ∃ (u₁ : ℕ → X₁ → U₁)
      (hu₁ : ∀ k, @Measurable X₁ U₁ (universallyMeasurable X₁) inferInstance (u₁ k)),
      IsInterfacePolicy M₁ M₂ R hPASR.1 u₂ u₁ ∧
      (⨅ (τ₂ : MarkovAdversary X₂ V₂) (_ : ∀ k, IsMarkovKernel (τ₂ k)),
        M₂.trajMeasure (MarkovPolicy.deterministic u₂ hu₂) τ₂
          {x | M₂.labelTraj x ∈ reachAvoidEvent}) ≤
      (⨅ (τ₁ : MarkovAdversary X₁ V₁) (_ : ∀ k, IsMarkovKernel (τ₁ k)),
        M₁.trajMeasure (MarkovPolicy.deterministic u₁ hu₁) τ₁
          {x | M₁.labelTraj x ∈ reachAvoidEvent}) := by
  obtain ⟨u₁, hu₁, hint⟩ :=
    exists_univMeasurable_interface_policy_of_countable M₁ M₂ hR_meas hPASR u₂ hu₂
  exact ⟨u₁, hu₁, hint,
    pasr_reachAvoid_refinement_markov M₁ hM₁_label M₂ hM₂_label hR_meas hPASR
      u₂ hu₂ u₁ hu₁ hint⟩

end FiniteStateReachAvoid

end Papers.arxiv_2508_05062

end

