module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08800.Absorbing
public import Papers.arxiv_2501_08800.EpisodeStopping
public import Papers.arxiv_2501_08800.OptimalPolicy

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Remark 7 (Absorbing Terminal States) and Truncated First-Visit Bridge

This module formalizes Remark 7 of Subsection 2.5 and Section 7 of
Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the
Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`), together with the stopped-path law
invariance and truncated first-visit bridge used to establish the equivalence between Algorithm 2
and Algorithm 3 in Remark 8:

1. **Value and stopped-path law invariance**: stationary Markov policies agreeing outside an
   absorbing terminal set $\Delta$ share the same value function
   (`FiniteMDP.valueSM_eq_of_eq_on_compl_terminal`) and the same stopped-path law
   (`FiniteMDP.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal`,
   `FiniteMDP.map_stoppedPath_episodeLaw_eq_of_eq_on_compl_terminal`).
2. **State marginals and almost-sure finite absorption**: under an SM policy $\pi$, the $n$-step
   state law of an episode is governed by $(P_\pi)^n$
   (`FiniteMDP.episodeLaw_state_eq_policyTransMatrix_pow`); for any positive SM policy under
   `FiniteMDP.HasAbsorbingTerminal`, non-absorption decays geometrically and
   $T_\Delta < \infty$ almost surely (`FiniteMDP.episodeLaw_terminalHitTime_lt_top_eq_one`,
   `FiniteMDP.ae_terminalHitTime_lt_top`, `FiniteMDP.ae_terminalHitTime_lt_top_episodeLawFromInit`).
3. **Truncated first-visit times and returns**: `truncFirstVisitTime` ($\tilde\tau_{x,a}$) and
   `FiniteMDP.truncFirstVisitReturn` ($\tilde G_{x,a}$), their measurability, invariance under
   `stoppedPath`, and almost-sure coincidence with `firstVisitTime` and
   `FiniteMDP.firstVisitReturn` on $\mathcal{Z}_\Delta = \{(x, a) : x \notin \Delta\}$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2501_08800`:

* `FiniteMDP.valueSM_eq_of_eq_on_compl_terminal`, `initFromStatePMF`,
  `FiniteMDP.stoppedStepKernel`, `FiniteMDP.map_stoppedPath_episodeLawFromInit`,
  `FiniteMDP.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal`,
  `FiniteMDP.map_stoppedPath_episodeLaw_eq_of_eq_on_compl_terminal`.
* `FiniteMDP.episodeLaw_stateAction_eq_policyTransMatrix_pow`,
  `FiniteMDP.episodeLaw_state_eq_ofReal_policyTransMatrix_pow`,
  `FiniteMDP.episodeLaw_state_eq_policyTransMatrix_pow`,
  `FiniteMDP.exists_geometric_decay_not_mem_terminal`,
  `FiniteMDP.episodeLaw_terminalHitTime_lt_top_eq_one`,
  `FiniteMDP.ae_terminalHitTime_lt_top`,
  `FiniteMDP.ae_terminalHitTime_lt_top_episodeLawFromInit`.
* `truncFirstVisitTime`, `isStoppingTime_truncFirstVisitTime`,
  `measurable_truncFirstVisitTime`, `truncFirstVisitTime_stoppedPath`,
  `truncFirstVisitTime_eq_firstVisitTime_of_absorbing`,
  `FiniteMDP.truncFirstVisitReturn`, `FiniteMDP.measurable_truncFirstVisitReturn`,
  `FiniteMDP.truncFirstVisitReturn_stoppedPath`,
  `FiniteMDP.truncFirstVisitReturn_eq_firstVisitReturn_of_absorbing`,
  `FiniteMDP.ae_truncFirstVisit_eq_firstVisit_episodeLawFromInit`.

## Source correspondence

* Subsection 2.5 (`\label{smrs}`, Remark 7 `\label{any}`, Algorithm 3 equations `\eqref{fvf0}` and
  `\eqref{fvf3}`) in `3revision.tex` (lines 632–691):
  `FiniteMDP.valueSM_eq_of_eq_on_compl_terminal`,
  `FiniteMDP.episodeLaw_terminalHitTime_lt_top_eq_one`, `truncFirstVisitTime`,
  `FiniteMDP.truncFirstVisitReturn`.
* Section 7 (`\label{mrs}`, proof of Remark 7 `\label{any}` and first-episode bridge for Remark 8
  `\label{plur}`) in `3revision.tex` (lines 1241–1310):
  `FiniteMDP.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal`,
  `FiniteMDP.episodeLaw_state_eq_policyTransMatrix_pow`,
  `FiniteMDP.exists_geometric_decay_not_mem_terminal`,
  `FiniteMDP.ae_truncFirstVisit_eq_firstVisit_episodeLawFromInit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Private helpers -/

section PrivateHelpers

private lemma pmf_sum_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) : ∑ i : ι, p i = 1 :=
  (tsum_fintype fun i ↦ p i).symm.trans p.tsum_coe

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma withTopNat_measurableSpace_eq_enat :
    (WithTop.instMeasurableSpace : MeasurableSpace (WithTop ℕ)) = ENat.instMeasurableSpace := by
  refine le_antisymm le_top fun s _ ↦ ?_
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ measurableSet_singleton x

private lemma measurable_pairStep {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] (z : StateAction X A) :
    Measurable (fun r : ℝ ↦ (z, r) : ℝ → EpisodeStep X A) :=
  measurable_const.prodMk measurable_id

private lemma stoppedPath_congr_le {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {w₁ w₂ : EpisodePath X A} :
    ∀ t : ℕ, (∀ k ≤ t, w₁ k = w₂ k) → stoppedPath Δ w₁ t = stoppedPath Δ w₂ t
  | 0, h => by rw [stoppedPath_zero, stoppedPath_zero, h 0 le_rfl]
  | t + 1, h => by
    rw [stoppedPath_succ, stoppedPath_succ,
      stoppedPath_congr_le t (fun k hk ↦ h k (hk.trans (Nat.le_succ t))),
      h (t + 1) le_rfl]

private def extPrefix {X : Type*} {A : X → Type*} (n : ℕ)
    (u : Fin (n + 1) → EpisodeStep X A) : EpisodePath X A :=
  fun t ↦ u ⟨min t n, Nat.lt_succ_of_le (Nat.min_le_right t n)⟩

private lemma measurable_extPrefix {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] (n : ℕ) :
    Measurable (extPrefix (X := X) (A := A) n) := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_pi_apply (⟨min t n, Nat.lt_succ_of_le (Nat.min_le_right t n)⟩ : Fin (n + 1))

private def stopPrefix {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (n : ℕ) (u : Fin (n + 1) → EpisodeStep X A) :
    Fin (n + 1) → EpisodeStep X A :=
  fun i ↦ stoppedPath Δ (extPrefix n u) i.1

private lemma measurable_stopPrefix {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (Δ : Set X) (n : ℕ) :
    Measurable (stopPrefix (X := X) (A := A) Δ n) := by
  rw [measurable_pi_iff]
  intro i
  exact ((measurable_pi_apply i.1).comp (measurable_stoppedPath Δ)).comp (measurable_extPrefix n)

private lemma stopPrefix_comp_prefix {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (n : ℕ) (w : EpisodePath X A) :
    stopPrefix Δ n (fun i : Fin (n + 1) ↦ w i.1) =
      fun i : Fin (n + 1) ↦ stoppedPath Δ w i.1 := by
  funext i
  refine stoppedPath_congr_le i.1 fun k hk ↦ ?_
  have hkn : k ≤ n := hk.trans (Nat.lt_succ_iff.mp i.2)
  simp [extPrefix, Nat.min_eq_left hkn]

private lemma stopPrefix_last_eq_of_notMem {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {n : ℕ} {u : Fin (n + 1) → EpisodeStep X A}
    (h : (stopPrefix Δ n u (Fin.last n)).1.1 ∉ Δ) :
    stopPrefix Δ n u (Fin.last n) = u (Fin.last n) := by
  have hlt : (n : ℕ∞) < terminalHitTime Δ (extPrefix n u) := by
    rw [← not_le]
    intro hle
    exact h ((stoppedPath_mem_iff Δ (extPrefix n u) n).mpr hle)
  have heq := stoppedPath_eq_of_lt_hitTime Δ (extPrefix n u) n hlt
  simpa [stopPrefix, extPrefix, Fin.last] using heq

private lemma lintegral_comp_fst_eq_sum {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (μ : Measure (EpisodeStep X A)) (g : StateAction X A → ℝ≥0∞) :
    ∫⁻ p, g p.1 ∂μ = ∑ z : StateAction X A, g z * μ {p : EpisodeStep X A | p.1 = z} := by
  classical
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hfun : (fun p : EpisodeStep X A ↦ g p.1) =
      fun p ↦ ∑ z : StateAction X A,
        ({q : EpisodeStep X A | q.1 = z}).indicator (fun _ ↦ g z) p := by
    funext p
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro z _ hzp
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hzp) _
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  rw [hfun, lintegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmeas : MeasurableSet {q : EpisodeStep X A | q.1 = z} :=
      measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z})
    rw [lintegral_indicator hmeas, setLIntegral_const]
  · intro z _
    have hmeas : MeasurableSet {q : EpisodeStep X A | q.1 = z} :=
      measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z})
    exact measurable_const.indicator hmeas

end PrivateHelpers

/-! ### Value invariance and stopped-path law invariance -/

section RemarkSevenPartOne

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]

/-- If two stationary Markov policies coincide outside an absorbing terminal set `Δ`, then they
have identical value functions on the entire state space `X`. -/
theorem FiniteMDP.valueSM_eq_of_eq_on_compl_terminal [DecidableEq X] (M : FiniteMDP X A)
    {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ) {π π' : SMPolicy X A}
    (hπ : ∀ x ∉ Δ, ∀ a : A x, π x a = π' x a) (x : X) :
    M.valueSM π x = M.valueSM π' x := by
  have hfix : M.policyBellmanOp π (M.valueSM π') = M.valueSM π' := by
    ext y
    by_cases hy : y ∈ Δ
    · rw [FiniteMDP.policyBellmanOp_def, hΔ.policyReward_eq_zero π hy,
        M.valueSM_eq_zero_of_mem_terminal hΔ π' hy, FiniteMDP.policyTransEval_def]
      have hsum : ∑ z : X, M.policyTrans π y z * M.valueSM π' z = 0 := by
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z ∈ Δ
        · rw [M.valueSM_eq_zero_of_mem_terminal hΔ π' hz, mul_zero]
        · rw [hΔ.policyTrans_eq_zero_of_not_mem π hy hz, zero_mul]
      rw [hsum, mul_zero, add_zero]
    · have hrew : M.policyReward π y = M.policyReward π' y := by
        rw [FiniteMDP.policyReward_def, FiniteMDP.policyReward_def]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hπ y hy a]
      have htrans : M.policyTransEval π (M.valueSM π') y =
          M.policyTransEval π' (M.valueSM π') y := by
        rw [FiniteMDP.policyTransEval_def, FiniteMDP.policyTransEval_def]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [FiniteMDP.policyTrans_def, FiniteMDP.policyTrans_def]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hπ y hy a]
      rw [FiniteMDP.policyBellmanOp_def, hrew, htrans, ← FiniteMDP.policyBellmanOp_def]
      exact congrFun (M.policyBellmanOp_valueSM π') y
  exact (congrFun (M.eq_valueSM_of_policyBellmanOp_fixedPoint π hfix) x).symm

/-- Initial state-action PMF obtained by sampling `X_0 ~ μ₀` and then `A_0 ~ π(X_0, ·)`. -/
def initFromStatePMF {X : Type*} {A : X → Type*} (μ₀ : PMF X) (π : SMPolicy X A) :
    PMF (StateAction X A) :=
  μ₀.bind fun x ↦ initStateActionPMF x π

/-- Definitional unfolding of `initFromStatePMF`. -/
lemma initFromStatePMF_def {X : Type*} {A : X → Type*} (μ₀ : PMF X) (π : SMPolicy X A) :
    initFromStatePMF μ₀ π = μ₀.bind fun x ↦ initStateActionPMF x π := by
  rfl

/-- Evaluation of `initFromStatePMF μ₀ π` at a state-action pair `z = ⟨x, a⟩`. -/
@[simp] lemma initFromStatePMF_apply {X : Type*} {A : X → Type*}
    (μ₀ : PMF X) (π : SMPolicy X A) (z : StateAction X A) :
    initFromStatePMF μ₀ π z = μ₀ z.1 * π z.1 z.2 := by
  rcases z with ⟨x, a⟩
  rw [initFromStatePMF_def, PMF.bind_apply]
  refine (tsum_eq_single x fun y hyx ↦ ?_).trans ?_
  · rw [initStateActionPMF_apply_of_ne (Ne.symm hyx), mul_zero]
  · rw [initStateActionPMF_apply_self]

/-- Specializing `initFromStatePMF` to a Dirac state distribution `PMF.pure x` recovers
`initStateActionPMF x π`. -/
@[simp] lemma initFromStatePMF_pure {X : Type*} {A : X → Type*}
    (x : X) (π : SMPolicy X A) :
    initFromStatePMF (PMF.pure x) π = initStateActionPMF x π := by
  rw [initFromStatePMF_def, PMF.pure_bind]

/-- One-step Markov kernel governing the stopped episode path `stoppedPath Δ w`: once in `Δ`, it
deterministically freezes at `(z, 0)`, and outside `Δ` it advances via `M.stepDistFrom z π`
composed with `normalizeOnTerminal Δ`. -/
def FiniteMDP.stoppedStepKernel (M : FiniteMDP X A) (Δ : Set X) (π : SMPolicy X A) :
    Kernel (EpisodeStep X A) (EpisodeStep X A) :=
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  (Kernel.ofFunOfCountable (fun z : StateAction X A ↦
    let _ := Classical.propDecidable (z.1 ∈ Δ)
    if z.1 ∈ Δ then Measure.dirac (z, (0 : ℝ))
    else (M.stepDistFrom z π).map (normalizeOnTerminal Δ))).comap Prod.fst measurable_fst

/-- `M.stoppedStepKernel Δ π` is a Markov kernel. -/
theorem FiniteMDP.isMarkovKernel_stoppedStepKernel (M : FiniteMDP X A) (Δ : Set X)
    (π : SMPolicy X A) : IsMarkovKernel (M.stoppedStepKernel Δ π) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel (Kernel.ofFunOfCountable (fun z : StateAction X A ↦
      let _ := Classical.propDecidable (z.1 ∈ Δ)
      if z.1 ∈ Δ then Measure.dirac (z, (0 : ℝ))
      else (M.stepDistFrom z π).map (normalizeOnTerminal Δ))) := by
    refine ⟨fun z ↦ ?_⟩
    change IsProbabilityMeasure (let _ := Classical.propDecidable (z.1 ∈ Δ)
      if z.1 ∈ Δ then Measure.dirac (z, (0 : ℝ))
      else (M.stepDistFrom z π).map (normalizeOnTerminal Δ))
    split_ifs
    · infer_instance
    · have _ : IsProbabilityMeasure (M.stepDistFrom z π) :=
        M.isProbabilityMeasure_stepDistFrom z π
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_normalizeOnTerminal Δ).aemeasurable).2 inferInstance
  change IsMarkovKernel ((Kernel.ofFunOfCountable _).comap Prod.fst measurable_fst)
  infer_instance

/-- Evaluation of `M.stoppedStepKernel Δ π` at a terminal step `p.1.1 ∈ Δ`. -/
@[simp] lemma FiniteMDP.stoppedStepKernel_apply_of_mem (M : FiniteMDP X A) {Δ : Set X}
    (π : SMPolicy X A) {p : EpisodeStep X A} (hp : p.1.1 ∈ Δ) :
    M.stoppedStepKernel Δ π p = Measure.dirac (p.1, (0 : ℝ)) := by
  change (let _ := Classical.propDecidable (p.1.1 ∈ Δ)
    if p.1.1 ∈ Δ then Measure.dirac (p.1, (0 : ℝ))
    else (M.stepDistFrom p.1 π).map (normalizeOnTerminal Δ)) = Measure.dirac (p.1, (0 : ℝ))
  simp [hp]

/-- Evaluation of `M.stoppedStepKernel Δ π` at a non-terminal step `p.1.1 ∉ Δ`. -/
@[simp] lemma FiniteMDP.stoppedStepKernel_apply_of_notMem (M : FiniteMDP X A) {Δ : Set X}
    (π : SMPolicy X A) {p : EpisodeStep X A} (hp : p.1.1 ∉ Δ) :
    M.stoppedStepKernel Δ π p = (M.stepDistFrom p.1 π).map (normalizeOnTerminal Δ) := by
  change (let _ := Classical.propDecidable (p.1.1 ∈ Δ)
    if p.1.1 ∈ Δ then Measure.dirac (p.1, (0 : ℝ))
    else (M.stepDistFrom p.1 π).map (normalizeOnTerminal Δ)) =
      (M.stepDistFrom p.1 π).map (normalizeOnTerminal Δ)
  simp [hp]

/-- Pushing `M.episodeLawFromInit ν π` forward by `stoppedPath Δ` yields the Markov chain law with
normalized initial distribution and transition kernel `M.stoppedStepKernel Δ π`. -/
theorem FiniteMDP.map_stoppedPath_episodeLawFromInit (M : FiniteMDP X A) (Δ : Set X)
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    (M.episodeLawFromInit ν π).map (stoppedPath Δ) =
      @markovChainLaw _ _ ((initFromPMF ν).map (normalizeOnTerminal Δ))
        (M.stoppedStepKernel Δ π) (M.isMarkovKernel_stoppedStepKernel Δ π) := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsMarkovKernel (M.stoppedStepKernel Δ π) := M.isMarkovKernel_stoppedStepKernel Δ π
  have _ : IsProbabilityMeasure (initFromPMF ν) := isProbabilityMeasure_initFromPMF ν
  have _ : IsProbabilityMeasure ((initFromPMF ν).map (normalizeOnTerminal Δ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_normalizeOnTerminal Δ).aemeasurable).2 inferInstance
  have h0 : ((M.episodeLawFromInit ν π).map (stoppedPath Δ)).map (fun w ↦ w 0) =
      (initFromPMF ν).map (normalizeOnTerminal Δ) := by
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_stoppedPath Δ)]
    have hcomp : ((fun w : EpisodePath X A ↦ w 0) ∘ stoppedPath Δ) =
        normalizeOnTerminal Δ ∘ (fun w : EpisodePath X A ↦ w 0) := by
      funext w; exact stoppedPath_zero Δ w
    rw [hcomp, ← Measure.map_map (measurable_normalizeOnTerminal Δ) (measurable_pi_apply 0),
      M.episodeLawFromInit_def, markovChainLaw_map_eval_zero]
  refine Measure.eq_markovChainLaw ((initFromPMF ν).map (normalizeOnTerminal Δ))
    (M.stoppedStepKernel Δ π) h0 fun n ↦ ?_
  let pref : EpisodePath X A → (Fin (n + 1) → EpisodeStep X A) := fun w i ↦ w i.1
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let F : (Fin (n + 1) → EpisodeStep X A) × EpisodeStep X A →
      (Fin (n + 1) → EpisodeStep X A) × EpisodeStep X A :=
    fun q ↦ (stopPrefix Δ n q.1, stoppedStep Δ (stopPrefix Δ n q.1 (Fin.last n)) q.2)
  have hF_meas : Measurable F :=
    ((measurable_stopPrefix Δ n).comp measurable_fst).prodMk
      ((measurable_stoppedStep Δ).comp
        (((measurable_pi_apply (Fin.last n)).comp
          ((measurable_stopPrefix Δ n).comp measurable_fst)).prodMk measurable_snd))
  have hcomp_step :
      (fun w : EpisodePath X A ↦ (pref w, w (n + 1))) ∘ stoppedPath Δ =
        F ∘ (fun w : EpisodePath X A ↦ (pref w, w (n + 1))) := by
    funext w
    refine Prod.ext (stopPrefix_comp_prefix Δ n w).symm ?_
    change stoppedPath Δ w (n + 1) =
      stoppedStep Δ (stopPrefix Δ n (pref w) (Fin.last n)) (w (n + 1))
    rw [stoppedPath_succ, stopPrefix_comp_prefix Δ n w]
    rfl
  have hcomp_pref : pref ∘ stoppedPath Δ = stopPrefix Δ n ∘ pref := by
    funext w
    exact (stopPrefix_comp_prefix Δ n w).symm
  rw [Measure.map_map (hpref_meas.prodMk (measurable_pi_apply (n + 1))) (measurable_stoppedPath Δ),
    hcomp_step,
    ← Measure.map_map hF_meas (hpref_meas.prodMk (measurable_pi_apply (n + 1))),
    Measure.map_map hpref_meas (measurable_stoppedPath Δ), hcomp_pref,
    ← Measure.map_map (measurable_stopPrefix Δ n) hpref_meas,
    M.episodeLawFromInit_def,
    markovChainLaw_map_prefix_succ_eq_compProd (initFromPMF ν) (M.smStepKernel π) n]
  let ρ : Measure (Fin (n + 1) → EpisodeStep X A) :=
    (markovChainLaw (initFromPMF ν) (M.smStepKernel π)).map pref
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (ρ.map (stopPrefix Δ n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stopPrefix Δ n).aemeasurable).2 inferInstance
  ext s hs
  rw [Measure.map_apply hF_meas hs, Measure.compProd_apply (hF_meas hs),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_stopPrefix Δ n)]
  refine lintegral_congr fun u ↦ ?_
  simp only [Kernel.comap_apply]
  have hB_meas : MeasurableSet (Prod.mk (stopPrefix Δ n u) ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  by_cases hu : (stopPrefix Δ n u (Fin.last n)).1.1 ∈ Δ
  · rw [M.stoppedStepKernel_apply_of_mem π hu, Measure.dirac_apply' _ hB_meas]
    by_cases hmem : (stopPrefix Δ n u, ((stopPrefix Δ n u (Fin.last n)).1, (0 : ℝ))) ∈ s
    · have hpre : Prod.mk u ⁻¹' (F ⁻¹' s) = Set.univ := by
        ext next
        simp [F, stoppedStep_of_mem hu, hmem]
      rw [hpre, measure_univ, Set.indicator_of_mem
        (show ((stopPrefix Δ n u (Fin.last n)).1, (0 : ℝ))
          ∈ Prod.mk (stopPrefix Δ n u) ⁻¹' s from hmem), Pi.one_apply]
    · have hpre : Prod.mk u ⁻¹' (F ⁻¹' s) = ∅ := by
        ext next
        simp [F, stoppedStep_of_mem hu, hmem]
      rw [hpre, measure_empty, Set.indicator_of_notMem
        (show ((stopPrefix Δ n u (Fin.last n)).1, (0 : ℝ))
          ∉ Prod.mk (stopPrefix Δ n u) ⁻¹' s from hmem)]
  · rw [M.stoppedStepKernel_apply_of_notMem π hu,
      Measure.map_apply (measurable_normalizeOnTerminal Δ) hB_meas,
      stopPrefix_last_eq_of_notMem hu, FiniteMDP.smStepKernel_apply]
    have hpre : Prod.mk u ⁻¹' (F ⁻¹' s) =
        normalizeOnTerminal Δ ⁻¹' (Prod.mk (stopPrefix Δ n u) ⁻¹' s) := by
      ext next
      simp only [Set.mem_preimage, F, stoppedStep_of_notMem hu]
    rw [hpre]

/-- If two SM policies agree outside `Δ`, then `M.stoppedStepKernel Δ π = M.stoppedStepKernel Δ π'`.
-/
theorem FiniteMDP.stoppedStepKernel_eq_of_eq_on_compl_terminal (M : FiniteMDP X A)
    {Δ : Set X} {π π' : SMPolicy X A} (hπ : ∀ x ∉ Δ, ∀ a : A x, π x a = π' x a) :
    M.stoppedStepKernel Δ π = M.stoppedStepKernel Δ π' := by
  ext p s hs
  by_cases hp : p.1.1 ∈ Δ
  · rw [M.stoppedStepKernel_apply_of_mem π hp, M.stoppedStepKernel_apply_of_mem π' hp]
  · rw [M.stoppedStepKernel_apply_of_notMem π hp, M.stoppedStepKernel_apply_of_notMem π' hp,
      Measure.map_apply (measurable_normalizeOnTerminal Δ) hs,
      Measure.map_apply (measurable_normalizeOnTerminal Δ) hs,
      M.stepDistFrom_apply p.1 π (hs.preimage (measurable_normalizeOnTerminal Δ)),
      M.stepDistFrom_apply p.1 π' (hs.preimage (measurable_normalizeOnTerminal Δ)),
      Fintype.sum_sigma, Fintype.sum_sigma]
    dsimp only
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ Δ
    · have hnorm : ∀ a : A y,
          (fun r : ℝ ↦ (⟨y, a⟩, r)) ⁻¹' (normalizeOnTerminal Δ ⁻¹' s) =
            (fun r : ℝ ↦ (⟨y, Classical.arbitrary (A y)⟩, r)) ⁻¹' s := fun a ↦ by
        ext r
        have hp : ((⟨y, a⟩, r) : EpisodeStep X A).1.1 ∈ Δ := hy
        simp [normalizeOnTerminal_of_mem hp]
      simp_rw [hnorm, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [pmf_sum_eq_one, pmf_sum_eq_one]
    · exact Finset.sum_congr rfl fun a _ ↦ by rw [hπ y hy a]

omit [Nonempty X] in
/-- If two SM policies agree outside `Δ`, then pushing the initial measure
`initFromPMF (initFromStatePMF μ₀ π)` forward by `normalizeOnTerminal Δ` does not depend on the
actions chosen inside `Δ`. -/
theorem map_normalizeOnTerminal_initFromPMF_initFromStatePMF_eq_of_eq_on_compl_terminal
    {Δ : Set X} (μ₀ : PMF X) {π π' : SMPolicy X A}
    (hπ : ∀ x ∉ Δ, ∀ a : A x, π x a = π' x a) :
    (initFromPMF (initFromStatePMF μ₀ π)).map (normalizeOnTerminal Δ) =
      (initFromPMF (initFromStatePMF μ₀ π')).map (normalizeOnTerminal Δ) := by
  ext s hs
  rw [Measure.map_apply (measurable_normalizeOnTerminal Δ) hs,
    Measure.map_apply (measurable_normalizeOnTerminal Δ) hs,
    initFromPMF_apply _ (hs.preimage (measurable_normalizeOnTerminal Δ)),
    initFromPMF_apply _ (hs.preimage (measurable_normalizeOnTerminal Δ)),
    Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ Δ
  · have hind : ∀ a : A x,
        (normalizeOnTerminal Δ ⁻¹' s).indicator (1 : EpisodeStep X A → ℝ≥0∞) (⟨x, a⟩, (0 : ℝ)) =
          s.indicator (1 : EpisodeStep X A → ℝ≥0∞)
            (⟨x, Classical.arbitrary (A x)⟩, (0 : ℝ)) := fun a ↦ by
      have hp : ((⟨x, a⟩, (0 : ℝ)) : EpisodeStep X A).1.1 ∈ Δ := hx
      by_cases hmem : (⟨x, Classical.arbitrary (A x)⟩, (0 : ℝ)) ∈ s
      · have hmem' : (⟨x, a⟩, (0 : ℝ)) ∈ normalizeOnTerminal Δ ⁻¹' s := by
          simpa [Set.mem_preimage, normalizeOnTerminal_of_mem hp] using hmem
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', Pi.one_apply, Pi.one_apply]
      · have hmem' : (⟨x, a⟩, (0 : ℝ)) ∉ normalizeOnTerminal Δ ⁻¹' s := by
          simpa [Set.mem_preimage, normalizeOnTerminal_of_mem hp] using hmem
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    simp_rw [initFromStatePMF_apply, hind, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [pmf_sum_eq_one, pmf_sum_eq_one]
  · exact Finset.sum_congr rfl fun a _ ↦ by rw [initFromStatePMF_apply, initFromStatePMF_apply,
      hπ x hx a]

/-- One-episode stopped-path law invariance for initial state distribution `μ₀`: if two SM
policies agree outside `Δ`, then their stopped trajectories have the exact same law. -/
theorem FiniteMDP.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal
    (M : FiniteMDP X A) (Δ : Set X) (μ₀ : PMF X) {π π' : SMPolicy X A}
    (hπ : ∀ x ∉ Δ, ∀ a : A x, π x a = π' x a) :
    (M.episodeLawFromInit (initFromStatePMF μ₀ π) π).map (stoppedPath Δ) =
      (M.episodeLawFromInit (initFromStatePMF μ₀ π') π').map (stoppedPath Δ) := by
  rw [M.map_stoppedPath_episodeLawFromInit Δ (initFromStatePMF μ₀ π) π,
    M.map_stoppedPath_episodeLawFromInit Δ (initFromStatePMF μ₀ π') π',
    map_normalizeOnTerminal_initFromPMF_initFromStatePMF_eq_of_eq_on_compl_terminal μ₀ hπ]
  congr 1
  exact M.stoppedStepKernel_eq_of_eq_on_compl_terminal hπ

/-- One-episode stopped-path law invariance from a fixed initial state `x`: if two SM policies
agree outside `Δ`, then `M.episodeLaw x (smToPolicy π)` and `M.episodeLaw x (smToPolicy π')`
induce the same stopped-path law. -/
theorem FiniteMDP.map_stoppedPath_episodeLaw_eq_of_eq_on_compl_terminal
    (M : FiniteMDP X A) (Δ : Set X) (x : X) {π π' : SMPolicy X A}
    (hπ : ∀ y ∉ Δ, ∀ a : A y, π y a = π' y a) :
    (M.episodeLaw x (smToPolicy π)).map (stoppedPath Δ) =
      (M.episodeLaw x (smToPolicy π')).map (stoppedPath Δ) := by
  rw [M.episodeLaw_smToPolicy, M.episodeLaw_smToPolicy,
    ← initFromStatePMF_pure x π, ← initFromStatePMF_pure x π']
  exact M.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal Δ (PMF.pure x) hπ

end RemarkSevenPartOne

/-! ### State marginals, geometric decay, and almost-sure finite absorption -/

section RemarkSevenPartTwo

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  [DecidableEq X]
  (M : FiniteMDP X A)

/-- Under a stationary Markov policy `π`, the time-`n` state-action marginal of
`M.episodeLaw x (smToPolicy π)` equals `(P_π^n)(x, z.1) * π(z.1, z.2)`. -/
theorem FiniteMDP.episodeLaw_stateAction_eq_policyTransMatrix_pow (x : X) (π : SMPolicy X A) :
    ∀ (n : ℕ) (z : StateAction X A),
      M.episodeLaw x (smToPolicy π) {w : EpisodePath X A | (w n).1 = z} =
        ENNReal.ofReal ((M.policyTransMatrix π ^ n) x z.1) * π z.1 z.2 := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  intro n
  induction n with
  | zero =>
    intro z
    have hmeas : MeasurableSet {p : EpisodeStep X A | p.1 = z} :=
      measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z})
    have hpre : {w : EpisodePath X A | (w 0).1 = z} =
        (fun w : EpisodePath X A ↦ w 0) ⁻¹' {p : EpisodeStep X A | p.1 = z} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hmeas, M.episodeLaw_smToPolicy,
      M.episodeLawFromInit_def, markovChainLaw_map_eval_zero, initFromPMF_apply _ hmeas]
    classical
    have hsum : ∑ z' : StateAction X A,
        initStateActionPMF x π z' * ({p : EpisodeStep X A | p.1 = z}).indicator 1 (z', (0 : ℝ)) =
          initStateActionPMF x π z := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hne
        simp [Set.indicator_of_notMem, hne]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    rw [hsum, pow_zero, Matrix.one_apply]
    by_cases hxz : x = z.1
    · rcases z with ⟨y, a⟩
      dsimp only at hxz ⊢
      subst hxz
      simp [initStateActionPMF_apply_self]
    · rcases z with ⟨y, a⟩
      dsimp only at hxz ⊢
      simp [hxz, initStateActionPMF_apply_of_ne (Ne.symm hxz)]
  | succ n ih =>
    intro z'
    have hmeas : MeasurableSet {p : EpisodeStep X A | p.1 = z'} :=
      measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z'})
    have hpre : {w : EpisodePath X A | (w (n + 1)).1 = z'} =
        (fun w : EpisodePath X A ↦ w (n + 1)) ⁻¹' {p : EpisodeStep X A | p.1 = z'} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (n + 1)) hmeas, M.episodeLaw_smToPolicy,
      M.episodeLawFromInit_def, markovChainLaw_map_eval_succ,
      Measure.bind_apply hmeas (Kernel.aemeasurable _)]
    have hkern : ∀ p : EpisodeStep X A,
        M.smStepKernel π p {q : EpisodeStep X A | q.1 = z'} = M.P p.1 z'.1 * π z'.1 z'.2 := by
      intro p
      rw [FiniteMDP.smStepKernel_apply, M.stepDistFrom_apply p.1 π hmeas]
      rw [Finset.sum_eq_single z']
      · have h1 : M.S p.1 z'.1 Set.univ = 1 :=
          @measure_univ _ _ (M.S p.1 z'.1) (M.isProb_S p.1 z'.1)
        have hpre1 : (fun r : ℝ ↦ (z', r)) ⁻¹' {q : EpisodeStep X A | q.1 = z'} = Set.univ := by
          ext r; simp
        rw [hpre1, h1, mul_one]
      · intro z'' _ hne
        have hpre0 : (fun r : ℝ ↦ (z'', r)) ⁻¹' {q : EpisodeStep X A | q.1 = z'} = ∅ := by
          ext r; simp [hne]
        rw [hpre0, measure_empty, mul_zero]
      · intro hz'; exact (hz' (Finset.mem_univ z')).elim
    simp_rw [hkern]
    rw [lintegral_comp_fst_eq_sum _ (fun z ↦ M.P z z'.1 * π z'.1 z'.2)]
    have hmeas_z : ∀ z : StateAction X A,
        ((markovChainLaw (initFromPMF (initStateActionPMF x π)) (M.smStepKernel π)).map
            (fun w ↦ w n)) {p : EpisodeStep X A | p.1 = z} =
          ENNReal.ofReal ((M.policyTransMatrix π ^ n) x z.1) * π z.1 z.2 := fun z ↦ by
      have hm : MeasurableSet {p : EpisodeStep X A | p.1 = z} :=
        measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z})
      rw [Measure.map_apply (measurable_pi_apply n) hm, ← M.episodeLawFromInit_def,
        ← M.episodeLaw_smToPolicy]
      exact ih z
    simp_rw [hmeas_z]
    rw [Fintype.sum_sigma]
    have hinner : ∀ u : X,
        ∑ a : A u, M.P ⟨u, a⟩ z'.1 * π z'.1 z'.2 *
            (ENNReal.ofReal ((M.policyTransMatrix π ^ n) x u) * π u a) =
          ENNReal.ofReal ((M.policyTransMatrix π ^ n) x u * M.policyTransMatrix π u z'.1) *
            π z'.1 z'.2 := fun u ↦ by
      have hrearr : ∀ a : A u,
          M.P ⟨u, a⟩ z'.1 * π z'.1 z'.2 *
              (ENNReal.ofReal ((M.policyTransMatrix π ^ n) x u) * π u a) =
            ENNReal.ofReal ((M.policyTransMatrix π ^ n) x u) *
              (M.P ⟨u, a⟩ z'.1 * π u a) * π z'.1 z'.2 := fun a ↦ by ring
      simp_rw [hrearr, ← Finset.sum_mul, ← Finset.mul_sum]
      have htrans_ofReal :
          ∑ a : A u, M.P ⟨u, a⟩ z'.1 * π u a = ENNReal.ofReal (M.policyTransMatrix π u z'.1) := by
        rw [FiniteMDP.policyTransMatrix_apply, FiniteMDP.policyTrans_def,
          ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      rw [htrans_ofReal, ← ENNReal.ofReal_mul (M.policyTransMatrix_pow_nonneg π n x u)]
    simp_rw [hinner, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
        mul_nonneg (M.policyTransMatrix_pow_nonneg π n x u) (M.policyTransMatrix_nonneg π u z'.1))]
    rw [pow_succ, Matrix.mul_apply]

/-- Under a stationary Markov policy `π`, the time-`n` state probability
`M.episodeLaw x (smToPolicy π) {w | (w n).1.1 = y}` equals `ENNReal.ofReal ((P_π^n)(x, y))`. -/
theorem FiniteMDP.episodeLaw_state_eq_ofReal_policyTransMatrix_pow (x : X) (π : SMPolicy X A)
    (n : ℕ) (y : X) :
    M.episodeLaw x (smToPolicy π) {w : EpisodePath X A | (w n).1.1 = y} =
      ENNReal.ofReal ((M.policyTransMatrix π ^ n) x y) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hunion : {w : EpisodePath X A | (w n).1.1 = y} =
      ⋃ a ∈ (Finset.univ : Finset (A y)), {w : EpisodePath X A | (w n).1 = ⟨y, a⟩} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro h
      rcases hw : (w n).1 with ⟨x', a'⟩
      rw [hw] at h
      dsimp only at h
      subst h
      exact ⟨a', rfl⟩
    · rintro ⟨a, ha⟩
      exact congrArg Sigma.fst ha
  rw [hunion, measure_biUnion_finset]
  · simp_rw [M.episodeLaw_stateAction_eq_policyTransMatrix_pow x π n]
    rw [← Finset.mul_sum, pmf_sum_eq_one, mul_one]
  · intro a₁ _ a₂ _ hne
    refine Set.disjoint_left.mpr fun w h1 h2 ↦ hne ?_
    have heq : (⟨y, a₁⟩ : StateAction X A) = ⟨y, a₂⟩ := h1.symm.trans h2
    exact eq_of_heq (Sigma.mk.inj heq).2
  · intro a _
    have hm : Measurable (fun w : EpisodePath X A ↦ (w n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    exact hm (@MeasurableSet.of_discrete (StateAction X A) _ _ {⟨y, a⟩})

/-- Under a stationary Markov policy `π`, the real-valued time-`n` state probability equals the
`(x, y)` entry of `M.policyTransMatrix π ^ n`. -/
theorem FiniteMDP.episodeLaw_state_eq_policyTransMatrix_pow (x : X) (π : SMPolicy X A)
    (n : ℕ) (y : X) :
    (M.episodeLaw x (smToPolicy π)).real {w : EpisodePath X A | (w n).1.1 = y} =
      (M.policyTransMatrix π ^ n) x y := by
  rw [Measure.real, M.episodeLaw_state_eq_ofReal_policyTransMatrix_pow,
    ENNReal.toReal_ofReal (M.policyTransMatrix_pow_nonneg π n x y)]

omit [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] in
/-- Geometric decay of non-absorption probabilities: under `HasAbsorbingTerminal Δ` and a positive
SM policy `π`, there exist `N : ℕ` and `q ∈ [0, 1)` such that after `m * N` steps the total mass
remaining outside `Δ` is at most `q ^ m` from every starting state `x`. -/
theorem FiniteMDP.exists_geometric_decay_not_mem_terminal {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) :
    ∃ N : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (m : ℕ) (x : X),
        ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ (m * N)) x y) y ≤ q ^ m := by
  have hreach : ∀ x : X, ∃ n : ℕ,
      0 < ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y := fun x ↦ by
    obtain ⟨y, hy, n, hpos⟩ := hΔ.reachable x
    have hpos' : 0 < (M.policyTransMatrix π ^ n) x y :=
      (M.policyTransMatrix_pow_pos_iff_maxTransMatrix_pow_pos hπ n x y).mpr hpos
    refine ⟨n, lt_of_lt_of_le ?_ (Finset.single_le_sum (fun z _ ↦
      Set.indicator_nonneg (fun _ _ ↦ M.policyTransMatrix_pow_nonneg π n x z) z)
      (Finset.mem_univ y))⟩
    rwa [Set.indicator_of_mem hy]
  choose nx hnx using hreach
  let N : ℕ := Finset.univ.sup nx
  have hN_pos : ∀ x : X,
      0 < ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) x y) y := fun x ↦
    lt_of_lt_of_le (hnx x)
      (hΔ.sum_policyTransMatrix_pow_mem_mono π x (Finset.le_sup (Finset.mem_univ x)))
  let p : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun x : X ↦ ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) x y) y)
  have hp_pos : 0 < p := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hN_pos x
  have hcompl_eq : ∀ (n : ℕ) (x : X),
      ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y =
        1 - ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y := fun n x ↦ by
    have hadd :
        ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y +
          ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y : X,
          Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y +
            Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y =
              (M.policyTransMatrix π ^ n) x y := fun y ↦ by
        by_cases hy : y ∈ Δ
        · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
        · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
      simp_rw [hpt]
      exact M.sum_policyTransMatrix_pow_row_eq_one π n x
    linarith
  have hstep_le : ∀ x : X,
      ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) x y) y ≤ 1 - p := fun x ↦ by
    rw [hcompl_eq N x]
    have hpx : p ≤ ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) x y) y :=
      Finset.inf'_le _ (Finset.mem_univ x)
    linarith
  have hq_nonneg : 0 ≤ 1 - p := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have h0 : 0 ≤ ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) x₀ y) y :=
      Finset.sum_nonneg fun y _ ↦
        Set.indicator_nonneg (fun _ _ ↦ M.policyTransMatrix_pow_nonneg π N x₀ y) y
    exact h0.trans (hstep_le x₀)
  refine ⟨N, 1 - p, hq_nonneg, by linarith, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro x
    rw [Nat.zero_mul, hcompl_eq 0 x, pow_zero (1 - p)]
    have h0 : 0 ≤ ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ 0) x y) y :=
      Finset.sum_nonneg fun y _ ↦
        Set.indicator_nonneg (fun _ _ ↦ M.policyTransMatrix_pow_nonneg π 0 x y) y
    linarith
  | succ m ih =>
    intro x
    have hexp : (m + 1) * N = m * N + N := by ring
    rw [hexp, pow_add]
    have hdecomp :
        ∑ y : X, Δᶜ.indicator
            (fun y ↦ (M.policyTransMatrix π ^ (m * N) * M.policyTransMatrix π ^ N) x y) y =
          ∑ z : X, Δᶜ.indicator (fun z ↦ (M.policyTransMatrix π ^ (m * N)) x z) z *
            ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) z y) y := by
      have h1 : ∀ y : X,
          Δᶜ.indicator
              (fun y ↦ (M.policyTransMatrix π ^ (m * N) * M.policyTransMatrix π ^ N) x y) y =
            ∑ z : X, (M.policyTransMatrix π ^ (m * N)) x z *
              Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) z y) y := fun y ↦ by
        by_cases hy : y ∈ Δ
        · simp [Set.indicator_of_notMem, hy]
        · have hyc : y ∈ Δᶜ := hy
          simp only [Set.indicator_of_mem hyc, Matrix.mul_apply]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.mul_sum]
      by_cases hz : z ∈ Δ
      · rw [Set.indicator_of_notMem (by simpa using hz), zero_mul]
        have hzero : ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) z y) y = 0 := by
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y ∈ Δ
          · simp [Set.indicator_of_notMem, hy]
          · rw [Set.indicator_of_mem (show y ∈ Δᶜ from hy),
              hΔ.policyTransMatrix_pow_eq_zero_of_not_mem π N hz hy]
        rw [hzero, mul_zero]
      · rw [Set.indicator_of_mem (show z ∈ Δᶜ from hz)]
    rw [hdecomp]
    calc ∑ z : X, Δᶜ.indicator (fun z ↦ (M.policyTransMatrix π ^ (m * N)) x z) z *
            ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ N) z y) y
        ≤ ∑ z : X, Δᶜ.indicator (fun z ↦ (M.policyTransMatrix π ^ (m * N)) x z) z * (1 - p) := by
          refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hstep_le z) ?_
          exact Set.indicator_nonneg (fun _ _ ↦ M.policyTransMatrix_pow_nonneg π (m * N) x z) z
      _ = (∑ z : X, Δᶜ.indicator (fun z ↦ (M.policyTransMatrix π ^ (m * N)) x z) z) * (1 - p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right (ih x) hq_nonneg
      _ = (1 - p) ^ (m + 1) := (pow_succ (1 - p) m).symm

/-- Under `HasAbsorbingTerminal Δ` and a positive SM policy `π`, the non-absorption event
`{terminalHitTime Δ = ⊤}` has probability `0` from every starting state `x`. -/
theorem FiniteMDP.episodeLaw_terminalHitTime_eq_top_eq_zero {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) (x : X) :
    M.episodeLaw x (smToPolicy π) {w : EpisodePath X A | terminalHitTime Δ w = ⊤} = 0 := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsProbabilityMeasure (M.episodeLaw x (smToPolicy π)) :=
    M.isProbabilityMeasure_episodeLaw x (smToPolicy π)
  obtain ⟨N, q, hq0, hq1, hdecay⟩ := M.exists_geometric_decay_not_mem_terminal hΔ hπ
  have hreal_le : ∀ m : ℕ,
      (M.episodeLaw x (smToPolicy π)).real {w : EpisodePath X A | terminalHitTime Δ w = ⊤} ≤
        q ^ m := fun m ↦ by
    have hsub : {w : EpisodePath X A | terminalHitTime Δ w = ⊤} ⊆
        {w : EpisodePath X A | (w (m * N)).1.1 ∉ Δ} := fun w hw ↦
      (terminalHitTime_eq_top_iff Δ w).mp hw (m * N)
    have hmeas_c : MeasurableSet {w : EpisodePath X A | (w (m * N)).1.1 ∉ Δ} :=
      (measurable_fst.comp (measurable_pi_apply (m * N)))
        (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∉ Δ})
    have hmono : (M.episodeLaw x (smToPolicy π)).real
          {w : EpisodePath X A | terminalHitTime Δ w = ⊤} ≤
        (M.episodeLaw x (smToPolicy π)).real {w : EpisodePath X A | (w (m * N)).1.1 ∉ Δ} :=
      measureReal_mono hsub
    classical
    have hunion : {w : EpisodePath X A | (w (m * N)).1.1 ∉ Δ} =
        ⋃ y ∈ Finset.univ.filter (· ∉ Δ), {w : EpisodePath X A | (w (m * N)).1.1 = y} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨(w (m * N)).1.1, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ heq ▸ hy⟩
    have hdisj : (↑(Finset.univ.filter (· ∉ Δ)) : Set X).PairwiseDisjoint
        (fun y ↦ {w : EpisodePath X A | (w (m * N)).1.1 = y}) := fun y₁ _ y₂ _ hne ↦
      Set.disjoint_left.mpr fun w h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_y : ∀ y : X, MeasurableSet {w : EpisodePath X A | (w (m * N)).1.1 = y} := fun y ↦
      (measurable_fst.comp (measurable_pi_apply (m * N)))
        (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 = y})
    have hsum_real : (M.episodeLaw x (smToPolicy π)).real
          {w : EpisodePath X A | (w (m * N)).1.1 ∉ Δ} =
        ∑ y : X, Δᶜ.indicator (fun y ↦ (M.policyTransMatrix π ^ (m * N)) x y) y := by
      rw [Measure.real, hunion, measure_biUnion_finset hdisj (fun y _ ↦ hmeas_y y),
        ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _)]
      have hterm : ∀ y : X,
          (M.episodeLaw x (smToPolicy π) {w : EpisodePath X A | (w (m * N)).1.1 = y}).toReal =
            (M.policyTransMatrix π ^ (m * N)) x y := fun y ↦
        M.episodeLaw_state_eq_policyTransMatrix_pow x π (m * N) y
      simp_rw [hterm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ Δ
      · simp [Set.indicator_of_notMem, hy]
      · simp [hy]
    exact hmono.trans (hsum_real.le.trans (hdecay m x))
  have hle_zero :
      (M.episodeLaw x (smToPolicy π)).real {w : EpisodePath X A | terminalHitTime Δ w = ⊤} ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      (Filter.Eventually.of_forall hreal_le)
  have hreal_zero :
      (M.episodeLaw x (smToPolicy π)).real {w : EpisodePath X A | terminalHitTime Δ w = ⊤} = 0 :=
    le_antisymm hle_zero measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right (measure_ne_top _ _)

/-- Under `HasAbsorbingTerminal Δ` and a positive SM policy `π`, the absorbing terminal set `Δ` is
reached in finite time with probability `1` from every starting state `x`. -/
theorem FiniteMDP.episodeLaw_terminalHitTime_lt_top_eq_one {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) (x : X) :
    M.episodeLaw x (smToPolicy π) {w : EpisodePath X A | terminalHitTime Δ w < ⊤} = 1 := by
  have _ : IsProbabilityMeasure (M.episodeLaw x (smToPolicy π)) :=
    M.isProbabilityMeasure_episodeLaw x (smToPolicy π)
  have hcompl : {w : EpisodePath X A | terminalHitTime Δ w < ⊤} =
      ({w : EpisodePath X A | terminalHitTime Δ w = ⊤})ᶜ := by
    ext w
    simp [lt_top_iff_ne_top]
  rw [hcompl, measure_compl (measurableSet_terminalHitTime_eq_top Δ) (measure_ne_top _ _),
    measure_univ, M.episodeLaw_terminalHitTime_eq_top_eq_zero hΔ hπ x, tsub_zero]

/-- Almost-sure finite absorption under `M.episodeLaw x (smToPolicy π)` for any positive SM policy
`π`. -/
theorem FiniteMDP.ae_terminalHitTime_lt_top {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) (x : X) :
    ∀ᵐ w ∂(M.episodeLaw x (smToPolicy π)), terminalHitTime Δ w < ⊤ := by
  rw [ae_iff]
  have heq : {w : EpisodePath X A | ¬terminalHitTime Δ w < ⊤} =
      {w : EpisodePath X A | terminalHitTime Δ w = ⊤} := by
    ext w
    simp [lt_top_iff_ne_top]
  rw [heq]
  exact M.episodeLaw_terminalHitTime_eq_top_eq_zero hΔ hπ x

/-- Almost-sure finite absorption under `M.episodeLawFromInit ν π` for any initial state-action PMF
`ν` and any positive SM policy `π`. -/
theorem FiniteMDP.ae_terminalHitTime_lt_top_episodeLawFromInit {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (ν : PMF (StateAction X A)) {π : SMPolicy X A}
    (hπ : IsPositiveSMPolicy π) :
    ∀ᵐ w ∂(M.episodeLawFromInit ν π), terminalHitTime Δ w < ⊤ := by
  let B : Set (EpisodePath X A) := {w : EpisodePath X A | terminalHitTime Δ w = ⊤}
  have hpure : ∀ z : StateAction X A, M.episodeLawFromInit (PMF.pure z) π B = 0 := fun z ↦ by
    have h0 := M.episodeLaw_terminalHitTime_eq_top_eq_zero hΔ hπ z.1
    rw [M.episodeLaw_smToPolicy, M.episodeLawFromInit_eq_sum (initStateActionPMF z.1 π) π,
      measure_finset_sum_apply] at h0
    have hterm := (Finset.sum_eq_zero_iff.mp h0) z (Finset.mem_univ z)
    rw [smul_apply, smul_eq_mul, initStateActionPMF_apply_self] at hterm
    exact (mul_eq_zero.mp hterm).resolve_left ((isPositiveSMPolicy_iff π).mp hπ z.1 z.2)
  rw [ae_iff]
  have heq : {w : EpisodePath X A | ¬terminalHitTime Δ w < ⊤} = B := by
    ext w
    simp [B, lt_top_iff_ne_top]
  rw [heq, M.episodeLawFromInit_eq_sum ν π, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [smul_apply, smul_eq_mul, hpure z, mul_zero]

end RemarkSevenPartTwo

/-! ### Truncated first-visit times and returns -/

section TruncatedFirstVisit

/-- Truncated first-visit time
$\tilde\tau_z(w) = \inf\{t \in \llbracket 0, T_\Delta(w) \rrbracket : (X_t, A_t) = z\}$, with
convention $\inf \emptyset = \infty$. -/
def truncFirstVisitTime {X : Type*} {A : X → Type*} (Δ : Set X) (z : StateAction X A)
    (w : EpisodePath X A) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (n : ℕ∞) ≤ terminalHitTime Δ w ∧ (w n).1 = z}

/-- Definitional unfolding of `truncFirstVisitTime`. -/
lemma truncFirstVisitTime_def {X : Type*} {A : X → Type*} (Δ : Set X) (z : StateAction X A)
    (w : EpisodePath X A) :
    truncFirstVisitTime Δ z w =
      sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (n : ℕ∞) ≤ terminalHitTime Δ w ∧ (w n).1 = z} := by
  rfl

/-- Image-set form of `truncFirstVisitTime`. -/
lemma truncFirstVisitTime_eq_sInf_image {X : Type*} {A : X → Type*} (Δ : Set X)
    (z : StateAction X A) (w : EpisodePath X A) :
    truncFirstVisitTime Δ z w =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {t : ℕ | (t : ℕ∞) ≤ terminalHitTime Δ w ∧ (w t).1 = z}) := by
  rw [truncFirstVisitTime_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨n, h1, h2, h3⟩ ↦ ⟨n, ⟨h2, h3⟩, h1⟩, fun ⟨n, ⟨h2, h3⟩, h1⟩ ↦ ⟨n, h1, h2, h3⟩⟩

/-- `truncFirstVisitTime Δ z w = ⊤` iff `z` is never visited at or before `terminalHitTime Δ w`. -/
lemma truncFirstVisitTime_eq_top_iff {X : Type*} {A : X → Type*} (Δ : Set X)
    (z : StateAction X A) (w : EpisodePath X A) :
    truncFirstVisitTime Δ z w = ⊤ ↔ ∀ n : ℕ, (n : ℕ∞) ≤ terminalHitTime Δ w → (w n).1 ≠ z := by
  rw [truncFirstVisitTime_def, sInf_eq_top]
  constructor
  · intro h n hle hz
    exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, rfl, hle, hz⟩)
  · rintro h _ ⟨n, rfl, hle, hz⟩
    exact absurd hz (h n hle)

/-- `truncFirstVisitTime Δ z w ≠ ⊤` iff `z` is visited at some step `n ≤ terminalHitTime Δ w`. -/
lemma truncFirstVisitTime_ne_top_iff {X : Type*} {A : X → Type*} (Δ : Set X)
    (z : StateAction X A) (w : EpisodePath X A) :
    truncFirstVisitTime Δ z w ≠ ⊤ ↔ ∃ n : ℕ, (n : ℕ∞) ≤ terminalHitTime Δ w ∧ (w n).1 = z := by
  rw [ne_eq, truncFirstVisitTime_eq_top_iff]
  push Not
  rfl

/-- `truncFirstVisitTime Δ z w ≤ n` iff `z` is visited at some step `k ≤ n` with
`k ≤ terminalHitTime Δ w`. -/
lemma truncFirstVisitTime_le_coe_iff {X : Type*} {A : X → Type*} (Δ : Set X)
    (z : StateAction X A) (w : EpisodePath X A) (n : ℕ) :
    truncFirstVisitTime Δ z w ≤ (n : ℕ∞) ↔
      ∃ k ≤ n, (k : ℕ∞) ≤ terminalHitTime Δ w ∧ (w k).1 = z := by
  constructor
  · intro hle
    have hne : truncFirstVisitTime Δ z w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    obtain ⟨m, hmle, hm⟩ := (truncFirstVisitTime_ne_top_iff Δ z w).mp hne
    have hmem := csInf_mem
      (s := {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (k : ℕ∞) ≤ terminalHitTime Δ w ∧ (w k).1 = z})
      ⟨m, m, rfl, hmle, hm⟩
    rcases hmem with ⟨k, hk_eq, hk_le, hk_z⟩
    refine ⟨k, ?_, hk_le, hk_z⟩
    rw [truncFirstVisitTime_def, ← hk_eq] at hle
    exact Nat.cast_le.mp hle
  · rintro ⟨k, hkn, hkle, hkz⟩
    rw [truncFirstVisitTime_def]
    have hmem : (k : ℕ∞) ∈
        {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧ (m : ℕ∞) ≤ terminalHitTime Δ w ∧ (w m).1 = z} :=
      ⟨k, rfl, hkle, hkz⟩
    exact (sInf_le hmem).trans (Nat.cast_le.mpr hkn)

/-- `truncFirstVisitTime Δ z w = n` iff `n` is the smallest time `≤ terminalHitTime Δ w` at which
`(w n).1 = z`. -/
lemma truncFirstVisitTime_eq_coe_iff {X : Type*} {A : X → Type*} (Δ : Set X)
    (z : StateAction X A) (w : EpisodePath X A) (n : ℕ) :
    truncFirstVisitTime Δ z w = (n : ℕ∞) ↔
      (n : ℕ∞) ≤ terminalHitTime Δ w ∧ (w n).1 = z ∧ ∀ k < n, (w k).1 ≠ z := by
  constructor
  · intro heq
    have hne : truncFirstVisitTime Δ z w ≠ ⊤ := by rw [heq]; exact ENat.natCast_ne_top n
    obtain ⟨m, hmle, hm⟩ := (truncFirstVisitTime_ne_top_iff Δ z w).mp hne
    have hmem := csInf_mem
      (s := {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (k : ℕ∞) ≤ terminalHitTime Δ w ∧ (w k).1 = z})
      ⟨m, m, rfl, hmle, hm⟩
    rcases hmem with ⟨k, hk_eq, hk_le, hk_z⟩
    rw [← truncFirstVisitTime_def, heq] at hk_eq
    have hkn : k = n := Nat.cast_injective hk_eq
    subst hkn
    refine ⟨hk_le, hk_z, fun j hjn hj ↦ ?_⟩
    have hj_le : (j : ℕ∞) ≤ terminalHitTime Δ w := (Nat.cast_le.mpr hjn.le).trans hk_le
    have hle : (k : ℕ∞) ≤ (j : ℕ∞) := by
      rw [← heq, truncFirstVisitTime_def]
      exact sInf_le ⟨j, rfl, hj_le, hj⟩
    exact hjn.not_ge (Nat.cast_le.mp hle)
  · rintro ⟨hnle, hnz, hlt⟩
    rw [truncFirstVisitTime_def]
    refine le_antisymm (sInf_le ⟨n, rfl, hnle, hnz⟩) (le_sInf ?_)
    rintro t ⟨k, rfl, _, hkz⟩
    refine Nat.cast_le.mpr ?_
    by_contra hkn
    exact hlt k (not_le.mp hkn) hkz

/-- `truncFirstVisitTime Δ z` is a stopping time with respect to `episodeFiltration X A`. -/
theorem isStoppingTime_truncFirstVisitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (Δ : Set X) (z : StateAction X A) :
    IsStoppingTime (episodeFiltration X A) (truncFirstVisitTime Δ z) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  intro n
  have hle_hit : ∀ (w : EpisodePath X A) (k : ℕ),
      (k : ℕ∞) ≤ terminalHitTime Δ w ↔ ∀ j < k, (w j).1.1 ∉ Δ := fun w k ↦ by
    constructor
    · intro hle j hjk hj
      have hle' : terminalHitTime Δ w ≤ (j : ℕ∞) :=
        (terminalHitTime_le_coe_iff Δ w j).mpr ⟨j, le_rfl, hj⟩
      exact hjk.not_ge (Nat.cast_le.mp (hle.trans hle'))
    · intro hnone
      rw [terminalHitTime_def]
      refine le_sInf ?_
      rintro t ⟨m, rfl, hm⟩
      refine Nat.cast_le.mpr ?_
      by_contra hmk
      exact hnone m (not_le.mp hmk) hm
  have hset : {w : EpisodePath X A | truncFirstVisitTime Δ z w ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1),
        ((⋂ j ∈ Finset.range k, {w : EpisodePath X A | (w j).1.1 ∉ Δ}) ∩
          {w : EpisodePath X A | (w k).1 = z}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff, exists_prop, truncFirstVisitTime_le_coe_iff, hle_hit]
  have hmeas_u : MeasurableSet[episodeFiltration X A n]
      (⋃ k ∈ Finset.range (n + 1),
        ((⋂ j ∈ Finset.range k, {w : EpisodePath X A | (w j).1.1 ∉ Δ}) ∩
          {w : EpisodePath X A | (w k).1 = z})) := by
    refine Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter (Finset.range k) fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
      have hmeas_j : Measurable[episodeFiltration X A n] (fun w : EpisodePath X A ↦ (w j).1) :=
        measurable_fst.comp
          ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ EpisodeStep X A) j).mono
            ((episodeFiltration X A).mono hjn) le_rfl)
      exact hmeas_j (@MeasurableSet.of_discrete (StateAction X A) _ _ {u | u.1 ∉ Δ})
    · have hmeas_k : Measurable[episodeFiltration X A n] (fun w : EpisodePath X A ↦ (w k).1) :=
        measurable_fst.comp
          ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ EpisodeStep X A) k).mono
            ((episodeFiltration X A).mono hkn) le_rfl)
      exact hmeas_k (@MeasurableSet.of_discrete (StateAction X A) _ _ {z})
  exact hset.symm ▸ hmeas_u

/-- Measurability of `truncFirstVisitTime Δ z`. -/
theorem measurable_truncFirstVisitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (Δ : Set X) (z : StateAction X A) :
    Measurable (truncFirstVisitTime (X := X) (A := A) Δ z) :=
  withTopNat_measurableSpace_eq_enat ▸ (isStoppingTime_truncFirstVisitTime Δ z).measurable'

/-- For any non-terminal state-action pair `z` (`z.1 ∉ Δ`), `truncFirstVisitTime Δ z` is invariant
under replacing `w` by `stoppedPath Δ w`. -/
lemma truncFirstVisitTime_stoppedPath {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {z : StateAction X A} (hz : z.1 ∉ Δ) (w : EpisodePath X A) :
    truncFirstVisitTime Δ z (stoppedPath Δ w) = truncFirstVisitTime Δ z w := by
  rw [truncFirstVisitTime_def, truncFirstVisitTime_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, terminalHitTime_stoppedPath]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun hle ↦ ?_
  rcases hle.lt_or_eq with hlt | heq
  · rw [stoppedPath_eq_of_lt_hitTime Δ w n hlt]
  · have hmem_w : (w n).1.1 ∈ Δ := mem_of_terminalHitTime_eq_coe heq.symm
    have hmem_s : (stoppedPath Δ w n).1.1 ∈ Δ := (stoppedPath_mem_iff Δ w n).mpr heq.ge
    have hne_w : (w n).1 ≠ z := fun h ↦ hz (h ▸ hmem_w)
    have hne_s : (stoppedPath Δ w n).1 ≠ z := fun h ↦ hz (h ▸ hmem_s)
    simp [hne_w, hne_s]

/-- On any path satisfying pathwise absorption in `Δ`, the truncated first-visit time of any
non-terminal pair `z` (`z.1 ∉ Δ`) coincides with the untruncated `firstVisitTime z w`. -/
lemma truncFirstVisitTime_eq_firstVisitTime_of_absorbing {X : Type*} {A : X → Type*}
    {Δ : Set X} {z : StateAction X A} (hz : z.1 ∉ Δ) {w : EpisodePath X A}
    (habs : ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0) :
    truncFirstVisitTime Δ z w = firstVisitTime z w := by
  rw [truncFirstVisitTime_def, firstVisitTime_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  have hlt : terminalHitTime Δ w < (n : ℕ∞) := not_le.mp hnot
  obtain ⟨k, hkn, hk⟩ := (terminalHitTime_le_coe_iff Δ w n).mp hlt.le
  have hmem : (w n).1.1 ∈ Δ := (habs k n hk hkn).1
  exact hz (h ▸ hmem)

/-- On any path satisfying pathwise absorption in `Δ`, `truncFirstVisitTime Δ z (stoppedPath Δ w)`
coincides with `firstVisitTime z w` for every `z` with `z.1 ∉ Δ`. -/
lemma truncFirstVisitTime_stoppedPath_eq_firstVisitTime_of_absorbing {X : Type*} {A : X → Type*}
    [∀ x, Nonempty (A x)] {Δ : Set X} {z : StateAction X A} (hz : z.1 ∉ Δ)
    {w : EpisodePath X A}
    (habs : ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0) :
    truncFirstVisitTime Δ z (stoppedPath Δ w) = firstVisitTime z w :=
  (truncFirstVisitTime_stoppedPath hz w).trans
    (truncFirstVisitTime_eq_firstVisitTime_of_absorbing hz habs)

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Truncated first-visit discounted return
$\tilde G_z(w) = \sum_{t=0}^{T_\Delta(w) - \tilde\tau_z(w) - 1} \gamma^t R_{\tilde\tau_z(w)+t+1}$,
with convention $\tilde G_z(w) = 0$ when $\tilde\tau_z(w) = \infty$ or $T_\Delta(w) = \infty$. -/
def FiniteMDP.truncFirstVisitReturn (Δ : Set X) (z : StateAction X A)
    (w : EpisodePath X A) : ℝ :=
  match truncFirstVisitTime Δ z w, terminalHitTime Δ w with
  | (τ : ℕ), (T : ℕ) => ∑ t ∈ Finset.range (T - τ), M.γ ^ t * (w (τ + t + 1)).2
  | _, _ => 0

/-- Definitional unfolding of `FiniteMDP.truncFirstVisitReturn`. -/
lemma FiniteMDP.truncFirstVisitReturn_def (Δ : Set X) (z : StateAction X A)
    (w : EpisodePath X A) :
    M.truncFirstVisitReturn Δ z w =
      match truncFirstVisitTime Δ z w, terminalHitTime Δ w with
      | (τ : ℕ), (T : ℕ) => ∑ t ∈ Finset.range (T - τ), M.γ ^ t * (w (τ + t + 1)).2
      | _, _ => 0 := by
  rfl

/-- `M.truncFirstVisitReturn Δ z w = 0` whenever `truncFirstVisitTime Δ z w = ⊤`. -/
@[simp] lemma FiniteMDP.truncFirstVisitReturn_of_eq_top {Δ : Set X} {z : StateAction X A}
    {w : EpisodePath X A} (h : truncFirstVisitTime Δ z w = ⊤) :
    M.truncFirstVisitReturn Δ z w = 0 := by
  rw [M.truncFirstVisitReturn_def, h]
  rfl

/-- `M.truncFirstVisitReturn Δ z w = 0` whenever `terminalHitTime Δ w = ⊤`. -/
@[simp] lemma FiniteMDP.truncFirstVisitReturn_of_hitTime_eq_top {Δ : Set X}
    {z : StateAction X A} {w : EpisodePath X A} (h : terminalHitTime Δ w = ⊤) :
    M.truncFirstVisitReturn Δ z w = 0 := by
  rw [M.truncFirstVisitReturn_def, h]
  cases truncFirstVisitTime Δ z w <;> rfl

/-- Evaluation of `M.truncFirstVisitReturn Δ z w` when both `truncFirstVisitTime Δ z w` and
`terminalHitTime Δ w` are finite. -/
lemma FiniteMDP.truncFirstVisitReturn_of_eq_coe {Δ : Set X} {z : StateAction X A}
    {w : EpisodePath X A} {τ T : ℕ}
    (hτ : truncFirstVisitTime Δ z w = (τ : ℕ∞)) (hT : terminalHitTime Δ w = (T : ℕ∞)) :
    M.truncFirstVisitReturn Δ z w =
      ∑ t ∈ Finset.range (T - τ), M.γ ^ t * (w (τ + t + 1)).2 := by
  rw [M.truncFirstVisitReturn_def, hτ, hT]

/-- Measurability of `M.truncFirstVisitReturn Δ z`. -/
theorem FiniteMDP.measurable_truncFirstVisitReturn [∀ x, MeasurableSpace (A x)]
    [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) (z : StateAction X A) :
    Measurable (M.truncFirstVisitReturn Δ z) := by
  have heq : M.truncFirstVisitReturn Δ z = fun w ↦
      ∑' p : ℕ × ℕ,
        ({w' : EpisodePath X A |
          truncFirstVisitTime Δ z w' = (p.1 : ℕ∞) ∧
            terminalHitTime Δ w' = (p.2 : ℕ∞)}).indicator
          (fun w' ↦ ∑ t ∈ Finset.range (p.2 - p.1), M.γ ^ t * (w' (p.1 + t + 1)).2) w := by
    funext w
    cases hτ : truncFirstVisitTime Δ z w with
    | top =>
      rw [M.truncFirstVisitReturn_of_eq_top hτ]
      have h0 : ∀ p : ℕ × ℕ,
          ({w' : EpisodePath X A |
            truncFirstVisitTime Δ z w' = (p.1 : ℕ∞) ∧
              terminalHitTime Δ w' = (p.2 : ℕ∞)}).indicator
            (fun w' ↦ ∑ t ∈ Finset.range (p.2 - p.1), M.γ ^ t * (w' (p.1 + t + 1)).2) w = 0 :=
        fun p ↦ by simp [hτ, (ENat.natCast_ne_top p.1).symm]
      simp [h0]
    | coe τ =>
      cases hT : terminalHitTime Δ w with
      | top =>
        rw [M.truncFirstVisitReturn_of_hitTime_eq_top hT]
        have h0 : ∀ p : ℕ × ℕ,
            ({w' : EpisodePath X A |
              truncFirstVisitTime Δ z w' = (p.1 : ℕ∞) ∧
                terminalHitTime Δ w' = (p.2 : ℕ∞)}).indicator
              (fun w' ↦ ∑ t ∈ Finset.range (p.2 - p.1), M.γ ^ t * (w' (p.1 + t + 1)).2) w = 0 :=
          fun p ↦ by simp [hT, (ENat.natCast_ne_top p.2).symm]
        simp [h0]
      | coe T =>
        rw [M.truncFirstVisitReturn_of_eq_coe hτ hT, tsum_eq_single (τ, T)]
        · simp [hτ, hT]
        · intro p hp
          refine Set.indicator_of_notMem ?_ _
          rintro ⟨h1, h2⟩
          rw [hτ] at h1
          rw [hT] at h2
          exact hp (Prod.ext (Nat.cast_injective h1).symm (Nat.cast_injective h2).symm)
  rw [heq]
  refine Measurable.tsum fun p ↦ ?_
  have hmeas_set : MeasurableSet
      {w' : EpisodePath X A |
        truncFirstVisitTime Δ z w' = (p.1 : ℕ∞) ∧ terminalHitTime Δ w' = (p.2 : ℕ∞)} :=
    ((measurable_truncFirstVisitTime Δ z) (measurableSet_singleton (p.1 : ℕ∞))).inter
      ((measurable_terminalHitTime Δ) (measurableSet_singleton (p.2 : ℕ∞)))
  have hmeas_sum : Measurable
      (fun w' : EpisodePath X A ↦
        ∑ t ∈ Finset.range (p.2 - p.1), M.γ ^ t * (w' (p.1 + t + 1)).2) :=
    Finset.measurable_sum _ fun t _ ↦
      measurable_const.mul (measurable_snd.comp (measurable_pi_apply (p.1 + t + 1)))
  exact hmeas_sum.indicator hmeas_set

/-- For any non-terminal state-action pair `z` (`z.1 ∉ Δ`), `M.truncFirstVisitReturn Δ z` is
invariant under replacing `w` by `stoppedPath Δ w`. -/
lemma FiniteMDP.truncFirstVisitReturn_stoppedPath {Δ : Set X} {z : StateAction X A}
    (hz : z.1 ∉ Δ) (w : EpisodePath X A) :
    M.truncFirstVisitReturn Δ z (stoppedPath Δ w) = M.truncFirstVisitReturn Δ z w := by
  rw [M.truncFirstVisitReturn_def, M.truncFirstVisitReturn_def,
    truncFirstVisitTime_stoppedPath hz w, terminalHitTime_stoppedPath Δ w]
  cases hτ : truncFirstVisitTime Δ z w with
  | top => rfl
  | coe τ =>
    cases hT : terminalHitTime Δ w with
    | top => rfl
    | coe T =>
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt_T : τ + t < T := by
        have ht' := Finset.mem_range.mp ht
        omega
      have hnot : (stoppedPath Δ w (τ + t)).1.1 ∉ Δ := fun hmem ↦ by
        have hle := (stoppedPath_mem_iff Δ w (τ + t)).mp hmem
        rw [hT] at hle
        exact hlt_T.not_ge (Nat.cast_le.mp hle)
      rw [stoppedPath_succ, stoppedStep_of_notMem hnot, normalizeOnTerminal_reward]

/-- On any absorbing path with finite terminal hitting time, the truncated first-visit return of
any non-terminal pair `z` (`z.1 ∉ Δ`) coincides with `M.firstVisitReturn z w`. -/
lemma FiniteMDP.truncFirstVisitReturn_eq_firstVisitReturn_of_absorbing {Δ : Set X}
    {z : StateAction X A} (hz : z.1 ∉ Δ) {w : EpisodePath X A}
    (habs : ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0)
    (hT_fin : terminalHitTime Δ w < ⊤) :
    M.truncFirstVisitReturn Δ z w = M.firstVisitReturn z w := by
  obtain ⟨T, hT_eq⟩ := WithTop.ne_top_iff_exists.mp hT_fin.ne
  have hT : terminalHitTime Δ w = (T : ℕ∞) := hT_eq.symm
  have hτ_eq : truncFirstVisitTime Δ z w = firstVisitTime z w :=
    truncFirstVisitTime_eq_firstVisitTime_of_absorbing hz habs
  cases hτ : firstVisitTime z w with
  | top =>
    rw [M.truncFirstVisitReturn_of_eq_top (hτ_eq.trans hτ),
      M.firstVisitReturn_eq_zero_of_eq_top hτ]
  | coe τ =>
    rw [M.truncFirstVisitReturn_of_eq_coe (hτ_eq.trans hτ) hT,
      M.firstVisitReturn_of_eq_coe_eq_tsum hτ]
    symm
    refine tsum_eq_sum fun t ht ↦ ?_
    have hge : T - τ ≤ t := Nat.le_of_not_lt (Finset.mem_range.not.mp ht)
    have hTle : T ≤ τ + t := by omega
    have hrew0 : (w (τ + t + 1)).2 = 0 :=
      (habs T (τ + t) (mem_of_terminalHitTime_eq_coe hT) hTle).2
    rw [hrew0, mul_zero]

/-- On any absorbing path with finite terminal hitting time,
`M.truncFirstVisitReturn Δ z (stoppedPath Δ w)` coincides with `M.firstVisitReturn z w` for every
`z` with `z.1 ∉ Δ`. -/
lemma FiniteMDP.truncFirstVisitReturn_stoppedPath_eq_firstVisitReturn_of_absorbing {Δ : Set X}
    {z : StateAction X A} (hz : z.1 ∉ Δ) {w : EpisodePath X A}
    (habs : ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0)
    (hT_fin : terminalHitTime Δ w < ⊤) :
    M.truncFirstVisitReturn Δ z (stoppedPath Δ w) = M.firstVisitReturn z w :=
  (M.truncFirstVisitReturn_stoppedPath hz w).trans
    (M.truncFirstVisitReturn_eq_firstVisitReturn_of_absorbing hz habs hT_fin)

/-- Almost-sure coincidence of truncated and untruncated first-visit times and returns (both on `w`
and on `stoppedPath Δ w`) for all non-terminal pairs `z` under `HasAbsorbingTerminal Δ` and any
positive SM policy `π`. -/
theorem FiniteMDP.ae_truncFirstVisit_eq_firstVisit_episodeLawFromInit
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] [DecidableEq X]
    {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ) (ν : PMF (StateAction X A))
    {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) :
    ∀ᵐ w ∂(M.episodeLawFromInit ν π),
      ∀ z : StateAction X A, z.1 ∉ Δ →
        truncFirstVisitTime Δ z w = firstVisitTime z w ∧
          truncFirstVisitTime Δ z (stoppedPath Δ w) = firstVisitTime z w ∧
          M.truncFirstVisitReturn Δ z w = M.firstVisitReturn z w ∧
          M.truncFirstVisitReturn Δ z (stoppedPath Δ w) = M.firstVisitReturn z w := by
  filter_upwards [M.ae_mem_terminal_of_ge_hitTime hΔ ν π,
    M.ae_terminalHitTime_lt_top_episodeLawFromInit hΔ ν hπ] with w habs hT z hz
  exact ⟨truncFirstVisitTime_eq_firstVisitTime_of_absorbing hz habs,
    truncFirstVisitTime_stoppedPath_eq_firstVisitTime_of_absorbing hz habs,
    M.truncFirstVisitReturn_eq_firstVisitReturn_of_absorbing hz habs hT,
    M.truncFirstVisitReturn_stoppedPath_eq_firstVisitReturn_of_absorbing hz habs hT⟩

end TruncatedFirstVisit

end Papers.arxiv_2501_08800
