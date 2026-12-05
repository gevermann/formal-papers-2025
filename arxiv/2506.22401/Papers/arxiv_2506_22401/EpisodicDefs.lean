module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Episodic MDP Model, Primal-Dual Motivation, and Value-Incentivized Actor-Critic

This module formalizes Section 2 and Section 3.1 of Tong Yang, Bo Dai, Lin Xiao, and Yuejie Chi,
*"Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
Sample-Efficient Online RL"* (`arXiv:2506.22401v1`), under standard Lean axioms:

- `EpisodicMDP`, `IsStagePolicy`, `stagePolicySpace`, `IsEpisodicPolicy`, `episodicPolicySpace`,
  `stageStateActionKernel`, `stageStateMeasure`, and `episodicVisitationMeasure`.
- `proxyVStage`, `proxyVStageInit`, `proxyVInit`, `nextStageVal`, `episodicBellmanOp`,
  `episodicVVal`, `episodicQVal`, `episodicVInit`, `episodicOptVVal`, `episodicOptQVal`,
  `episodicOptVInit`, `episodicGreedyOptPolicy`, and `episodicRegret`.
- `mexEmpiricalLoss`, `mexObjective`, `IsBellmanOptFeasible`, `IsBellmanConsistFeasible`,
  `dualReparameterization`, `mexPopLagrangian`, `mexPopReparamObj`, `vacPopLagrangian`, and
  `vacPopReparamObj`, together with the repaired Dai–Baird identity and sign counterexample.
- `episodicTDResidual`, `episodicSqBellmanErr`, `episodicExcessLossSample`, `episodicStageLoss`,
  `episodicEmpiricalLoss`, `episodicVACObjective`, and `EpisodicVACRun`.
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

/-! ### 1. Episodic Markov Decision Processes -/

/-- Finite-horizon inhomogeneous episodic Markov decision process `(S, A, P, r, H)`. -/
structure EpisodicMDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- Inhomogeneous Markov transition kernels `P_h : S × A → Δ(S)`. -/
  P : Fin H → Kernel (S × A) S
  /-- Every transition kernel `P_h` is a Markov kernel. -/
  isMarkov : ∀ h, IsMarkovKernel (P h)
  /-- Step reward functions `r_h : S × A → [0, 1]`. -/
  r : Fin H → S × A → ℝ
  /-- Each reward function `r_h` is measurable. -/
  measurable_r : ∀ h, Measurable (r h)
  /-- Rewards are nonnegative. -/
  r_nonneg : ∀ h sa, 0 ≤ r h sa
  /-- Rewards are bounded above by `1`. -/
  r_le_one : ∀ h sa, r h sa ≤ 1

instance instIsMarkovKernelEpisodicMDP {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : EpisodicMDP S A H) (h : Fin H) : IsMarkovKernel (M.P h) := M.isMarkov h

private theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Every step reward `r_h(s, a)` has absolute value bounded by `1`. -/
theorem EpisodicMDP.abs_r_le_one {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : EpisodicMDP S A H) (h : Fin H) (sa : S × A) : |M.r h sa| ≤ 1 :=
  abs_le.mpr ⟨by linarith [M.r_nonneg h sa], M.r_le_one h sa⟩

/-- Every step reward `r_h` is integrable under any finite measure on `S × A`. -/
theorem EpisodicMDP.integrable_r {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : EpisodicMDP S A H) (h : Fin H) (ν : Measure (S × A)) [IsFiniteMeasure ν] :
    Integrable (M.r h) ν :=
  integrable_of_abs_le (M.measurable_r h) 1 (M.abs_r_le_one h)

/-! ### 2. Stage and Episodic Policies -/

/-- Uniform single-stage policy assigning weight `1 / |A|` to every action. -/
noncomputable def uniformStagePolicy (S A : Type*) [Fintype A] : S → A → ℝ :=
  fun _ _ ↦ (Fintype.card A : ℝ)⁻¹
theorem uniformStagePolicy_def (S A : Type*) [Fintype A] :
    uniformStagePolicy S A = fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem uniformStagePolicy_apply {S A : Type*} [Fintype A] (s : S) (a : A) :
    uniformStagePolicy S A s a = (Fintype.card A : ℝ)⁻¹ := by rfl

/-- Single-stage Markov policy `π : S → A → ℝ` measurable in `s` with simplex weights over `A`. -/
def IsStagePolicy {S A : Type*} [MeasurableSpace S] [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ a, Measurable (fun s ↦ π s a)) ∧ ∀ s, (Finset.univ : Finset A).IsSimplexWeightOn (π s)

/-- Space `Π = Δ(A)^S` of all measurable single-stage Markov policies. -/
def stagePolicySpace (S A : Type*) [MeasurableSpace S] [Fintype A] : Set (S → A → ℝ) :=
  {π | IsStagePolicy π}

/-- An `H`-step episodic Markov policy profile `π = {π_h}_{h ∈ [H]}`. -/
def IsEpisodicPolicy {S A : Type*} [MeasurableSpace S] [Fintype A] {H : ℕ}
    (π : Fin H → S → A → ℝ) : Prop := ∀ h, IsStagePolicy (π h)

/-- Space `Π^H` of all `H`-step episodic Markov policy profiles. -/
def episodicPolicySpace (S A : Type*) [MeasurableSpace S] [Fintype A] (H : ℕ) :
    Set (Fin H → S → A → ℝ) := {π | IsEpisodicPolicy π}

section Policies
variable {S A : Type*} [MeasurableSpace S] [Fintype A] {H : ℕ}

theorem isStagePolicy_def (π : S → A → ℝ) : IsStagePolicy π =
    ((∀ a, Measurable (fun s ↦ π s a)) ∧
      ∀ s, (Finset.univ : Finset A).IsSimplexWeightOn (π s)) := by rfl
@[simp, grind =] theorem isStagePolicy_iff {π : S → A → ℝ} : IsStagePolicy π ↔
    (∀ a, Measurable (fun s ↦ π s a)) ∧
      ∀ s, (Finset.univ : Finset A).IsSimplexWeightOn (π s) := Iff.rfl
theorem stagePolicySpace_def : stagePolicySpace S A = {π | IsStagePolicy π} := by rfl
@[simp, grind =] theorem mem_stagePolicySpace_iff {π : S → A → ℝ} :
    π ∈ stagePolicySpace S A ↔ IsStagePolicy π := Iff.rfl
theorem isEpisodicPolicy_def (π : Fin H → S → A → ℝ) :
    IsEpisodicPolicy π = ∀ h, IsStagePolicy (π h) := by rfl
@[simp, grind =] theorem isEpisodicPolicy_iff {π : Fin H → S → A → ℝ} :
    IsEpisodicPolicy π ↔ ∀ h, IsStagePolicy (π h) := Iff.rfl
theorem IsEpisodicPolicy.stage {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) :
    IsStagePolicy (π h) := hπ h
theorem episodicPolicySpace_def : episodicPolicySpace S A H = {π | IsEpisodicPolicy π} := by rfl
@[simp, grind =] theorem mem_episodicPolicySpace_iff {π : Fin H → S → A → ℝ} :
    π ∈ episodicPolicySpace S A H ↔ IsEpisodicPolicy π := Iff.rfl

theorem isEpisodicPolicy_of_mem_pi {Pcal : Fin H → Set (S → A → ℝ)}
    (hPcal : ∀ h, Pcal h ⊆ stagePolicySpace S A) ⦃π : Fin H → S → A → ℝ⦄
    (hπ : π ∈ Set.pi Set.univ Pcal) : IsEpisodicPolicy π :=
  fun h ↦ mem_stagePolicySpace_iff.mp (hPcal h (hπ h (Set.mem_univ h)))

theorem IsStagePolicy.measurable {π : S → A → ℝ} (hπ : IsStagePolicy π) (a : A) :
    Measurable (fun s ↦ π s a) := hπ.1 a
theorem IsStagePolicy.isSimplexWeightOn {π : S → A → ℝ} (hπ : IsStagePolicy π) (s : S) :
    (Finset.univ : Finset A).IsSimplexWeightOn (π s) := hπ.2 s
theorem IsStagePolicy.nonneg {π : S → A → ℝ} (hπ : IsStagePolicy π) (s : S) (a : A) :
    0 ≤ π s a := (Finset.isSimplexWeightOn_iff.mp (hπ.2 s)).1 a (Finset.mem_univ a)
theorem IsStagePolicy.sum_eq_one {π : S → A → ℝ} (hπ : IsStagePolicy π) (s : S) :
    ∑ a : A, π s a = 1 := (Finset.isSimplexWeightOn_iff.mp (hπ.2 s)).2
theorem IsStagePolicy.le_one {π : S → A → ℝ} (hπ : IsStagePolicy π) (s : S) (a : A) :
    π s a ≤ 1 := (Finset.single_le_sum (fun a' _ ↦ hπ.nonneg s a')
  (Finset.mem_univ a)).trans_eq (hπ.sum_eq_one s)

/-- Weighted action expectation `s ↦ ∑ a, π(a | s) g(s, a)` is measurable for measurable `g`. -/
theorem IsStagePolicy.measurable_sum_mul [MeasurableSpace A] {π : S → A → ℝ}
    (hπ : IsStagePolicy π) {g : S × A → ℝ} (hg : Measurable g) :
    Measurable (fun s ↦ ∑ a : A, π s a * g (s, a)) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (hπ.measurable a).mul (hg.comp (measurable_id.prodMk measurable_const))

/-- Weighted action expectation `s ↦ ∑ a, π(a | s) g s a` is measurable when each slice is. -/
theorem IsStagePolicy.measurable_sum_mul' {π : S → A → ℝ} (hπ : IsStagePolicy π)
    {g : S → A → ℝ} (hg : ∀ a, Measurable (fun s ↦ g s a)) :
    Measurable (fun s ↦ ∑ a : A, π s a * g s a) :=
  Finset.measurable_sum Finset.univ fun a _ ↦ (hπ.measurable a).mul (hg a)

/-- Uniform bound on `|∑ a, π(a | s) g(s, a)|` from a pointwise bound on `|g(s, a)|`. -/
theorem IsStagePolicy.abs_sum_mul_le {π : S → A → ℝ} (hπ : IsStagePolicy π) {g : S × A → ℝ}
    {C : ℝ} {s : S} (hC : ∀ a, |g (s, a)| ≤ C) : |∑ a : A, π s a * g (s, a)| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : A, |π s a * g (s, a)|
      ≤ ∑ a : A, π s a * C := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg (hπ.nonneg s a)]
        exact mul_le_mul_of_nonneg_left (hC a) (hπ.nonneg s a)
    _ = C := by rw [← Finset.sum_mul, hπ.sum_eq_one s, one_mul]

theorem isStagePolicy_uniformStagePolicy [Nonempty A] : IsStagePolicy (uniformStagePolicy S A) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ Finset.isSimplexWeightOn_iff.mpr
    ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
      simp [uniformStagePolicy_apply, Fintype.card_ne_zero]⟩⟩

end Policies

/-! ### 3. Visitation Measures and Episode Rollout Kernels -/

section Visitation
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H : ℕ}

private theorem measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (t : Finset ι)
    (μ : ι → Measure X) (E : Set X) : (∑ i ∈ t, μ i) E = ∑ i ∈ t, μ i E := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [Finset.sum_insert h, ih]

/-- Single-stage state-action Markov kernel `s ↦ ∑_{a ∈ A} π(a | s) δ_{(s, a)}`. -/
noncomputable def stageStateActionKernel (π : S → A → ℝ) (hπ : IsStagePolicy π) :
    Kernel S (S × A) where
  toFun s := ∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a)
  measurable' := Measure.measurable_of_measurable_coe _ fun E hE ↦ by
    have h_eq : (fun s ↦ (∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a)) E) =
        fun s ↦ ∑ a : A, ENNReal.ofReal (π s a) *
          ((fun s' : S ↦ (s', a)) ⁻¹' E).indicator 1 s := by
      ext s; rw [measure_finset_sum_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]; rfl
    rw [h_eq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (hπ.measurable a).ennreal_ofReal.mul
        (measurable_const.indicator ((measurable_id.prodMk measurable_const) hE))

@[simp, grind =] theorem stageStateActionKernel_apply (π : S → A → ℝ) (hπ : IsStagePolicy π)
    (s : S) : stageStateActionKernel π hπ s =
      ∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a) := by rfl

instance instIsMarkovKernelStageStateActionKernel (π : S → A → ℝ) (hπ : IsStagePolicy π) :
    IsMarkovKernel (stageStateActionKernel π hπ) where
  isProbabilityMeasure s :=
    { measure_univ := by
        rw [stageStateActionKernel_apply, measure_finset_sum_apply]
        have h1 : ∀ a : A, (ENNReal.ofReal (π s a) • Measure.dirac (s, a)) Set.univ =
            ENNReal.ofReal (π s a) := fun a ↦ by
          rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
            Pi.one_apply, smul_eq_mul, mul_one]
        simp_rw [h1]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hπ.nonneg s a), hπ.sum_eq_one s,
          ENNReal.ofReal_one] }

private theorem dirac_sum_integrable_and_integral {X ι : Type*} [MeasurableSpace X]
    (t : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ t, w i ≠ ∞) (p : ι → X) {f : X → ℝ}
    (hf : StronglyMeasurable f) : Integrable f (∑ i ∈ t, w i • Measure.dirac (p i)) ∧
      ∫ x, f x ∂(∑ i ∈ t, w i • Measure.dirac (p i)) = ∑ i ∈ t, (w i).toReal * f (p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i₀ t hi₀ ih =>
    rcases ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) with ⟨hint_t, hint_eq⟩
    have hint_0 : Integrable f (w i₀ • Measure.dirac (p i₀)) :=
      (integrable_dirac' hf (by simp)).smul_measure (hw i₀ (Finset.mem_insert_self i₀ t))
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    exact ⟨hint_0.add_measure hint_t, by
      rw [integral_add_measure hint_0 hint_t, integral_smul_measure,
        integral_dirac' f (p i₀) hf, smul_eq_mul, hint_eq]⟩

/-- Every measurable real function on `S × A` is integrable under `stageStateActionKernel`. -/
theorem integrable_stageStateActionKernel (π : S → A → ℝ) (hπ : IsStagePolicy π) (s : S)
    {f : S × A → ℝ} (hf : Measurable f) : Integrable f (stageStateActionKernel π hπ s) := by
  rw [stageStateActionKernel_apply]
  exact (dirac_sum_integrable_and_integral Finset.univ (fun a ↦ ENNReal.ofReal (π s a))
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun a ↦ (s, a)) hf.stronglyMeasurable).1

/-- Integrating measurable `f` against `stageStateActionKernel` gives `∑_a π(a | s) f(s, a)`. -/
theorem integral_stageStateActionKernel (π : S → A → ℝ) (hπ : IsStagePolicy π) (s : S)
    {f : S × A → ℝ} (hf : Measurable f) :
    ∫ sa, f sa ∂(stageStateActionKernel π hπ s) = ∑ a : A, π s a * f (s, a) := by
  rw [stageStateActionKernel_apply,
    (dirac_sum_integrable_and_integral Finset.univ (fun a ↦ ENNReal.ofReal (π s a))
      (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun a ↦ (s, a)) hf.stronglyMeasurable).2]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_ofReal (hπ.nonneg s a)]

/-- Marginal state distribution `ρ_k` at stage `k ∈ {0, …, H}` under initial measure `ρ`. -/
noncomputable def stageStateMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) : Fin (H + 1) → Measure S :=
  Fin.induction ρ fun h μ_h ↦ (M.P h ∘ₖ stageStateActionKernel (π h) (hπ.stage h)) ∘ₘ μ_h
theorem stageStateMeasure_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) :
    stageStateMeasure M ρ π hπ = Fin.induction ρ fun h μ_h ↦
      (M.P h ∘ₖ stageStateActionKernel (π h) (hπ.stage h)) ∘ₘ μ_h := by rfl
@[simp, grind =] theorem stageStateMeasure_zero (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) : stageStateMeasure M ρ π hπ 0 = ρ := by
  change Fin.induction (motive := fun _ ↦ Measure S) ρ _ 0 = ρ; exact Fin.induction_zero _ _
@[simp, grind =] theorem stageStateMeasure_succ (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    stageStateMeasure M ρ π hπ h.succ =
      (M.P h ∘ₖ stageStateActionKernel (π h) (hπ.stage h)) ∘ₘ
        stageStateMeasure M ρ π hπ h.castSucc := by
  change Fin.induction (motive := fun _ ↦ Measure S) ρ _ h.succ = _
  exact Fin.induction_succ _ _ h

instance instIsFiniteMeasureStageStateMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π)
    (k : Fin (H + 1)) : IsFiniteMeasure (stageStateMeasure M ρ π hπ k) := by
  induction k using Fin.induction with
  | zero => rw [stageStateMeasure_zero]; infer_instance
  | succ h ih => rw [stageStateMeasure_succ]; infer_instance

instance instIsProbabilityMeasureStageStateMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π)
    (k : Fin (H + 1)) : IsProbabilityMeasure (stageStateMeasure M ρ π hπ k) := by
  induction k using Fin.induction with
  | zero => rw [stageStateMeasure_zero]; infer_instance
  | succ h ih => rw [stageStateMeasure_succ]; infer_instance

/-- Stage-`h` state-action visitation measure `d^\pi_{\rho, h}` on `S × A`. -/
noncomputable def episodicVisitationMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) : Measure (S × A) :=
  stageStateActionKernel (π h) (hπ.stage h) ∘ₘ stageStateMeasure M ρ π hπ h.castSucc
theorem episodicVisitationMeasure_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) : episodicVisitationMeasure M ρ π hπ =
      fun h ↦ stageStateActionKernel (π h) (hπ.stage h) ∘ₘ
        stageStateMeasure M ρ π hπ h.castSucc := by rfl
@[simp, grind =] theorem episodicVisitationMeasure_apply (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    episodicVisitationMeasure M ρ π hπ h =
      stageStateActionKernel (π h) (hπ.stage h) ∘ₘ stageStateMeasure M ρ π hπ h.castSucc := by rfl

theorem stageStateMeasure_succ_eq_comp_visitation (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    stageStateMeasure M ρ π hπ h.succ = M.P h ∘ₘ episodicVisitationMeasure M ρ π hπ h := by
  rw [stageStateMeasure_succ, episodicVisitationMeasure_apply, Measure.comp_assoc]

instance instIsFiniteMeasureEpisodicVisitationMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    IsFiniteMeasure (episodicVisitationMeasure M ρ π hπ h) := by
  rw [episodicVisitationMeasure_apply]; infer_instance

instance instIsProbabilityMeasureEpisodicVisitationMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    IsProbabilityMeasure (episodicVisitationMeasure M ρ π hπ h) := by
  rw [episodicVisitationMeasure_apply]; infer_instance

theorem integral_episodicVisitationMeasure (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H)
    {g : S × A → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ sa, |g sa| ≤ C) :
    ∫ sa, g sa ∂(episodicVisitationMeasure M ρ π hπ h) =
      ∫ s, (∑ a : A, π h s a * g (s, a)) ∂(stageStateMeasure M ρ π hπ h.castSucc) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hint := integrable_of_abs_le hg_meas C hC (μ := episodicVisitationMeasure M ρ π hπ h)
  rw [episodicVisitationMeasure_apply] at hint ⊢
  rw [Measure.integral_bind (stageStateActionKernel (π h) (hπ.stage h)).measurable.aemeasurable
    hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
    integral_stageStateActionKernel (π h) (hπ.stage h) s hg_meas)

theorem integral_episodicVisitationCompProd (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (π : Fin H → S → A → ℝ) (hπ : IsEpisodicPolicy π) (h : Fin H)
    {g : (S × A) × S → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂((episodicVisitationMeasure M ρ π hπ h) ⊗ₘ M.P h) =
      ∫ sa, (∫ s', g (sa, s') ∂(M.P h sa)) ∂(episodicVisitationMeasure M ρ π hπ h) := by
  obtain ⟨C, hC⟩ := hg_bdd
  exact Measure.integral_compProd (integrable_of_abs_le hg_meas C hC)

end Visitation

/-! ### 4. Bellman Backup Operator, Value Functions, Optimal Policy, and Regret -/

section ProxyAlgebraic
variable {S A : Type*} [Fintype A] {H : ℕ}

/-- Proxy stage value function `V^\pi_{f, h}(s) = ∑_{a ∈ A} π_h(a | s) f_h(s, a)`. -/
def proxyVStage (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (s : S) : ℝ :=
  ∑ a : A, π h s a * f h (s, a)
theorem proxyVStage_def (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) :
    proxyVStage f π = fun h s ↦ ∑ a : A, π h s a * f h (s, a) := by rfl
@[simp, grind =] theorem proxyVStage_apply (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) : proxyVStage f π h s = ∑ a : A, π h s a * f h (s, a) := by rfl

/-- Next-stage proxy value `V^\pi_{f, h+1}(s')` (`0` at the terminal stage `h + 1 = H`). -/
def nextStageVal (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (s' : S) : ℝ :=
  if hlt : h.1 + 1 < H then proxyVStage f π ⟨h.1 + 1, hlt⟩ s' else 0
theorem nextStageVal_def (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) :
    nextStageVal f π = fun h s' ↦
      if hlt : h.1 + 1 < H then proxyVStage f π ⟨h.1 + 1, hlt⟩ s' else 0 := by rfl
@[simp, grind =] theorem nextStageVal_apply (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ)
    (h : Fin H) (s' : S) : nextStageVal f π h s' =
      if hlt : h.1 + 1 < H then proxyVStage f π ⟨h.1 + 1, hlt⟩ s' else 0 := by rfl

end ProxyAlgebraic

section ProxyInit
variable {S A : Type*} [MeasurableSpace S] [Fintype A] {H : ℕ}

/-- Initial-distribution expectation `V^\pi_{f, h}(ρ) = ∫ s, V^\pi_{f, h}(s) ∂ρ` at stage `h`. -/
noncomputable def proxyVStageInit (ρ : Measure S) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) (h : Fin H) : ℝ := ∫ s, proxyVStage f π h s ∂ρ
theorem proxyVStageInit_def (ρ : Measure S) (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) :
    proxyVStageInit ρ f π = fun h ↦ ∫ s, proxyVStage f π h s ∂ρ := by rfl
@[simp, grind =] theorem proxyVStageInit_apply (ρ : Measure S) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) (h : Fin H) :
    proxyVStageInit ρ f π h = ∫ s, proxyVStage f π h s ∂ρ := by rfl

/-- Episode initial proxy value `V^\pi_f(ρ) = V^\pi_{f, 1}(ρ)` (and `0` when `H = 0`). -/
noncomputable def proxyVInit (H : ℕ) (ρ : Measure S) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) : ℝ := if hH : 0 < H then proxyVStageInit ρ f π ⟨0, hH⟩ else 0
theorem proxyVInit_def (H : ℕ) (ρ : Measure S) (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) :
    proxyVInit H ρ f π = if hH : 0 < H then proxyVStageInit ρ f π ⟨0, hH⟩ else 0 := by rfl
@[simp, grind =] theorem proxyVInit_zero (ρ : Measure S) (f : Fin 0 → S × A → ℝ)
    (π : Fin 0 → S → A → ℝ) : proxyVInit 0 ρ f π = 0 := by simp [proxyVInit_def]
theorem proxyVInit_of_pos (hH : 0 < H) (ρ : Measure S) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) : proxyVInit H ρ f π = proxyVStageInit ρ f π ⟨0, hH⟩ := by
  simp [proxyVInit_def, hH]
@[simp, grind =] theorem proxyVInit_succ (H : ℕ) (ρ : Measure S) (f : Fin (H + 1) → S × A → ℝ)
    (π : Fin (H + 1) → S → A → ℝ) :
    proxyVInit (H + 1) ρ f π = proxyVStageInit ρ f π 0 := by simp [proxyVInit_def]

theorem abs_nextStageVal_le {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ h sa, |f h sa| ≤ C)
    (h : Fin H) (s' : S) : |nextStageVal f π h s'| ≤ C := by
  rw [nextStageVal_apply]; split_ifs with hlt
  · exact (hπ.stage ⟨h.1 + 1, hlt⟩).abs_sum_mul_le fun a ↦ hC ⟨h.1 + 1, hlt⟩ (s', a)
  · simpa using hC0

end ProxyInit

section Values
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H : ℕ}

theorem measurable_nextStageVal {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ}
    (hf : ∀ h, Measurable (f h)) (hπ : IsEpisodicPolicy π) (h : Fin H) :
    Measurable (nextStageVal f π h) := by
  by_cases hlt : h.1 + 1 < H
  · rw [show nextStageVal f π h = proxyVStage f π ⟨h.1 + 1, hlt⟩ by ext s'; simp [hlt]]
    exact (hπ.stage ⟨h.1 + 1, hlt⟩).measurable_sum_mul (hf ⟨h.1 + 1, hlt⟩)
  · rw [show nextStageVal f π h = 0 by ext s'; simp [hlt]]; exact measurable_const

/-- Episodic Bellman backup operator `(\mathbb{P}^\pi_h f)(s, a)`. -/
noncomputable def episodicBellmanOp (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (f : Fin H → S × A → ℝ) (h : Fin H) (sa : S × A) : ℝ :=
  M.r h sa + ∫ s', nextStageVal f π h s' ∂(M.P h sa)
theorem episodicBellmanOp_def (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (f : Fin H → S × A → ℝ) : episodicBellmanOp M π f = fun h sa ↦
      M.r h sa + ∫ s', nextStageVal f π h s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem episodicBellmanOp_apply (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (f : Fin H → S × A → ℝ) (h : Fin H) (sa : S × A) :
    episodicBellmanOp M π f h sa = M.r h sa + ∫ s', nextStageVal f π h s' ∂(M.P h sa) := by rfl

theorem measurable_episodicBellmanOp (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    {f : Fin H → S × A → ℝ} (hπ : IsEpisodicPolicy π) (hf : ∀ h, Measurable (f h)) (h : Fin H) :
    Measurable (episodicBellmanOp M π f h) :=
  (M.measurable_r h).add
    (((measurable_nextStageVal hf hπ h).stronglyMeasurable.integral_kernel).measurable)

/-- True stage value function `V^\pi_k : S → ℝ` for `k ∈ {0, …, H}`. -/
noncomputable def episodicVVal (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ) :
    Fin (H + 1) → S → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun h V_next s ↦
    ∑ a : A, π h s a * (M.r h (s, a) + ∫ s', V_next s' ∂(M.P h (s, a)))
theorem episodicVVal_def (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ) :
    episodicVVal M π = Fin.reverseInduction (fun _ ↦ 0) fun h V_next s ↦
      ∑ a : A, π h s a * (M.r h (s, a) + ∫ s', V_next s' ∂(M.P h (s, a))) := by rfl
@[simp, grind =] theorem episodicVVal_last (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (s : S) : episodicVVal M π (Fin.last H) s = 0 := by
  change Fin.reverseInduction (motive := fun _ ↦ S → ℝ) (fun _ ↦ 0) _ (Fin.last H) s = 0
  rw [Fin.reverseInduction_last]

/-- True action-value function `Q^\pi_h : S × A → ℝ` at stage `h ∈ [H]`. -/
noncomputable def episodicQVal (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (h : Fin H) (sa : S × A) : ℝ := M.r h sa + ∫ s', episodicVVal M π h.succ s' ∂(M.P h sa)
theorem episodicQVal_def (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ) : episodicQVal M π =
    fun h sa ↦ M.r h sa + ∫ s', episodicVVal M π h.succ s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem episodicQVal_apply (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (h : Fin H) (sa : S × A) :
    episodicQVal M π h sa = M.r h sa + ∫ s', episodicVVal M π h.succ s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem episodicVVal_castSucc (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) :
    episodicVVal M π h.castSucc s = proxyVStage (episodicQVal M π) π h s := by
  change Fin.reverseInduction (motive := fun _ ↦ S → ℝ) (fun _ ↦ 0) _ h.castSucc s = _
  rw [Fin.reverseInduction_castSucc, proxyVStage_apply]; rfl

/-- Expected episode return `V^\pi(ρ) = ∫ s, V^\pi_0(s) ∂ρ` under initial distribution `ρ`. -/
noncomputable def episodicVInit (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) : ℝ := ∫ s, episodicVVal M π 0 s ∂ρ
theorem episodicVInit_def (M : EpisodicMDP S A H) (ρ : Measure S) :
    episodicVInit M ρ = fun π ↦ ∫ s, episodicVVal M π 0 s ∂ρ := by rfl
@[simp, grind =] theorem episodicVInit_apply (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) : episodicVInit M ρ π = ∫ s, episodicVVal M π 0 s ∂ρ := by rfl

theorem episodicVVal_succ_eq_nextStageVal (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ)
    (h : Fin H) (s' : S) :
    episodicVVal M π h.succ s' = nextStageVal (episodicQVal M π) π h s' := by
  rw [nextStageVal_apply]; split_ifs with hlt
  · rw [show h.succ = (⟨h.1 + 1, hlt⟩ : Fin H).castSucc by ext; rfl, episodicVVal_castSucc]
  · rw [show h.succ = Fin.last H by ext; change h.1 + 1 = H; omega, episodicVVal_last]

/-- Bellman consistency equation `Q^\pi = \mathbb{P}^\pi Q^\pi`. -/
theorem episodicQVal_eq_episodicBellmanOp (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ) :
    episodicQVal M π = episodicBellmanOp M π (episodicQVal M π) := by
  ext h sa; simp [episodicQVal_apply, episodicBellmanOp_apply, episodicVVal_succ_eq_nextStageVal]

theorem episodicVInit_eq_proxyVInit (M : EpisodicMDP S A H) (ρ : Measure S)
    (π : Fin H → S → A → ℝ) : episodicVInit M ρ π = proxyVInit H ρ (episodicQVal M π) π := by
  by_cases hH : 0 < H
  · rw [proxyVInit_of_pos hH, proxyVStageInit_apply, episodicVInit_apply,
      show (0 : Fin (H + 1)) = (⟨0, hH⟩ : Fin H).castSucc by ext; rfl]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ episodicVVal_castSucc M π _ s)
  · obtain rfl : H = 0 := by omega
    rw [proxyVInit_zero, episodicVInit_apply, show (0 : Fin 1) = Fin.last 0 from rfl]
    simp only [episodicVVal_last, integral_zero]

omit [Fintype A] in
private theorem qVal_step_bounds (M : EpisodicMDP S A H) (h : Fin H) {V_next : S → ℝ}
    (hm : Measurable V_next) (h0 : ∀ s', 0 ≤ V_next s')
    (hle : ∀ s', V_next s' ≤ (H - h.succ.1 : ℝ)) (sa : S × A) :
    0 ≤ M.r h sa + ∫ s', V_next s' ∂(M.P h sa) ∧
      M.r h sa + ∫ s', V_next s' ∂(M.P h sa) ≤ (H - h.1 : ℝ) := by
  have hint := integrable_of_abs_le hm (H - h.succ.1 : ℝ) (μ := M.P h sa) fun s' ↦ by
    rw [abs_of_nonneg (h0 s')]; exact hle s'
  have hint_le : ∫ s', V_next s' ∂(M.P h sa) ≤ (H - h.succ.1 : ℝ) :=
    (integral_mono hint (integrable_const _) hle).trans_eq (by simp)
  have hsucc : (h.succ.1 : ℝ) = (h.1 : ℝ) + 1 := by simp [Fin.val_succ]
  exact ⟨add_nonneg (M.r_nonneg h sa) (integral_nonneg h0), by linarith [M.r_le_one h sa]⟩

private theorem episodicVVal_props (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (k : Fin (H + 1)) : Measurable (episodicVVal M π k) ∧
      ∀ s, 0 ≤ episodicVVal M π k s ∧ episodicVVal M π k s ≤ (H - k.1 : ℝ) := by
  induction k using Fin.reverseInduction with
  | last =>
    refine ⟨?_, fun s ↦ by simp⟩
    rw [show episodicVVal M π (Fin.last H) = 0 by ext s; simp]; exact measurable_const
  | cast h ih =>
    rcases ih with ⟨hm, hb⟩
    have hmq : Measurable (episodicQVal M π h) :=
      (M.measurable_r h).add ((hm.stronglyMeasurable.integral_kernel).measurable)
    have hbq := fun sa ↦ qVal_step_bounds M h hm (fun s' ↦ (hb s').1) (fun s' ↦ (hb s').2) sa
    refine ⟨?_, fun s ↦ ?_⟩
    · rw [show episodicVVal M π h.castSucc = proxyVStage (episodicQVal M π) π h by ext s; simp]
      exact (hπ.stage h).measurable_sum_mul hmq
    · rw [episodicVVal_castSucc, proxyVStage_apply]
      refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ.stage h).nonneg s a) (hbq (s, a)).1, ?_⟩
      refine (Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hbq (s, a)).2 ((hπ.stage h).nonneg s a)).trans_eq ?_
      rw [← Finset.sum_mul, (hπ.stage h).sum_eq_one s, one_mul]; rfl

theorem measurable_episodicVVal (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (k : Fin (H + 1)) : Measurable (episodicVVal M π k) :=
  (episodicVVal_props M hπ k).1
theorem episodicVVal_nonneg (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (k : Fin (H + 1)) (s : S) : 0 ≤ episodicVVal M π k s :=
  ((episodicVVal_props M hπ k).2 s).1
theorem episodicVVal_le (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (k : Fin (H + 1)) (s : S) :
    episodicVVal M π k s ≤ (H - k.1 : ℝ) := ((episodicVVal_props M hπ k).2 s).2

theorem measurable_episodicQVal (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) : Measurable (episodicQVal M π h) :=
  (M.measurable_r h).add
    (((measurable_episodicVVal M hπ h.succ).stronglyMeasurable.integral_kernel).measurable)
theorem episodicQVal_nonneg (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) : 0 ≤ episodicQVal M π h sa :=
  (qVal_step_bounds M h (measurable_episodicVVal M hπ h.succ)
    (episodicVVal_nonneg M hπ h.succ) (episodicVVal_le M hπ h.succ) sa).1
theorem episodicQVal_le (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) : episodicQVal M π h sa ≤ (H - h.1 : ℝ) :=
  (qVal_step_bounds M h (measurable_episodicVVal M hπ h.succ)
    (episodicVVal_nonneg M hπ h.succ) (episodicVVal_le M hπ h.succ) sa).2

private theorem sum_fin_sub_succ : ∀ {H : ℕ} (g : Fin (H + 1) → ℝ),
    ∑ h : Fin H, (g h.castSucc - g h.succ) = g 0 - g (Fin.last H)
  | 0, _ => by simp
  | H + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_succ (fun k : Fin (H + 1) ↦ g k.castSucc)
    simp only [Fin.castSucc_zero] at ih
    change (∑ i : Fin H, (g i.castSucc.castSucc - g i.succ.castSucc)) +
      (g (Fin.last H).castSucc - g (Fin.last (H + 1))) = g 0 - g (Fin.last (H + 1))
    linarith

private theorem integrable_kernel_integral_of_abs_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {g : Y → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    Integrable (fun x ↦ ∫ y, g y ∂(κ x)) μ :=
  Integrable.of_bound (hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun x ↦ (norm_integral_le_integral_norm _).trans <|
      (integral_mono (integrable_of_abs_le hg.norm C fun y ↦ by simpa using hC y)
        (integrable_const C) fun y ↦ by simpa [Real.norm_eq_abs] using hC y).trans_eq (by simp))

/-- Telescoping unrolling identity for any measurable bounded `f : Fin H → S × A → ℝ`. -/
theorem proxyVInit_eq_sum_visitation (M : EpisodicMDP S A H) (ρ : Measure S) [IsFiniteMeasure ρ]
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) {f : Fin H → S × A → ℝ}
    (hf_meas : ∀ h, Measurable (f h)) (hf_bdd : ∃ C, ∀ h sa, |f h sa| ≤ C) :
    proxyVInit H ρ f π = ∑ h : Fin H, ∫ sa, (f h sa - ∫ s', nextStageVal f π h s' ∂(M.P h sa))
      ∂(episodicVisitationMeasure M ρ π hπ h) := by
  obtain ⟨C, hC⟩ := hf_bdd
  let C' : ℝ := max C 0
  have hC' : ∀ h sa, |f h sa| ≤ C' := fun h sa ↦ (hC h sa).trans (le_max_left C 0)
  let V_f : Fin (H + 1) → S → ℝ := fun k s ↦
    if hk : k.1 < H then proxyVStage f π ⟨k.1, hk⟩ s else 0
  let g : Fin (H + 1) → ℝ := fun k ↦ ∫ s, V_f k s ∂(stageStateMeasure M ρ π hπ k)
  have hg0 : g 0 = proxyVInit H ρ f π := by
    by_cases hH : 0 < H
    · simp [g, V_f, hH, proxyVInit_of_pos hH]
    · obtain rfl : H = 0 := by omega
      simp [g, V_f]
  have hglast : g (Fin.last H) = 0 := by simp [g, V_f]
  rw [show proxyVInit H ρ f π = ∑ h : Fin H, (g h.castSucc - g h.succ) by
    linarith [sum_fin_sub_succ g]]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hg_cast : g h.castSucc = ∫ sa, f h sa ∂(episodicVisitationMeasure M ρ π hπ h) := by
    rw [integral_episodicVisitationMeasure M ρ π hπ h (hf_meas h) ⟨C', hC' h⟩]
    simp [g, V_f, h.2, proxyVStage_apply]
  have hmeas_nsv := measurable_nextStageVal hf_meas hπ h
  have hbdd_nsv := abs_nextStageVal_le hπ (le_max_right C 0) hC' h
  have hg_succ : g h.succ =
      ∫ sa, (∫ s', nextStageVal f π h s' ∂(M.P h sa))
        ∂(episodicVisitationMeasure M ρ π hπ h) := by
    change ∫ s', V_f h.succ s' ∂(stageStateMeasure M ρ π hπ h.succ) = _
    rw [show V_f h.succ = nextStageVal f π h by ext s'; simp [V_f, Fin.val_succ],
      stageStateMeasure_succ_eq_comp_visitation]
    exact Measure.integral_bind (M.P h).measurable.aemeasurable
      (integrable_of_abs_le hmeas_nsv C' hbdd_nsv)
  rw [hg_cast, hg_succ, ← integral_sub (integrable_of_abs_le (hf_meas h) C' (hC' h))
    (integrable_kernel_integral_of_abs_le (M.P h) hmeas_nsv C' hbdd_nsv)]

/-- Unrolling identity `V^\pi(ρ) = ∑_{h=1}^H \mathbb{E}_{(s,a) \sim d^\pi_{\rho, h}}[r_h]`. -/
theorem episodicVInit_eq_sum_visitation (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) :
    episodicVInit M ρ π =
      ∑ h : Fin H, ∫ sa, M.r h sa ∂(episodicVisitationMeasure M ρ π hπ h) := by
  have h_bdd : ∃ C, ∀ h sa, |episodicQVal M π h sa| ≤ C := ⟨(H : ℝ), fun h sa ↦ by
    rw [abs_of_nonneg (episodicQVal_nonneg M hπ h sa)]
    linarith [episodicQVal_le M hπ h sa, Nat.cast_nonneg (α := ℝ) h.1]⟩
  rw [episodicVInit_eq_proxyVInit,
    proxyVInit_eq_sum_visitation M ρ hπ (measurable_episodicQVal M hπ) h_bdd]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ?_)
  have hq := congr_fun (congr_fun (episodicQVal_eq_episodicBellmanOp M π) h) sa
  rw [episodicBellmanOp_apply] at hq; linarith

/-- Performance-difference / value-difference identity for `V^\pi_f(ρ) - V^\pi(ρ)`. -/
theorem proxyVInit_sub_episodicVInit (M : EpisodicMDP S A H) (ρ : Measure S) [IsFiniteMeasure ρ]
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) {f : Fin H → S × A → ℝ}
    (hf_meas : ∀ h, Measurable (f h)) (hf_bdd : ∃ C, ∀ h sa, |f h sa| ≤ C) :
    proxyVInit H ρ f π - episodicVInit M ρ π =
      ∑ h : Fin H, ∫ sa, (f h sa - episodicBellmanOp M π f h sa)
        ∂(episodicVisitationMeasure M ρ π hπ h) := by
  rw [proxyVInit_eq_sum_visitation M ρ hπ hf_meas hf_bdd,
    episodicVInit_eq_sum_visitation M ρ hπ, ← Finset.sum_sub_distrib]
  obtain ⟨C, hC⟩ := hf_bdd
  have hC' : ∀ h sa, |f h sa| ≤ max C 0 := fun h sa ↦ (hC h sa).trans (le_max_left C 0)
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hint_lhs : Integrable (fun sa ↦ f h sa - ∫ s', nextStageVal f π h s' ∂(M.P h sa))
      (episodicVisitationMeasure M ρ π hπ h) :=
    Integrable.sub (integrable_of_abs_le (hf_meas h) (max C 0) (hC' h))
      (integrable_kernel_integral_of_abs_le (M.P h) (measurable_nextStageVal hf_meas hπ h)
        (max C 0) (abs_nextStageVal_le hπ (le_max_right C 0) hC' h))
  rw [← integral_sub hint_lhs (M.integrable_r h _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ by
    dsimp only; rw [episodicBellmanOp_apply]; ring)

private theorem measurable_finset_sup' {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    {g : S → ι → ℝ} (hg : ∀ i, Measurable (fun s ↦ g s i)) :
    Measurable (fun s ↦ t.sup' ht (g s)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    rw [show (fun s ↦ ({i} : Finset ι).sup' _ (g s)) = fun s ↦ g s i by ext s; simp]; exact hg i
  | cons i t hit ht ih =>
    rw [show (fun s ↦ (t.cons i hit).sup' _ (g s)) = fun s ↦ g s i ⊔ t.sup' ht (g s) by
      ext s; exact Finset.sup'_cons ht (g s)]
    exact (hg i).sup ih

/-- Optimal stage value function `V^\star_k : S → ℝ` for `k ∈ {0, …, H}`. -/
noncomputable def episodicOptVVal [Nonempty A] (M : EpisodicMDP S A H) : Fin (H + 1) → S → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun h V_next s ↦
    Finset.univ.sup' Finset.univ_nonempty fun a ↦ M.r h (s, a) + ∫ s', V_next s' ∂(M.P h (s, a))
theorem episodicOptVVal_def [Nonempty A] (M : EpisodicMDP S A H) :
    episodicOptVVal M = Fin.reverseInduction (fun _ ↦ 0) fun h V_next s ↦
      Finset.univ.sup' Finset.univ_nonempty fun a ↦
        M.r h (s, a) + ∫ s', V_next s' ∂(M.P h (s, a)) := by rfl
@[simp, grind =] theorem episodicOptVVal_last [Nonempty A] (M : EpisodicMDP S A H) (s : S) :
    episodicOptVVal M (Fin.last H) s = 0 := by
  change Fin.reverseInduction (motive := fun _ ↦ S → ℝ) (fun _ ↦ 0) _ (Fin.last H) s = 0
  rw [Fin.reverseInduction_last]

/-- Optimal action-value function `Q^\star_h : S × A → ℝ` at stage `h ∈ [H]`. -/
noncomputable def episodicOptQVal [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (sa : S × A) : ℝ := M.r h sa + ∫ s', episodicOptVVal M h.succ s' ∂(M.P h sa)
theorem episodicOptQVal_def [Nonempty A] (M : EpisodicMDP S A H) : episodicOptQVal M =
    fun h sa ↦ M.r h sa + ∫ s', episodicOptVVal M h.succ s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem episodicOptQVal_apply [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (sa : S × A) :
    episodicOptQVal M h sa = M.r h sa + ∫ s', episodicOptVVal M h.succ s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem episodicOptVVal_castSucc [Nonempty A] (M : EpisodicMDP S A H)
    (h : Fin H) (s : S) : episodicOptVVal M h.castSucc s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ episodicOptQVal M h (s, a)) := by
  change Fin.reverseInduction (motive := fun _ ↦ S → ℝ) (fun _ ↦ 0) _ h.castSucc s = _
  rw [Fin.reverseInduction_castSucc]; rfl

/-- Optimal expected episode return `V^\star(ρ) = ∫ s, V^\star_0(s) ∂ρ`. -/
noncomputable def episodicOptVInit [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S) : ℝ :=
  ∫ s, episodicOptVVal M 0 s ∂ρ
theorem episodicOptVInit_def [Nonempty A] (M : EpisodicMDP S A H) :
    episodicOptVInit M = fun ρ ↦ ∫ s, episodicOptVVal M 0 s ∂ρ := by rfl
@[simp, grind =] theorem episodicOptVInit_apply [Nonempty A] (M : EpisodicMDP S A H)
    (ρ : Measure S) : episodicOptVInit M ρ = ∫ s, episodicOptVVal M 0 s ∂ρ := by rfl

private theorem episodicOptVVal_props [Nonempty A] (M : EpisodicMDP S A H) (k : Fin (H + 1)) :
    Measurable (episodicOptVVal M k) ∧
      ∀ s, 0 ≤ episodicOptVVal M k s ∧ episodicOptVVal M k s ≤ (H - k.1 : ℝ) := by
  induction k using Fin.reverseInduction with
  | last =>
    refine ⟨?_, fun s ↦ by simp⟩
    rw [show episodicOptVVal M (Fin.last H) = 0 by ext s; simp]; exact measurable_const
  | cast h ih =>
    rcases ih with ⟨hm, hb⟩
    have hmq : Measurable (episodicOptQVal M h) :=
      (M.measurable_r h).add ((hm.stronglyMeasurable.integral_kernel).measurable)
    have hbq := fun sa ↦ qVal_step_bounds M h hm (fun s' ↦ (hb s').1) (fun s' ↦ (hb s').2) sa
    refine ⟨?_, fun s ↦ ?_⟩
    · rw [show episodicOptVVal M h.castSucc = fun s ↦
          Finset.univ.sup' Finset.univ_nonempty (fun a ↦ episodicOptQVal M h (s, a)) by
        ext s; simp]
      exact measurable_finset_sup' Finset.univ Finset.univ_nonempty fun a ↦
        hmq.comp (measurable_id.prodMk measurable_const)
    · rw [episodicOptVVal_castSucc]; obtain ⟨a₀⟩ := ‹Nonempty A›
      exact ⟨(hbq (s, a₀)).1.trans
        (Finset.le_sup' (fun a ↦ episodicOptQVal M h (s, a)) (Finset.mem_univ a₀)),
        (Finset.sup'_le_iff _ _).mpr fun a _ ↦ (hbq (s, a)).2⟩

theorem measurable_episodicOptVVal [Nonempty A] (M : EpisodicMDP S A H) (k : Fin (H + 1)) :
    Measurable (episodicOptVVal M k) := (episodicOptVVal_props M k).1
theorem episodicOptVVal_nonneg [Nonempty A] (M : EpisodicMDP S A H) (k : Fin (H + 1)) (s : S) :
    0 ≤ episodicOptVVal M k s := ((episodicOptVVal_props M k).2 s).1
theorem episodicOptVVal_le [Nonempty A] (M : EpisodicMDP S A H) (k : Fin (H + 1)) (s : S) :
    episodicOptVVal M k s ≤ (H - k.1 : ℝ) := ((episodicOptVVal_props M k).2 s).2

theorem measurable_episodicOptQVal [Nonempty A] (M : EpisodicMDP S A H) (h : Fin H) :
    Measurable (episodicOptQVal M h) :=
  (M.measurable_r h).add
    (((measurable_episodicOptVVal M h.succ).stronglyMeasurable.integral_kernel).measurable)
theorem episodicOptQVal_nonneg [Nonempty A] (M : EpisodicMDP S A H) (h : Fin H) (sa : S × A) :
    0 ≤ episodicOptQVal M h sa :=
  (qVal_step_bounds M h (measurable_episodicOptVVal M h.succ)
    (episodicOptVVal_nonneg M h.succ) (episodicOptVVal_le M h.succ) sa).1
theorem episodicOptQVal_le [Nonempty A] (M : EpisodicMDP S A H) (h : Fin H) (sa : S × A) :
    episodicOptQVal M h sa ≤ (H - h.1 : ℝ) :=
  (qVal_step_bounds M h (measurable_episodicOptVVal M h.succ)
    (episodicOptVVal_nonneg M h.succ) (episodicOptVVal_le M h.succ) sa).2

end Values

section OptPolicy
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ}

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem exists_fin_eq_sup' (g : S → A → ℝ) (s : S) :
    ∃ i : Fin (Fintype.card A),
      g s ((Fintype.equivFin A).symm i) = Finset.univ.sup' Finset.univ_nonempty (g s) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (g s)
  exact ⟨Fintype.equivFin A a, by simpa using ha.symm⟩

private noncomputable def greedyActionIdx (g : S → A → ℝ) (s : S) : Fin (Fintype.card A) := by
  classical
  exact Fin.find (fun i ↦
    g s ((Fintype.equivFin A).symm i) = Finset.univ.sup' Finset.univ_nonempty (g s))
    (exists_fin_eq_sup' g s)

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem greedyActionIdx_spec (g : S → A → ℝ) (s : S) :
    g s ((Fintype.equivFin A).symm (greedyActionIdx g s)) =
      Finset.univ.sup' Finset.univ_nonempty (g s) := by
  classical exact Fin.find_spec (exists_fin_eq_sup' g s)

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem greedyActionIdx_min (g : S → A → ℝ) (s : S) {j : Fin (Fintype.card A)}
    (hj : j < greedyActionIdx g s) :
    g s ((Fintype.equivFin A).symm j) ≠ Finset.univ.sup' Finset.univ_nonempty (g s) := by
  classical exact Fin.find_min (exists_fin_eq_sup' g s) hj

private noncomputable def greedyStagePolicy (g : S → A → ℝ) (s : S) (a : A) : ℝ :=
  if Fintype.equivFin A a = greedyActionIdx g s then 1 else 0

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem sum_greedyStagePolicy_mul (g : S → A → ℝ) (s : S) :
    ∑ a : A, greedyStagePolicy g s a * g s a = Finset.univ.sup' Finset.univ_nonempty (g s) := by
  classical
  let e := Fintype.equivFin A
  simp only [greedyStagePolicy]; rw [← e.symm.sum_comp]
  have h_id : ∀ x, Fintype.equivFin A (e.symm x) = x := e.apply_symm_apply
  simp_rw [h_id, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (greedyActionIdx g s),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  exact greedyActionIdx_spec g s

omit [MeasurableSpace A] in
private theorem isStagePolicy_greedyStagePolicy {g : S → A → ℝ}
    (hg : ∀ a, Measurable (fun s ↦ g s a)) : IsStagePolicy (greedyStagePolicy g) := by
  classical
  let e := Fintype.equivFin A
  have hsup := measurable_finset_sup' Finset.univ Finset.univ_nonempty hg
  refine ⟨fun a ↦ ?_, fun s ↦ Finset.isSimplexWeightOn_iff.mpr ⟨?_, ?_⟩⟩
  · let E : Set S :=
      {s | g s (e.symm (Fintype.equivFin A a)) = Finset.univ.sup' Finset.univ_nonempty (g s)} ∩
        ⋂ j : {j : Fin (Fintype.card A) // j < Fintype.equivFin A a},
          {s | g s (e.symm j.1) = Finset.univ.sup' Finset.univ_nonempty (g s)}ᶜ
    have hE : MeasurableSet E := (measurableSet_eq_fun (hg _) hsup).inter
      (MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun (hg _) hsup).compl)
    have h_eq : (fun s ↦ greedyStagePolicy g s a) = E.indicator 1 := by
      ext s
      have hspec := greedyActionIdx_spec g s
      have hiff : Fintype.equivFin A a = greedyActionIdx g s ↔ s ∈ E :=
        ⟨fun heq ↦ ⟨by simpa [e, heq] using hspec, Set.mem_iInter.mpr fun j ↦
          greedyActionIdx_min g s (by simpa [heq] using j.2)⟩,
        fun ⟨hi_eq, hmin⟩ ↦ le_antisymm
          (not_lt.mp fun hlt ↦ Set.mem_iInter.mp hmin ⟨greedyActionIdx g s, hlt⟩ hspec)
          (not_lt.mp fun hlt ↦ greedyActionIdx_min g s hlt hi_eq)⟩
      by_cases hm : s ∈ E
      · rw [greedyStagePolicy, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hm) h,
          Set.indicator_of_mem hm, Pi.one_apply]
      · rw [greedyStagePolicy, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hm,
          Set.indicator_of_notMem hm]
    rw [h_eq]; exact measurable_const.indicator hE
  · intro a _; by_cases h : Fintype.equivFin A a = greedyActionIdx g s <;>
      simp [greedyStagePolicy, h]
  · simp only [greedyStagePolicy]; rw [← e.symm.sum_comp]
    have h_id : ∀ x, Fintype.equivFin A (e.symm x) = x := e.apply_symm_apply
    simp_rw [h_id]; simp

/-- Deterministic measurable greedy optimal policy `π^\star`. -/
noncomputable def episodicGreedyOptPolicy (M : EpisodicMDP S A H) : Fin H → S → A → ℝ :=
  fun h ↦ greedyStagePolicy (fun s a ↦ episodicOptQVal M h (s, a))

theorem isEpisodicPolicy_episodicGreedyOptPolicy (M : EpisodicMDP S A H) :
    IsEpisodicPolicy (episodicGreedyOptPolicy M) :=
  fun h ↦ isStagePolicy_greedyStagePolicy fun _a ↦
    (measurable_episodicOptQVal M h).comp (measurable_id.prodMk measurable_const)

@[simp] theorem episodicVVal_episodicGreedyOptPolicy (M : EpisodicMDP S A H) :
    episodicVVal M (episodicGreedyOptPolicy M) = episodicOptVVal M := by
  have h_all : ∀ k, episodicVVal M (episodicGreedyOptPolicy M) k = episodicOptVVal M k :=
    fun k ↦ by
      induction k using Fin.reverseInduction with
      | last => ext s; simp
      | cast h ih =>
        ext s; rw [episodicVVal_castSucc, proxyVStage_apply, episodicOptVVal_castSucc]
        have h_q : ∀ a, episodicQVal M (episodicGreedyOptPolicy M) h (s, a) =
            episodicOptQVal M h (s, a) := fun a ↦ by
          simp [episodicQVal_apply, episodicOptQVal_apply, ih]
        simp_rw [h_q]; exact sum_greedyStagePolicy_mul (fun s' a ↦ episodicOptQVal M h (s', a)) s
  ext k s; exact congr_fun (h_all k) s

@[simp] theorem episodicQVal_episodicGreedyOptPolicy (M : EpisodicMDP S A H) :
    episodicQVal M (episodicGreedyOptPolicy M) = episodicOptQVal M := by
  ext h sa; simp [episodicQVal_apply, episodicOptQVal_apply]

theorem episodicVInit_episodicGreedyOptPolicy (M : EpisodicMDP S A H) (ρ : Measure S) :
    episodicVInit M ρ (episodicGreedyOptPolicy M) = episodicOptVInit M ρ := by
  simp [episodicVInit_apply, episodicOptVInit_apply]

/-- Bellman optimality equation `Q^\star = \mathbb{P}^{\pi^\star} Q^\star`. -/
theorem episodicOptQVal_eq_episodicBellmanOp_greedy (M : EpisodicMDP S A H) :
    episodicOptQVal M = episodicBellmanOp M (episodicGreedyOptPolicy M) (episodicOptQVal M) := by
  rw [← episodicQVal_episodicGreedyOptPolicy]
  exact episodicQVal_eq_episodicBellmanOp M (episodicGreedyOptPolicy M)

private theorem qVal_le_optQVal_of_vVal_le (M : EpisodicMDP S A H)
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H)
    (hle : ∀ s', episodicVVal M π h.succ s' ≤ episodicOptVVal M h.succ s') (sa : S × A) :
    episodicQVal M π h sa ≤ episodicOptQVal M h sa := by
  rw [episodicQVal_apply, episodicOptQVal_apply]
  have hint1 := integrable_of_abs_le (measurable_episodicVVal M hπ h.succ) (H - h.succ.1 : ℝ)
    (μ := M.P h sa) fun s' ↦ by
      rw [abs_of_nonneg (episodicVVal_nonneg M hπ h.succ s')]
      exact episodicVVal_le M hπ h.succ s'
  have hint2 := integrable_of_abs_le (measurable_episodicOptVVal M h.succ) (H - h.succ.1 : ℝ)
    (μ := M.P h sa) fun s' ↦ by
      rw [abs_of_nonneg (episodicOptVVal_nonneg M h.succ s')]
      exact episodicOptVVal_le M h.succ s'
  linarith [integral_mono hint1 hint2 hle]

/-- Optimal value function dominates `V^\pi` at every stage and state for any policy `π`. -/
theorem episodicVVal_le_episodicOptVVal (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (k : Fin (H + 1)) (s : S) :
    episodicVVal M π k s ≤ episodicOptVVal M k s := by
  induction k using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [episodicVVal_castSucc, proxyVStage_apply, episodicOptVVal_castSucc]
    let supVal := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ episodicOptQVal M h (s, a))
    calc ∑ a : A, π h s a * episodicQVal M π h (s, a) ≤ ∑ a : A, π h s a * supVal :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            ((qVal_le_optQVal_of_vVal_le M hπ h ih (s, a)).trans
              (Finset.le_sup' (fun b ↦ episodicOptQVal M h (s, b)) (Finset.mem_univ a)))
            ((hπ.stage h).nonneg s a)
      _ = supVal := by rw [← Finset.sum_mul, (hπ.stage h).sum_eq_one s, one_mul]

theorem episodicQVal_le_episodicOptQVal (M : EpisodicMDP S A H) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) :
    episodicQVal M π h sa ≤ episodicOptQVal M h sa :=
  qVal_le_optQVal_of_vVal_le M hπ h (episodicVVal_le_episodicOptVVal M hπ h.succ) sa

theorem episodicVInit_le_episodicOptVInit (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) :
    episodicVInit M ρ π ≤ episodicOptVInit M ρ := by
  rw [episodicVInit_apply, episodicOptVInit_apply]
  have hint1 := integrable_of_abs_le (measurable_episodicVVal M hπ 0) (H : ℝ) (μ := ρ) fun s ↦ by
    rw [abs_of_nonneg (episodicVVal_nonneg M hπ 0 s)]; simpa using episodicVVal_le M hπ 0 s
  have hint2 := integrable_of_abs_le (measurable_episodicOptVVal M 0) (H : ℝ) (μ := ρ) fun s ↦ by
    rw [abs_of_nonneg (episodicOptVVal_nonneg M 0 s)]; simpa using episodicOptVVal_le M 0 s
  exact integral_mono hint1 hint2 (episodicVVal_le_episodicOptVVal M hπ 0)

/-- Cumulative online episodic regret `\mathrm{Regret}(T)`. -/
noncomputable def episodicRegret (M : EpisodicMDP S A H) (ρ : Measure S) (T : ℕ)
    (π_seq : ℕ → Fin H → S → A → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, (episodicOptVInit M ρ - episodicVInit M ρ (π_seq t))
theorem episodicRegret_def (M : EpisodicMDP S A H) (ρ : Measure S) (T : ℕ) :
    episodicRegret M ρ T = fun π_seq ↦
      ∑ t ∈ Finset.range T, (episodicOptVInit M ρ - episodicVInit M ρ (π_seq t)) := by rfl
@[simp, grind =] theorem episodicRegret_apply (M : EpisodicMDP S A H) (ρ : Measure S) (T : ℕ)
    (π_seq : ℕ → Fin H → S → A → ℝ) : episodicRegret M ρ T π_seq =
      ∑ t ∈ Finset.range T, (episodicOptVInit M ρ - episodicVInit M ρ (π_seq t)) := by rfl

/-- Regret decomposition into optimism gap and critic-true value gap. -/
theorem episodicRegret_eq_add (M : EpisodicMDP S A H) (ρ : Measure S) (T : ℕ)
    (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ) :
    episodicRegret M ρ T π_seq =
      (∑ t ∈ Finset.range T, (episodicOptVInit M ρ - proxyVInit H ρ (f_seq t) (π_seq t))) +
      (∑ t ∈ Finset.range T, (proxyVInit H ρ (f_seq t) (π_seq t) -
        episodicVInit M ρ (π_seq t))) := by
  rw [episodicRegret_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end OptPolicy

/-! ### 5. Primal-Dual Motivation, Reparameterized Lagrangians, and Sign Counterexample -/

section GreedyAlgebraic
variable {S A : Type*} [Fintype A] [Nonempty A] {H : ℕ}

/-- Greedy stage value `\max_{a ∈ A} f_h(s, a)` used in MEX. -/
def greedyVStage (f : Fin H → S × A → ℝ) (h : Fin H) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f h (s, a))
theorem greedyVStage_def (f : Fin H → S × A → ℝ) : greedyVStage f = fun h s ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f h (s, a)) := by rfl
@[simp, grind =] theorem greedyVStage_apply (f : Fin H → S × A → ℝ) (h : Fin H) (s : S) :
    greedyVStage f h s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f h (s, a)) := by rfl

/-- Next-stage greedy value `\max_{a ∈ A} f_{h+1}(s', a)`, equal to `0` at `h + 1 = H`. -/
def nextGreedyVal (f : Fin H → S × A → ℝ) (h : Fin H) (s' : S) : ℝ :=
  if hlt : h.1 + 1 < H then greedyVStage f ⟨h.1 + 1, hlt⟩ s' else 0
theorem nextGreedyVal_def (f : Fin H → S × A → ℝ) : nextGreedyVal f = fun h s' ↦
    if hlt : h.1 + 1 < H then greedyVStage f ⟨h.1 + 1, hlt⟩ s' else 0 := by rfl
@[simp, grind =] theorem nextGreedyVal_apply (f : Fin H → S × A → ℝ) (h : Fin H) (s' : S) :
    nextGreedyVal f h s' =
      if hlt : h.1 + 1 < H then greedyVStage f ⟨h.1 + 1, hlt⟩ s' else 0 := by rfl

end GreedyAlgebraic

/-- Initial greedy value `\mathbb{E}_{s_1 \sim ρ}[\max_{a ∈ A} f_1(s_1, a)]`. -/
noncomputable def greedyVInit {S A : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A]
    (H : ℕ) (ρ : Measure S) (f : Fin H → S × A → ℝ) : ℝ :=
  if hH : 0 < H then ∫ s, greedyVStage f ⟨0, hH⟩ s ∂ρ else 0
theorem greedyVInit_def {S A : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A]
    (H : ℕ) (ρ : Measure S) (f : Fin H → S × A → ℝ) :
    greedyVInit H ρ f = if hH : 0 < H then ∫ s, greedyVStage f ⟨0, hH⟩ s ∂ρ else 0 := by rfl

/-- Dai–Baird dual variable reparameterization `λ = (q - g) / β`. -/
noncomputable def dualReparameterization (β q g : ℝ) : ℝ := (q - g) / β
theorem dualReparameterization_def : dualReparameterization = fun β q g ↦ (q - g) / β := by rfl
@[simp, grind =] theorem dualReparameterization_apply (β q g : ℝ) :
    dualReparameterization β q g = (q - g) / β := by rfl

/-- Repaired Dai–Baird quadratic reparameterization identity with `-1 / (2 * β)`. -/
theorem dualReparameterization_quad_eq {β : ℝ} (hβ : β ≠ 0) (δ_val q g : ℝ) :
    dualReparameterization β q g * (δ_val - q) + (β / 2) * (dualReparameterization β q g) ^ 2 =
      -(1 / (2 * β)) * ((δ_val - q) ^ 2 - (δ_val - g) ^ 2) := by
  rw [dualReparameterization_apply]; field_simp [hβ]; ring

/-- Concrete counterexample showing that the unnegated `+1 / (2 * β)` sign fails
(`β = 1`, `δ_val = 0`, `q = 0`, `g = 1`). -/
theorem exists_reparam_sign_counterexample :
    ∃ β δ_val q g : ℝ, 0 < β ∧
      dualReparameterization β q g * (δ_val - q) +
        (β / 2) * (dualReparameterization β q g) ^ 2 ≠
        (1 / (2 * β)) * ((δ_val - q) ^ 2 - (δ_val - g) ^ 2) :=
  ⟨1, 0, 0, 1, zero_lt_one, by norm_num [dualReparameterization_apply]⟩

/-- Next-stage policy weight `π_{h+1}(a' | s')`, defaulting to uniform at `h + 1 = H`. -/
noncomputable def stageNextPolicy {S A : Type*} [Fintype A] {H : ℕ}
    (π : Fin H → S → A → ℝ) (h : Fin H) (s' : S) (a' : A) : ℝ :=
  if hlt : h.1 + 1 < H then π ⟨h.1 + 1, hlt⟩ s' a' else (Fintype.card A : ℝ)⁻¹
theorem stageNextPolicy_def {S A : Type*} [Fintype A] {H : ℕ} (π : Fin H → S → A → ℝ) :
    stageNextPolicy π = fun h s' a' ↦
      if hlt : h.1 + 1 < H then π ⟨h.1 + 1, hlt⟩ s' a' else (Fintype.card A : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem stageNextPolicy_apply {S A : Type*} [Fintype A] {H : ℕ}
    (π : Fin H → S → A → ℝ) (h : Fin H) (s' : S) (a' : A) : stageNextPolicy π h s' a' =
      if hlt : h.1 + 1 < H then π ⟨h.1 + 1, hlt⟩ s' a' else (Fintype.card A : ℝ)⁻¹ := by rfl

theorem sum_stageNextPolicy_mul_eq_nextStageVal {S A : Type*} [Fintype A] {H : ℕ}
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (s' : S) :
    (∑ a' : A, stageNextPolicy π h s' a' *
        (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0)) =
      nextStageVal f π h s' := by
  by_cases hlt : h.1 + 1 < H <;> simp [hlt, proxyVStage_apply]

theorem isStagePolicy_stageNextPolicy {S A : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A]
    {H : ℕ} {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) :
    IsStagePolicy (stageNextPolicy π h) := by
  by_cases hlt : h.1 + 1 < H
  · rw [show stageNextPolicy π h = π ⟨h.1 + 1, hlt⟩ by ext s' a'; simp [hlt]]
    exact hπ.stage ⟨h.1 + 1, hlt⟩
  · rw [show stageNextPolicy π h = uniformStagePolicy S A by ext s' a'; simp [hlt]]
    exact isStagePolicy_uniformStagePolicy

/-- Temporal-difference residual `l_h(f, f', ξ, a') = r_h(s, a) + f_{h+1}(s', a') - f'_h(s, a)`
at next action `a'`. -/
def episodicTDResidual {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : EpisodicMDP S A H) (f f' : Fin H → S × A → ℝ) (h : Fin H) (ξ : (S × A) × S)
    (a' : A) : ℝ :=
  M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) - f' h ξ.1
theorem episodicTDResidual_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : EpisodicMDP S A H) (f f' : Fin H → S × A → ℝ) : episodicTDResidual M f f' = fun h ξ a' ↦
      M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        f' h ξ.1 := by rfl
@[simp, grind =] theorem episodicTDResidual_apply {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {H : ℕ} (M : EpisodicMDP S A H) (f f' : Fin H → S × A → ℝ)
    (h : Fin H) (ξ : (S × A) × S) (a' : A) : episodicTDResidual M f f' h ξ a' =
      M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        f' h ξ.1 := by rfl

private theorem sInf_image_neg_mul_eq {α : Type*} (U : Set α) (F G : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hFG : ∀ x, G x = -c * F x) : sInf (G '' U) = -(c * sSup (F '' U)) := by
  have h_img : G '' U = (-c) • (F '' U) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, hFG]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨F x, ⟨x, hx, rfl⟩, hy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩
  rw [h_img, Real.sInf_smul_of_nonpos (by linarith), smul_eq_mul, neg_mul]

private theorem fin_backward_ind {H : ℕ} {P : Fin H → Prop}
    (step : ∀ h : Fin H, (∀ hlt : h.1 + 1 < H, P ⟨h.1 + 1, hlt⟩) → P h) (h : Fin H) : P h := by
  suffices ∀ n, ∀ h : Fin H, H - 1 - h.1 = n → P h from this (H - 1 - h.1) h rfl
  intro n; induction n with
  | zero => exact fun h _ ↦ step h fun hlt ↦ absurd hlt (by omega)
  | succ n ih => exact fun h _ ↦ step h fun hlt ↦ ih ⟨h.1 + 1, hlt⟩ (by simp; omega)

section PrimalDual
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H : ℕ}

/-- MEX empirical Bellman optimality loss `\mathcal{L}_t(f)`. -/
noncomputable def mexEmpiricalLoss [Nonempty A] (M : EpisodicMDP S A H)
    (Qcal : Fin H → Set (S × A → ℝ)) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) : ℝ :=
  ∑ h : Fin H,
    (((D h).map (fun ξ ↦ (M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) ^ 2)).sum -
      sInf ((fun g_h : S × A → ℝ ↦
        ((D h).map (fun ξ ↦ (M.r h ξ.1 + nextGreedyVal f h ξ.2 - g_h ξ.1) ^ 2)).sum) '' Qcal h))
theorem mexEmpiricalLoss_def [Nonempty A] (M : EpisodicMDP S A H)
    (Qcal : Fin H → Set (S × A → ℝ)) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) : mexEmpiricalLoss M Qcal D f = ∑ h : Fin H,
      (((D h).map (fun ξ ↦ (M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) ^ 2)).sum -
        sInf ((fun g_h : S × A → ℝ ↦
          ((D h).map (fun ξ ↦ (M.r h ξ.1 + nextGreedyVal f h ξ.2 - g_h ξ.1) ^ 2)).sum) ''
            Qcal h)) := by rfl

/-- Model-free MEX optimistic objective. -/
noncomputable def mexObjective [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) : ℝ := greedyVInit H ρ f - α * mexEmpiricalLoss M Qcal D f
theorem mexObjective_def [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S)) :
    mexObjective M ρ Qcal α D = fun f ↦ greedyVInit H ρ f - α * mexEmpiricalLoss M Qcal D f := by
  rfl
@[simp, grind =] theorem mexObjective_apply [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) :
    mexObjective M ρ Qcal α D f = greedyVInit H ρ f - α * mexEmpiricalLoss M Qcal D f := by rfl

/-- Exact Bellman optimality constraint feasibility for a candidate `Q`-profile `f`. -/
def IsBellmanOptFeasible [Nonempty A] (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ) : Prop :=
  ∀ h sa, f h sa = M.r h sa + ∫ s', nextGreedyVal f h s' ∂(M.P h sa)
theorem isBellmanOptFeasible_def [Nonempty A] (M : EpisodicMDP S A H)
    (f : Fin H → S × A → ℝ) : IsBellmanOptFeasible M f =
      ∀ h sa, f h sa = M.r h sa + ∫ s', nextGreedyVal f h s' ∂(M.P h sa) := by rfl
@[simp, grind =] theorem isBellmanOptFeasible_iff [Nonempty A] (M : EpisodicMDP S A H)
    {f : Fin H → S × A → ℝ} : IsBellmanOptFeasible M f ↔
      ∀ h sa, f h sa = M.r h sa + ∫ s', nextGreedyVal f h s' ∂(M.P h sa) := Iff.rfl

theorem isBellmanOptFeasible_episodicOptQVal [Nonempty A] (M : EpisodicMDP S A H) :
    IsBellmanOptFeasible M (episodicOptQVal M) := by
  intro h sa; rw [episodicOptQVal_apply]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  rw [nextGreedyVal_apply]; split_ifs with hlt
  · rw [show h.succ = (⟨h.1 + 1, hlt⟩ : Fin H).castSucc by ext; rfl, episodicOptVVal_castSucc,
      greedyVStage_apply]
  · rw [show h.succ = Fin.last H by ext; change h.1 + 1 = H; omega, episodicOptVVal_last]

/-- Unique feasibility of `Q^\star` for the population Bellman optimality program. -/
theorem eq_episodicOptQVal_of_isBellmanOptFeasible [Nonempty A] (M : EpisodicMDP S A H)
    {f : Fin H → S × A → ℝ} (hf : IsBellmanOptFeasible M f) : f = episodicOptQVal M := by
  ext h sa; refine congr_fun (fin_backward_ind (P := fun h ↦ f h = episodicOptQVal M h)
    (fun h ih ↦ ?_) h) sa
  ext sa; rw [hf h sa, isBellmanOptFeasible_episodicOptQVal M h sa]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  rw [nextGreedyVal_apply, nextGreedyVal_apply]; split_ifs with hlt
  · simp [greedyVStage_apply, ih hlt]
  · rfl

/-- Exact Bellman consistency constraint feasibility for `(f, π)`. -/
def IsBellmanConsistFeasible (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) : Prop := ∀ h sa, f h sa = episodicBellmanOp M π f h sa
theorem isBellmanConsistFeasible_def (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) :
    IsBellmanConsistFeasible M f π = ∀ h sa, f h sa = episodicBellmanOp M π f h sa := by rfl
@[simp, grind =] theorem isBellmanConsistFeasible_iff (M : EpisodicMDP S A H)
    {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ} :
    IsBellmanConsistFeasible M f π ↔ ∀ h sa, f h sa = episodicBellmanOp M π f h sa := Iff.rfl

theorem isBellmanConsistFeasible_episodicQVal (M : EpisodicMDP S A H) (π : Fin H → S → A → ℝ) :
    IsBellmanConsistFeasible M (episodicQVal M π) π :=
  fun h sa ↦ congr_fun (congr_fun (episodicQVal_eq_episodicBellmanOp M π) h) sa

/-- Unique feasibility of `Q^\pi` for the Bellman consistency program at policy `π`. -/
theorem eq_episodicQVal_of_isBellmanConsistFeasible (M : EpisodicMDP S A H)
    {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ}
    (hf : IsBellmanConsistFeasible M f π) : f = episodicQVal M π := by
  ext h sa; refine congr_fun (fin_backward_ind (P := fun h ↦ f h = episodicQVal M π h)
    (fun h ih ↦ ?_) h) sa
  ext sa; rw [hf h sa, isBellmanConsistFeasible_episodicQVal M π h sa,
    episodicBellmanOp_apply, episodicBellmanOp_apply]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  rw [nextStageVal_apply, nextStageVal_apply]; split_ifs with hlt
  · simp [proxyVStage_apply, ih hlt]
  · rfl

/-- Population regularized Lagrangian of MEX over dual variable sets `Lcal_h`. -/
noncomputable def mexPopLagrangian [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Lcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) : ℝ :=
  greedyVInit H ρ f + ∑ h : Fin H, sInf ((fun lam_h : S × A → ℝ ↦
    ∫ ξ, (lam_h ξ.1 * (M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) +
      (β / 2) * (lam_h ξ.1) ^ 2) ∂(D_pop h)) '' Lcal h)
theorem mexPopLagrangian_def [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Lcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) : mexPopLagrangian M ρ D_pop Lcal β f =
      greedyVInit H ρ f + ∑ h : Fin H, sInf ((fun lam_h : S × A → ℝ ↦
        ∫ ξ, (lam_h ξ.1 * (M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) +
          (β / 2) * (lam_h ξ.1) ^ 2) ∂(D_pop h)) '' Lcal h) := by rfl

/-- Reparameterized population MEX objective over `g_h ∈ Qcal_h`. -/
noncomputable def mexPopReparamObj [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) : ℝ :=
  greedyVInit H ρ f - ∑ h : Fin H, (1 / (2 * β)) * sSup ((fun g_h : S × A → ℝ ↦
    ∫ ξ, ((M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) ^ 2 -
      (M.r h ξ.1 + nextGreedyVal f h ξ.2 - g_h ξ.1) ^ 2) ∂(D_pop h)) '' Qcal h)
theorem mexPopReparamObj_def [Nonempty A] (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) : mexPopReparamObj M ρ D_pop Qcal β f =
      greedyVInit H ρ f - ∑ h : Fin H, (1 / (2 * β)) * sSup ((fun g_h : S × A → ℝ ↦
        ∫ ξ, ((M.r h ξ.1 + nextGreedyVal f h ξ.2 - f h ξ.1) ^ 2 -
          (M.r h ξ.1 + nextGreedyVal f h ξ.2 - g_h ξ.1) ^ 2) ∂(D_pop h)) '' Qcal h) := by rfl

/-- Under `dualReparameterization` (`β > 0`), `mexPopLagrangian` equals `mexPopReparamObj`. -/
theorem mexPopLagrangian_eq_mexPopReparamObj [Nonempty A] (M : EpisodicMDP S A H)
    (ρ : Measure S) (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ))
    {β : ℝ} (hβ : 0 < β) (f : Fin H → S × A → ℝ) :
    mexPopLagrangian M ρ D_pop
      (fun h ↦ (fun g_h sa ↦ dualReparameterization β (f h sa) (g_h sa)) '' Qcal h) β f =
      mexPopReparamObj M ρ D_pop Qcal β f := by
  rw [mexPopLagrangian_def, mexPopReparamObj_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Set.image_image]
  refine sInf_image_neg_mul_eq (Qcal h) _ _ (by positivity) fun g_h ↦ ?_
  have h_pt := fun ξ : (S × A) × S ↦ dualReparameterization_quad_eq hβ.ne'
    (M.r h ξ.1 + nextGreedyVal f h ξ.2) (f h ξ.1) (g_h ξ.1)
  simp_rw [h_pt]; exact integral_const_mul _ _

/-- Population regularized Lagrangian of VAC over dual variable sets `Lcal_h`. -/
noncomputable def vacPopLagrangian (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Lcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : ℝ :=
  proxyVInit H ρ f π + ∑ h : Fin H, sInf ((fun lam_h : S × A → ℝ ↦
    ∫ ξ, (∑ a' : A, stageNextPolicy π h ξ.2 a' *
      (lam_h ξ.1 * episodicTDResidual M f f h ξ a' + (β / 2) * (lam_h ξ.1) ^ 2))
        ∂(D_pop h)) '' Lcal h)
theorem vacPopLagrangian_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Lcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : vacPopLagrangian M ρ D_pop Lcal β f π =
      proxyVInit H ρ f π + ∑ h : Fin H, sInf ((fun lam_h : S × A → ℝ ↦
        ∫ ξ, (∑ a' : A, stageNextPolicy π h ξ.2 a' *
          (lam_h ξ.1 * episodicTDResidual M f f h ξ a' + (β / 2) * (lam_h ξ.1) ^ 2))
            ∂(D_pop h)) '' Lcal h) := by rfl

/-- Reparameterized population VAC objective over `g_h ∈ Qcal_h`. -/
noncomputable def vacPopReparamObj (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : ℝ :=
  proxyVInit H ρ f π - ∑ h : Fin H, (1 / (2 * β)) * sSup ((fun g_h : S × A → ℝ ↦
    ∫ ξ, (∑ a' : A, stageNextPolicy π h ξ.2 a' *
      (episodicTDResidual M f f h ξ a' ^ 2 -
        (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
          g_h ξ.1) ^ 2)) ∂(D_pop h)) '' Qcal h)
theorem vacPopReparamObj_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ)) (β : ℝ)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : vacPopReparamObj M ρ D_pop Qcal β f π =
      proxyVInit H ρ f π - ∑ h : Fin H, (1 / (2 * β)) * sSup ((fun g_h : S × A → ℝ ↦
        ∫ ξ, (∑ a' : A, stageNextPolicy π h ξ.2 a' *
          (episodicTDResidual M f f h ξ a' ^ 2 -
            (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
              g_h ξ.1) ^ 2)) ∂(D_pop h)) '' Qcal h) := by rfl

/-- Under `dualReparameterization` (`β > 0`), `vacPopLagrangian` equals `vacPopReparamObj`. -/
theorem vacPopLagrangian_eq_vacPopReparamObj (M : EpisodicMDP S A H) (ρ : Measure S)
    (D_pop : Fin H → Measure ((S × A) × S)) (Qcal : Fin H → Set (S × A → ℝ))
    {β : ℝ} (hβ : 0 < β) (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) :
    vacPopLagrangian M ρ D_pop
      (fun h ↦ (fun g_h sa ↦ dualReparameterization β (f h sa) (g_h sa)) '' Qcal h) β f π =
      vacPopReparamObj M ρ D_pop Qcal β f π := by
  rw [vacPopLagrangian_def, vacPopReparamObj_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Set.image_image]
  refine sInf_image_neg_mul_eq (Qcal h) _ _ (by positivity) fun g_h ↦ ?_
  have h_pt : ∀ ξ : (S × A) × S,
      (∑ a' : A, stageNextPolicy π h ξ.2 a' *
        (dualReparameterization β (f h ξ.1) (g_h ξ.1) * episodicTDResidual M f f h ξ a' +
          (β / 2) * dualReparameterization β (f h ξ.1) (g_h ξ.1) ^ 2)) =
      -(1 / (2 * β)) * ∑ a' : A, stageNextPolicy π h ξ.2 a' *
        (episodicTDResidual M f f h ξ a' ^ 2 -
          (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
            g_h ξ.1) ^ 2) := fun ξ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    let δ := M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0)
    have hq := dualReparameterization_quad_eq hβ.ne' δ (f h ξ.1) (g_h ξ.1)
    rw [episodicTDResidual_apply]
    change stageNextPolicy π h ξ.2 a' *
        (dualReparameterization β (f h ξ.1) (g_h ξ.1) * (δ - f h ξ.1) +
          (β / 2) * dualReparameterization β (f h ξ.1) (g_h ξ.1) ^ 2) =
      -(1 / (2 * β)) * (stageNextPolicy π h ξ.2 a' * ((δ - f h ξ.1) ^ 2 - (δ - g_h ξ.1) ^ 2))
    rw [hq]; ring
  simp_rw [h_pt]; exact integral_const_mul _ _

end PrimalDual

/-! ### 6. Online Value-Incentivized Actor-Critic Loss, Bellman Error, and Protocol -/

section OnlineVAC
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H : ℕ}

theorem episodicTDResidual_bellmanOp (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) (h : Fin H) (ξ : (S × A) × S) (a' : A) :
    episodicTDResidual M f (episodicBellmanOp M π f) h ξ a' =
      (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        ∫ s', nextStageVal f π h s' ∂(M.P h ξ.1) := by
  simp only [episodicTDResidual_apply, episodicBellmanOp_apply]; ring

theorem episodicTDResidual_sub_bellmanOp (M : EpisodicMDP S A H)
    (f f' : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (ξ : (S × A) × S) (a' : A) :
    episodicTDResidual M f f' h ξ a' - episodicTDResidual M f (episodicBellmanOp M π f) h ξ a' =
      episodicBellmanOp M π f h ξ.1 - f' h ξ.1 := by
  simp only [episodicTDResidual_apply, episodicBellmanOp_apply]; ring

/-- Expected TD residual over `s' \sim P_h(\cdot | s, a)` and `a' \sim π_{h+1}(\cdot | s')`
equals `(\mathbb{P}^\pi_h f)(s, a) - f_h(s, a)`. -/
theorem integral_sum_stageNextPolicy_mul_episodicTDResidual [Nonempty A]
    (M : EpisodicMDP S A H) {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ}
    (hf_meas : ∀ h, Measurable (f h)) (hf_bdd : ∃ C, ∀ h sa, |f h sa| ≤ C)
    (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) :
    (∫ s', (∑ a' : A, stageNextPolicy π h s' a' *
        episodicTDResidual M f f h (sa, s') a') ∂(M.P h sa)) =
      episodicBellmanOp M π f h sa - f h sa := by
  have h_sum : ∀ s' : S,
      (∑ a' : A, stageNextPolicy π h s' a' * episodicTDResidual M f f h (sa, s') a') =
        (M.r h sa - f h sa) + nextStageVal f π h s' := fun s' ↦ by
    have hpol := isStagePolicy_stageNextPolicy hπ h
    rw [show (∑ a' : A, stageNextPolicy π h s' a' * episodicTDResidual M f f h (sa, s') a') =
      (∑ a' : A, stageNextPolicy π h s' a' * (M.r h sa - f h sa)) +
        ∑ a' : A, stageNextPolicy π h s' a' *
          (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a' _ ↦ by rw [episodicTDResidual_apply]; ring,
      ← Finset.sum_mul, hpol.sum_eq_one s', one_mul, sum_stageNextPolicy_mul_eq_nextStageVal]
  simp_rw [h_sum]; obtain ⟨C, hC⟩ := hf_bdd
  have hint_nsv := integrable_of_abs_le (measurable_nextStageVal hf_meas hπ h) (max C 0)
    (μ := M.P h sa) (abs_nextStageVal_le hπ (le_max_right C 0)
      (fun h' sa' ↦ (hC h' sa').trans (le_max_left C 0)) h)
  rw [integral_add (integrable_const _) hint_nsv, integral_const, probReal_univ, one_smul,
    episodicBellmanOp_apply]; ring

/-- Pointwise squared Bellman error `\ell_h(f, s, a, π)`. -/
noncomputable def episodicSqBellmanErr (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (h : Fin H) (sa : S × A) (π : Fin H → S → A → ℝ) : ℝ :=
  (episodicBellmanOp M π f h sa - f h sa) ^ 2
theorem episodicSqBellmanErr_def (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ) :
    episodicSqBellmanErr M f = fun h sa π ↦ (episodicBellmanOp M π f h sa - f h sa) ^ 2 := by rfl
@[simp, grind =] theorem episodicSqBellmanErr_apply (M : EpisodicMDP S A H)
    (f : Fin H → S × A → ℝ) (h : Fin H) (sa : S × A) (π : Fin H → S → A → ℝ) :
    episodicSqBellmanErr M f h sa π = (episodicBellmanOp M π f h sa - f h sa) ^ 2 := by rfl
theorem episodicSqBellmanErr_nonneg (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (h : Fin H) (sa : S × A) (π : Fin H → S → A → ℝ) :
    0 ≤ episodicSqBellmanErr M f h sa π := by rw [episodicSqBellmanErr_apply]; exact sq_nonneg _

/-- Per-sample excess squared TD loss `X_{f, π, h}(ξ)`. -/
noncomputable def episodicExcessLossSample (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) (h : Fin H) (ξ : (S × A) × S) : ℝ :=
  ∑ a' : A, stageNextPolicy π h ξ.2 a' * (episodicTDResidual M f f h ξ a' ^ 2 -
    episodicTDResidual M f (episodicBellmanOp M π f) h ξ a' ^ 2)
theorem episodicExcessLossSample_def (M : EpisodicMDP S A H) (f : Fin H → S × A → ℝ)
    (π : Fin H → S → A → ℝ) : episodicExcessLossSample M f π = fun h ξ ↦
      ∑ a' : A, stageNextPolicy π h ξ.2 a' * (episodicTDResidual M f f h ξ a' ^ 2 -
        episodicTDResidual M f (episodicBellmanOp M π f) h ξ a' ^ 2) := by rfl
@[simp, grind =] theorem episodicExcessLossSample_apply (M : EpisodicMDP S A H)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (ξ : (S × A) × S) :
    episodicExcessLossSample M f π h ξ =
      ∑ a' : A, stageNextPolicy π h ξ.2 a' * (episodicTDResidual M f f h ξ a' ^ 2 -
        episodicTDResidual M f (episodicBellmanOp M π f) h ξ a' ^ 2) := by rfl

/-- Exact algebraic factorization of `episodicExcessLossSample`. -/
theorem episodicExcessLossSample_eq_mul [Nonempty A] (M : EpisodicMDP S A H)
    (f : Fin H → S × A → ℝ) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (sa : S × A) (s' : S) :
    episodicExcessLossSample M f π h (sa, s') = (episodicBellmanOp M π f h sa - f h sa) *
      ((episodicBellmanOp M π f h sa - f h sa) +
        2 * (nextStageVal f π h s' - ∫ s'', nextStageVal f π h s'' ∂(M.P h sa))) := by
  let Δ := episodicBellmanOp M π f h sa - f h sa
  let μ_nsv := ∫ s'', nextStageVal f π h s'' ∂(M.P h sa)
  have hpol := isStagePolicy_stageNextPolicy hπ h
  have h_term : ∀ a' : A,
      episodicTDResidual M f f h (sa, s') a' ^ 2 -
        episodicTDResidual M f (episodicBellmanOp M π f) h (sa, s') a' ^ 2 =
      Δ ^ 2 + 2 * Δ *
        ((if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0) - μ_nsv) := fun a' ↦ by
    have hdiff := episodicTDResidual_sub_bellmanOp M f f π h (sa, s') a'
    have hbell := episodicTDResidual_bellmanOp M f π h (sa, s') a'
    have hl1 : episodicTDResidual M f f h (sa, s') a' =
        Δ + ((if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0) - μ_nsv) := by linarith
    rw [hl1, hbell]; ring
  rw [episodicExcessLossSample_apply]; simp_rw [h_term]
  rw [show (∑ a' : A, stageNextPolicy π h s' a' * (Δ ^ 2 + 2 * Δ *
          ((if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0) - μ_nsv))) =
      (∑ a' : A, stageNextPolicy π h s' a' * (Δ ^ 2 - 2 * Δ * μ_nsv)) +
        2 * Δ * ∑ a' : A, stageNextPolicy π h s' a' *
          (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (s', a') else 0) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_mul, hpol.sum_eq_one s', one_mul, sum_stageNextPolicy_mul_eq_nextStageVal]
  ring

/-- Conditional expectation of `X_{f, π, h}((s, a), s')` over `s' \sim P_h(\cdot | s, a)` equals
`\ell_h(f, s, a, π)`. -/
theorem integral_episodicExcessLossSample [Nonempty A] (M : EpisodicMDP S A H)
    {f : Fin H → S × A → ℝ} {π : Fin H → S → A → ℝ} (hf_meas : ∀ h, Measurable (f h))
    (hf_bdd : ∃ C, ∀ h sa, |f h sa| ≤ C) (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) :
    ∫ s', episodicExcessLossSample M f π h (sa, s') ∂(M.P h sa) =
      episodicSqBellmanErr M f h sa π := by
  simp_rw [episodicExcessLossSample_eq_mul M f hπ h sa]; obtain ⟨C, hC⟩ := hf_bdd
  have hint_nsv := integrable_of_abs_le (measurable_nextStageVal hf_meas hπ h) (max C 0)
    (μ := M.P h sa) (abs_nextStageVal_le hπ (le_max_right C 0)
      (fun h' sa' ↦ (hC h' sa').trans (le_max_left C 0)) h)
  let Δ := episodicBellmanOp M π f h sa - f h sa
  let μ_nsv := ∫ s'', nextStageVal f π h s'' ∂(M.P h sa)
  have h1 : Integrable (fun s' ↦ 2 * (nextStageVal f π h s' - μ_nsv)) (M.P h sa) :=
    (hint_nsv.sub (integrable_const μ_nsv)).const_mul 2
  have h2 : ∫ s', (Δ + 2 * (nextStageVal f π h s' - μ_nsv)) ∂(M.P h sa) = Δ := by
    rw [integral_add (integrable_const Δ) h1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hint_nsv (integrable_const μ_nsv), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  change ∫ s', Δ * (Δ + 2 * (nextStageVal f π h s' - μ_nsv)) ∂(M.P h sa) =
    episodicSqBellmanErr M f h sa π
  rw [integral_const_mul, h2, episodicSqBellmanErr_apply]; ring

/-- Stage-`h` empirical VAC loss `\mathcal{L}_{t, h}(f, π)` on transition dataset `D_h`. -/
noncomputable def episodicStageLoss (M : EpisodicMDP S A H) (Qcal_h : Set (S × A → ℝ))
    (D_h : List ((S × A) × S)) (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) : ℝ :=
  (D_h.map (fun ξ ↦ ∑ a' : A,
      stageNextPolicy π h ξ.2 a' * episodicTDResidual M f f h ξ a' ^ 2)).sum -
    sInf ((fun g_h : S × A → ℝ ↦ (D_h.map (fun ξ ↦ ∑ a' : A, stageNextPolicy π h ξ.2 a' *
      (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        g_h ξ.1) ^ 2)).sum) '' Qcal_h)
theorem episodicStageLoss_def (M : EpisodicMDP S A H) (Qcal_h : Set (S × A → ℝ))
    (D_h : List ((S × A) × S)) (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) :
    episodicStageLoss M Qcal_h D_h f π h =
      (D_h.map (fun ξ ↦ ∑ a' : A,
          stageNextPolicy π h ξ.2 a' * episodicTDResidual M f f h ξ a' ^ 2)).sum -
        sInf ((fun g_h : S × A → ℝ ↦ (D_h.map (fun ξ ↦ ∑ a' : A, stageNextPolicy π h ξ.2 a' *
          (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
            g_h ξ.1) ^ 2)).sum) '' Qcal_h) := by rfl

/-- Terminal-stage simplification of the next-action expectation in `episodicStageLoss`. -/
theorem sum_stageNextPolicy_sq_eq_of_not_lt [Nonempty A] (M : EpisodicMDP S A H)
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) {h : Fin H}
    (h_term : ¬ h.1 + 1 < H) (g_h : S × A → ℝ) (ξ : (S × A) × S) :
    (∑ a' : A, stageNextPolicy π h ξ.2 a' *
      (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        g_h ξ.1) ^ 2) = (M.r h ξ.1 - g_h ξ.1) ^ 2 := by
  simp [h_term, Fintype.card_ne_zero]

private theorem list_sum_nonneg_of_forall {α : Type*} (l : List α) (w : α → ℝ)
    (hw : ∀ x ∈ l, 0 ≤ w x) : 0 ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    exact add_nonneg (hw hd List.mem_cons_self) (ih fun x hx ↦ hw x (List.mem_cons_of_mem hd hx))

/-- Under Bellman completeness `(episodicBellmanOp M π f h ∈ Qcal_h)`, the empirical sum of
`episodicExcessLossSample` is bounded above by `episodicStageLoss`. -/
theorem sum_episodicExcessLossSample_le_episodicStageLoss [Nonempty A]
    (M : EpisodicMDP S A H) (Qcal_h : Set (S × A → ℝ)) (D_h : List ((S × A) × S))
    (f : Fin H → S × A → ℝ) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (hcomp : episodicBellmanOp M π f h ∈ Qcal_h) :
    (D_h.map (episodicExcessLossSample M f π h)).sum ≤ episodicStageLoss M Qcal_h D_h f π h := by
  have hpol := isStagePolicy_stageNextPolicy hπ h
  let S_fn : (S × A → ℝ) → ℝ := fun g_h ↦ (D_h.map (fun ξ ↦ ∑ a' : A, stageNextPolicy π h ξ.2 a' *
    (M.r h ξ.1 + (if hlt : h.1 + 1 < H then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
      g_h ξ.1) ^ 2)).sum
  have h_split : (D_h.map (episodicExcessLossSample M f π h)).sum =
      S_fn (f h) - S_fn (episodicBellmanOp M π f h) := by
    dsimp only [S_fn]; induction D_h with
    | nil => simp
    | cons ξ tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, episodicExcessLossSample_apply,
        episodicTDResidual_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have h_loss : episodicStageLoss M Qcal_h D_h f π h = S_fn (f h) - sInf (S_fn '' Qcal_h) := by
    rw [episodicStageLoss_def]; simp_rw [episodicTDResidual_apply]; rfl
  rw [h_split, h_loss]
  have hbdd : BddBelow (S_fn '' Qcal_h) := ⟨0, by
    rintro _ ⟨g_h, _, rfl⟩
    exact list_sum_nonneg_of_forall D_h _ fun ξ _ ↦
      Finset.sum_nonneg fun a' _ ↦ mul_nonneg (hpol.nonneg ξ.2 a') (sq_nonneg _)⟩
  linarith [csInf_le hbdd ⟨episodicBellmanOp M π f h, hcomp, rfl⟩]

/-- Total empirical VAC loss `\mathcal{L}_t(f, π) = ∑_{h=1}^H \mathcal{L}_{t, h}(f, π)`. -/
noncomputable def episodicEmpiricalLoss (M : EpisodicMDP S A H)
    (Qcal : Fin H → Set (S × A → ℝ)) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : ℝ :=
  ∑ h : Fin H, episodicStageLoss M (Qcal h) (D h) f π h
theorem episodicEmpiricalLoss_def (M : EpisodicMDP S A H) (Qcal : Fin H → Set (S × A → ℝ))
    (D : Fin H → List ((S × A) × S)) : episodicEmpiricalLoss M Qcal D =
      fun f π ↦ ∑ h : Fin H, episodicStageLoss M (Qcal h) (D h) f π h := by rfl
@[simp, grind =] theorem episodicEmpiricalLoss_apply (M : EpisodicMDP S A H)
    (Qcal : Fin H → Set (S × A → ℝ)) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : episodicEmpiricalLoss M Qcal D f π =
      ∑ h : Fin H, episodicStageLoss M (Qcal h) (D h) f π h := by rfl

/-- Sample-based VAC objective `V^\pi_f(ρ) - α \mathcal{L}_t(f, π)` maximized in online VAC. -/
noncomputable def episodicVACObjective (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : ℝ :=
  proxyVInit H ρ f π - α * episodicEmpiricalLoss M Qcal D f π
theorem episodicVACObjective_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S)) :
    episodicVACObjective M ρ Qcal α D =
      fun f π ↦ proxyVInit H ρ f π - α * episodicEmpiricalLoss M Qcal D f π := by rfl
@[simp, grind =] theorem episodicVACObjective_apply (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (α : ℝ) (D : Fin H → List ((S × A) × S))
    (f : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) : episodicVACObjective M ρ Qcal α D f π =
      proxyVInit H ρ f π - α * episodicEmpiricalLoss M Qcal D f π := by rfl

/-- Measure-theoretic online interaction protocol of Value-Incentivized Actor-Critic over `T`
episodes on a filtered probability space `(Ω, ℱ, μ)`. -/
structure EpisodicVACRun (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) (α : ℝ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) where
  /-- The underlying sample space measure `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Critic sequence `f_t` for episodes `t = 0, …, T - 1`. -/
  f : ℕ → Ω → Fin H → S × A → ℝ
  /-- Actor policy sequence `π_t` for episodes `t = 0, …, T - 1`. -/
  π : ℕ → Ω → Fin H → S → A → ℝ
  /-- Collected transition tuples `ξ_{t, h} = ((s_{t, h}, a_{t, h}), s_{t, h+1})`. -/
  ξ : ℕ → Fin H → Ω → (S × A) × S
  /-- Each critic iterate `f_t` belongs to `∏_{h} Qcal_h`. -/
  f_mem : ∀ t < T, ∀ ω, f t ω ∈ Set.pi Set.univ Qcal
  /-- Each actor iterate `π_t` belongs to `∏_{h} Pcal_h`. -/
  π_mem : ∀ t < T, ∀ ω, π t ω ∈ Set.pi Set.univ Pcal
  /-- Each `(f_t, π_t)` maximizes the empirical VAC objective over `Qcal × Pcal` given the
  historical dataset collected during episodes `0, …, t - 1`. -/
  maximizes : ∀ t < T, ∀ ω, ∀ f' ∈ Set.pi Set.univ Qcal, ∀ π' ∈ Set.pi Set.univ Pcal,
    episodicVACObjective M ρ Qcal α (fun h ↦ List.ofFn (fun i : Fin t ↦ ξ i.1 h ω)) f' π' ≤
      episodicVACObjective M ρ Qcal α (fun h ↦ List.ofFn (fun i : Fin t ↦ ξ i.1 h ω))
        (f t ω) (π t ω)
  /-- Transition tuple `ξ_{t, h}` collected in episode `t` is `ℱ (t + 1)`-measurable. -/
  measurable_ξ : ∀ t < T, ∀ h, Measurable[ℱ (t + 1)] (ξ t h)
  /-- Stage visitation expectations under `π_t` are `ℱ t`-strongly measurable. -/
  adapted_visitation : ∀ t (ht : t < T) (h : Fin H) (g : S × A → ℝ),
    Measurable g → (∃ C, ∀ sa, |g sa| ≤ C) → StronglyMeasurable[ℱ t] (fun ω ↦
      ∫ sa, g sa ∂(episodicVisitationMeasure M ρ (π t ω) (hPcal_sub (π_mem t ht ω)) h))
  /-- Conditional expectation of `g(ξ_{t, h})` given `ℱ t` equals its expectation under the
  Markov rollout transition law `d^{\pi_t}_{\rho, h} ⊗ₘ P_h`. -/
  condExp_ξ : ∀ t (ht : t < T) (h : Fin H) (g : (S × A) × S → ℝ),
    Measurable g → (∃ C, ∀ x, |g x| ≤ C) → μ[fun ω ↦ g (ξ t h ω) | ℱ t] =ᵐ[μ] fun ω ↦
      ∫ x, g x ∂((episodicVisitationMeasure M ρ (π t ω) (hPcal_sub (π_mem t ht ω)) h) ⊗ₘ M.P h)

/-- Optimism inequality for any comparator `(f⋆, π̃) ∈ Qcal × Pcal` along an `EpisodicVACRun`. -/
theorem EpisodicVACRun.proxyVInit_sub_le {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π} {α : ℝ} {T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {f_star : Fin H → S × A → ℝ} (hf_star : f_star ∈ Set.pi Set.univ Qcal)
    {π_tilde : Fin H → S → A → ℝ} (hπ_tilde : π_tilde ∈ Set.pi Set.univ Pcal)
    {t : ℕ} (ht : t < T) (ω : Ω) :
    proxyVInit H ρ f_star π_tilde - proxyVInit H ρ (run.f t ω) (run.π t ω) ≤
      α * (episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) f_star π_tilde -
        episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω)) := by
  have hmax := run.maximizes t ht ω f_star hf_star π_tilde hπ_tilde
  simp only [episodicVACObjective_apply] at hmax; linarith

end OnlineVAC

end Papers.arxiv_2506_22401
