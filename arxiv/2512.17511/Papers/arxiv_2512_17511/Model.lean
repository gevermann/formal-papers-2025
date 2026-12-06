module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Absorbing Markov Decision Processes: Control Model, Policies, and Occupancy Measures

This module formalizes the Markov control model and occupancy-measure framework of Section 2 of
`arXiv:2512.17511`:
- `AbsorbingMDP X A d`: discrete-time Markov decision process on a measurable state space `X`
  and compact Borel action space `A`, with admissible state-action set `K`, measurable selector
  `θ`, transition Markov kernel `Q`, initial probability law `η`, bounded measurable reward
  `r : X × A → (Fin d → ℝ)`, and absorbing measurable set `Δ ⊆ X`;
- policies `Policy` (`Π`), randomized stationary policies `StationaryPolicy` (`𝕊`), chattering
  stationary policies `ChatteringPolicy` (`ℂ_p`), deterministic stationary policies
  `DeterministicPolicy` (`𝔻`), and finite mixtures of deterministic stationary policies
  (`IsFiniteMixtureOfOrder`, `IsFiniteMixture`);
- canonical strategic probability measure `strategicMeasure M π` on `ℕ → X × A` constructed via
  Ionescu-Tulcea (`ProbabilityTheory.Kernel.trajMeasure`), first entrance time `absorbingTime`,
  `IsAbsorbing` (`Δ`-absorbing) and `IsUniformlyAbsorbing` (uniformly `Δ`-absorbing) conditions;
- occupancy measures `occupancyMeasure M π`, occupancy sets `occupancySet` (`𝒪`) and
  `signedOccupancySet`, characteristic equation solutions `characteristicSet` (`𝒞`),
  `Q I_{Δ^c}`-invariant signed measures `IsKernelInvariant`, and performance vector
  `performanceVec` (`ℛ`).

## Main declarations

- `Papers.arxiv_2512_17511.AbsorbingMDP`: absorbing Markov control model structure.
- `Papers.arxiv_2512_17511.History`, `Papers.arxiv_2512_17511.Policy`,
  `Papers.arxiv_2512_17511.StationaryPolicy`, `Papers.arxiv_2512_17511.ChatteringPolicy`,
  `Papers.arxiv_2512_17511.DeterministicPolicy`: policy classes `Π`, `𝕊`, `ℂ_p`, `𝔻`.
- `Papers.arxiv_2512_17511.strategicMeasure`: Ionescu-Tulcea trajectory probability law `ℙ_π`.
- `Papers.arxiv_2512_17511.absorbingTime`, `Papers.arxiv_2512_17511.IsAbsorbing`,
  `Papers.arxiv_2512_17511.IsUniformlyAbsorbing`: entrance time `T_Δ` and absorption regimes.
- `Papers.arxiv_2512_17511.occupancyMeasure`, `Papers.arxiv_2512_17511.occupancySet`,
  `Papers.arxiv_2512_17511.signedOccupancySet`, `Papers.arxiv_2512_17511.characteristicSet`,
  `Papers.arxiv_2512_17511.IsKernelInvariant`, `Papers.arxiv_2512_17511.performanceVec`.

## Source correspondence

- Section 2.1: `AbsorbingMDP`, `History`, `Policy`, `StationaryPolicy`,
  `ChatteringPolicy`, `DeterministicPolicy`, `strategicMeasure`.
- Section 2.2: `absorbingTime`, `IsAbsorbing`,
  `IsUniformlyAbsorbing`, `occupancyMeasure`, `occupancySet`, `IsFiniteMixtureOfOrder`,
  `IsFiniteMixture`, `characteristicSet`, `IsKernelInvariant`, `performanceVec`.

## Formalization Notes

None.
-/

public section

open Filter MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section ControlModel

/-- A discrete-time Markov control model `M = (X, A, {A(x)}, Q, η, r)` with absorbing set `Δ`
satisfying the measurability conditions `(M.1)` and `(M.2)` and the absorption invariance
conditions on `Δ`. -/
structure AbsorbingMDP (X A : Type*) [MeasurableSpace X] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [CompactSpace A] (d : ℕ) where
  /-- Set `K ⊆ X × A` of feasible state-action pairs. -/
  admissible : Set (X × A)
  /-- Condition `(M.1)`: `K` is measurable in `X × A`. -/
  measurableSet_admissible : MeasurableSet admissible
  /-- Condition `(M.2)`: existence of a measurable selector whose graph lies in `K`. -/
  exists_measurable_selector : ∃ θ : X → A, Measurable θ ∧ ∀ x, (x, θ x) ∈ admissible
  /-- Transition stochastic kernel `Q` on `X` given `X × A`. -/
  transition : Kernel (X × A) X
  /-- `Q` is a Markov kernel. -/
  isMarkovKernel_transition : IsMarkovKernel transition
  /-- Initial probability distribution `η` on `X`. -/
  initial : Measure X
  /-- `η` is a probability measure. -/
  isProbabilityMeasure_initial : IsProbabilityMeasure initial
  /-- Bounded measurable `d`-dimensional reward function `r : X × A → ℝ^d`. -/
  reward : X × A → (Fin d → ℝ)
  /-- Measurability of `r`. -/
  measurable_reward : Measurable reward
  /-- Uniform boundedness of `r`. -/
  bounded_reward : ∃ B : ℝ, ∀ p : X × A, ‖reward p‖ ≤ B
  /-- Absorbing measurable subset `Δ ⊆ X`. -/
  absorbingSet : Set X
  /-- Measurability of `Δ`. -/
  measurableSet_absorbingSet : MeasurableSet absorbingSet
  /-- Absorption invariance: `Q(Δ | x, a) = 1` whenever `x ∈ Δ`. -/
  transition_absorbingSet_of_mem : ∀ x ∈ absorbingSet, ∀ a : A, transition (x, a) absorbingSet = 1
  /-- Zero reward in `Δ`: `r(x, a) = 0` whenever `x ∈ Δ`. -/
  reward_of_mem_absorbingSet : ∀ x ∈ absorbingSet, ∀ a : A, reward (x, a) = 0

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

instance instIsMarkovKernelTransition (M : AbsorbingMDP X A d) :
    IsMarkovKernel M.transition :=
  M.isMarkovKernel_transition

instance instIsProbabilityMeasureInitial (M : AbsorbingMDP X A d) :
    IsProbabilityMeasure M.initial :=
  M.isProbabilityMeasure_initial

/-- The set `A(x) = {a ∈ A : (x, a) ∈ K}` of admissible actions in state `x`. -/
@[expose] def AbsorbingMDP.admissibleAt (M : AbsorbingMDP X A d) (x : X) : Set A :=
  {a : A | (x, a) ∈ M.admissible}

/-- Definitional unfolding of `AbsorbingMDP.admissibleAt`. -/
lemma AbsorbingMDP.admissibleAt_def (M : AbsorbingMDP X A d) (x : X) :
    M.admissibleAt x = {a : A | (x, a) ∈ M.admissible} := rfl

/-- Membership characterization for `AbsorbingMDP.admissibleAt`. -/
@[simp, grind =]
lemma AbsorbingMDP.mem_admissibleAt_iff (M : AbsorbingMDP X A d) (x : X) (a : A) :
    a ∈ M.admissibleAt x ↔ (x, a) ∈ M.admissible := by rfl

/-- For every state `x`, `M.admissibleAt x` is measurable. -/
lemma AbsorbingMDP.measurableSet_admissibleAt (M : AbsorbingMDP X A d) (x : X) :
    MeasurableSet (M.admissibleAt x) :=
  M.measurableSet_admissible.preimage measurable_prodMk_left

/-- For every state `x`, `M.admissibleAt x` is nonempty. -/
lemma AbsorbingMDP.nonempty_admissibleAt (M : AbsorbingMDP X A d) (x : X) :
    (M.admissibleAt x).Nonempty := by
  obtain ⟨θ, _, hθ⟩ := M.exists_measurable_selector
  exact ⟨θ x, hθ x⟩

end ControlModel

section Policies

/-- Space `H_n` of admissible histories `(x_0, a_0, ..., x_n)` up to time `n`. -/
abbrev History (X A : Type*) (n : ℕ) : Type _ :=
  ((i : Finset.Iic n) → X) × ((i : Finset.Iio n) → A)

/-- The current state `x_n` of a history `h_n = (x_0, a_0, ..., x_n) ∈ H_n`. -/
@[expose] def History.currentState {X A : Type*} {n : ℕ} (h : History X A n) : X :=
  h.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩

/-- Definitional unfolding of `History.currentState`. -/
lemma History.currentState_def {X A : Type*} {n : ℕ} (h : History X A n) :
    h.currentState = h.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ := rfl

/-- Measurability of `History.currentState`. -/
lemma measurable_currentState {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (n : ℕ) :
    Measurable (History.currentState (X := X) (A := A) (n := n)) :=
  (measurable_pi_apply _).comp measurable_fst

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- An admissible control policy `π = {π_n}_{n ≥ 0} ∈ Π`. -/
structure Policy (M : AbsorbingMDP X A d) where
  /-- Decision kernel `π_n` on `A` given `H_n`. -/
  kernel : (n : ℕ) → Kernel (History X A n) A
  /-- Each `π_n` is a stochastic kernel. -/
  isMarkovKernel : ∀ n, IsMarkovKernel (kernel n)
  /-- Admissibility: `π_n(A(x_n) | h_n) = 1`. -/
  admissible : ∀ n (h : History X A n), kernel n h (M.admissibleAt h.currentState) = 1

instance instIsMarkovKernelPolicy (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    IsMarkovKernel (π.kernel n) :=
  π.isMarkovKernel n

/-- A randomized stationary policy `φ ∈ 𝕊`. -/
structure StationaryPolicy (M : AbsorbingMDP X A d) where
  /-- Stationary stochastic kernel `φ` on `A` given `X`. -/
  kernel : Kernel X A
  /-- `φ` is a stochastic kernel. -/
  isMarkovKernel : IsMarkovKernel kernel
  /-- Admissibility: `φ(A(x) | x) = 1` for every `x ∈ X`. -/
  admissible : ∀ x : X, kernel x (M.admissibleAt x) = 1

instance instIsMarkovKernelStationary (M : AbsorbingMDP X A d) (φ : StationaryPolicy M) :
    IsMarkovKernel φ.kernel :=
  φ.isMarkovKernel

/-- Every randomized stationary policy induces a history-dependent policy in `Π`. -/
@[expose]
noncomputable def StationaryPolicy.toPolicy {M : AbsorbingMDP X A d} (φ : StationaryPolicy M) :
    Policy M where
  kernel n := φ.kernel.comap History.currentState (measurable_currentState n)
  isMarkovKernel n := Kernel.IsMarkovKernel.comap φ.kernel (measurable_currentState n)
  admissible n h := by
    rw [Kernel.comap_apply]
    exact φ.admissible h.currentState

/-- Definitional unfolding of `StationaryPolicy.toPolicy`. -/
lemma StationaryPolicy.toPolicy_def {M : AbsorbingMDP X A d} (φ : StationaryPolicy M) (n : ℕ) :
    φ.toPolicy.kernel n = φ.kernel.comap History.currentState (measurable_currentState n) := rfl

/-- A deterministic stationary policy `φ ∈ 𝔻`. -/
structure DeterministicPolicy (M : AbsorbingMDP X A d) where
  /-- Measurable state-to-action selector `φ : X → A`. -/
  selector : X → A
  /-- Measurability of `φ`. -/
  measurable : Measurable selector
  /-- Admissibility: `φ(x) ∈ A(x)` for all `x ∈ X`. -/
  admissible : ∀ x : X, selector x ∈ M.admissibleAt x

/-- Every deterministic stationary policy defines a randomized stationary policy via Dirac
measures `x ↦ δ_{φ(x)}`. -/
@[expose] noncomputable def DeterministicPolicy.toStationaryPolicy {M : AbsorbingMDP X A d}
    (φ : DeterministicPolicy M) : StationaryPolicy M where
  kernel := Kernel.deterministic φ.selector φ.measurable
  isMarkovKernel := inferInstance
  admissible x := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (M.measurableSet_admissibleAt x)]
    exact Set.indicator_of_mem (φ.admissible x) _

/-- Definitional unfolding of `DeterministicPolicy.toStationaryPolicy`. -/
lemma DeterministicPolicy.toStationaryPolicy_def {M : AbsorbingMDP X A d}
    (φ : DeterministicPolicy M) :
    φ.toStationaryPolicy.kernel = Kernel.deterministic φ.selector φ.measurable := rfl

/-- Every deterministic stationary policy defines an admissible policy in `Π`. -/
@[expose] noncomputable def DeterministicPolicy.toPolicy {M : AbsorbingMDP X A d}
    (φ : DeterministicPolicy M) : Policy M :=
  φ.toStationaryPolicy.toPolicy

/-- Definitional unfolding of `DeterministicPolicy.toPolicy`. -/
lemma DeterministicPolicy.toPolicy_def {M : AbsorbingMDP X A d} (φ : DeterministicPolicy M) :
    φ.toPolicy = φ.toStationaryPolicy.toPolicy := rfl

/-- Predicate stating that `w : Fin p → ℝ` belongs to the standard simplex `S_p`. -/
@[expose]
def IsSimplexWeight {p : ℕ} (w : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, 0 ≤ w i) ∧ ∑ i : Fin p, w i = 1

/-- A finitely supported (chattering) stationary kernel `Φ ∈ ℂ_p` of order `p` represented as
`Φ(da | x) = ∑_{i=1}^p β_i(x) δ_{φ_i(x)}(da)` with `φ_i ∈ 𝔻` and `β : X → S_p` measurable. -/
structure ChatteringPolicy (M : AbsorbingMDP X A d) (p : ℕ) where
  /-- Component deterministic stationary policies `φ_1, ..., φ_p ∈ 𝔻`. -/
  selectors : Fin p → DeterministicPolicy M
  /-- Measurable simplex-valued weight function `β : X → S_p`. -/
  weights : X → (Fin p → ℝ)
  /-- Measurability of `β`. -/
  measurable_weights : Measurable weights
  /-- Simplex constraint `β(x) ∈ S_p` for all `x ∈ X`. -/
  weights_mem_simplex : ∀ x : X, IsSimplexWeight (weights x)

/-- The stochastic kernel `Φ(da | x) = ∑_{i} β_i(x) δ_{φ_i(x)}(da)` associated to a chattering
stationary policy `Φ ∈ ℂ_p`. -/
@[expose] noncomputable def ChatteringPolicy.kernel {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) : Kernel X A where
  toFun x :=
    ∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) • Measure.dirac ((Φ.selectors i).selector x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heval : ∀ x : X,
        (∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) •
          Measure.dirac ((Φ.selectors i).selector x)) s =
        ∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) *
          s.indicator 1 ((Φ.selectors i).selector x) := fun x ↦ by
      have hsum : ∀ (I : Finset (Fin p)) (g : Fin p → Measure A),
          (∑ i ∈ I, g i) s = ∑ i ∈ I, g i s := by
        intro I g
        induction I using Finset.induction_on with
        | empty => simp
        | insert a I ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    simp_rw [heval]
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp Φ.measurable_weights)
    · exact (measurable_const.indicator hs).comp (Φ.selectors i).measurable

/-- Definitional unfolding of `ChatteringPolicy.kernel`. -/
lemma ChatteringPolicy.kernel_def {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) (x : X) :
    Φ.kernel x =
      ∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) • Measure.dirac ((Φ.selectors i).selector x) :=
  rfl

/-- Evaluation of `ChatteringPolicy.kernel` on measurable sets. -/
lemma ChatteringPolicy.kernel_apply {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) (x : X) {s : Set A} (hs : MeasurableSet s) :
    Φ.kernel x s =
      ∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) * s.indicator 1 ((Φ.selectors i).selector x) := by
  change (∑ i : Fin p, ENNReal.ofReal (Φ.weights x i) •
    Measure.dirac ((Φ.selectors i).selector x)) s = _
  have hsum : ∀ (I : Finset (Fin p)) (g : Fin p → Measure A),
      (∑ i ∈ I, g i) s = ∑ i ∈ I, g i s := by
    intro I g
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Every chattering stationary policy `Φ ∈ ℂ_p` defines a randomized stationary policy in `𝕊`. -/
@[expose] noncomputable def ChatteringPolicy.toStationaryPolicy {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) : StationaryPolicy M where
  kernel := Φ.kernel
  isMarkovKernel := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [Φ.kernel_apply x MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin p)), 0 ≤ Φ.weights x i := fun i _ ↦
      (Φ.weights_mem_simplex x).1 i
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, (Φ.weights_mem_simplex x).2, ENNReal.ofReal_one]
  admissible x := by
    rw [Φ.kernel_apply x (M.measurableSet_admissibleAt x)]
    have hind : ∀ i : Fin p, (M.admissibleAt x).indicator (1 : A → ℝ≥0∞)
        ((Φ.selectors i).selector x) = 1 := fun i ↦
      Set.indicator_of_mem ((Φ.selectors i).admissible x) _
    simp only [hind, mul_one]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin p)), 0 ≤ Φ.weights x i := fun i _ ↦
      (Φ.weights_mem_simplex x).1 i
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, (Φ.weights_mem_simplex x).2, ENNReal.ofReal_one]

/-- Definitional unfolding of `ChatteringPolicy.toStationaryPolicy`. -/
lemma ChatteringPolicy.toStationaryPolicy_def {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) :
    Φ.toStationaryPolicy.kernel = Φ.kernel := rfl

/-- Every chattering stationary policy `Φ ∈ ℂ_p` defines an admissible policy in `Π`. -/
@[expose] noncomputable def ChatteringPolicy.toPolicy {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) : Policy M :=
  Φ.toStationaryPolicy.toPolicy

/-- Definitional unfolding of `ChatteringPolicy.toPolicy`. -/
lemma ChatteringPolicy.toPolicy_def {M : AbsorbingMDP X A d} {p : ℕ}
    (Φ : ChatteringPolicy M p) :
    Φ.toPolicy = Φ.toStationaryPolicy.toPolicy := rfl

end Policies

section StrategicMeasuresAndOccupancy

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- Initial history `h_0 = (x)` built from an initial state `x : X`. -/
@[expose] def stateToHistoryZero (x : X) : History X A 0 :=
  (fun _ ↦ x, fun i ↦ absurd i.2 (Finset.notMem_empty i.1))

omit [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A] in
/-- Definitional unfolding of `stateToHistoryZero`. -/
lemma stateToHistoryZero_def (x : X) :
    stateToHistoryZero (A := A) x =
      (fun _ ↦ x, fun i ↦ absurd i.2 (Finset.notMem_empty i.1)) := rfl

omit [TopologicalSpace A] [BorelSpace A] [CompactSpace A] in
lemma measurable_stateToHistoryZero : Measurable (stateToHistoryZero (X := X) (A := A)) := by
  refine Measurable.prodMk (Measurable.of_eval fun _ ↦ measurable_id) ?_
  exact Measurable.of_eval fun i ↦ absurd i.2 (Finset.notMem_empty i.1)

/-- Combine a state-action prefix `(x_0, a_0), ..., (x_n, a_n)` and next state `x_{n+1}` into
a history `h_{n+1} ∈ H_{n+1}`. -/
@[expose]
def prefixToHistory (n : ℕ) (w : (i : Finset.Iic n) → X × A) (x' : X) : History X A (n + 1) :=
  (fun i ↦ if h : i.1 ≤ n then (w ⟨i.1, Finset.mem_Iic.mpr h⟩).1 else x',
   fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Iio.mp i.2))⟩).2)

omit [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A] in
/-- Definitional unfolding of `prefixToHistory`. -/
lemma prefixToHistory_def (n : ℕ) (w : (i : Finset.Iic n) → X × A) (x' : X) :
    prefixToHistory n w x' =
      (fun i ↦ if h : i.1 ≤ n then (w ⟨i.1, Finset.mem_Iic.mpr h⟩).1 else x',
       fun i ↦ (w ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Iio.mp i.2))⟩).2) :=
  rfl

omit [TopologicalSpace A] [BorelSpace A] [CompactSpace A] in
lemma measurable_prefixToHistory (n : ℕ) :
    Measurable (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun i ↦ ?_
    by_cases h : i.1 ≤ n
    · simp only [h, ↓reduceDIte]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [h, ↓reduceDIte]
      exact measurable_snd
  · refine Measurable.of_eval fun i ↦ ?_
    exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)

/-- Initial distribution on `X × A` induced by `η` and `π_0`. -/
@[expose]
noncomputable def initStateAction (M : AbsorbingMDP X A d) (π : Policy M) : Measure (X × A) :=
  M.initial ⊗ₘ (π.kernel 0).comap stateToHistoryZero measurable_stateToHistoryZero

/-- Definitional unfolding of `initStateAction`. -/
lemma initStateAction_def (M : AbsorbingMDP X A d) (π : Policy M) :
    initStateAction M π =
      M.initial ⊗ₘ (π.kernel 0).comap stateToHistoryZero measurable_stateToHistoryZero := rfl

instance instIsProbabilityMeasureInitStateAction (M : AbsorbingMDP X A d) (π : Policy M) :
    IsProbabilityMeasure (initStateAction M π) := by
  dsimp [initStateAction]
  have : IsMarkovKernel ((π.kernel 0).comap stateToHistoryZero measurable_stateToHistoryZero) :=
    Kernel.IsMarkovKernel.comap (π.kernel 0) measurable_stateToHistoryZero
  infer_instance

/-- One-step transition kernel from `(X × A)^{≤ n}` to `X × A` under `Q` and `π_{n+1}`. -/
@[expose] noncomputable def stepKernel (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → X × A) (X × A) :=
  (M.transition.comap (fun w : (i : Finset.Iic n) → X × A ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)) ⊗ₖ
    ((π.kernel (n + 1)).comap
      (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2)
      (measurable_prefixToHistory n))

/-- Definitional unfolding of `stepKernel`. -/
lemma stepKernel_def (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    stepKernel M π n =
      (M.transition.comap (fun w : (i : Finset.Iic n) → X × A ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _)) ⊗ₖ
        ((π.kernel (n + 1)).comap
          (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2)
          (measurable_prefixToHistory n)) := rfl

instance instIsMarkovKernelStepKernel (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    IsMarkovKernel (stepKernel M π n) := by
  dsimp [stepKernel]
  have : IsMarkovKernel
      (M.transition.comap (fun w : (i : Finset.Iic n) → X × A ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _)) :=
    Kernel.IsMarkovKernel.comap M.transition (measurable_pi_apply _)
  have : IsMarkovKernel
      ((π.kernel (n + 1)).comap
        (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2)
        (measurable_prefixToHistory n)) :=
    Kernel.IsMarkovKernel.comap (π.kernel (n + 1)) (measurable_prefixToHistory n)
  infer_instance

/-- Strategic probability measure `ℙ_π` on canonical trajectories `Ω = ℕ → X × A`, constructed via
Ionescu-Tulcea (`Kernel.trajMeasure`). -/
@[expose] noncomputable def strategicMeasure (M : AbsorbingMDP X A d) (π : Policy M) :
    Measure (ℕ → X × A) :=
  Kernel.trajMeasure (initStateAction M π) (stepKernel M π)

/-- Definitional unfolding of `strategicMeasure`. -/
lemma strategicMeasure_def (M : AbsorbingMDP X A d) (π : Policy M) :
    strategicMeasure M π = Kernel.trajMeasure (initStateAction M π) (stepKernel M π) := rfl

instance instIsProbabilityMeasureStrategicMeasure (M : AbsorbingMDP X A d) (π : Policy M) :
    IsProbabilityMeasure (strategicMeasure M π) := by
  dsimp [strategicMeasure]
  infer_instance

/-- The joint distribution of `(frestrictLe n ω, ω (n + 1))` under `strategicMeasure M π` is
`(strategicMeasure M π).map (frestrictLe n) ⊗ₘ stepKernel M π n`. -/
lemma strategicMeasure_map_frestrictLe_succ (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    (strategicMeasure M π).map (fun ω : ℕ → X × A ↦ (frestrictLe n ω, ω (n + 1))) =
      (strategicMeasure M π).map (frestrictLe n) ⊗ₘ stepKernel M π n := by
  rw [strategicMeasure_def M π]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

/-- First hitting time `T_Δ(ω) = inf {t ∈ ℕ : X_t(ω) ∈ Δ}` in `ℕ∞` (with `⊤` when `Δ` is never
entered). -/
@[expose]
noncomputable def absorbingTime (M : AbsorbingMDP X A d) (ω : ℕ → X × A) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ t : ℕ, n = t ∧ (ω t).1 ∈ M.absorbingSet}

/-- Characterization of `{T_Δ > t}`: no state at times `0, ..., t` lies in `Δ`. -/
lemma natCast_lt_absorbingTime_iff (M : AbsorbingMDP X A d) (ω : ℕ → X × A) (t : ℕ) :
    (t : ℕ∞) < absorbingTime M ω ↔ ∀ k ≤ t, (ω k).1 ∉ M.absorbingSet := by
  rw [absorbingTime, lt_sInf_iff]
  constructor
  · rintro ⟨b, htb, hb⟩ k hk hkmem
    have hle : b ≤ (k : ℕ∞) := hb ⟨k, rfl, hkmem⟩
    exact not_lt_of_ge (hle.trans (Nat.cast_le.mpr hk)) htb
  · intro h
    refine ⟨((t + 1 : ℕ) : ℕ∞), Nat.cast_lt.mpr (Nat.lt_succ_self t), ?_⟩
    rintro _ ⟨k, rfl, hkmem⟩
    have hgt : t < k := by
      by_contra hle
      exact h k (not_lt.mp hle) hkmem
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)

/-- For every `t : ℕ`, the event `{ω | T_Δ(ω) > t}` is measurable. -/
lemma measurableSet_natCast_lt_absorbingTime (M : AbsorbingMDP X A d) (t : ℕ) :
    MeasurableSet {ω : ℕ → X × A | (t : ℕ∞) < absorbingTime M ω} := by
  have heq : {ω : ℕ → X × A | (t : ℕ∞) < absorbingTime M ω} =
      ⋂ k ∈ Finset.range (t + 1), {ω : ℕ → X × A | (ω k).1 ∉ M.absorbingSet} := by
    ext ω
    rw [mem_ofPred_eq, natCast_lt_absorbingTime_iff, mem_iInter]
    simp only [mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_ofPred_eq]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
  exact M.measurableSet_absorbingSet.compl.preimage (measurable_fst.comp (measurable_pi_apply k))

/-- A control model `M` is `Δ`-absorbing when `𝔼_π[T_Δ] = ∑_{t=0}^∞ ℙ_π{T_Δ > t} < ∞` for every
admissible policy `π ∈ Π`. -/
@[expose]
def IsAbsorbing (M : AbsorbingMDP X A d) : Prop :=
  ∀ π : Policy M, (∑' t : ℕ, strategicMeasure M π {ω | (t : ℕ∞) < absorbingTime M ω}) < ⊤

/-- A control model `M` is uniformly `Δ`-absorbing when it is `Δ`-absorbing and the tail sums
`sup_{π ∈ Π} ∑_{t=n}^∞ ℙ_π{T_Δ > t}` converge to `0` as `n → ∞`. -/
@[expose]
def IsUniformlyAbsorbing (M : AbsorbingMDP X A d) : Prop :=
  IsAbsorbing M ∧
    Tendsto (fun n : ℕ ↦
      ⨆ π : Policy M, ∑' t : ℕ, strategicMeasure M π {ω | ((n + t : ℕ) : ℕ∞) < absorbingTime M ω})
      atTop (𝓝 0)

/-- The occupancy measure `μ_π` of an admissible policy `π ∈ Π` on `X × A`:
`μ_π(Γ) = ∑_{t=0}^∞ ℙ_π({T_Δ > t} ∩ {(X_t, A_t) ∈ Γ})`. -/
@[expose]
noncomputable def occupancyMeasure (M : AbsorbingMDP X A d) (π : Policy M) : Measure (X × A) :=
  Measure.sum fun t : ℕ ↦
    ((strategicMeasure M π).restrict {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t)

/-- Definitional unfolding of `occupancyMeasure`. -/
lemma occupancyMeasure_def (M : AbsorbingMDP X A d) (π : Policy M) :
    occupancyMeasure M π =
      Measure.sum fun t : ℕ ↦
        ((strategicMeasure M π).restrict {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t) :=
  rfl

/-- Evaluation of `occupancyMeasure M π` on measurable subsets of `X × A`. -/
lemma occupancyMeasure_apply (M : AbsorbingMDP X A d) (π : Policy M) {Γ : Set (X × A)}
    (hΓ : MeasurableSet Γ) :
    occupancyMeasure M π Γ =
      ∑' t : ℕ, strategicMeasure M π
        ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ) := by
  rw [occupancyMeasure_def M π, Measure.sum_apply _ hΓ]
  refine tsum_congr fun t ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply t) hΓ,
    Measure.restrict_apply (hΓ.preimage (measurable_pi_apply t)), Set.inter_comm]

/-- Total mass of `occupancyMeasure M π` equals `∑_{t=0}^∞ ℙ_π{T_Δ > t}`. -/
lemma occupancyMeasure_univ (M : AbsorbingMDP X A d) (π : Policy M) :
    occupancyMeasure M π Set.univ =
      ∑' t : ℕ, strategicMeasure M π {ω | (t : ℕ∞) < absorbingTime M ω} := by
  rw [occupancyMeasure_apply M π MeasurableSet.univ]
  simp

/-- When `M` is `Δ`-absorbing, every occupancy measure `μ_π` is a finite measure. -/
lemma isFiniteMeasure_occupancyMeasure {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (π : Policy M) : IsFiniteMeasure (occupancyMeasure M π) :=
  ⟨by rw [occupancyMeasure_univ]; exact hM π⟩

/-- The set `𝒪 = {μ_π : π ∈ Π}` of all occupancy measures. -/
@[expose]
noncomputable def occupancySet (M : AbsorbingMDP X A d) : Set (Measure (X × A)) :=
  Set.range (occupancyMeasure M)

/-- The set `𝒪_Λ = {μ_π : π ∈ Λ}` of occupancy measures generated by a subset `Λ ⊆ Π`. -/
@[expose]
noncomputable def occupancySetOn (M : AbsorbingMDP X A d) (Λ : Set (Policy M)) :
    Set (Measure (X × A)) :=
  occupancyMeasure M '' Λ

/-- The signed occupancy set `{μ_π.toSignedMeasure : π ∈ Π} ⊆ SignedMeasure (X × A)` for an
absorbing control model. -/
@[expose]
noncomputable def signedOccupancySet {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) :
    Set (SignedMeasure (X × A)) :=
  Set.range fun π : Policy M ↦
    have : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
    (occupancyMeasure M π).toSignedMeasure

/-- A stationary policy `γ ∈ 𝕊` is a finite mixture of `n` deterministic stationary policies
(`γ ∈ 𝔽_n`) if `μ_γ = ∑_{j=1}^n α_j μ_{γ_j}` for some `γ_j ∈ 𝔻` and `(α_1, ..., α_n) ∈ S_n`. -/
@[expose]
def IsFiniteMixtureOfOrder {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (n : ℕ) (γ : StationaryPolicy M) : Prop :=
  ∃ (α : Fin n → ℝ) (φ : Fin n → DeterministicPolicy M),
    IsSimplexWeight α ∧
      (have : IsFiniteMeasure (occupancyMeasure M γ.toPolicy) :=
        isFiniteMeasure_occupancyMeasure hM γ.toPolicy
       (occupancyMeasure M γ.toPolicy).toSignedMeasure) =
        ∑ j : Fin n,
          (have : IsFiniteMeasure (occupancyMeasure M (φ j).toPolicy) :=
            isFiniteMeasure_occupancyMeasure hM (φ j).toPolicy
           α j • (occupancyMeasure M (φ j).toPolicy).toSignedMeasure)

/-- A stationary policy `γ ∈ 𝕊` is a finite mixture of deterministic stationary policies (`γ ∈ 𝔽`)
if `γ ∈ 𝔽_n` for some `n ≥ 1`. -/
@[expose]
def IsFiniteMixture {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (γ : StationaryPolicy M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsFiniteMixtureOfOrder hM n γ

section SignedOperators

variable {α : Type*} [MeasurableSpace α]

/-- Integration of a real-valued function against a finite signed measure via Jordan
decomposition `∫ f dν := ∫ f dν^+ - ∫ f dν^-`. -/
@[expose] noncomputable def signedIntegral (ν : SignedMeasure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x ∂ν.toJordanDecomposition.posPart - ∫ x, f x ∂ν.toJordanDecomposition.negPart

/-- Definitional unfolding of `signedIntegral`. -/
lemma signedIntegral_def (ν : SignedMeasure α) (f : α → ℝ) :
    signedIntegral ν f =
      ∫ x, f x ∂ν.toJordanDecomposition.posPart - ∫ x, f x ∂ν.toJordanDecomposition.negPart :=
  rfl

private lemma jordan_add_pos_neg (ν₁ ν₂ : SignedMeasure α) :
    (ν₁ + ν₂).toJordanDecomposition.posPart +
        ν₁.toJordanDecomposition.negPart + ν₂.toJordanDecomposition.negPart =
      (ν₁ + ν₂).toJordanDecomposition.negPart +
        ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.posPart := by
  ext s hs
  have h12 := congrArg (fun ξ : SignedMeasure α ↦ ξ s)
    (ν₁ + ν₂).toSignedMeasure_toJordanDecomposition
  have h1 := congrArg (fun ξ : SignedMeasure α ↦ ξ s)
    ν₁.toSignedMeasure_toJordanDecomposition
  have h2 := congrArg (fun ξ : SignedMeasure α ↦ ξ s)
    ν₂.toSignedMeasure_toJordanDecomposition
  simp only [add_apply, JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply, Measure.real_def, hs, ↓reduceIte] at h12 h1 h2
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)]
  simp only [add_apply]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ s, measure_ne_top _ s⟩)
      (measure_ne_top _ s),
    ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ s, measure_ne_top _ s⟩)
      (measure_ne_top _ s),
    ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)]
  linarith

lemma signedIntegral_add (ν₁ ν₂ : SignedMeasure α) {f : α → ℝ}
    (hf : ∀ (μ : Measure α) [IsFiniteMeasure μ], Integrable f μ) :
    signedIntegral (ν₁ + ν₂) f = signedIntegral ν₁ f + signedIntegral ν₂ f := by
  unfold signedIntegral
  have hj := congrArg (fun μ : Measure α ↦ ∫ x, f x ∂μ) (jordan_add_pos_neg ν₁ ν₂)
  rw [integral_add_measure (hf _) (hf _), integral_add_measure (hf _) (hf _),
    integral_add_measure (hf _) (hf _), integral_add_measure (hf _) (hf _)] at hj
  linarith

lemma signedIntegral_smul (c : ℝ) (ν : SignedMeasure α) (f : α → ℝ) :
    signedIntegral (c • ν) f = c * signedIntegral ν f := by
  unfold signedIntegral
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hlt.le
    rw [SignedMeasure.toJordanDecomposition_smul_real,
      ν.toJordanDecomposition.real_smul_posPart_neg c hlt,
      ν.toJordanDecomposition.real_smul_negPart_neg c hlt,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hc']
    ring
  · simp [SignedMeasure.toJordanDecomposition_zero]
  · rw [SignedMeasure.toJordanDecomposition_smul_real,
      ν.toJordanDecomposition.real_smul_posPart_nonneg c hgt.le,
      ν.toJordanDecomposition.real_smul_negPart_nonneg c hgt.le,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hgt.le]
    ring

end SignedOperators

/-- Linear action `ν ↦ ν Q` of a Markov kernel `Q : Kernel (X × A) X` on finite signed measures,
defined via Jordan decomposition `ν = ν^+ - ν^-` by `(Q ∘ₘ ν^+) - (Q ∘ₘ ν^-)`. -/
@[expose]
noncomputable def signedKernelComp (Q : Kernel (X × A) X) [IsMarkovKernel Q]
    (ν : SignedMeasure (X × A)) : SignedMeasure X :=
  (Q ∘ₘ ν.toJordanDecomposition.posPart).toSignedMeasure -
    (Q ∘ₘ ν.toJordanDecomposition.negPart).toSignedMeasure

omit [TopologicalSpace A] [BorelSpace A] [CompactSpace A] in
/-- Evaluation of `signedKernelComp Q ν` on a measurable set `B ⊆ X` as a signed integral. -/
lemma signedKernelComp_apply_eq_signedIntegral (Q : Kernel (X × A) X) [IsMarkovKernel Q]
    (ν : SignedMeasure (X × A)) {B : Set X} (hB : MeasurableSet B) :
    signedKernelComp Q ν B = signedIntegral ν (fun p ↦ (Q p B).toReal) := by
  simp only [signedKernelComp, sub_apply, Measure.toSignedMeasure_apply, Measure.real_def,
    hB, ↓reduceIte, signedIntegral]
  congr 1 <;>
    (rw [Measure.bind_apply hB (by fun_prop),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          (ENNReal.measurable_toReal.comp (Q.measurable_coe hB)).aestronglyMeasurable]
     simp only [ENNReal.ofReal_toReal (measure_ne_top _ B)])

omit [TopologicalSpace A] [BorelSpace A] [CompactSpace A] in
/-- For a finite measure `μ`, `signedKernelComp Q μ.toSignedMeasure = (Q ∘ₘ μ).toSignedMeasure`.
-/
lemma signedKernelComp_toSignedMeasure (Q : Kernel (X × A) X) [IsMarkovKernel Q]
    (μ : Measure (X × A)) [IsFiniteMeasure μ] :
    signedKernelComp Q μ.toSignedMeasure = (Q ∘ₘ μ).toSignedMeasure := by
  ext B hB
  have hmeas : μ.toSignedMeasure.toJordanDecomposition.posPart =
      μ + μ.toSignedMeasure.toJordanDecomposition.negPart := by
    ext s hs
    have heq := congrArg (fun ξ : SignedMeasure (X × A) ↦ ξ s)
      μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition
    simp only [Measure.toSignedMeasure_apply, JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.real_def, hs, ↓reduceIte] at heq
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)]
    simp only [add_apply]
    rw [ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)]
    linarith
  have hbind : (Q ∘ₘ μ.toSignedMeasure.toJordanDecomposition.posPart) B =
      (Q ∘ₘ μ) B + (Q ∘ₘ μ.toSignedMeasure.toJordanDecomposition.negPart) B := by
    rw [hmeas, Measure.bind_apply hB (by fun_prop), Measure.bind_apply hB (by fun_prop),
      Measure.bind_apply hB (by fun_prop), lintegral_add_measure]
  simp only [signedKernelComp, sub_apply, Measure.toSignedMeasure_apply, Measure.real_def,
    hB, ↓reduceIte, hbind, ENNReal.toReal_add (measure_ne_top _ B) (measure_ne_top _ B)]
  ring

/-- `signedKernelComp Q` is `ℝ`-linear on `SignedMeasure (X × A)`. -/
@[expose]
noncomputable def signedKernelCompLinear (Q : Kernel (X × A) X) [IsMarkovKernel Q] :
    SignedMeasure (X × A) →ₗ[ℝ] SignedMeasure X where
  toFun := signedKernelComp Q
  map_add' ν₁ ν₂ := by
    ext B hB
    rw [add_apply, signedKernelComp_apply_eq_signedIntegral Q (ν₁ + ν₂) hB,
      signedKernelComp_apply_eq_signedIntegral Q ν₁ hB,
      signedKernelComp_apply_eq_signedIntegral Q ν₂ hB]
    refine signedIntegral_add ν₁ ν₂ fun μ _ ↦ ?_
    refine Integrable.of_bound
      (ENNReal.measurable_toReal.comp (Q.measurable_coe hB)).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  map_smul' c ν := by
    ext B hB
    rw [RingHom.id_apply, smul_apply, smul_eq_mul,
      signedKernelComp_apply_eq_signedIntegral Q (c • ν) hB,
      signedKernelComp_apply_eq_signedIntegral Q ν hB]
    exact signedIntegral_smul c ν _

/-- A finite signed measure `ϑ ∈ M(X × A)` is `Q I_{Δ^c}`-invariant when
`ϑ^X = (ϑ Q) I_{Δ^c}`. -/
@[expose]
def IsKernelInvariant (M : AbsorbingMDP X A d) (ϑ : SignedMeasure (X × A)) : Prop :=
  ϑ.map Prod.fst = (signedKernelComp M.transition ϑ).restrict M.absorbingSetᶜ

/-- Set `𝒞` of nonnegative finite signed measures solving the characteristic equations:
`ν ≥ 0`, `ν(K^c) = 0`, and `ν^X = (η + ν Q) I_{Δ^c}`. -/
@[expose] def characteristicSet (M : AbsorbingMDP X A d) : Set (SignedMeasure (X × A)) :=
  {ν : SignedMeasure (X × A) |
    0 ≤ ν ∧ ν M.admissibleᶜ = 0 ∧
      ν.map Prod.fst =
        (M.initial.toSignedMeasure + signedKernelComp M.transition ν).restrict M.absorbingSetᶜ}

/-- Definitional unfolding of `characteristicSet`. -/
lemma characteristicSet_def (M : AbsorbingMDP X A d) :
    characteristicSet M =
      {ν : SignedMeasure (X × A) |
        0 ≤ ν ∧ ν M.admissibleᶜ = 0 ∧
          ν.map Prod.fst =
            (M.initial.toSignedMeasure + signedKernelComp M.transition ν).restrict
              M.absorbingSetᶜ} := rfl

/-- Linear reward functional `ν ↦ ν(r) = ∫ r dν ∈ ℝ^d` on `SignedMeasure (X × A)`. -/
@[expose] noncomputable def rewardLinearMap (M : AbsorbingMDP X A d) :
    SignedMeasure (X × A) →ₗ[ℝ] (Fin d → ℝ) where
  toFun ν k := signedIntegral ν (fun p ↦ M.reward p k)
  map_add' ν₁ ν₂ := by
    ext k
    obtain ⟨B, hB⟩ := M.bounded_reward
    rw [Pi.add_apply]
    refine signedIntegral_add ν₁ ν₂ fun μ _ ↦ ?_
    refine Integrable.of_bound
      ((measurable_pi_apply k).comp M.measurable_reward).aestronglyMeasurable
      B (ae_of_all _ fun p ↦ ?_)
    exact (norm_le_pi_norm (M.reward p) k).trans (hB p)
  map_smul' c ν := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact signedIntegral_smul c ν _

/-- Evaluation of `rewardLinearMap M ν` on coordinate `k`. -/
lemma rewardLinearMap_apply (M : AbsorbingMDP X A d) (ν : SignedMeasure (X × A)) (k : Fin d) :
    rewardLinearMap M ν k = signedIntegral ν (fun p ↦ M.reward p k) := rfl

/-- Performance vector `ℛ(π) = 𝔼_π[∑_{t=0}^∞ r(X_t, A_t)] ∈ ℝ^d` of an admissible policy
`π ∈ Π` (Definition 2.10). -/
noncomputable def performanceVec {M : AbsorbingMDP X A d} (_hM : IsAbsorbing M)
    (π : Policy M) : Fin d → ℝ :=
  fun k ↦ ∫ ω, ∑' t : ℕ, M.reward (ω t) k ∂strategicMeasure M π

private lemma strategicMeasure_absorbingSet_not_exit_step (M : AbsorbingMDP X A d)
    (π : Policy M) (t : ℕ) :
    strategicMeasure M π
      {ω : ℕ → X × A | (ω t).1 ∈ M.absorbingSet ∧ (ω (t + 1)).1 ∉ M.absorbingSet} = 0 := by
  let S₁ : Set ((i : Finset.Iic t) → X × A) :=
    {w | (w ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ M.absorbingSet}
  let S₂ : Set (X × A) := M.absorbingSetᶜ ×ˢ Set.univ
  have hS₁ : MeasurableSet S₁ :=
    M.measurableSet_absorbingSet.preimage (measurable_fst.comp (measurable_pi_apply _))
  have hS₂ : MeasurableSet S₂ := M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ
  have hpre : {ω : ℕ → X × A | (ω t).1 ∈ M.absorbingSet ∧ (ω (t + 1)).1 ∉ M.absorbingSet} =
      (fun ω : ℕ → X × A ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' (S₁ ×ˢ S₂) := by
    ext ω; simp [S₁, S₂, frestrictLe]
  rw [hpre, ← Measure.map_apply (by fun_prop) (hS₁.prod hS₂),
    strategicMeasure_map_frestrictLe_succ, Measure.compProd_apply (hS₁.prod hS₂)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ S₁
  · have hpre_w : Prod.mk w ⁻¹' (S₁ ×ˢ S₂) = S₂ := by
      ext p; simp [hw]
    dsimp only
    rw [hpre_w, stepKernel_def, Kernel.compProd_apply hS₂]
    have hinner : ∀ x' : X,
        ((π.kernel (t + 1)).comap
          (fun p : ((i : Finset.Iic t) → X × A) × X ↦ prefixToHistory t p.1 p.2)
          (measurable_prefixToHistory t) (w, x'))
          (Prod.mk x' ⁻¹' S₂) = M.absorbingSetᶜ.indicator 1 x' := by
      intro x'
      by_cases hx' : x' ∈ M.absorbingSetᶜ
      · have hpre_x : Prod.mk x' ⁻¹' S₂ = Set.univ := by ext a; simp [S₂, hx']
        rw [hpre_x, Set.indicator_of_mem hx', Pi.one_apply, measure_univ]
      · have hpre_x : Prod.mk x' ⁻¹' S₂ = ∅ := by ext a; simp [S₂, hx']
        rw [hpre_x, Set.indicator_of_notMem hx', measure_empty]
    simp_rw [hinner]
    rw [lintegral_indicator_one M.measurableSet_absorbingSet.compl, Kernel.comap_apply,
      Pi.zero_apply, prob_compl_eq_zero_iff M.measurableSet_absorbingSet]
    exact M.transition_absorbingSet_of_mem _ hw _
  · have hpre_w : Prod.mk w ⁻¹' (S₁ ×ˢ S₂) = ∅ := by
      ext p; simp [hw]
    simp [hpre_w]

private lemma signedIntegral_toSignedMeasure_eq_integral_of_bounded
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    signedIntegral μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  have hmeas : μ.toSignedMeasure.toJordanDecomposition.posPart =
      μ + μ.toSignedMeasure.toJordanDecomposition.negPart := by
    ext s hs
    have heq := congrArg (fun ξ : SignedMeasure α ↦ ξ s)
      μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition
    simp only [Measure.toSignedMeasure_apply, JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.real_def, hs, ↓reduceIte] at heq
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)]
    simp only [add_apply]
    rw [ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)]
    linarith
  have hint : ∀ (ν : Measure α) [IsFiniteMeasure ν], Integrable f ν := fun ν _ ↦
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hB x)
  rw [signedIntegral, hmeas, integral_add_measure (hint _) (hint _)]
  ring

/-- Equivalence between the path-sum expectation definition of `performanceVec` (Definition 2.10)
and the occupancy-measure integral `∫_{X × A} r(x, a) μ_π(dx, da)` for any `Δ`-absorbing model. -/
theorem performanceVec_eq_rewardLinearMap {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (π : Policy M) :
    performanceVec hM π =
      (have : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
       rewardLinearMap M (occupancyMeasure M π).toSignedMeasure) := by
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
  have hstay_null : strategicMeasure M π
      (⋃ t : ℕ, {ω : ℕ → X × A | (ω t).1 ∈ M.absorbingSet ∧
        (ω (t + 1)).1 ∉ M.absorbingSet}) = 0 :=
    measure_iUnion_null (strategicMeasure_absorbingSet_not_exit_step M π)
  have hae_stay : ∀ᵐ ω ∂strategicMeasure M π,
      ∀ t : ℕ, (ω t).1 ∈ M.absorbingSet → (ω (t + 1)).1 ∈ M.absorbingSet := by
    rw [ae_iff]
    convert hstay_null using 2
    ext ω
    simp
  have hae_mono : ∀ᵐ ω ∂strategicMeasure M π,
      ∀ k t : ℕ, k ≤ t → (ω k).1 ∈ M.absorbingSet → (ω t).1 ∈ M.absorbingSet := by
    filter_upwards [hae_stay] with ω hstay k t hkt hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
    induction m with
    | zero => simpa using hk
    | succ m ihm => exact hstay (k + m) (ihm (Nat.le_add_right k m))
  obtain ⟨B, hB⟩ := M.bounded_reward
  let B' : ℝ := max B 0
  have hB' : ∀ p : X × A, ∀ k : Fin d, |M.reward p k| ≤ B' := fun p k ↦
    ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (M.reward p) k).trans (hB p))).trans
      (le_max_left B 0)
  ext k
  let f : ℕ → (ℕ → X × A) → ℝ := fun t ω ↦
    {ω : ℕ → X × A | (t : ℕ∞) < absorbingTime M ω}.indicator (fun ω ↦ M.reward (ω t) k) ω
  have hae_eq : (fun ω ↦ ∑' t : ℕ, M.reward (ω t) k) =ᵐ[strategicMeasure M π]
      fun ω ↦ ∑' t : ℕ, f t ω := by
    filter_upwards [hae_mono] with ω hmono
    congr 1 with t
    by_cases ht : (t : ℕ∞) < absorbingTime M ω
    · simp [f, ht]
    · have hnot : ¬ ∀ j ≤ t, (ω j).1 ∉ M.absorbingSet := by
        rwa [← natCast_lt_absorbingTime_iff]
      push Not at hnot
      obtain ⟨j, hjt, hj⟩ := hnot
      have hωt : (ω t).1 ∈ M.absorbingSet := hmono j t hjt hj
      have hr0 : M.reward (ω t) k = 0 := by
        have := congrFun (M.reward_of_mem_absorbingSet _ hωt (ω t).2) k
        simpa using this
      simp [f, ht, hr0]
  have hf_meas : ∀ t : ℕ, Measurable (f t) := fun t ↦
    ((measurable_pi_apply k).comp (M.measurable_reward.comp (measurable_pi_apply t))).indicator
      (measurableSet_natCast_lt_absorbingTime M t)
  have htsum_enorm : (∑' t : ℕ, ∫⁻ ω, ‖f t ω‖ₑ ∂strategicMeasure M π) ≠ ⊤ := by
    have hle : (∑' t : ℕ, ∫⁻ ω, ‖f t ω‖ₑ ∂strategicMeasure M π) ≤
        ENNReal.ofReal B' *
          ∑' t : ℕ, strategicMeasure M π {ω | (t : ℕ∞) < absorbingTime M ω} := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun t ↦ ?_
      have hpt : ∀ ω : ℕ → X × A, ‖f t ω‖ₑ ≤
          {ω : ℕ → X × A | (t : ℕ∞) < absorbingTime M ω}.indicator
            (fun _ ↦ ENNReal.ofReal B') ω := by
        intro ω
        by_cases ht : (t : ℕ∞) < absorbingTime M ω
        · have hmem : ω ∈ {ω : ℕ → X × A | (t : ℕ∞) < absorbingTime M ω} := ht
          dsimp only [f]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hB' (ω t) k)
        · simp [f, ht]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_indicator (measurableSet_natCast_lt_absorbingTime M t), lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hM π))).ne
  have hint_tsum : (∫ ω, ∑' t : ℕ, f t ω ∂strategicMeasure M π) =
      ∑' t : ℕ, ∫ ω, f t ω ∂strategicMeasure M π :=
    integral_tsum (fun t ↦ (hf_meas t).aestronglyMeasurable) htsum_enorm
  have hstep : ∀ t : ℕ, (∫ ω, f t ω ∂strategicMeasure M π) =
      ∫ p, M.reward p k ∂(((strategicMeasure M π).restrict
        {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t)) := by
    intro t
    have hrew_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
      (measurable_pi_apply k).comp M.measurable_reward
    rw [integral_indicator (measurableSet_natCast_lt_absorbingTime M t),
      integral_map (measurable_pi_apply t).aemeasurable hrew_meas.aestronglyMeasurable]
  have hrew_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
    (measurable_pi_apply k).comp M.measurable_reward
  have hrk_int : Integrable (fun p : X × A ↦ M.reward p k) (occupancyMeasure M π) :=
    Integrable.of_bound hrew_meas.aestronglyMeasurable B' (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hB' p k)
  have hsum_occ : (∑' t : ℕ, ∫ p, M.reward p k ∂(((strategicMeasure M π).restrict
      {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t))) =
      ∫ p, M.reward p k ∂occupancyMeasure M π := by
    rw [occupancyMeasure_def] at hrk_int ⊢
    exact (hasSum_integral_measure hrk_int).tsum_eq
  rw [performanceVec, integral_congr_ae hae_eq, hint_tsum]
  simp_rw [hstep]
  rw [hsum_occ, rewardLinearMap_apply]
  exact (signedIntegral_toSignedMeasure_eq_integral_of_bounded (occupancyMeasure M π)
    hrew_meas (fun p ↦ hB' p k)).symm

/-- Constrained signed hyperplane `ℋ(r, α) = {ν ∈ M(X × A) : ν(r) = α}`. -/
@[expose]
def rewardHyperplane (M : AbsorbingMDP X A d) (α : Fin d → ℝ) : Set (SignedMeasure (X × A)) :=
  {ν : SignedMeasure (X × A) | rewardLinearMap M ν = α}

/-- Definitional unfolding of `rewardHyperplane`. -/
lemma rewardHyperplane_def (M : AbsorbingMDP X A d) (α : Fin d → ℝ) :
    rewardHyperplane M α = {ν : SignedMeasure (X × A) | rewardLinearMap M ν = α} := rfl

/-- Constrained signed occupancy set `𝒪(r, α) = 𝒪 ∩ ℋ(r, α)`. -/
@[expose] noncomputable def constrainedOccupancySet {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (α : Fin d → ℝ) : Set (SignedMeasure (X × A)) :=
  signedOccupancySet hM ∩ rewardHyperplane M α

/-- Definitional unfolding of `constrainedOccupancySet`. -/
lemma constrainedOccupancySet_def {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) (α : Fin d → ℝ) :
    constrainedOccupancySet hM α = signedOccupancySet hM ∩ rewardHyperplane M α := rfl

end StrategicMeasuresAndOccupancy

end Papers.arxiv_2512_17511
