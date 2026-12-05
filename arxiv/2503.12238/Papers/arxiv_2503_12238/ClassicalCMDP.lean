module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Markov Decision Processes and Linear Programming Reformulation

Formalization of classical discrete-time infinite-horizon discounted constrained Markov decision
processes (CMDPs) and their occupancy-measure and linear programming reformulations in Lean with
standard axioms, following Section 2 of V. Varagapriya, *Generalized transition uncertainties in
constrained Markov decision processes* (arXiv:2503.12238).

## Main declarations

- **Histories and policies**: `History`, `HistoryPolicy`, `MarkovPolicy`, `StationaryPolicy`,
  `StationaryPolicy.deterministic`, `StationaryPolicy.ofOccupancy`.
- **CMDP tuple**: `ConstrainedMDP`, `ConstrainedMDP.withTransition`.
- **Trajectory measure**: `TrajStep`, `ConstrainedMDP.trajMeasure`,
  `ConstrainedMDP.trajStateActionProb`, `ConstrainedMDP.trajStateActionProb_zero`,
  `ConstrainedMDP.sum_trajStateActionProb_succ`,
  `ConstrainedMDP.sum_trajStateActionProb_stationary`,
  `ConstrainedMDP.trajStateActionProb_stationary`.
- **Occupation measures and costs**: `ConstrainedMDP.occupationMeasure`,
  `ConstrainedMDP.discountedCost`, `ConstrainedMDP.objectiveCost`, `ConstrainedMDP.constraintCost`,
  `ConstrainedMDP.IsClassicalFeasible`, `ConstrainedMDP.IsClassicalOptimal`,
  `ConstrainedMDP.classicalFeasibleValues`, `ConstrainedMDP.classicalOptVal`.
- **Stationary matrix formulas**: `stationaryCostVec`, `stationaryTransitionMatrix`,
  `stationaryTransitionMatrix_mem_rowStochastic`, `isUnit_one_sub_smul_stationaryTransitionMatrix`,
  `ConstrainedMDP.objectiveCost_stationary_eq_matrix`,
  `ConstrainedMDP.constraintCost_stationary_eq_matrix`.
- **Occupancy polytope and LP equivalence**: `ConstrainedMDP.occupancyPolytope`,
  `ConstrainedMDP.occupationMeasure_mem_occupancyPolytope`,
  `ConstrainedMDP.occupationMeasure_ofOccupancy`,
  `ConstrainedMDP.exists_stationaryPolicy_occupationMeasure_eq`,
  `ConstrainedMDP.IsEquiLPFeasible`, `ConstrainedMDP.IsEquiLPOptimal`,
  `ConstrainedMDP.classicalFeasibleValues_eq_equiLPFeasibleValues`,
  `ConstrainedMDP.classicalOptVal_eq_equiLPOptVal`,
  `ConstrainedMDP.isClassicalOptimal_ofOccupancy_of_isEquiLPOptimal`.
- **Witness**: `finTwoWitnessCMDP`, `finTwoWitnessCMDP_attainment`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 2
(`\label{Constrained Markov decision processes}`, lines 197–256):
- Tuple, histories, and policy classes (lines 198–205): `ConstrainedMDP`, `History`,
  `HistoryPolicy`, `MarkovPolicy`, `StationaryPolicy`.
- Discounted costs and occupation measure (lines 211–224): `ConstrainedMDP.trajMeasure`,
  `ConstrainedMDP.trajStateActionProb`, `ConstrainedMDP.occupationMeasure`,
  `ConstrainedMDP.discountedCost`, `ConstrainedMDP.objectiveCost`,
  `ConstrainedMDP.constraintCost`.
- Classical CMDP `\eqref{COP_HD_policy}` (lines 225–228): `ConstrainedMDP.IsClassicalFeasible`,
  `ConstrainedMDP.IsClassicalOptimal`, `ConstrainedMDP.classicalFeasibleValues`,
  `ConstrainedMDP.classicalOptVal`.
- Altman Theorem 3.1 (lines 229–230): `ConstrainedMDP.exists_stationaryPolicy_occupationMeasure_eq`,
  `ConstrainedMDP.classicalFeasibleValues_eq_stationaryFeasibleValues`,
  `ConstrainedMDP.classicalOptVal_eq_stationaryOptVal`.
- Stationary matrix formulas `\eqref{statonry_cost}` (lines 230–234): `stationaryCostVec`,
  `stationaryTransitionMatrix`, `ConstrainedMDP.objectiveCost_stationary_eq_matrix`,
  `ConstrainedMDP.constraintCost_stationary_eq_matrix`.
- Occupancy polytope and Altman Theorem 3.2 `\eqref{equi_LP}` (lines 235–252):
  `ConstrainedMDP.occupancyPolytope`, `StationaryPolicy.ofOccupancy`,
  `ConstrainedMDP.occupationMeasure_mem_occupancyPolytope`,
  `ConstrainedMDP.occupationMeasure_ofOccupancy`, `ConstrainedMDP.IsEquiLPFeasible`,
  `ConstrainedMDP.IsEquiLPOptimal`, `ConstrainedMDP.equiLPFeasibleValues`,
  `ConstrainedMDP.equiLPOptVal`,
  `ConstrainedMDP.classicalFeasibleValues_eq_equiLPFeasibleValues`,
  `ConstrainedMDP.classicalOptVal_eq_equiLPOptVal`,
  `ConstrainedMDP.isClassicalOptimal_ofOccupancy_of_isEquiLPOptimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2503_12238

/-! ### 1. Histories and Policies -/

/-- Finite state-action history $(s_0, a_0, \ldots, s_{t-1}, a_{t-1}, s_t)$ at epoch `t`. -/
abbrev History (S : Type*) (A : S → Type*) (t : ℕ) := (Fin t → (s : S) × A s) × S

/-- History-dependent randomized policy ($f^h \in F_{HD}$). -/
@[ext]
structure HistoryPolicy (S : Type*) (A : S → Type*) [∀ s, Fintype (A s)] where
  /-- Decision rule at time `t` and history `h`. -/
  rule : ∀ (t : ℕ) (h : History S A t), A h.2 → ℝ
  /-- Action probabilities are nonnegative. -/
  rule_nonneg : ∀ t h a, 0 ≤ rule t h a
  /-- Action probabilities sum to `1` at every time and history. -/
  rule_sum : ∀ t h, ∑ a : A h.2, rule t h a = 1

namespace HistoryPolicy
variable {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)]

@[simp] theorem sum_rule (fh : HistoryPolicy S A) (t : ℕ) (h : History S A t) :
    ∑ a : A h.2, fh.rule t h a = 1 := fh.rule_sum t h

theorem rule_le_one (fh : HistoryPolicy S A) (t : ℕ) (h : History S A t) (a : A h.2) :
    fh.rule t h a ≤ 1 := by
  rw [← fh.sum_rule t h]
  exact Finset.single_le_sum (fun b _ ↦ fh.rule_nonneg t h b) (Finset.mem_univ a)

/-- Existence of a history-dependent policy forces every action set `A s` to be nonempty. -/
theorem nonempty_action (fh : HistoryPolicy S A) (s : S) : Nonempty (A s) := by
  by_contra hempty
  have h0 : ∑ a : A s, fh.rule 0 (Fin.elim0, s) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ False.elim ((not_nonempty_iff.mp hempty).false a)
  linarith [fh.rule_sum 0 (Fin.elim0, s)]

end HistoryPolicy

/-- Markovian randomized policy depending only on time `t` and current state `s`. -/
@[ext]
structure MarkovPolicy (S : Type*) (A : S → Type*) [∀ s, Fintype (A s)] where
  /-- Time- and state-dependent action distribution. -/
  rule : ℕ → (s : S) → A s → ℝ
  /-- Action probabilities are nonnegative. -/
  rule_nonneg : ∀ t s a, 0 ≤ rule t s a
  /-- Action probabilities sum to `1` at every time and state. -/
  rule_sum : ∀ t s, ∑ a : A s, rule t s a = 1

namespace MarkovPolicy
variable {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)]

@[simp] theorem sum_rule (fm : MarkovPolicy S A) (t : ℕ) (s : S) :
    ∑ a : A s, fm.rule t s a = 1 := fm.rule_sum t s

theorem rule_le_one (fm : MarkovPolicy S A) (t : ℕ) (s : S) (a : A s) :
    fm.rule t s a ≤ 1 := by
  rw [← fm.sum_rule t s]
  exact Finset.single_le_sum (fun b _ ↦ fm.rule_nonneg t s b) (Finset.mem_univ a)

/-- Embed a Markovian policy into `HistoryPolicy S A`. -/
@[expose] def toHistoryPolicy (fm : MarkovPolicy S A) : HistoryPolicy S A where
  rule t h a := fm.rule t h.2 a
  rule_nonneg t h a := fm.rule_nonneg t h.2 a
  rule_sum t h := fm.rule_sum t h.2

@[simp] theorem toHistoryPolicy_rule (fm : MarkovPolicy S A) (t : ℕ) (h : History S A t)
    (a : A h.2) : fm.toHistoryPolicy.rule t h a = fm.rule t h.2 a := rfl

end MarkovPolicy

/-- Stationary randomized policy ($f \in F_S$), independent of history and time. -/
@[ext]
structure StationaryPolicy (S : Type*) (A : S → Type*) [∀ s, Fintype (A s)] where
  /-- State-dependent action probabilities. -/
  prob : (s : S) → A s → ℝ
  /-- Action probabilities are nonnegative. -/
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  /-- Action probabilities sum to `1` at every state. -/
  prob_sum : ∀ s, ∑ a : A s, prob s a = 1

namespace StationaryPolicy
variable {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)]

/-- Coerce a stationary policy `f` directly to its state-action probability map `f s a`. -/
instance : CoeFun (StationaryPolicy S A) (fun _ ↦ (s : S) → A s → ℝ) :=
  ⟨StationaryPolicy.prob⟩

@[simp] theorem sum_prob (f : StationaryPolicy S A) (s : S) : ∑ a : A s, f s a = 1 :=
  f.prob_sum s

/-- Every action probability of a stationary policy is at most `1`. -/
theorem prob_le_one (f : StationaryPolicy S A) (s : S) (a : A s) : f s a ≤ 1 := by
  rw [← f.sum_prob s]
  exact Finset.single_le_sum (fun b _ ↦ f.prob_nonneg s b) (Finset.mem_univ a)

/-- Embed a stationary policy into `MarkovPolicy S A`. -/
@[expose] def toMarkovPolicy (f : StationaryPolicy S A) : MarkovPolicy S A where
  rule _ s a := f s a; rule_nonneg _ := f.prob_nonneg; rule_sum _ := f.prob_sum

@[simp] theorem toMarkovPolicy_rule (f : StationaryPolicy S A) (t : ℕ) (s : S) (a : A s) :
    f.toMarkovPolicy.rule t s a = f s a := rfl

/-- Embed a stationary policy into `HistoryPolicy S A`. -/
@[expose] def toHistoryPolicy (f : StationaryPolicy S A) : HistoryPolicy S A :=
  f.toMarkovPolicy.toHistoryPolicy

@[simp] theorem toHistoryPolicy_rule (f : StationaryPolicy S A) (t : ℕ) (h : History S A t)
    (a : A h.2) : f.toHistoryPolicy.rule t h a = f h.2 a := rfl

theorem toHistoryPolicy_injective :
    Function.Injective (toHistoryPolicy : StationaryPolicy S A → HistoryPolicy S A) := by
  intro f₁ f₂ h; ext s a
  exact congrFun (congrArg (fun fh : HistoryPolicy S A ↦ fh.rule 0 (Fin.elim0, s)) h) a

/-- Stationary deterministic policy assigning probability `1` to `d s` at each state `s`. -/
@[expose] def deterministic (d : (s : S) → A s) : StationaryPolicy S A where
  prob s a := let _ := Classical.decEq (A s); if a = d s then 1 else 0
  prob_nonneg s a := by classical split_ifs <;> norm_num
  prob_sum s := by classical simp

@[simp] theorem deterministic_apply_self (d : (s : S) → A s) (s : S) :
    deterministic d s (d s) = 1 := by
  classical
  change (let _ := Classical.decEq (A s); if d s = d s then (1 : ℝ) else 0) = 1
  simp

@[simp] theorem deterministic_apply_of_ne (d : (s : S) → A s) {s : S} {a : A s} (ha : a ≠ d s) :
    deterministic d s a = 0 := by
  classical
  change (let _ := Classical.decEq (A s); if a = d s then (1 : ℝ) else 0) = 0
  simp [ha]

/-- Construct a stationary policy from a nonnegative occupancy vector `ρ` by normalizing where
$\sum_{a'} \rho(s, a') > 0$ and falling back to `defaultPolicy` elsewhere. -/
@[expose] def ofOccupancy (ρ : ((s : S) × A s) → ℝ) (hρ : ∀ sa, 0 ≤ ρ sa)
    (defaultPolicy : StationaryPolicy S A) : StationaryPolicy S A where
  prob s a :=
    if 0 < ∑ a' : A s, ρ ⟨s, a'⟩ then ρ ⟨s, a⟩ / ∑ a' : A s, ρ ⟨s, a'⟩
    else defaultPolicy s a
  prob_nonneg s a := by
    split_ifs with h
    · exact div_nonneg (hρ ⟨s, a⟩) h.le
    · exact defaultPolicy.prob_nonneg s a
  prob_sum s := by
    split_ifs with h
    · rw [← Finset.sum_div, div_self h.ne']
    · exact defaultPolicy.prob_sum s

theorem ofOccupancy_apply_of_pos (ρ : ((s : S) × A s) → ℝ) (hρ : ∀ sa, 0 ≤ ρ sa)
    (defaultPolicy : StationaryPolicy S A) {s : S} (hs : 0 < ∑ a' : A s, ρ ⟨s, a'⟩)
    (a : A s) : ofOccupancy ρ hρ defaultPolicy s a = ρ ⟨s, a⟩ / ∑ a' : A s, ρ ⟨s, a'⟩ := by
  simp [ofOccupancy, hs]

theorem ofOccupancy_apply_of_not_pos (ρ : ((s : S) × A s) → ℝ) (hρ : ∀ sa, 0 ≤ ρ sa)
    (defaultPolicy : StationaryPolicy S A) {s : S} (hs : ¬ 0 < ∑ a' : A s, ρ ⟨s, a'⟩)
    (a : A s) : ofOccupancy ρ hρ defaultPolicy s a = defaultPolicy s a := by
  simp [ofOccupancy, hs]

end StationaryPolicy

/-! ### 2. Constrained Markov Decision Process Tuple -/

/-- Discrete-time infinite-horizon discounted constrained Markov decision process (CMDP) tuple
$(S, A, \mathcal{K}, \gamma, p, c, (d^k)_{k \in K}, (\xi_k)_{k \in K})$ with $\alpha \in (0, 1)$. -/
@[ext]
structure ConstrainedMDP (S : Type*) (A : S → Type*) (K : Type*)
    [Fintype S] [∀ s, Fintype (A s)] where
  /-- Initial state probability distribution $\gamma$. -/
  γ : S → ℝ
  /-- Initial state probabilities are nonnegative. -/
  γ_nonneg : ∀ s, 0 ≤ γ s
  /-- Initial state probabilities sum to `1`. -/
  γ_sum : ∑ s, γ s = 1
  /-- State transition probabilities $p(s' \mid s, a)$. -/
  p : ((s : S) × A s) → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  p_nonneg : ∀ sa s', 0 ≤ p sa s'
  /-- Transition probabilities from each state-action pair sum to `1`. -/
  p_sum : ∀ sa, ∑ s', p sa s' = 1
  /-- Objective running cost vector $c$. -/
  c : ((s : S) × A s) → ℝ
  /-- Constraint running cost vectors $d^k$ for $k \in K$. -/
  d : K → ((s : S) × A s) → ℝ
  /-- Constraint upper bounds $\xi_k$ for $k \in K$. -/
  ξ : K → ℝ
  /-- Discount factor $\alpha \in (0, 1)$. -/
  α : ℝ
  /-- Strict positivity of the discount factor. -/
  α_pos : 0 < α
  /-- Strict sub-unit discount factor. -/
  α_lt_one : α < 1

namespace ConstrainedMDP
variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Every CMDP has a nonempty state space because initial probabilities sum to `1`. -/
theorem nonempty_state (M : ConstrainedMDP S A K) : Nonempty S := by
  by_contra hempty
  have h0 : ∑ s : S, M.γ s = 0 :=
    Finset.sum_eq_zero fun s _ ↦ False.elim ((not_nonempty_iff.mp hempty).false s)
  linarith [M.γ_sum]

@[simp] theorem sum_γ (M : ConstrainedMDP S A K) : ∑ s : S, M.γ s = 1 := M.γ_sum
@[simp] theorem sum_p (M : ConstrainedMDP S A K) (sa : (s : S) × A s) : ∑ s' : S, M.p sa s' = 1 :=
  M.p_sum sa
theorem one_sub_α_pos (M : ConstrainedMDP S A K) : 0 < 1 - M.α := sub_pos.mpr M.α_lt_one

/-- Replace the transition kernel `p` while keeping `γ`, `c`, `d`, `ξ`, and `α` unchanged. -/
@[expose] def withTransition (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (hp'_nonneg : ∀ sa s', 0 ≤ p' sa s') (hp'_sum : ∀ sa, ∑ s', p' sa s' = 1) :
    ConstrainedMDP S A K where
  γ := M.γ; γ_nonneg := M.γ_nonneg; γ_sum := M.γ_sum
  p := p'; p_nonneg := hp'_nonneg; p_sum := hp'_sum
  c := M.c; d := M.d; ξ := M.ξ; α := M.α; α_pos := M.α_pos; α_lt_one := M.α_lt_one

@[simp] theorem withTransition_γ (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).γ = M.γ := rfl
@[simp] theorem withTransition_p (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).p = p' := rfl
@[simp] theorem withTransition_c (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).c = M.c := rfl
@[simp] theorem withTransition_d (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).d = M.d := rfl
@[simp] theorem withTransition_ξ (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).ξ = M.ξ := rfl
@[simp] theorem withTransition_α (M : ConstrainedMDP S A K) (p' : ((s : S) × A s) → S → ℝ)
    (h1 : ∀ sa s', 0 ≤ p' sa s') (h2 : ∀ sa, ∑ s', p' sa s' = 1) :
    (M.withTransition p' h1 h2).α = M.α := rfl

end ConstrainedMDP

/-! ### 3. Trajectory Space, Stationary Matrices, and Ionescu–Tulcea Measure -/

/-- Single state-action coordinate along an infinite CMDP trajectory, endowed with the discrete
σ-algebra to avoid requiring ambient measurable-space instances on `S` and `A`. -/
@[ext]
structure TrajStep (S : Type*) (A : S → Type*) where
  /-- Underlying state-action pair `(s, a)`. -/
  toSigma : (s : S) × A s

namespace TrajStep

/-- Canonical equivalence between `TrajStep S A` and `(s : S) × A s`. -/
@[expose] def equivSigma (S : Type*) (A : S → Type*) : TrajStep S A ≃ (s : S) × A s where
  toFun := TrajStep.toSigma; invFun := TrajStep.mk; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equivSigma_apply {S : Type*} {A : S → Type*} (x : TrajStep S A) :
    equivSigma S A x = x.toSigma := rfl
@[simp] theorem equivSigma_symm_apply {S : Type*} {A : S → Type*} (sa : (s : S) × A s) :
    (equivSigma S A).symm sa = ⟨sa⟩ := rfl

/-- Discrete measurable space structure on `TrajStep S A`. -/
instance instMeasurableSpace (S : Type*) (A : S → Type*) : MeasurableSpace (TrajStep S A) := ⊤

/-- Every subset of `TrajStep S A` is measurable under the discrete σ-algebra. -/
instance instDiscreteMeasurableSpace (S : Type*) (A : S → Type*) :
    DiscreteMeasurableSpace (TrajStep S A) :=
  inferInstanceAs (@DiscreteMeasurableSpace (TrajStep S A) ⊤)

/-- Finite type instance on `TrajStep S A` transported from `(s : S) × A s`. -/
instance instFintype (S : Type*) (A : S → Type*) [Fintype S] [∀ s, Fintype (A s)] :
    Fintype (TrajStep S A) := Fintype.ofEquiv ((s : S) × A s) (equivSigma S A).symm

end TrajStep

section StationaryMatrixDefs
variable {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)]

/-- State-indexed expected running cost vector $c_f(s) = \sum_{a \in A(s)} f(s, a)\,c(s, a)$. -/
@[expose] def stationaryCostVec (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A s, f s a * cost ⟨s, a⟩

theorem stationaryCostVec_def (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) :
    stationaryCostVec f cost = fun s ↦ ∑ a : A s, f s a * cost ⟨s, a⟩ := rfl

@[simp, grind =] theorem stationaryCostVec_apply (f : StationaryPolicy S A)
    (cost : ((s : S) × A s) → ℝ) (s : S) :
    stationaryCostVec f cost s = ∑ a : A s, f s a * cost ⟨s, a⟩ := rfl

/-- Induced Markov transition matrix $P_f(s, s') = \sum_{a \in A(s)} f(s, a)\,p(s' \mid s, a)$. -/
@[expose] def stationaryTransitionMatrix (p : ((s : S) × A s) → S → ℝ)
    (f : StationaryPolicy S A) : Matrix S S ℝ :=
  fun s s' ↦ ∑ a : A s, f s a * p ⟨s, a⟩ s'

theorem stationaryTransitionMatrix_def (p : ((s : S) × A s) → S → ℝ)
    (f : StationaryPolicy S A) :
    stationaryTransitionMatrix p f = fun s s' ↦ ∑ a : A s, f s a * p ⟨s, a⟩ s' := rfl

@[simp, grind =] theorem stationaryTransitionMatrix_apply (p : ((s : S) × A s) → S → ℝ)
    (f : StationaryPolicy S A) (s s' : S) :
    stationaryTransitionMatrix p f s s' = ∑ a : A s, f s a * p ⟨s, a⟩ s' := rfl

end StationaryMatrixDefs

namespace ConstrainedMDP

section TrajectoryMeasure
variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

private def trajInitPMF (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) : PMF (TrajStep S A) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (M.γ x.toSigma.1 * fh.rule 0 (Fin.elim0, x.toSigma.1) x.toSigma.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · have hsum : ∑ x : TrajStep S A,
            M.γ x.toSigma.1 * fh.rule 0 (Fin.elim0, x.toSigma.1) x.toSigma.2 = 1 := by
          refine (Fintype.sum_equiv (TrajStep.equivSigma S A) _
            (fun sa ↦ M.γ sa.1 * fh.rule 0 (Fin.elim0, sa.1) sa.2) (fun _ ↦ rfl)).trans ?_
          rw [Fintype.sum_sigma]
          have hrow (s : S) : ∑ a : A s, M.γ s * fh.rule 0 (Fin.elim0, s) a = M.γ s := by
            rw [← Finset.mul_sum, fh.rule_sum 0 (Fin.elim0, s), mul_one]
          simp_rw [hrow, M.sum_γ]
        rw [hsum, ENNReal.ofReal_one]
      · exact fun x _ ↦ mul_nonneg (M.γ_nonneg x.toSigma.1)
          (fh.rule_nonneg 0 (Fin.elim0, x.toSigma.1) x.toSigma.2))

private abbrev trajPrefixToHistory (t : ℕ) (u : (i : Iic t) → TrajStep S A) (s' : S) :
    History S A (t + 1) :=
  (fun k : Fin (t + 1) ↦ (u ⟨k.1, mem_Iic.2 (Nat.le_of_lt_succ k.2)⟩).toSigma, s')

private def trajStepPMF (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (u : (i : Iic t) → TrajStep S A) : PMF (TrajStep S A) :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma y.toSigma.1 *
      fh.rule (t + 1) (trajPrefixToHistory t u y.toSigma.1) y.toSigma.2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · have hsum : ∑ y : TrajStep S A,
            M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma y.toSigma.1 *
              fh.rule (t + 1) (trajPrefixToHistory t u y.toSigma.1) y.toSigma.2 = 1 := by
          refine (Fintype.sum_equiv (TrajStep.equivSigma S A) _
            (fun sa ↦ M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma sa.1 *
              fh.rule (t + 1) (trajPrefixToHistory t u sa.1) sa.2) (fun _ ↦ rfl)).trans ?_
          rw [Fintype.sum_sigma]
          have hrow (s : S) : ∑ a : A s, M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s *
              fh.rule (t + 1) (trajPrefixToHistory t u s) a =
              M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s := by
            rw [← Finset.mul_sum, fh.rule_sum (t + 1) (trajPrefixToHistory t u s), mul_one]
          simp_rw [hrow, M.sum_p]
        rw [hsum, ENNReal.ofReal_one]
      · exact fun y _ ↦ mul_nonneg (M.p_nonneg _ _) (fh.rule_nonneg _ _ _))

private def trajStepKernel (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ) :
    Kernel ((i : Iic t) → TrajStep S A) (TrajStep S A) :=
  Kernel.ofPMF (M.trajStepPMF fh t)

private instance instIsMarkovKernelTrajStepKernel (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (t : ℕ) : IsMarkovKernel (M.trajStepKernel fh t) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Genuine infinite-horizon trajectory probability measure $\mathbb{P}_\gamma^{f^h}$ on
$\mathbb{N} \to \mathrm{TrajStep}\,S\,A$ constructed via the Ionescu–Tulcea theorem. -/
def trajMeasure (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) :
    Measure (ℕ → TrajStep S A) :=
  Kernel.trajMeasure (X := fun _ ↦ TrajStep S A) (M.trajInitPMF fh).toMeasure
    (M.trajStepKernel fh)

/-- The trajectory measure `M.trajMeasure fh` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) : IsProbabilityMeasure (M.trajMeasure fh) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

/-- Marginal probability $\mathbb{P}_\gamma^{f^h}(\mathbb{X}_t = s, \mathbb{A}_t = a)$. -/
@[expose] def trajStateActionProb (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (sa : (s : S) × A s) : ℝ := (M.trajMeasure fh).real {ω | (ω t).toSigma = sa}

theorem trajStateActionProb_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (sa : (s : S) × A s) :
    M.trajStateActionProb fh t sa = (M.trajMeasure fh).real {ω | (ω t).toSigma = sa} := rfl

/-- Marginal state-action probabilities are nonnegative. -/
theorem trajStateActionProb_nonneg (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (sa : (s : S) × A s) : 0 ≤ M.trajStateActionProb fh t sa := measureReal_nonneg

private lemma trajStateActionProb_eq_map_real (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (t : ℕ) (sa : (s : S) × A s) :
    M.trajStateActionProb fh t sa = ((M.trajMeasure fh).map (fun ω ↦ ω t)).real {⟨sa⟩} := by
  rw [trajStateActionProb_def, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _)]
  congr 2; ext ω; simp [TrajStep.ext_iff]

/-- State-action probabilities at any fixed time `t` sum to `1`. -/
theorem sum_trajStateActionProb (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ) :
    ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa = 1 := by
  have hprob : IsProbabilityMeasure ((M.trajMeasure fh).map (fun ω ↦ ω t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).mpr inferInstance
  simp_rw [trajStateActionProb_eq_map_real]
  refine (Fintype.sum_equiv (TrajStep.equivSigma S A)
    (fun x ↦ ((M.trajMeasure fh).map (fun ω ↦ ω t)).real {x})
    (fun sa ↦ ((M.trajMeasure fh).map (fun ω ↦ ω t)).real {⟨sa⟩}) (fun _ ↦ rfl)).symm.trans ?_
  rw [sum_measureReal_singleton, Finset.coe_univ, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Marginal state-action probabilities are at most `1`. -/
theorem trajStateActionProb_le_one (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (sa : (s : S) × A s) : M.trajStateActionProb fh t sa ≤ 1 := by
  rw [← M.sum_trajStateActionProb fh t]
  exact Finset.single_le_sum (fun b _ ↦ M.trajStateActionProb_nonneg fh t b) (Finset.mem_univ sa)

/-- Expectation of a running cost `cost` at time `t` under `M.trajMeasure fh`. -/
theorem integral_trajMeasure_eval (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (t : ℕ)
    (cost : ((s : S) × A s) → ℝ) :
    ∫ ω, cost (ω t).toSigma ∂(M.trajMeasure fh) =
      ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa * cost sa := by
  have hprob : IsProbabilityMeasure ((M.trajMeasure fh).map (fun ω ↦ ω t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).mpr inferInstance
  change ∫ ω, (cost ∘ TrajStep.toSigma) (ω t) ∂(M.trajMeasure fh) = _
  rw [← integral_map (measurable_pi_apply t).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp_rw [Function.comp_apply, smul_eq_mul, trajStateActionProb_eq_map_real]
  exact Fintype.sum_equiv (TrajStep.equivSigma S A) _ _ (fun _ ↦ rfl)

/-- Initial-time state-action probability $\mathbb{P}_\gamma^{f^h}(X_0 = s, A_0 = a)
= \gamma(s) f^h_0((s), a)$. -/
theorem trajStateActionProb_zero (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (s : S) (a : A s) :
    M.trajStateActionProb fh 0 ⟨s, a⟩ = M.γ s * fh.rule 0 (Fin.elim0, s) a := by
  have hzero : (M.trajMeasure fh).map (fun ω ↦ ω 0) = (M.trajInitPMF fh).toMeasure := by
    let e : ((i : Iic (0 : ℕ)) → TrajStep S A) ≃ᵐ TrajStep S A := MeasurableEquiv.piUnique _
    have hcomp : (fun ω : ℕ → TrajStep S A ↦ ω 0) = e ∘ frestrictLe 0 := rfl
    have hpre : (M.trajMeasure fh).map (frestrictLe 0) =
        (M.trajInitPMF fh).toMeasure.map e.symm := by
      rw [trajMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    rw [hcomp, ← Measure.map_map e.measurable (measurable_frestrictLe 0), hpre,
      Measure.map_map e.measurable e.symm.measurable]
    have hid : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
    rw [hid, Measure.map_id]
  rw [trajStateActionProb_eq_map_real, hzero, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), trajInitPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (mul_nonneg (M.γ_nonneg s)
      (fh.rule_nonneg 0 (Fin.elim0, s) a))]

theorem sum_trajStateActionProb_zero (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (s : S) : ∑ a : A s, M.trajStateActionProb fh 0 ⟨s, a⟩ = M.γ s := by
  simp_rw [trajStateActionProb_zero, ← Finset.mul_sum]
  rw [fh.rule_sum 0 (Fin.elim0, s), mul_one]

private lemma trajMeasure_succ_apply_real (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (t : ℕ) (E : Set (TrajStep S A)) (g : (s : S) × A s → ℝ) (hg : ∀ sa, 0 ≤ g sa)
    (hkern : ∀ u : (i : Iic t) → TrajStep S A,
      (M.trajStepKernel fh t u) E = ENNReal.ofReal (g (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma)) :
    ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))).real E =
      ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa * g sa := by
  have hE : MeasurableSet E := .of_discrete
  have hmap_eval : ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))) E =
      ((M.trajMeasure fh).map (fun ω ↦ (frestrictLe t ω, ω (t + 1)))) (Set.univ ×ˢ E) := by
    rw [Measure.map_apply (measurable_pi_apply (t + 1)) hE,
      Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hE)]
    congr 1; ext ω; simp
  have hcomp : ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))) E =
      ∫⁻ u, (M.trajStepKernel fh t u) E ∂((M.trajMeasure fh).map (frestrictLe t)) := by
    rw [hmap_eval, trajMeasure, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply (MeasurableSet.univ.prod hE)]
    exact lintegral_congr fun u ↦ by simp
  let last : ((i : Iic t) → TrajStep S A) → TrajStep S A := fun u ↦ u ⟨t, mem_Iic.2 le_rfl⟩
  have hlast : (fun ω : ℕ → TrajStep S A ↦ ω t) = last ∘ frestrictLe t := rfl
  have hprob : IsProbabilityMeasure ((M.trajMeasure fh).map (fun ω ↦ ω t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).mpr inferInstance
  have hint : ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))) E =
      ∑ x : TrajStep S A, ((M.trajMeasure fh).map (fun ω ↦ ω t)) {x} *
        ENNReal.ofReal (g x.toSigma) := by
    rw [hcomp]; simp_rw [hkern]
    rw [← lintegral_map (f := fun x : TrajStep S A ↦ ENNReal.ofReal (g x.toSigma)) (g := last)
        Measurable.of_discrete (measurable_pi_apply _),
      Measure.map_map (measurable_pi_apply _ : Measurable last) (measurable_frestrictLe t),
      ← hlast, lintegral_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [measureReal_def, hint, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top]
  refine Fintype.sum_equiv (TrajStep.equivSigma S A) _ _ fun x ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal (hg x.toSigma),
    ← TrajStep.equivSigma_apply, ← trajStateActionProb_eq_map_real]
  cases x; rfl

/-- One-step state-marginal Chapman–Kolmogorov identity for arbitrary history-dependent policies. -/
theorem sum_trajStateActionProb_succ (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (t : ℕ) (s' : S) :
    ∑ a' : A s', M.trajStateActionProb fh (t + 1) ⟨s', a'⟩ =
      ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa * M.p sa s' := by
  classical
  let E : Set (TrajStep S A) := {y | y.toSigma.1 = s'}
  have hkern : ∀ u : (i : Iic t) → TrajStep S A,
      (M.trajStepKernel fh t u) E = ENNReal.ofReal (M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s') :=
    fun u ↦ by
      rw [trajStepKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply _ .of_discrete, tsum_fintype]
      have h1 : (∑ y : TrajStep S A, E.indicator (M.trajStepPMF fh t u) y) =
          ∑ s : S, ∑ a : A s, (if s = s' then ENNReal.ofReal (M.p
            (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s * fh.rule (t + 1) (trajPrefixToHistory t u s) a)
            else 0) := by
        calc
          ∑ y : TrajStep S A, E.indicator (M.trajStepPMF fh t u) y
            = ∑ sa : (s : S) × A s, if sa.1 = s' then ENNReal.ofReal (M.p
                (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma sa.1 *
                fh.rule (t + 1) (trajPrefixToHistory t u sa.1) sa.2) else 0 :=
                Fintype.sum_equiv (TrajStep.equivSigma S A) _ _ fun y ↦ by
                  by_cases hy : y.toSigma.1 = s' <;> simp [E, hy, trajStepPMF]
          _ = _ := Fintype.sum_sigma _
      have hsplit (s : S) : (∑ a : A s, if s = s' then ENNReal.ofReal
          (M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s * fh.rule (t + 1) (trajPrefixToHistory t u s) a)
          else 0) = if s = s' then ∑ a : A s, ENNReal.ofReal
          (M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s * fh.rule (t + 1) (trajPrefixToHistory t u s) a)
          else 0 := by by_cases hs : s = s' <;> simp [hs]
      rw [h1]
      simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
          mul_nonneg (M.p_nonneg _ _) (fh.rule_nonneg _ _ _),
        ← Finset.mul_sum, fh.rule_sum (t + 1) (trajPrefixToHistory t u s'), mul_one]
  have hreal := M.trajMeasure_succ_apply_real fh t E (fun sa ↦ M.p sa s')
    (fun sa ↦ M.p_nonneg sa s') hkern
  have hprob : IsProbabilityMeasure ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (t + 1)).aemeasurable).mpr
      inferInstance
  have hlhs : ((M.trajMeasure fh).map (fun ω ↦ ω (t + 1))).real E =
      ∑ a' : A s', M.trajStateActionProb fh (t + 1) ⟨s', a'⟩ := by
    let ν := (M.trajMeasure fh).map (fun ω ↦ ω (t + 1))
    have hcoe : (↑(Finset.univ.filter fun y : TrajStep S A ↦ y.toSigma.1 = s') :
        Set (TrajStep S A)) = E := by ext y; simp [E]
    rw [← hcoe, ← sum_measureReal_singleton, Finset.sum_filter]
    calc
      ∑ y : TrajStep S A, (if y.toSigma.1 = s' then ν.real {y} else 0)
        = ∑ sa : (s : S) × A s, (if sa.1 = s' then ν.real {⟨sa⟩} else 0) :=
            Fintype.sum_equiv (TrajStep.equivSigma S A) _ _ fun y ↦ by cases y; rfl
      _ = ∑ s : S, ∑ a : A s, (if s = s' then ν.real {⟨⟨s, a⟩⟩} else 0) := Fintype.sum_sigma _
      _ = ∑ a' : A s', ν.real {⟨⟨s', a'⟩⟩} := by
            have hsp (s : S) : (∑ a : A s, if s = s' then ν.real {⟨⟨s, a⟩⟩} else 0) =
                if s = s' then ∑ a : A s, ν.real {⟨⟨s, a⟩⟩} else 0 := by
              by_cases h : s = s' <;> simp [h]
            simp [hsp]
      _ = ∑ a' : A s', M.trajStateActionProb fh (t + 1) ⟨s', a'⟩ := by
            simp_rw [trajStateActionProb_eq_map_real]
            rfl
  rwa [hlhs] at hreal

/-- Action conditional factorization for Markovian policies. -/
theorem trajStateActionProb_markov (M : ConstrainedMDP S A K) (fm : MarkovPolicy S A)
    (t : ℕ) (s : S) (a : A s) :
    M.trajStateActionProb fm.toHistoryPolicy t ⟨s, a⟩ =
      (∑ a' : A s, M.trajStateActionProb fm.toHistoryPolicy t ⟨s, a'⟩) * fm.rule t s a := by
  cases t with
  | zero =>
    rw [sum_trajStateActionProb_zero, trajStateActionProb_zero, MarkovPolicy.toHistoryPolicy_rule]
  | succ t =>
    have hkern : ∀ u : (i : Iic t) → TrajStep S A,
        (M.trajStepKernel fm.toHistoryPolicy t u) {⟨⟨s, a⟩⟩} =
          ENNReal.ofReal (M.p (u ⟨t, mem_Iic.2 le_rfl⟩).toSigma s * fm.rule (t + 1) s a) :=
      fun u ↦ by
        rw [trajStepKernel, Kernel.ofPMF_apply_singleton, trajStepPMF, PMF.ofFintype_apply]; rfl
    have hreal := M.trajMeasure_succ_apply_real fm.toHistoryPolicy t {⟨⟨s, a⟩⟩}
      (fun sa ↦ M.p sa s * fm.rule (t + 1) s a)
      (fun sa ↦ mul_nonneg (M.p_nonneg sa s) (fm.rule_nonneg (t + 1) s a)) hkern
    rw [← trajStateActionProb_eq_map_real] at hreal
    simp_rw [← mul_assoc, ← Finset.sum_mul] at hreal
    rwa [← sum_trajStateActionProb_succ] at hreal

/-- For a stationary policy `f`, the time-`t` state marginal equals `(M.γ ᵥ* (P_f ^ t)) s`. -/
theorem sum_trajStateActionProb_stationary [DecidableEq S] (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (t : ℕ) (s : S) :
    ∑ a : A s, M.trajStateActionProb f.toHistoryPolicy t ⟨s, a⟩ =
      (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s := by
  induction t generalizing s with
  | zero => rw [pow_zero, Matrix.vecMul_one, sum_trajStateActionProb_zero]
  | succ t ih =>
    rw [sum_trajStateActionProb_succ, Fintype.sum_sigma]
    have hterm (s₀ : S) (a₀ : A s₀) :
        M.trajStateActionProb f.toHistoryPolicy t ⟨s₀, a₀⟩ * M.p ⟨s₀, a₀⟩ s =
          (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s₀ *
            (f s₀ a₀ * M.p ⟨s₀, a₀⟩ s) := by
      have hm := M.trajStateActionProb_markov f.toMarkovPolicy t s₀ a₀
      change M.trajStateActionProb f.toHistoryPolicy t ⟨s₀, a₀⟩ =
        (∑ a' : A s₀, M.trajStateActionProb f.toHistoryPolicy t ⟨s₀, a'⟩) * f s₀ a₀ at hm
      rw [hm, ih s₀, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, ← stationaryTransitionMatrix_apply]
    change ∑ s₀ : S, (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s₀ *
        stationaryTransitionMatrix M.p f s₀ s =
      (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ (t + 1))) s
    rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl

/-- For a stationary policy `f`, the time-`t` state-action probability equals
`(M.γ ᵥ* (P_f ^ t)) s * f s a`. -/
theorem trajStateActionProb_stationary [DecidableEq S] (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (t : ℕ) (s : S) (a : A s) :
    M.trajStateActionProb f.toHistoryPolicy t ⟨s, a⟩ =
      (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s * f s a := by
  have hm := M.trajStateActionProb_markov f.toMarkovPolicy t s a
  change M.trajStateActionProb f.toHistoryPolicy t ⟨s, a⟩ =
    (∑ a' : A s, M.trajStateActionProb f.toHistoryPolicy t ⟨s, a'⟩) * f s a at hm
  rw [hm, sum_trajStateActionProb_stationary]

end TrajectoryMeasure

/-! ### 4. Occupation Measures and Discounted Costs -/

section OccupationAndCost
variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Summability of the discounted state-action occupancy series. -/
theorem summable_discount_mul_trajStateActionProb (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (sa : (s : S) × A s) :
    Summable (fun t : ℕ ↦ M.α ^ t * M.trajStateActionProb fh t sa) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one M.α_pos.le M.α_lt_one) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.α_pos.le t),
    abs_of_nonneg (M.trajStateActionProb_nonneg fh t sa)]
  exact mul_le_of_le_one_right (pow_nonneg M.α_pos.le t) (M.trajStateActionProb_le_one fh t sa)

/-- Summability of the discounted expected running cost series. -/
theorem summable_discount_mul_integral_cost (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (cost : ((s : S) × A s) → ℝ) :
    Summable (fun t : ℕ ↦ M.α ^ t * ∫ ω, cost (ω t).toSigma ∂(M.trajMeasure fh)) := by
  let C : ℝ := ∑ sa : (s : S) × A s, |cost sa|
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one M.α_pos.le M.α_lt_one).mul_left C) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.α_pos.le t),
    integral_trajMeasure_eval]
  calc
    M.α ^ t * |∑ sa, M.trajStateActionProb fh t sa * cost sa|
      ≤ M.α ^ t * ∑ sa, |M.trajStateActionProb fh t sa * cost sa| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg M.α_pos.le t)
    _ = M.α ^ t * ∑ sa, M.trajStateActionProb fh t sa * |cost sa| := by
        congr 1; exact Finset.sum_congr rfl fun sa _ ↦ by
          rw [abs_mul, abs_of_nonneg (M.trajStateActionProb_nonneg fh t sa)]
    _ ≤ M.α ^ t * ∑ sa, 1 * |cost sa| := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sa _ ↦
        mul_le_mul_of_nonneg_right (M.trajStateActionProb_le_one fh t sa) (abs_nonneg _))
        (pow_nonneg M.α_pos.le t)
    _ = C * M.α ^ t := by simp [C, mul_comm]

/-- Discounted occupation measure $g_\alpha(\gamma, f^h; s, a) =
(1 - \alpha) \sum_{t=0}^\infty \alpha^t \mathbb{P}_\gamma^{f^h}(X_t = s, A_t = a)$. -/
@[expose] def occupationMeasure (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (sa : (s : S) × A s) : ℝ :=
  (1 - M.α) * ∑' t : ℕ, M.α ^ t * M.trajStateActionProb fh t sa

theorem occupationMeasure_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (sa : (s : S) × A s) :
    M.occupationMeasure fh sa = (1 - M.α) * ∑' t : ℕ, M.α ^ t * M.trajStateActionProb fh t sa :=
  rfl

theorem occupationMeasure_nonneg (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (sa : (s : S) × A s) : 0 ≤ M.occupationMeasure fh sa :=
  mul_nonneg M.one_sub_α_pos.le (tsum_nonneg fun t ↦
    mul_nonneg (pow_nonneg M.α_pos.le t) (M.trajStateActionProb_nonneg fh t sa))

/-- Total mass of the discounted occupation measure equals `1`. -/
theorem sum_occupationMeasure (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) :
    ∑ sa : (s : S) × A s, M.occupationMeasure fh sa = 1 := by
  simp_rw [occupationMeasure_def, ← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun sa _ ↦ M.summable_discount_mul_trajStateActionProb fh sa]
  have hterm : (fun t : ℕ ↦ ∑ sa : (s : S) × A s, M.α ^ t * M.trajStateActionProb fh t sa) =
      fun t : ℕ ↦ M.α ^ t := by
    ext t; rw [← Finset.mul_sum, M.sum_trajStateActionProb fh t, mul_one]
  rw [hterm, tsum_geometric_of_lt_one M.α_pos.le M.α_lt_one]
  exact mul_inv_cancel₀ M.one_sub_α_pos.ne'

theorem occupationMeasure_le_one (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (sa : (s : S) × A s) : M.occupationMeasure fh sa ≤ 1 := by
  rw [← M.sum_occupationMeasure fh]
  exact Finset.single_le_sum (fun b _ ↦ M.occupationMeasure_nonneg fh b) (Finset.mem_univ sa)

/-- Normalized expected $\alpha$-discounted cost. -/
@[expose] def discountedCost (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (cost : ((s : S) × A s) → ℝ) : ℝ :=
  (1 - M.α) * ∑' t : ℕ, M.α ^ t * ∫ ω, cost (ω t).toSigma ∂(M.trajMeasure fh)

theorem discountedCost_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A)
    (cost : ((s : S) × A s) → ℝ) : M.discountedCost fh cost =
      (1 - M.α) * ∑' t : ℕ, M.α ^ t * ∫ ω, cost (ω t).toSigma ∂(M.trajMeasure fh) := rfl

/-- Discounted cost equals the inner product of `M.occupationMeasure fh` with `cost`. -/
theorem discountedCost_eq_sum_occupationMeasure (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (cost : ((s : S) × A s) → ℝ) :
    M.discountedCost fh cost = ∑ sa : (s : S) × A s, M.occupationMeasure fh sa * cost sa := by
  rw [discountedCost_def]
  simp_rw [integral_trajMeasure_eval, Finset.mul_sum, ← mul_assoc]
  rw [Summable.tsum_finsetSum (fun sa _ ↦
    (M.summable_discount_mul_trajStateActionProb fh sa).mul_right (cost sa)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun sa _ ↦ by rw [tsum_mul_right, occupationMeasure_def, mul_assoc]

/-- Objective expected discounted cost $C_\alpha(\gamma, f^h)$. -/
@[expose] def objectiveCost (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) : ℝ :=
  M.discountedCost fh M.c

theorem objectiveCost_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) :
    M.objectiveCost fh = M.discountedCost fh M.c := rfl

/-- Objective cost equals the inner product of `M.occupationMeasure fh` with `M.c`. -/
theorem objectiveCost_eq_sum_occupationMeasure (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) :
    M.objectiveCost fh = ∑ sa : (s : S) × A s, M.occupationMeasure fh sa * M.c sa :=
  M.discountedCost_eq_sum_occupationMeasure fh M.c

/-- Constraint expected discounted cost $D_\alpha^k(\gamma, f^h)$ for index `k : K`. -/
@[expose] def constraintCost (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (k : K) : ℝ :=
  M.discountedCost fh (M.d k)

theorem constraintCost_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) (k : K) :
    M.constraintCost fh k = M.discountedCost fh (M.d k) := rfl

/-- Constraint cost equals the inner product of `M.occupationMeasure fh` with `M.d k`. -/
theorem constraintCost_eq_sum_occupationMeasure (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) (k : K) :
    M.constraintCost fh k = ∑ sa : (s : S) × A s, M.occupationMeasure fh sa * M.d k sa :=
  M.discountedCost_eq_sum_occupationMeasure fh (M.d k)

/-- Feasibility predicate for `\eqref{COP_HD_policy}`: $D_\alpha^k(\gamma, f^h) \le \xi_k$. -/
@[expose] def IsClassicalFeasible (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) : Prop :=
  ∀ k : K, M.constraintCost fh k ≤ M.ξ k

theorem isClassicalFeasible_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) :
    M.IsClassicalFeasible fh ↔ ∀ k : K, M.constraintCost fh k ≤ M.ξ k := Iff.rfl

@[simp, grind =] theorem isClassicalFeasible_iff (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) : M.IsClassicalFeasible fh ↔ ∀ k : K, M.constraintCost fh k ≤ M.ξ k :=
  Iff.rfl

/-- Optimality predicate for `\eqref{COP_HD_policy}` over history-dependent policies. -/
@[expose] def IsClassicalOptimal (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) : Prop :=
  M.IsClassicalFeasible fh ∧ ∀ fh' : HistoryPolicy S A, M.IsClassicalFeasible fh' →
    M.objectiveCost fh ≤ M.objectiveCost fh'

theorem isClassicalOptimal_def (M : ConstrainedMDP S A K) (fh : HistoryPolicy S A) :
    M.IsClassicalOptimal fh ↔ M.IsClassicalFeasible fh ∧
      ∀ fh' : HistoryPolicy S A, M.IsClassicalFeasible fh' →
        M.objectiveCost fh ≤ M.objectiveCost fh' := Iff.rfl

@[simp, grind =] theorem isClassicalOptimal_iff (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) : M.IsClassicalOptimal fh ↔ M.IsClassicalFeasible fh ∧
      ∀ fh' : HistoryPolicy S A, M.IsClassicalFeasible fh' →
        M.objectiveCost fh ≤ M.objectiveCost fh' := Iff.rfl

/-- Achievable objective upper bounds `{z | ∃ fh, IsClassicalFeasible fh ∧ C_α(fh) ≤ z}`. -/
@[expose] def classicalFeasibleValues (M : ConstrainedMDP S A K) : Set ℝ :=
  {z | ∃ fh : HistoryPolicy S A, M.IsClassicalFeasible fh ∧ M.objectiveCost fh ≤ z}

theorem classicalFeasibleValues_def (M : ConstrainedMDP S A K) :
    M.classicalFeasibleValues =
      {z | ∃ fh : HistoryPolicy S A, M.IsClassicalFeasible fh ∧ M.objectiveCost fh ≤ z} := rfl

/-- Achievable objective upper bounds over stationary policies. -/
@[expose] def stationaryFeasibleValues (M : ConstrainedMDP S A K) : Set ℝ :=
  {z | ∃ f : StationaryPolicy S A,
    M.IsClassicalFeasible f.toHistoryPolicy ∧ M.objectiveCost f.toHistoryPolicy ≤ z}

theorem stationaryFeasibleValues_def (M : ConstrainedMDP S A K) :
    M.stationaryFeasibleValues = {z | ∃ f : StationaryPolicy S A,
      M.IsClassicalFeasible f.toHistoryPolicy ∧ M.objectiveCost f.toHistoryPolicy ≤ z} := rfl

/-- Extended-real optimal value of `\eqref{COP_HD_policy}` (`⊤` when infeasible). -/
@[expose] def classicalOptVal (M : ConstrainedMDP S A K) : EReal :=
  ⨅ fh ∈ {fh : HistoryPolicy S A | M.IsClassicalFeasible fh}, (M.objectiveCost fh : EReal)

theorem classicalOptVal_def (M : ConstrainedMDP S A K) :
    M.classicalOptVal =
      ⨅ fh ∈ {fh : HistoryPolicy S A | M.IsClassicalFeasible fh},
        (M.objectiveCost fh : EReal) := rfl

/-- Extended-real optimal value of `\eqref{COP_HD_policy}` restricted to stationary policies. -/
@[expose] def stationaryOptVal (M : ConstrainedMDP S A K) : EReal :=
  ⨅ f ∈ {f : StationaryPolicy S A | M.IsClassicalFeasible f.toHistoryPolicy},
    (M.objectiveCost f.toHistoryPolicy : EReal)

theorem stationaryOptVal_def (M : ConstrainedMDP S A K) :
    M.stationaryOptVal =
      ⨅ f ∈ {f : StationaryPolicy S A | M.IsClassicalFeasible f.toHistoryPolicy},
        (M.objectiveCost f.toHistoryPolicy : EReal) := rfl

private lemma neg_sum_abs_le_sum_mul {ι : Type*} [Fintype ι] {ρ c : ι → ℝ}
    (hnn : ∀ i, 0 ≤ ρ i) (hsum : ∑ i, ρ i = 1) : -(∑ i, |c i|) ≤ ∑ i, ρ i * c i := by
  rw [neg_le]
  calc
    -(∑ i, ρ i * c i) ≤ |∑ i, ρ i * c i| := neg_le_abs _
    _ ≤ ∑ i, |ρ i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ρ i * |c i| := Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hnn i)]
    _ ≤ ∑ i, 1 * |c i| := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq hsum) (abs_nonneg _)
    _ = ∑ i, |c i| := by simp

/-- The set of achievable classical CMDP objective bounds is bounded below. -/
theorem bddBelow_classicalFeasibleValues (M : ConstrainedMDP S A K) :
    BddBelow M.classicalFeasibleValues := by
  refine ⟨-(∑ sa : (s : S) × A s, |M.c sa|), ?_⟩
  rintro z ⟨fh, _, hle⟩
  refine le_trans ?_ hle
  rw [objectiveCost_eq_sum_occupationMeasure]
  exact neg_sum_abs_le_sum_mul (M.occupationMeasure_nonneg fh) (M.sum_occupationMeasure fh)

end OccupationAndCost

end ConstrainedMDP

/-! ### 5. Stationary Matrix Cost Formula -/

section StationaryMatrix

variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

private lemma perronRoot_smul_stationaryTransitionMatrix_lt_one (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) :
    Matrix.perronRoot (M.α • stationaryTransitionMatrix M.p f) < 1 := by
  classical
  have hsto : stationaryTransitionMatrix M.p f ∈ Matrix.rowStochastic ℝ S := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (f.prob_nonneg s a) (M.p_nonneg ⟨s, a⟩ s'), fun s ↦ ?_⟩
    simp_rw [stationaryTransitionMatrix_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, M.sum_p, mul_one, f.sum_prob]
  have hsub : (M.α • stationaryTransitionMatrix M.p f).IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_iff]
    refine ⟨fun s s' ↦ mul_nonneg M.α_pos.le (Matrix.nonneg_of_mem_rowStochastic hsto), fun s ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hsto s, mul_one]
    exact M.α_lt_one.le
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hsub fun s ↦
    ⟨1, Nat.one_pos, ?_⟩
  simp only [pow_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hsto s, mul_one]
  exact M.α_lt_one

variable [DecidableEq S]

/-- Under any stationary policy `f`, `stationaryTransitionMatrix M.p f` is row-stochastic. -/
theorem stationaryTransitionMatrix_mem_rowStochastic (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) :
    stationaryTransitionMatrix M.p f ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (f.prob_nonneg s a) (M.p_nonneg ⟨s, a⟩ s'), fun s ↦ ?_⟩
  simp_rw [stationaryTransitionMatrix_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, M.sum_p, mul_one, f.sum_prob]

/-- For every stationary policy `f`, `1 - M.α • stationaryTransitionMatrix M.p f` is invertible. -/
theorem isUnit_one_sub_smul_stationaryTransitionMatrix (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) : IsUnit (1 - M.α • stationaryTransitionMatrix M.p f) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_smul_stationaryTransitionMatrix_lt_one M f)

/-- Resolvent Neumann series $\sum_{t=0}^\infty (\alpha P_f)^t = (I - \alpha P_f)^{-1}$. -/
theorem hasSum_pow_smul_stationaryTransitionMatrix (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) :
    HasSum (fun t : ℕ ↦ (M.α • stationaryTransitionMatrix M.p f) ^ t)
      (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_smul_stationaryTransitionMatrix_lt_one M f)

private lemma hasSum_discount_vecMul_stationary (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (s : S) :
    HasSum (fun t : ℕ ↦ M.α ^ t * (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s)
      ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) s) := by
  have hmat := hasSum_pow_smul_stationaryTransitionMatrix M f
  have hentry (s₀ : S) : HasSum (fun t : ℕ ↦ M.α ^ t * (stationaryTransitionMatrix M.p f ^ t) s₀ s)
      ((1 - M.α • stationaryTransitionMatrix M.p f)⁻¹ s₀ s) := by
    simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul] using
      Pi.hasSum.mp (Pi.hasSum.mp hmat s₀) s
  have h1 := hasSum_sum (s := Finset.univ) (fun s₀ _ ↦ (hentry s₀).mul_left (M.γ s₀))
  have hfun : (fun t : ℕ ↦ ∑ s₀ : S,
      M.γ s₀ * (M.α ^ t * (stationaryTransitionMatrix M.p f ^ t) s₀ s)) =
      fun t : ℕ ↦ M.α ^ t * (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s := by
    ext t; simp only [Matrix.vecMul, dotProduct]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s₀ _ ↦ by ring
  rwa [hfun] at h1

/-- State marginal of the discounted occupation measure under stationary policy `f`. -/
theorem ConstrainedMDP.sum_occupationMeasure_stationary (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (s : S) :
    (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) s) =
      ∑ a : A s, M.occupationMeasure f.toHistoryPolicy ⟨s, a⟩ := by
  rw [← (hasSum_discount_vecMul_stationary M f s).tsum_eq]
  symm; simp_rw [ConstrainedMDP.occupationMeasure_def, ← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun a _ ↦
    M.summable_discount_mul_trajStateActionProb f.toHistoryPolicy ⟨s, a⟩]
  congr 1
  exact tsum_congr fun t ↦ by rw [← Finset.mul_sum, M.sum_trajStateActionProb_stationary f t s]

/-- Explicit closed form for the occupation measure of a stationary policy `f`. -/
theorem ConstrainedMDP.occupationMeasure_stationary (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (s : S) (a : A s) :
    M.occupationMeasure f.toHistoryPolicy ⟨s, a⟩ =
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) s) * f s a := by
  rw [← (hasSum_discount_vecMul_stationary M f s).tsum_eq, ConstrainedMDP.occupationMeasure_def]
  simp_rw [M.trajStateActionProb_stationary f]
  have h1 : (fun t : ℕ ↦ M.α ^ t * ((M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s * f s a)) =
      fun t : ℕ ↦ (M.α ^ t * (M.γ ᵥ* (stationaryTransitionMatrix M.p f ^ t)) s) * f s a := by
    ext t; ring
  rw [h1, tsum_mul_right, mul_assoc]

/-- Matrix evaluation formula for general discounted costs under a stationary policy `f`. -/
theorem ConstrainedMDP.discountedCost_stationary_eq_matrix (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) :
    M.discountedCost f.toHistoryPolicy cost =
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) ⬝ᵥ
        stationaryCostVec f cost) := by
  rw [ConstrainedMDP.discountedCost_eq_sum_occupationMeasure, Fintype.sum_sigma]
  have hrow (s : S) : ∑ a : A s, M.occupationMeasure f.toHistoryPolicy ⟨s, a⟩ * cost ⟨s, a⟩ =
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) s) *
        stationaryCostVec f cost s := by
    simp_rw [M.occupationMeasure_stationary f s, mul_assoc, ← Finset.mul_sum,
      stationaryCostVec_apply]
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Matrix evaluation formula for the objective cost $C_\alpha(\gamma, f)$. -/
theorem ConstrainedMDP.objectiveCost_stationary_eq_matrix (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) :
    M.objectiveCost f.toHistoryPolicy =
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) ⬝ᵥ
        stationaryCostVec f M.c) :=
  M.discountedCost_stationary_eq_matrix f M.c

/-- Matrix evaluation formula for the constraint cost $D_\alpha^k(\gamma, f)$. -/
theorem ConstrainedMDP.constraintCost_stationary_eq_matrix (M : ConstrainedMDP S A K)
    (f : StationaryPolicy S A) (k : K) :
    M.constraintCost f.toHistoryPolicy k =
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) ⬝ᵥ
        stationaryCostVec f (M.d k)) :=
  M.discountedCost_stationary_eq_matrix f (M.d k)

end StationaryMatrix

/-! ### 6. Occupancy Polytope, Altman's Theorems 3.1 & 3.2, and LP Equivalence -/

namespace ConstrainedMDP

section OccupancyPolytopeAndLP
variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Occupancy polytope $\mathcal{Q}_\alpha(\gamma)$ of nonnegative state-action vectors
$\rho$ satisfying $\sum_{(s, a)} \rho(s, a)(\delta(\bar{s}, s) - \alpha p(\bar{s} \mid s, a))
= (1 - \alpha)\gamma(\bar{s})$. -/
@[expose] def occupancyPolytope (M : ConstrainedMDP S A K) : Set (((s : S) × A s) → ℝ) :=
  {ρ | (∀ sBar : S,
      ∑ sa : (s : S) × A s,
        ρ sa * ((let _ := Classical.decEq S; if sBar = sa.1 then (1 : ℝ) else 0) -
          M.α * M.p sa sBar) = (1 - M.α) * M.γ sBar) ∧
    ∀ sa : (s : S) × A s, 0 ≤ ρ sa}

theorem occupancyPolytope_def (M : ConstrainedMDP S A K) :
    M.occupancyPolytope = {ρ | (∀ sBar : S,
      ∑ sa : (s : S) × A s,
        ρ sa * ((let _ := Classical.decEq S; if sBar = sa.1 then (1 : ℝ) else 0) -
          M.α * M.p sa sBar) = (1 - M.α) * M.γ sBar) ∧
      ∀ sa : (s : S) × A s, 0 ≤ ρ sa} := rfl

private lemma sum_kronecker_sub_discount_mul_p (M : ConstrainedMDP S A K)
    (ρ : ((s : S) × A s) → ℝ) (sBar : S) :
    (∑ sa : (s : S) × A s,
      ρ sa * ((let _ := Classical.decEq S; if sBar = sa.1 then (1 : ℝ) else 0) -
        M.α * M.p sa sBar)) =
      (∑ a : A sBar, ρ ⟨sBar, a⟩) - M.α * ∑ sa : (s : S) × A s, ρ sa * M.p sa sBar := by
  classical
  have hterm (sa : (s : S) × A s) :
      ρ sa * ((let _ := Classical.decEq S; if sBar = sa.1 then (1 : ℝ) else 0) -
        M.α * M.p sa sBar) =
        (if sBar = sa.1 then ρ sa else 0) - M.α * (ρ sa * M.p sa sBar) := by
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1; rw [Fintype.sum_sigma]
  have hsplit (s : S) : (∑ a : A s, if sBar = s then ρ ⟨s, a⟩ else 0) =
      if s = sBar then ∑ a : A s, ρ ⟨s, a⟩ else 0 := by
    by_cases h : s = sBar
    · subst h; simp
    · simp [h, Ne.symm h]
  simp [hsplit]

/-- Simplified flow-balance characterization of membership in `M.occupancyPolytope`. -/
theorem mem_occupancyPolytope_iff (M : ConstrainedMDP S A K) (ρ : ((s : S) × A s) → ℝ) :
    ρ ∈ M.occupancyPolytope ↔
      (∀ sBar : S,
        (∑ a : A sBar, ρ ⟨sBar, a⟩) - M.α * ∑ sa : (s : S) × A s, ρ sa * M.p sa sBar =
          (1 - M.α) * M.γ sBar) ∧
      ∀ sa : (s : S) × A s, 0 ≤ ρ sa := by
  simp only [occupancyPolytope_def, Set.mem_ofPred_eq, sum_kronecker_sub_discount_mul_p]

/-- Every history-dependent policy induces an occupation measure inside `M.occupancyPolytope`. -/
theorem occupationMeasure_mem_occupancyPolytope (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) : M.occupationMeasure fh ∈ M.occupancyPolytope := by
  rw [mem_occupancyPolytope_iff]
  refine ⟨fun sBar ↦ ?_, fun sa ↦ M.occupationMeasure_nonneg fh sa⟩
  have hsum1 : Summable (fun t : ℕ ↦
      M.α ^ t * ∑ a : A sBar, M.trajStateActionProb fh t ⟨sBar, a⟩) := by
    simpa [Finset.mul_sum] using summable_sum (s := (Finset.univ : Finset (A sBar)))
      fun a _ ↦ M.summable_discount_mul_trajStateActionProb fh ⟨sBar, a⟩
  have hterm1 : (∑ a : A sBar, M.occupationMeasure fh ⟨sBar, a⟩) =
      (1 - M.α) * ∑' t : ℕ, M.α ^ t * ∑ a : A sBar, M.trajStateActionProb fh t ⟨sBar, a⟩ := by
    simp_rw [occupationMeasure_def, ← Finset.mul_sum]
    rw [← Summable.tsum_finsetSum fun a _ ↦
      M.summable_discount_mul_trajStateActionProb fh ⟨sBar, a⟩]
    congr 1; exact tsum_congr fun t ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : (∑' t : ℕ, M.α ^ t * ∑ a : A sBar, M.trajStateActionProb fh t ⟨sBar, a⟩) =
      M.γ sBar + ∑' t : ℕ,
        M.α ^ (t + 1) * ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa * M.p sa sBar := by
    rw [hsum1.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, sum_trajStateActionProb_zero]
    congr 1; exact tsum_congr fun t ↦ by rw [sum_trajStateActionProb_succ]
  have hterm2 : M.α * ∑ sa : (s : S) × A s, M.occupationMeasure fh sa * M.p sa sBar =
      (1 - M.α) * ∑' t : ℕ,
        M.α ^ (t + 1) * ∑ sa : (s : S) × A s, M.trajStateActionProb fh t sa * M.p sa sBar := by
    have hre (sa : (s : S) × A s) : M.occupationMeasure fh sa * M.p sa sBar =
        (1 - M.α) * ∑' t : ℕ, (M.α ^ t * M.trajStateActionProb fh t sa) * M.p sa sBar := by
      rw [occupationMeasure_def, mul_assoc, ← tsum_mul_right]
    simp_rw [hre, ← Finset.mul_sum]
    rw [← Summable.tsum_finsetSum fun sa _ ↦
      (M.summable_discount_mul_trajStateActionProb fh sa).mul_right (M.p sa sBar),
      ← mul_assoc, mul_comm M.α (1 - M.α), mul_assoc, ← tsum_mul_left]
    congr 1; refine tsum_congr fun t ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sa _ ↦ by rw [pow_succ']; ring
  rw [hterm1, hsplit, hterm2]; ring

/-- Any `ρ ∈ M.occupancyPolytope` is realized as the occupation measure of
`StationaryPolicy.ofOccupancy ρ hρ_mem.2 defaultPolicy`. -/
theorem occupationMeasure_ofOccupancy (M : ConstrainedMDP S A K)
    {ρ : ((s : S) × A s) → ℝ} (hρ_mem : ρ ∈ M.occupancyPolytope)
    (defaultPolicy : StationaryPolicy S A) :
    M.occupationMeasure (StationaryPolicy.ofOccupancy ρ hρ_mem.2 defaultPolicy).toHistoryPolicy =
      ρ := by
  classical
  let f := StationaryPolicy.ofOccupancy ρ hρ_mem.2 defaultPolicy
  let ρS : S → ℝ := fun s ↦ ∑ a : A s, ρ ⟨s, a⟩
  have hmul (s : S) (a : A s) : ρS s * f s a = ρ ⟨s, a⟩ := by
    by_cases hs : 0 < ρS s
    · rw [StationaryPolicy.ofOccupancy_apply_of_pos ρ hρ_mem.2 defaultPolicy hs a]
      exact mul_div_cancel₀ _ hs.ne'
    · have hz : ρS s = 0 :=
        le_antisymm (not_lt.mp hs) (Finset.sum_nonneg fun a' _ ↦ hρ_mem.2 ⟨s, a'⟩)
      have ha : ρ ⟨s, a⟩ = 0 := le_antisymm
        ((Finset.single_le_sum (fun a' _ ↦ hρ_mem.2 ⟨s, a'⟩) (Finset.mem_univ a)).trans hz.le)
        (hρ_mem.2 ⟨s, a⟩)
      rw [hz, zero_mul, ha]
  have hbalance := ((M.mem_occupancyPolytope_iff ρ).mp hρ_mem).1
  have hvec : ρS ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f) = (1 - M.α) • M.γ := by
    ext sBar
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hPf : (ρS ᵥ* stationaryTransitionMatrix M.p f) sBar =
        ∑ sa : (s : S) × A s, ρ sa * M.p sa sBar := by
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [stationaryTransitionMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, hmul s a]
    rw [hPf]; exact hbalance sBar
  have hunit := isUnit_one_sub_smul_stationaryTransitionMatrix M f
  have hinv_eq : ρS = (1 - M.α) • (M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) :=
    calc
      ρS = ρS ᵥ* 1 := (Matrix.vecMul_one ρS).symm
      _ = ρS ᵥ* ((1 - M.α • stationaryTransitionMatrix M.p f) *
          (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      _ = (ρS ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)) ᵥ*
          (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = ((1 - M.α) • M.γ) ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹ := by rw [hvec]
      _ = (1 - M.α) • (M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) :=
          Matrix.smul_vecMul _ _ _
  have hs (s : S) :
      (1 - M.α) * ((M.γ ᵥ* (1 - M.α • stationaryTransitionMatrix M.p f)⁻¹) s) = ρS s := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hinv_eq s).symm
  ext ⟨s, a⟩
  rw [M.occupationMeasure_stationary f s a, hs s, hmul s a]

/-- **Altman's Theorem 3.1 (stationarity sufficiency)**: every history-dependent policy `fh`
shares its occupation measure with some stationary policy `f`. -/
theorem exists_stationaryPolicy_occupationMeasure_eq (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) :
    ∃ f : StationaryPolicy S A,
      M.occupationMeasure f.toHistoryPolicy = M.occupationMeasure fh := by
  let defaultPolicy : StationaryPolicy S A :=
    { prob := fun s a ↦ fh.rule 0 (Fin.elim0, s) a
      prob_nonneg := fun s a ↦ fh.rule_nonneg 0 (Fin.elim0, s) a
      prob_sum := fun s ↦ fh.rule_sum 0 (Fin.elim0, s) }
  have hmem := M.occupationMeasure_mem_occupancyPolytope fh
  exact ⟨StationaryPolicy.ofOccupancy (M.occupationMeasure fh) hmem.2 defaultPolicy,
    M.occupationMeasure_ofOccupancy hmem defaultPolicy⟩

private lemma objectiveCost_eq_of_occupationMeasure_eq (M : ConstrainedMDP S A K)
    {fh₁ fh₂ : HistoryPolicy S A} (h : M.occupationMeasure fh₁ = M.occupationMeasure fh₂) :
    M.objectiveCost fh₁ = M.objectiveCost fh₂ := by
  simp_rw [objectiveCost_eq_sum_occupationMeasure, h]

private lemma isClassicalFeasible_of_occupationMeasure_eq (M : ConstrainedMDP S A K)
    {fh₁ fh₂ : HistoryPolicy S A} (h : M.occupationMeasure fh₁ = M.occupationMeasure fh₂) :
    M.IsClassicalFeasible fh₁ ↔ M.IsClassicalFeasible fh₂ := by
  simp_rw [isClassicalFeasible_iff, constraintCost_eq_sum_occupationMeasure, h]

/-- Achievable objective bounds over history-dependent policies equal those over stationary
policies. -/
theorem classicalFeasibleValues_eq_stationaryFeasibleValues (M : ConstrainedMDP S A K) :
    M.classicalFeasibleValues = M.stationaryFeasibleValues := by
  ext z; constructor
  · rintro ⟨fh, hfeas, hle⟩
    obtain ⟨f, hf⟩ := M.exists_stationaryPolicy_occupationMeasure_eq fh
    exact ⟨f, (M.isClassicalFeasible_of_occupationMeasure_eq hf).mpr hfeas,
      (M.objectiveCost_eq_of_occupationMeasure_eq hf).symm ▸ hle⟩
  · rintro ⟨f, hfeas, hle⟩; exact ⟨f.toHistoryPolicy, hfeas, hle⟩

/-- The optimal value over history-dependent policies equals that over stationary policies. -/
theorem classicalOptVal_eq_stationaryOptVal (M : ConstrainedMDP S A K) :
    M.classicalOptVal = M.stationaryOptVal := by
  rw [classicalOptVal_def, stationaryOptVal_def]
  refine le_antisymm (le_iInf₂ fun f hf ↦ iInf₂_le f.toHistoryPolicy hf) (le_iInf₂ fun fh hfh ↦ ?_)
  obtain ⟨f, hf⟩ := M.exists_stationaryPolicy_occupationMeasure_eq fh
  rw [← M.objectiveCost_eq_of_occupationMeasure_eq hf]
  exact iInf₂_le f ((M.isClassicalFeasible_of_occupationMeasure_eq hf).mpr hfh)

/-- Feasibility predicate for `\eqref{equi_LP}`. -/
@[expose] def IsEquiLPFeasible (M : ConstrainedMDP S A K) (ρ : ((s : S) × A s) → ℝ) : Prop :=
  ρ ∈ M.occupancyPolytope ∧ ∀ k : K, ∑ sa : (s : S) × A s, ρ sa * M.d k sa ≤ M.ξ k

theorem isEquiLPFeasible_def (M : ConstrainedMDP S A K) (ρ : ((s : S) × A s) → ℝ) :
    M.IsEquiLPFeasible ρ ↔
      ρ ∈ M.occupancyPolytope ∧ ∀ k : K, ∑ sa : (s : S) × A s, ρ sa * M.d k sa ≤ M.ξ k := Iff.rfl

@[simp, grind =] theorem isEquiLPFeasible_iff (M : ConstrainedMDP S A K)
    (ρ : ((s : S) × A s) → ℝ) : M.IsEquiLPFeasible ρ ↔
      ρ ∈ M.occupancyPolytope ∧ ∀ k : K, ∑ sa : (s : S) × A s, ρ sa * M.d k sa ≤ M.ξ k := Iff.rfl

/-- Optimality predicate for `\eqref{equi_LP}`. -/
@[expose] def IsEquiLPOptimal (M : ConstrainedMDP S A K) (ρ : ((s : S) × A s) → ℝ) : Prop :=
  M.IsEquiLPFeasible ρ ∧
    ∀ ρ' : ((s : S) × A s) → ℝ, M.IsEquiLPFeasible ρ' →
      ∑ sa : (s : S) × A s, ρ sa * M.c sa ≤ ∑ sa : (s : S) × A s, ρ' sa * M.c sa

theorem isEquiLPOptimal_def (M : ConstrainedMDP S A K) (ρ : ((s : S) × A s) → ℝ) :
    M.IsEquiLPOptimal ρ ↔ M.IsEquiLPFeasible ρ ∧
      ∀ ρ' : ((s : S) × A s) → ℝ, M.IsEquiLPFeasible ρ' →
        ∑ sa : (s : S) × A s, ρ sa * M.c sa ≤ ∑ sa : (s : S) × A s, ρ' sa * M.c sa := Iff.rfl

@[simp, grind =] theorem isEquiLPOptimal_iff (M : ConstrainedMDP S A K)
    (ρ : ((s : S) × A s) → ℝ) : M.IsEquiLPOptimal ρ ↔ M.IsEquiLPFeasible ρ ∧
      ∀ ρ' : ((s : S) × A s) → ℝ, M.IsEquiLPFeasible ρ' →
        ∑ sa : (s : S) × A s, ρ sa * M.c sa ≤ ∑ sa : (s : S) × A s, ρ' sa * M.c sa := Iff.rfl

/-- Set of achievable objective upper bounds for `\eqref{equi_LP}`. -/
@[expose] def equiLPFeasibleValues (M : ConstrainedMDP S A K) : Set ℝ :=
  {z | ∃ ρ : ((s : S) × A s) → ℝ,
    M.IsEquiLPFeasible ρ ∧ ∑ sa : (s : S) × A s, ρ sa * M.c sa ≤ z}

theorem equiLPFeasibleValues_def (M : ConstrainedMDP S A K) :
    M.equiLPFeasibleValues = {z | ∃ ρ : ((s : S) × A s) → ℝ,
      M.IsEquiLPFeasible ρ ∧ ∑ sa : (s : S) × A s, ρ sa * M.c sa ≤ z} := rfl

/-- Extended-real optimal value of `\eqref{equi_LP}`. -/
@[expose] def equiLPOptVal (M : ConstrainedMDP S A K) : EReal :=
  ⨅ ρ ∈ {ρ : ((s : S) × A s) → ℝ | M.IsEquiLPFeasible ρ},
    ((∑ sa : (s : S) × A s, ρ sa * M.c sa : ℝ) : EReal)

theorem equiLPOptVal_def (M : ConstrainedMDP S A K) :
    M.equiLPOptVal = ⨅ ρ ∈ {ρ : ((s : S) × A s) → ℝ | M.IsEquiLPFeasible ρ},
      ((∑ sa : (s : S) × A s, ρ sa * M.c sa : ℝ) : EReal) := rfl

theorem isEquiLPFeasible_occupationMeasure_iff (M : ConstrainedMDP S A K)
    (fh : HistoryPolicy S A) :
    M.IsEquiLPFeasible (M.occupationMeasure fh) ↔ M.IsClassicalFeasible fh := by
  simp only [isEquiLPFeasible_iff, isClassicalFeasible_iff, constraintCost_eq_sum_occupationMeasure]
  exact ⟨And.right, fun h ↦ ⟨M.occupationMeasure_mem_occupancyPolytope fh, h⟩⟩

/-- Any LP-feasible occupancy vector yields a classically feasible stationary policy. -/
theorem isClassicalFeasible_ofOccupancy_of_isEquiLPFeasible (M : ConstrainedMDP S A K)
    {ρ : ((s : S) × A s) → ℝ} (hρ : M.IsEquiLPFeasible ρ)
    (defaultPolicy : StationaryPolicy S A) :
    M.IsClassicalFeasible
      (StationaryPolicy.ofOccupancy ρ hρ.1.2 defaultPolicy).toHistoryPolicy := by
  rw [← M.isEquiLPFeasible_occupationMeasure_iff,
    M.occupationMeasure_ofOccupancy hρ.1 defaultPolicy]
  exact hρ

/-- The set of achievable objective upper bounds for `\eqref{equi_LP}` is bounded below. -/
theorem bddBelow_equiLPFeasibleValues (M : ConstrainedMDP S A K) :
    BddBelow M.equiLPFeasibleValues := by
  have hsum_one (ρ : ((s : S) × A s) → ℝ) (hρ : ρ ∈ M.occupancyPolytope) :
      ∑ sa : (s : S) × A s, ρ sa = 1 := by
    have hsum : ∑ sBar : S, ((∑ a : A sBar, ρ ⟨sBar, a⟩) -
        M.α * ∑ sa : (s : S) × A s, ρ sa * M.p sa sBar) =
        ∑ sBar : S, (1 - M.α) * M.γ sBar :=
      Finset.sum_congr rfl fun sBar _ ↦ ((M.mem_occupancyPolytope_iff ρ).mp hρ).1 sBar
    rw [Finset.sum_sub_distrib, ← Fintype.sum_sigma, ← Finset.mul_sum, Finset.sum_comm] at hsum
    have htrans : ∑ sa : (s : S) × A s, ∑ sBar : S, ρ sa * M.p sa sBar =
        ∑ sa : (s : S) × A s, ρ sa :=
      Finset.sum_congr rfl fun sa _ ↦ by rw [← Finset.mul_sum, M.sum_p sa, mul_one]
    rw [htrans, ← Finset.mul_sum, M.sum_γ, mul_one] at hsum
    exact mul_left_cancel₀ M.one_sub_α_pos.ne' (by linarith)
  refine ⟨-(∑ sa : (s : S) × A s, |M.c sa|), ?_⟩
  rintro z ⟨ρ, hρ, hle⟩
  exact le_trans (neg_sum_abs_le_sum_mul hρ.1.2 (hsum_one ρ hρ.1)) hle

/-- **Altman's Theorem 3.2 (LP value-set equivalence)**: when all action spaces are nonempty, the
achievable objective sets of `\eqref{COP_HD_policy}` and `\eqref{equi_LP}` are identical. -/
theorem classicalFeasibleValues_eq_equiLPFeasibleValues [∀ s, Nonempty (A s)]
    (M : ConstrainedMDP S A K) : M.classicalFeasibleValues = M.equiLPFeasibleValues := by
  let defaultPolicy := StationaryPolicy.deterministic (fun s ↦ Classical.arbitrary (A s))
  ext z; constructor
  · rintro ⟨fh, hfeas, hle⟩
    refine ⟨M.occupationMeasure fh, (M.isEquiLPFeasible_occupationMeasure_iff fh).mpr hfeas, ?_⟩
    rwa [← M.objectiveCost_eq_sum_occupationMeasure fh]
  · rintro ⟨ρ, hρ, hle⟩
    let f := StationaryPolicy.ofOccupancy ρ hρ.1.2 defaultPolicy
    refine ⟨f.toHistoryPolicy,
      M.isClassicalFeasible_ofOccupancy_of_isEquiLPFeasible hρ defaultPolicy, ?_⟩
    rwa [M.objectiveCost_eq_sum_occupationMeasure f.toHistoryPolicy,
      M.occupationMeasure_ofOccupancy hρ.1 defaultPolicy]

/-- **Altman's Theorem 3.2 (`EReal` optimal value equality)**: the extended-real optimal value of
`\eqref{COP_HD_policy}` equals that of `\eqref{equi_LP}`. -/
theorem classicalOptVal_eq_equiLPOptVal [∀ s, Nonempty (A s)] (M : ConstrainedMDP S A K) :
    M.classicalOptVal = M.equiLPOptVal := by
  let defaultPolicy := StationaryPolicy.deterministic (fun s ↦ Classical.arbitrary (A s))
  rw [classicalOptVal_def, equiLPOptVal_def]
  refine le_antisymm (le_iInf₂ fun ρ hρ ↦ ?_) (le_iInf₂ fun fh hfh ↦ ?_)
  · let f := StationaryPolicy.ofOccupancy ρ hρ.1.2 defaultPolicy
    have hcost : M.objectiveCost f.toHistoryPolicy = ∑ sa : (s : S) × A s, ρ sa * M.c sa := by
      rw [M.objectiveCost_eq_sum_occupationMeasure,
        M.occupationMeasure_ofOccupancy hρ.1 defaultPolicy]
    rw [← hcost]
    exact iInf₂_le f.toHistoryPolicy
      (M.isClassicalFeasible_ofOccupancy_of_isEquiLPFeasible hρ defaultPolicy)
  · rw [M.objectiveCost_eq_sum_occupationMeasure fh]
    exact iInf₂_le (M.occupationMeasure fh) ((M.isEquiLPFeasible_occupationMeasure_iff fh).mpr hfh)

/-- Guarded real `sInf` equality between `\eqref{COP_HD_policy}` and `\eqref{equi_LP}`. -/
theorem sInf_classicalFeasibleValues_eq_sInf_equiLPFeasibleValues [∀ s, Nonempty (A s)]
    (M : ConstrainedMDP S A K) (hfeas : ∃ fh : HistoryPolicy S A, M.IsClassicalFeasible fh) :
    sInf M.classicalFeasibleValues = sInf M.equiLPFeasibleValues := by
  obtain ⟨fh₀, hfh₀⟩ := hfeas
  have hne₁ : M.classicalFeasibleValues.Nonempty := ⟨M.objectiveCost fh₀, fh₀, hfh₀, le_rfl⟩
  have hne₂ : M.equiLPFeasibleValues.Nonempty :=
    M.classicalFeasibleValues_eq_equiLPFeasibleValues ▸ hne₁
  refine le_antisymm ?_ ?_
  · refine le_csInf hne₂ fun z hz ↦ ?_
    rw [← M.classicalFeasibleValues_eq_equiLPFeasibleValues] at hz
    exact csInf_le M.bddBelow_classicalFeasibleValues hz
  · refine le_csInf hne₁ fun z hz ↦ ?_
    rw [M.classicalFeasibleValues_eq_equiLPFeasibleValues] at hz
    exact csInf_le M.bddBelow_equiLPFeasibleValues hz

/-- Coercion compatibility between `M.classicalOptVal : EReal` and `sInf M.classicalFeasibleValues`
when the CMDP is feasible. -/
theorem classicalOptVal_eq_coe_sInf (M : ConstrainedMDP S A K)
    (hfeas : ∃ fh : HistoryPolicy S A, M.IsClassicalFeasible fh) :
    M.classicalOptVal = ((sInf M.classicalFeasibleValues : ℝ) : EReal) := by
  obtain ⟨fh₀, hfh₀⟩ := hfeas
  have hne : M.classicalFeasibleValues.Nonempty := ⟨M.objectiveCost fh₀, fh₀, hfh₀, le_rfl⟩
  have hbdd := M.bddBelow_classicalFeasibleValues
  obtain ⟨L, hL⟩ := M.bddBelow_classicalFeasibleValues
  have hv_top : M.classicalOptVal ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf₂_le fh₀ hfh₀)
  have hv_bot : M.classicalOptVal ≠ ⊥ := by
    have hle : (L : EReal) ≤ M.classicalOptVal := le_iInf₂ fun fh hfh ↦
      EReal.coe_le_coe_iff.mpr (hL ⟨fh, hfh, le_rfl⟩)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  refine le_antisymm ?_
    (le_iInf₂ fun fh hfh ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨fh, hfh, le_rfl⟩))
  rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_le_coe_iff]
  refine le_csInf hne fun z ⟨fh, hfh, hle⟩ ↦ ?_
  exact EReal.toReal_le_toReal ((iInf₂_le fh hfh).trans (EReal.coe_le_coe_iff.mpr hle))
    hv_bot (EReal.coe_ne_top _)

/-- **Altman's Theorem 3.2 (optimal policy reconstruction)**: if `ρStar` is optimal for
`\eqref{equi_LP}`, then `StationaryPolicy.ofOccupancy ρStar hρStar.1.1.2 defaultPolicy` yields an
optimal policy for `\eqref{COP_HD_policy}`. -/
theorem isClassicalOptimal_ofOccupancy_of_isEquiLPOptimal (M : ConstrainedMDP S A K)
    {ρStar : ((s : S) × A s) → ℝ} (hρStar : M.IsEquiLPOptimal ρStar)
    (defaultPolicy : StationaryPolicy S A) :
    M.IsClassicalOptimal
      (StationaryPolicy.ofOccupancy ρStar hρStar.1.1.2 defaultPolicy).toHistoryPolicy := by
  let fStar := StationaryPolicy.ofOccupancy ρStar hρStar.1.1.2 defaultPolicy
  refine ⟨M.isClassicalFeasible_ofOccupancy_of_isEquiLPFeasible hρStar.1 defaultPolicy,
    fun fh' hfh' ↦ ?_⟩
  rw [M.objectiveCost_eq_sum_occupationMeasure fStar.toHistoryPolicy,
    M.occupationMeasure_ofOccupancy hρStar.1.1 defaultPolicy,
    M.objectiveCost_eq_sum_occupationMeasure fh']
  exact hρStar.2 (M.occupationMeasure fh') ((M.isEquiLPFeasible_occupationMeasure_iff fh').mpr hfh')

end OccupancyPolytopeAndLP

end ConstrainedMDP

/-! ### 7. Non-Degenerate Two-State CMDP Witness -/

section FinTwoWitness

private def finTwoTrans : ((s : Fin 2) × (fun _ : Fin 2 ↦ Fin 2) s) → Fin 2 → ℝ
  | ⟨0, 0⟩ => ![1 / 2, 1 / 2]
  | ⟨0, 1⟩ => ![1, 0]
  | ⟨1, 0⟩ => ![0, 1]
  | ⟨1, 1⟩ => ![1, 0]

private def finTwoObjCost : ((s : Fin 2) × (fun _ : Fin 2 ↦ Fin 2) s) → ℝ
  | ⟨0, 0⟩ => 0 | ⟨0, 1⟩ => 2 | ⟨1, 0⟩ => 1 | ⟨1, 1⟩ => 4

private def finTwoConCost : Fin 1 → ((s : Fin 2) × (fun _ : Fin 2 ↦ Fin 2) s) → ℝ
  | 0, ⟨1, 0⟩ => 2 | _, _ => 0

/-- Concrete non-degenerate two-state, two-action CMDP with uniform initial distribution,
$\alpha = 1/2$, and one constraint $\xi_0 = 1/2$ whose optimal policy randomizes at state `1`. -/
def finTwoWitnessCMDP : ConstrainedMDP (Fin 2) (fun _ ↦ Fin 2) (Fin 1) where
  γ := ![1 / 2, 1 / 2]
  γ_nonneg s := by fin_cases s <;> norm_num
  γ_sum := by norm_num [Fin.sum_univ_two]
  p := finTwoTrans
  p_nonneg sa s' := by
    rcases sa with ⟨s, a⟩
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [finTwoTrans]
  p_sum sa := by
    rcases sa with ⟨s, a⟩
    fin_cases s <;> fin_cases a <;> norm_num [finTwoTrans, Fin.sum_univ_two]
  c := finTwoObjCost; d := finTwoConCost; ξ := ![1 / 2]; α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num

/-- Optimal LP occupancy vector `(1/2, 0, 1/4, 1/4)` for `finTwoWitnessCMDP`. -/
@[expose] def finTwoWitnessOptOccupancy : ((s : Fin 2) × (fun _ : Fin 2 ↦ Fin 2) s) → ℝ
  | ⟨0, 0⟩ => 1 / 2 | ⟨0, 1⟩ => 0 | ⟨1, 0⟩ => 1 / 4 | ⟨1, 1⟩ => 1 / 4

/-- Default fallback deterministic policy choosing action `0` everywhere. -/
def finTwoWitnessDefaultPolicy : StationaryPolicy (Fin 2) (fun _ ↦ Fin 2) :=
  StationaryPolicy.deterministic (fun _ ↦ 0)

/-- Verification of LP optimality, classical CMDP feasibility and attainment, optimal value `5 / 4`,
and genuine randomization `(1/2, 1/2)` at state `1` for `finTwoWitnessCMDP`. -/
theorem finTwoWitnessCMDP_attainment :
    finTwoWitnessCMDP.IsEquiLPOptimal finTwoWitnessOptOccupancy ∧
      (∀ hρ : ∀ sa, 0 ≤ finTwoWitnessOptOccupancy sa,
        let fStar := StationaryPolicy.ofOccupancy
          finTwoWitnessOptOccupancy hρ finTwoWitnessDefaultPolicy
        finTwoWitnessCMDP.IsClassicalFeasible fStar.toHistoryPolicy ∧
          finTwoWitnessCMDP.IsClassicalOptimal fStar.toHistoryPolicy ∧
          finTwoWitnessCMDP.objectiveCost fStar.toHistoryPolicy = 5 / 4 ∧
          fStar 1 0 = 1 / 2 ∧ fStar 1 1 = 1 / 2) ∧
      finTwoWitnessCMDP.classicalOptVal = ((5 / 4 : ℝ) : EReal) ∧
      sInf finTwoWitnessCMDP.classicalFeasibleValues = 5 / 4 := by
  have hρ_nn : ∀ sa, 0 ≤ finTwoWitnessOptOccupancy sa := by
    rintro ⟨s, a⟩; fin_cases s <;> fin_cases a <;> norm_num [finTwoWitnessOptOccupancy]
  have hρ_mem : finTwoWitnessOptOccupancy ∈ finTwoWitnessCMDP.occupancyPolytope := by
    rw [finTwoWitnessCMDP.mem_occupancyPolytope_iff]
    refine ⟨fun sBar ↦ ?_, hρ_nn⟩
    fin_cases sBar <;> norm_num [finTwoWitnessCMDP, finTwoWitnessOptOccupancy, finTwoTrans,
      Fintype.sum_sigma, Fin.sum_univ_two]
  have hρ_feas : finTwoWitnessCMDP.IsEquiLPFeasible finTwoWitnessOptOccupancy := by
    rw [finTwoWitnessCMDP.isEquiLPFeasible_iff]
    refine ⟨hρ_mem, fun k ↦ ?_⟩
    fin_cases k; norm_num [finTwoWitnessCMDP, finTwoWitnessOptOccupancy, finTwoConCost,
      Fintype.sum_sigma, Fin.sum_univ_two]
  have hρ_opt : finTwoWitnessCMDP.IsEquiLPOptimal finTwoWitnessOptOccupancy := by
    rw [finTwoWitnessCMDP.isEquiLPOptimal_iff]
    refine ⟨hρ_feas, fun ρ' hρ' ↦ ?_⟩
    have hbal := ((finTwoWitnessCMDP.mem_occupancyPolytope_iff ρ').mp hρ'.1).1
    have h0 := hbal 0; have h1 := hbal 1; have hc := hρ'.2 0
    have hx0 := hρ'.1.2 ⟨0, 0⟩; have hx1 := hρ'.1.2 ⟨0, 1⟩
    have hy0 := hρ'.1.2 ⟨1, 0⟩; have hy1 := hρ'.1.2 ⟨1, 1⟩
    simp only [finTwoWitnessCMDP, finTwoTrans, finTwoConCost, Fintype.sum_sigma,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h0 h1 hc
    simp only [finTwoWitnessCMDP, finTwoObjCost, finTwoWitnessOptOccupancy,
      Fintype.sum_sigma, Fin.sum_univ_two]
    linarith
  have hpol : ∀ hρ : ∀ sa, 0 ≤ finTwoWitnessOptOccupancy sa,
      let fStar := StationaryPolicy.ofOccupancy
        finTwoWitnessOptOccupancy hρ finTwoWitnessDefaultPolicy
      finTwoWitnessCMDP.IsClassicalFeasible fStar.toHistoryPolicy ∧
        finTwoWitnessCMDP.IsClassicalOptimal fStar.toHistoryPolicy ∧
        finTwoWitnessCMDP.objectiveCost fStar.toHistoryPolicy = 5 / 4 ∧
        fStar 1 0 = 1 / 2 ∧ fStar 1 1 = 1 / 2 := by
    intro hρ; dsimp only
    let fStar := StationaryPolicy.ofOccupancy
      finTwoWitnessOptOccupancy hρ finTwoWitnessDefaultPolicy
    have hopt := finTwoWitnessCMDP.isClassicalOptimal_ofOccupancy_of_isEquiLPOptimal
      hρ_opt finTwoWitnessDefaultPolicy
    have hobj : finTwoWitnessCMDP.objectiveCost fStar.toHistoryPolicy = 5 / 4 := by
      rw [finTwoWitnessCMDP.objectiveCost_eq_sum_occupationMeasure,
        finTwoWitnessCMDP.occupationMeasure_ofOccupancy hρ_mem finTwoWitnessDefaultPolicy]
      norm_num [finTwoWitnessCMDP, finTwoObjCost, finTwoWitnessOptOccupancy,
        Fintype.sum_sigma, Fin.sum_univ_two]
    have hsum1 : 0 < ∑ a' : Fin 2, finTwoWitnessOptOccupancy ⟨1, a'⟩ := by
      norm_num [finTwoWitnessOptOccupancy, Fin.sum_univ_two]
    have hf10 : fStar 1 0 = 1 / 2 := by
      rw [StationaryPolicy.ofOccupancy_apply_of_pos _ _ _ hsum1]
      norm_num [finTwoWitnessOptOccupancy, Fin.sum_univ_two]
    have hf11 : fStar 1 1 = 1 / 2 := by
      rw [StationaryPolicy.ofOccupancy_apply_of_pos _ _ _ hsum1]
      norm_num [finTwoWitnessOptOccupancy, Fin.sum_univ_two]
    exact ⟨hopt.1, hopt, hobj, hf10, hf11⟩
  have hspec := hpol hρ_nn
  set fStar := StationaryPolicy.ofOccupancy
    finTwoWitnessOptOccupancy hρ_nn finTwoWitnessDefaultPolicy
  have hsInf : sInf finTwoWitnessCMDP.classicalFeasibleValues = 5 / 4 := le_antisymm
    (csInf_le finTwoWitnessCMDP.bddBelow_classicalFeasibleValues
      ⟨fStar.toHistoryPolicy, hspec.1, hspec.2.2.1.le⟩)
    (le_csInf ⟨5 / 4, fStar.toHistoryPolicy, hspec.1, hspec.2.2.1.le⟩ fun z ⟨fh, hfh, hle⟩ ↦
      (hspec.2.2.1.symm.trans_le (hspec.2.1.2 fh hfh)).trans hle)
  have heval : finTwoWitnessCMDP.classicalOptVal = ((5 / 4 : ℝ) : EReal) := by
    rw [finTwoWitnessCMDP.classicalOptVal_eq_coe_sInf ⟨fStar.toHistoryPolicy, hspec.1⟩, hsInf]
  exact ⟨hρ_opt, hpol, heval, hsInf⟩

end FinTwoWitness

end Papers.arxiv_2503_12238

end
