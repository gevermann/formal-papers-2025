module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Vassos, Richard Lusby, Pierre Pinson,
   "Integrated optimization of operations and capacity planning under uncertainty for drayage
   procurement in container logistics", arXiv:2505.01808 (v1), https://arxiv.org/abs/2505.01808v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_01808.ImmediateCost

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Multistage Continuous Drayage Operations Program and Optimal Value Function

This module formalizes the deterministic multistage continuous drayage operations plan over a
finite planning horizon `Fin τ`, the scenario parameter record `DrayageScenario`, state trajectory
dynamics and total inventory conservation, state box bounds, joint convexity and compactness of the
feasible multistage allocation set, total multistage operational cost, and attainment and capacity
monotonicity of the scenario optimal value function `V_1^*(s_1, x)`.

## Main declarations

- **Multistage scenario and trajectory dynamics**:
  `DrayageProcurement.DrayageScenario`, `DrayageProcurement.multistageStates`,
  `DrayageProcurement.multistageStates_def`, `DrayageProcurement.multistageStates_zero`,
  `DrayageProcurement.multistageStates_succ`,
  `DrayageProcurement.multistageStates_restrictToLanes`,
  `DrayageProcurement.multistageStates_convex_comb`,
  `DrayageProcurement.totalInventory_multistageStates`,
  `DrayageProcurement.totalInventory_multistageStates_last`.
- **State bounds, feasible multistage plans, and compactness**:
  `DrayageProcurement.IsStateInBounds`, `DrayageProcurement.stateBoundsSet`,
  `DrayageProcurement.convex_stateBoundsSet`, `DrayageProcurement.IsPlanSupportedOnLanes`,
  `DrayageProcurement.restrictPlanToLanes`,
  `DrayageProcurement.isPlanSupportedOnLanes_restrictPlanToLanes`,
  `DrayageProcurement.IsFeasibleMultistagePlan`,
  `DrayageProcurement.isFeasibleMultistagePlan_restrictPlanToLanes_iff`,
  `DrayageProcurement.IsFeasibleMultistagePlan.initState_inBounds`,
  `DrayageProcurement.IsFeasibleMultistagePlan.alloc_le_cap`,
  `DrayageProcurement.IsFeasibleMultistagePlan.convex_comb`,
  `DrayageProcurement.IsFeasibleMultistagePlan.mono_cap`,
  `DrayageProcurement.convex_feasibleInitCapSet`,
  `DrayageProcurement.feasibleMultistageSupportSet`,
  `DrayageProcurement.isClosed_joint_feasibleMultistageSupportSet`,
  `DrayageProcurement.isClosed_feasibleMultistageSupportSet`,
  `DrayageProcurement.isCompact_feasibleMultistageSupportSet`.
- **Multistage operational cost, attainment, and optimal value `V_1^*(s_1, x)`**:
  `DrayageProcurement.multistageOperationalCost`,
  `DrayageProcurement.multistageOperationalCost_restrictPlanToLanes`,
  `DrayageProcurement.multistageOperationalCost_convex_comb`,
  `DrayageProcurement.multistageOptimalValue`,
  `DrayageProcurement.image_neg_multistageOperationalCost_eq_support`,
  `DrayageProcurement.continuous_joint_multistageOperationalCost`,
  `DrayageProcurement.continuous_of_convexOn_termCost`,
  `DrayageProcurement.bddAbove_image_neg_multistageOperationalCost_of_continuous`,
  `DrayageProcurement.bddAbove_image_neg_multistageOperationalCost`,
  `DrayageProcurement.multistageOptimalValue_attained_of_continuous`,
  `DrayageProcurement.multistageOptimalValue_attained`,
  `DrayageProcurement.neg_multistageOperationalCost_le_multistageOptimalValue`,
  `DrayageProcurement.multistageOptimalValue_le_of_forall_le`,
  `DrayageProcurement.multistageOptimalValue_mono_cap`.

## Source correspondence

Formalizes the multistage continuous drayage operations formulation underlying Section 4.1
(`\label{sec:optops}`, `\label{eq:imcostfst}`–`\label{eq:imcostlst}`) and Section 4.2
(`\label{eq:capvec}`, lines 424–448) of
`draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### 1. Multistage scenario structure and deterministic trajectory dynamics -/

/-- Scenario parameters for a `τ`-period continuous drayage operations problem over entry hubs `I`,
exit hubs `J`, and carrier sources `K`. -/
@[ext]
structure DrayageScenario (I J K : Type*) (τ : ℕ) where
  /-- Exogenous container inflows and outflows `(Q_t, D_t)` at each stage `t : Fin τ`. -/
  flows : Fin τ → FlowRealization I J
  /-- Finite set of lanes `(i, j)` served by each carrier source `k : K`. -/
  lanes : K → Finset (I × J)
  /-- Per-stage carrier-lane unit execution costs `w_{i,j,t}^k`. -/
  execCost : Fin τ → K → I × J → ℝ
  /-- Entry-hub inventory holding cost function `h_i : ℝ → ℝ`. -/
  entryHolding : I → ℝ → ℝ
  /-- Exit-hub holding and backorder cost function `h_j : ℝ → ℝ`. -/
  exitHolding : J → ℝ → ℝ
  /-- Terminal inventory valuation cost `c_{τ+1}(s_{τ+1})` (terminal value is `-termCost s`). -/
  termCost : State I J → ℝ
  /-- Upper storage capacity `\overline{S}_i` at each entry hub `i`. -/
  entryCap : I → ℝ
  /-- Maximum allowed backorder magnitude `\underline{S}_j` at each exit hub `j`. -/
  exitLower : J → ℝ
  /-- Upper storage capacity `\overline{S}_j` at each exit hub `j`. -/
  exitUpper : J → ℝ
  /-- Maximum aggregate drayage volume transferable in a single period. -/
  maxVol : ℝ

section AggregateLaneFlowHelpers

variable {I J K : Type*} [Fintype K]

private lemma aggregateLaneFlow_linear_comb (lanes : K → Finset (I × J))
    (a₁ a₂ : K → I × J → ℝ) (u v : ℝ) :
    aggregateLaneFlow lanes (u • a₁ + v • a₂) =
      u • aggregateLaneFlow lanes a₁ + v • aggregateLaneFlow lanes a₂ := by
  ext p
  simp only [aggregateLaneFlow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hp : p ∈ lanes k
  · simp [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [hp]

private lemma aggregateLaneFlow_restrictToLanes (lanes : K → Finset (I × J))
    (a : K → I × J → ℝ) :
    aggregateLaneFlow lanes (restrictToLanes lanes a) = aggregateLaneFlow lanes a := by
  ext p
  simp only [aggregateLaneFlow_apply, restrictToLanes_idem]

end AggregateLaneFlowHelpers

section MultistageTrajectory

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}

/-- Deterministic state trajectory `s_0, s_1, ..., s_τ` generated from initial state `s₁`,
exogenous flows `flows`, carrier lane coverage `lanes`, and carrier-lane allocation schedule
`allocs` via `Fin.induction` with step `nextState prev (aggregateLaneFlow lanes (allocs t))
(flows t)`. -/
noncomputable def multistageStates (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) : Fin (τ + 1) → State I J :=
  Fin.induction s₁ fun t prev ↦ nextState prev (aggregateLaneFlow lanes (allocs t)) (flows t)

theorem multistageStates_def (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) :
    multistageStates s₁ flows lanes allocs =
      Fin.induction s₁ fun t prev ↦
        nextState prev (aggregateLaneFlow lanes (allocs t)) (flows t) :=
  rfl

@[simp]
theorem multistageStates_zero (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) :
    multistageStates s₁ flows lanes allocs 0 = s₁ :=
  Fin.induction_zero _ _

@[simp]
theorem multistageStates_succ (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) (t : Fin τ) :
    multistageStates s₁ flows lanes allocs t.succ =
      nextState (multistageStates s₁ flows lanes allocs t.castSucc)
        (aggregateLaneFlow lanes (allocs t)) (flows t) :=
  Fin.induction_succ _ _ t

/-- Zeroing out entries outside covered lanes at every stage does not alter the state trajectory
`multistageStates`. -/
@[simp]
theorem multistageStates_restrictToLanes (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) :
    multistageStates s₁ flows lanes (fun t ↦ restrictToLanes lanes (allocs t)) =
      multistageStates s₁ flows lanes allocs := by
  funext r
  induction r using Fin.induction with
  | zero => simp
  | succ t ih =>
    simp only [multistageStates_succ, aggregateLaneFlow_restrictToLanes, ih]

/-- Affine linearity of the entire multistage state trajectory in `(s₁, allocs)`: for fixed
exogenous flows `flows` and weights `u + v = 1`, `multistageStates` commutes with affine
combinations of `(s₁, allocs)` at every stage `r : Fin (τ + 1)`. -/
theorem multistageStates_convex_comb (s₁ s₂ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs₁ allocs₂ : Fin τ → K → I × J → ℝ)
    {u v : ℝ} (huv : u + v = 1) (r : Fin (τ + 1)) :
    multistageStates (u • s₁ + v • s₂) flows lanes (u • allocs₁ + v • allocs₂) r =
      u • multistageStates s₁ flows lanes allocs₁ r +
        v • multistageStates s₂ flows lanes allocs₂ r := by
  induction r using Fin.induction with
  | zero =>
    simp
  | succ t ih =>
    simp only [multistageStates_succ]
    rw [ih]
    have ha : (u • allocs₁ + v • allocs₂) t = u • allocs₁ t + v • allocs₂ t := rfl
    rw [ha, aggregateLaneFlow_linear_comb]
    exact nextState_convex_comb _ _ _ _ (flows t) huv

/-- Telescoping total inventory conservation across all stages `r : Fin (τ + 1)`: internal drayage
allocations cancel at every step, so total inventory at stage `r` equals initial total inventory
plus cumulative net exogenous inflow minus outflow over stages `t < r`. -/
theorem totalInventory_multistageStates (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) (r : Fin (τ + 1)) :
    totalInventory (multistageStates s₁ flows lanes allocs r) =
      totalInventory s₁ +
        ∑ t ∈ Finset.univ.filter (fun t : Fin τ ↦ (t : ℕ) < (r : ℕ)),
          ((∑ i : I, (flows t).inflow i) - (∑ j : J, (flows t).outflow j)) := by
  induction r using Fin.induction with
  | zero =>
    simp
  | succ t₀ ih =>
    rw [multistageStates_succ, totalInventory_nextState, ih]
    have hfilt :
        Finset.univ.filter (fun t : Fin τ ↦ (t : ℕ) < (t₀.succ : ℕ)) =
          insert t₀ (Finset.univ.filter (fun t : Fin τ ↦ (t : ℕ) < (t₀.castSucc : ℕ))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
    have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin τ ↦ (t : ℕ) < (t₀.castSucc : ℕ)) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

/-- End-of-horizon total inventory conservation at `r = Fin.last τ`. -/
theorem totalInventory_multistageStates_last (s₁ : State I J) (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (allocs : Fin τ → K → I × J → ℝ) :
    totalInventory (multistageStates s₁ flows lanes allocs (Fin.last τ)) =
      totalInventory s₁ +
        ∑ t : Fin τ, ((∑ i : I, (flows t).inflow i) - (∑ j : J, (flows t).outflow j)) := by
  rw [totalInventory_multistageStates]
  have hfilt : Finset.univ.filter (fun t : Fin τ ↦ (t : ℕ) < (Fin.last τ : ℕ)) = Finset.univ := by
    ext t
    simp [Fin.is_lt]
  rw [hfilt]

end MultistageTrajectory

/-! ### 2. State bounds, feasible multistage plans, and compactness -/

section MultistageFeasibility

variable {I J K : Type*}

/-- Componentwise box bounds for an inventory state `s`: `0 ≤ s.entry i ≤ entryCap i` at every
entry hub `i` and `-exitLower j ≤ s.exit j ≤ exitUpper j` at every exit hub `j`. -/
def IsStateInBounds (entryCap : I → ℝ) (exitLower exitUpper : J → ℝ) (s : State I J) : Prop :=
  (∀ i : I, 0 ≤ s.entry i ∧ s.entry i ≤ entryCap i) ∧
    (∀ j : J, -exitLower j ≤ s.exit j ∧ s.exit j ≤ exitUpper j)

theorem isStateInBounds_def (entryCap : I → ℝ) (exitLower exitUpper : J → ℝ) (s : State I J) :
    IsStateInBounds entryCap exitLower exitUpper s =
      ((∀ i : I, 0 ≤ s.entry i ∧ s.entry i ≤ entryCap i) ∧
        (∀ j : J, -exitLower j ≤ s.exit j ∧ s.exit j ≤ exitUpper j)) :=
  rfl

@[simp, grind =]
theorem isStateInBounds_iff {entryCap : I → ℝ} {exitLower exitUpper : J → ℝ} {s : State I J} :
    IsStateInBounds entryCap exitLower exitUpper s ↔
      (∀ i : I, 0 ≤ s.entry i ∧ s.entry i ≤ entryCap i) ∧
        (∀ j : J, -exitLower j ≤ s.exit j ∧ s.exit j ≤ exitUpper j) :=
  Iff.rfl

/-- Convex combinations preserve `IsStateInBounds`. -/
theorem IsStateInBounds.convex_comb {entryCap : I → ℝ} {exitLower exitUpper : J → ℝ}
    {s₁ s₂ : State I J} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (h₁ : IsStateInBounds entryCap exitLower exitUpper s₁)
    (h₂ : IsStateInBounds entryCap exitLower exitUpper s₂) :
    IsStateInBounds entryCap exitLower exitUpper (u • s₁ + v • s₂) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [add_entry, smul_entry]
    have hcap : entryCap i = u * entryCap i + v * entryCap i := by
      linear_combination -(entryCap i) * huv
    have h1 := mul_le_mul_of_nonneg_left (h₁.1 i).2 hu
    have h2 := mul_le_mul_of_nonneg_left (h₂.1 i).2 hv
    exact ⟨add_nonneg (mul_nonneg hu (h₁.1 i).1) (mul_nonneg hv (h₂.1 i).1), by linarith⟩
  · simp only [add_exit, smul_exit]
    have hlo : -exitLower j = u * (-exitLower j) + v * (-exitLower j) := by
      linear_combination (exitLower j) * huv
    have hhi : exitUpper j = u * exitUpper j + v * exitUpper j := by
      linear_combination -(exitUpper j) * huv
    have hl1 := mul_le_mul_of_nonneg_left (h₁.2 j).1 hu
    have hl2 := mul_le_mul_of_nonneg_left (h₂.2 j).1 hv
    have hh1 := mul_le_mul_of_nonneg_left (h₁.2 j).2 hu
    have hh2 := mul_le_mul_of_nonneg_left (h₂.2 j).2 hv
    exact ⟨by linarith, by linarith⟩

/-- The box of feasible inventory states `{s | IsStateInBounds entryCap exitLower exitUpper s}`. -/
def stateBoundsSet (entryCap : I → ℝ) (exitLower exitUpper : J → ℝ) : Set (State I J) :=
  {s | IsStateInBounds entryCap exitLower exitUpper s}

theorem stateBoundsSet_def (entryCap : I → ℝ) (exitLower exitUpper : J → ℝ) :
    stateBoundsSet entryCap exitLower exitUpper =
      {s | IsStateInBounds entryCap exitLower exitUpper s} :=
  rfl

@[simp]
theorem mem_stateBoundsSet_iff {entryCap : I → ℝ} {exitLower exitUpper : J → ℝ} {s : State I J} :
    s ∈ stateBoundsSet entryCap exitLower exitUpper ↔
      IsStateInBounds entryCap exitLower exitUpper s :=
  Iff.rfl

/-- The state box `stateBoundsSet entryCap exitLower exitUpper` is convex in `State I J`. -/
theorem convex_stateBoundsSet (entryCap : I → ℝ) (exitLower exitUpper : J → ℝ) :
    Convex ℝ (stateBoundsSet entryCap exitLower exitUpper) :=
  fun _ h₁ _ h₂ _ _ hu hv huv ↦ h₁.convex_comb hu hv huv h₂

/-- A multistage allocation plan `allocs` is supported on `lanes` if `allocs t` is supported on
`lanes` at every period `t : Fin τ`. -/
def IsPlanSupportedOnLanes {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) : Prop :=
  ∀ t : Fin τ, IsSupportedOnLanes lanes (allocs t)

theorem isPlanSupportedOnLanes_def {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) :
    IsPlanSupportedOnLanes lanes allocs = (∀ t : Fin τ, IsSupportedOnLanes lanes (allocs t)) :=
  rfl

@[simp, grind =]
theorem isPlanSupportedOnLanes_iff {τ : ℕ} {lanes : K → Finset (I × J)}
    {allocs : Fin τ → K → I × J → ℝ} :
    IsPlanSupportedOnLanes lanes allocs ↔ ∀ t : Fin τ, IsSupportedOnLanes lanes (allocs t) :=
  Iff.rfl

/-- Canonical lane-supported representative of a multistage allocation plan, obtained by zeroing
entries outside `lanes k` at every stage `t : Fin τ`. -/
noncomputable def restrictPlanToLanes {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) : Fin τ → K → I × J → ℝ :=
  fun t ↦ restrictToLanes lanes (allocs t)

theorem restrictPlanToLanes_def {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) :
    restrictPlanToLanes lanes allocs = fun t ↦ restrictToLanes lanes (allocs t) :=
  rfl

@[simp]
theorem restrictPlanToLanes_apply {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) (t : Fin τ) :
    restrictPlanToLanes lanes allocs t = restrictToLanes lanes (allocs t) :=
  rfl

/-- `restrictPlanToLanes lanes allocs` is always supported on `lanes`. -/
theorem isPlanSupportedOnLanes_restrictPlanToLanes {τ : ℕ} (lanes : K → Finset (I × J))
    (allocs : Fin τ → K → I × J → ℝ) :
    IsPlanSupportedOnLanes lanes (restrictPlanToLanes lanes allocs) :=
  fun t ↦ isSupportedOnLanes_restrictToLanes lanes (allocs t)

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert b s hbs ih =>
    have hb : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have hs : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih (fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))
    have hadd : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := hb.add hs
    simpa [Finset.sum_insert hbs] using hadd

private lemma continuous_plan_eval {τ : ℕ} (t : Fin τ) (k : K) (p : I × J) :
    Continuous (fun allocs : Fin τ → K → I × J → ℝ ↦ allocs t k p) :=
  (continuous_apply p).comp ((continuous_apply k).comp (continuous_apply t))

private lemma continuous_plan_restrict {τ : ℕ} (lanes : K → Finset (I × J))
    (t : Fin τ) (k : K) (p : I × J) :
    Continuous (fun allocs : Fin τ → K → I × J → ℝ ↦ restrictToLanes lanes (allocs t) k p) := by
  by_cases hp : p ∈ lanes k
  · simpa [hp] using continuous_plan_eval (τ := τ) t k p
  · simpa [hp] using continuous_const

end MultistageFeasibility

section FeasibleMultistagePlan

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}

/-- Feasibility of a multistage continuous carrier-lane allocation plan `allocs` for scenario `sc`,
initial state `s₁`, and capacity schedule `x`:
1. At every stage `t : Fin τ`, `allocs t` satisfies the period-`t` allocation constraints
   `IsFeasibleAllocation` at state `multistageStates ... t.castSucc`, inflow `(sc.flows t).inflow`,
   exit upper cap `sc.exitUpper`, carrier capacities `fun k ↦ x k t`, and total volume
   `∑ k, ∑ p ∈ sc.lanes k, allocs t k p`, together with total volume at most `sc.maxVol`.
2. Every visited state `multistageStates ... r` (`r : Fin (τ + 1)`) lies within
   `IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper`. -/
def IsFeasibleMultistagePlan (sc : DrayageScenario I J K τ) (s₁ : State I J)
    (x : K → Fin τ → ℝ) (allocs : Fin τ → K → I × J → ℝ) : Prop :=
  (∀ t : Fin τ,
    IsFeasibleAllocation sc.lanes (fun k ↦ x k t)
      (multistageStates s₁ sc.flows sc.lanes allocs t.castSucc)
      (sc.flows t).inflow sc.exitUpper
      (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p)
      (allocs t) ∧
    (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p) ≤ sc.maxVol) ∧
  (∀ r : Fin (τ + 1),
    IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper
      (multistageStates s₁ sc.flows sc.lanes allocs r))

theorem isFeasibleMultistagePlan_def (sc : DrayageScenario I J K τ) (s₁ : State I J)
    (x : K → Fin τ → ℝ) (allocs : Fin τ → K → I × J → ℝ) :
    IsFeasibleMultistagePlan sc s₁ x allocs =
      ((∀ t : Fin τ,
        IsFeasibleAllocation sc.lanes (fun k ↦ x k t)
          (multistageStates s₁ sc.flows sc.lanes allocs t.castSucc)
          (sc.flows t).inflow sc.exitUpper
          (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p)
          (allocs t) ∧
        (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p) ≤ sc.maxVol) ∧
      (∀ r : Fin (τ + 1),
        IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper
          (multistageStates s₁ sc.flows sc.lanes allocs r))) :=
  rfl

@[simp, grind =]
theorem isFeasibleMultistagePlan_iff {sc : DrayageScenario I J K τ} {s₁ : State I J}
    {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ} :
    IsFeasibleMultistagePlan sc s₁ x allocs ↔
      (∀ t : Fin τ,
        IsFeasibleAllocation sc.lanes (fun k ↦ x k t)
          (multistageStates s₁ sc.flows sc.lanes allocs t.castSucc)
          (sc.flows t).inflow sc.exitUpper
          (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p)
          (allocs t) ∧
        (∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p) ≤ sc.maxVol) ∧
      (∀ r : Fin (τ + 1),
        IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper
          (multistageStates s₁ sc.flows sc.lanes allocs r)) :=
  Iff.rfl

/-- Restricting a multistage plan to covered lanes preserves feasibility iff the original plan is
feasible. -/
theorem isFeasibleMultistagePlan_restrictPlanToLanes_iff (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) (allocs : Fin τ → K → I × J → ℝ) :
    IsFeasibleMultistagePlan sc s₁ x (restrictPlanToLanes sc.lanes allocs) ↔
      IsFeasibleMultistagePlan sc s₁ x allocs := by
  have hsum : ∀ t : Fin τ,
      ∑ k : K, ∑ p ∈ sc.lanes k, restrictToLanes sc.lanes (allocs t) k p =
        ∑ k : K, ∑ p ∈ sc.lanes k, allocs t k p := fun t ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦
      restrictToLanes_apply_of_mem (allocs t) hp
  simp only [isFeasibleMultistagePlan_iff, restrictPlanToLanes_def,
    multistageStates_restrictToLanes, hsum, isFeasibleAllocation_restrictToLanes_iff]

/-- Every feasible multistage plan keeps the initial state `s₁` in bounds. -/
theorem IsFeasibleMultistagePlan.initState_inBounds {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ}
    (h : IsFeasibleMultistagePlan sc s₁ x allocs) :
    IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper s₁ := by
  simpa only [multistageStates_zero] using h.2 0

/-- Every covered-lane entry of a feasible multistage plan is bounded above by the corresponding
carrier capacity `x k t`. -/
theorem IsFeasibleMultistagePlan.alloc_le_cap {sc : DrayageScenario I J K τ} {s₁ : State I J}
    {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ}
    (h : IsFeasibleMultistagePlan sc s₁ x allocs) (t : Fin τ) {k : K} {p : I × J}
    (hp : p ∈ sc.lanes k) :
    allocs t k p ≤ x k t :=
  (h.1 t).1.alloc_le_cap hp

/-- Joint convexity of multistage plan feasibility in `(s₁, x, allocs)`: convex combinations of
feasible triples `(s₁, x₁, allocs₁)` and `(s₂, x₂, allocs₂)` remain feasible. -/
theorem IsFeasibleMultistagePlan.convex_comb {sc : DrayageScenario I J K τ}
    {s₁ s₂ : State I J} {x₁ x₂ : K → Fin τ → ℝ} {allocs₁ allocs₂ : Fin τ → K → I × J → ℝ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (h₁ : IsFeasibleMultistagePlan sc s₁ x₁ allocs₁)
    (h₂ : IsFeasibleMultistagePlan sc s₂ x₂ allocs₂) :
    IsFeasibleMultistagePlan sc (u • s₁ + v • s₂) (u • x₁ + v • x₂)
      (u • allocs₁ + v • allocs₂) := by
  refine ⟨fun t ↦ ?_, fun r ↦ ?_⟩
  · have hstate := multistageStates_convex_comb s₁ s₂ sc.flows sc.lanes allocs₁ allocs₂ huv
      t.castSucc
    have hsum :
        ∑ k : K, ∑ p ∈ sc.lanes k, (u • allocs₁ + v • allocs₂) t k p =
          u * (∑ k : K, ∑ p ∈ sc.lanes k, allocs₁ t k p) +
            v * (∑ k : K, ∑ p ∈ sc.lanes k, allocs₂ t k p) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hx : (fun k ↦ (u • x₁ + v • x₂) k t) = u • (fun k ↦ x₁ k t) + v • (fun k ↦ x₂ k t) :=
      rfl
    have ha : (u • allocs₁ + v • allocs₂) t = u • allocs₁ t + v • allocs₂ t := rfl
    constructor
    · rw [hstate, hsum, hx, ha]
      exact (h₁.1 t).1.convex_comb hu hv huv (h₂.1 t).1
    · rw [hsum]
      have hmv : sc.maxVol = u * sc.maxVol + v * sc.maxVol := by
        linear_combination -sc.maxVol * huv
      have hb₁ := mul_le_mul_of_nonneg_left (h₁.1 t).2 hu
      have hb₂ := mul_le_mul_of_nonneg_left (h₂.1 t).2 hv
      linarith
  · rw [multistageStates_convex_comb s₁ s₂ sc.flows sc.lanes allocs₁ allocs₂ huv r]
    exact (h₁.2 r).convex_comb hu hv huv (h₂.2 r)

/-- Monotonicity of multistage plan feasibility in reserved carrier capacities: if `x₁ ≤ x₂`
pointwise, every plan feasible under `x₁` remains feasible under `x₂`. -/
theorem IsFeasibleMultistagePlan.mono_cap {sc : DrayageScenario I J K τ} {s₁ : State I J}
    {x₁ x₂ : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ}
    (hx : ∀ k t, x₁ k t ≤ x₂ k t)
    (h : IsFeasibleMultistagePlan sc s₁ x₁ allocs) :
    IsFeasibleMultistagePlan sc s₁ x₂ allocs :=
  ⟨fun t ↦ ⟨(h.1 t).1.mono_cap (fun k ↦ hx k t), (h.1 t).2⟩, h.2⟩

/-- The set of `(s₁, x)` pairs admitting at least one feasible multistage plan is convex. -/
theorem convex_feasibleInitCapSet (sc : DrayageScenario I J K τ) :
    Convex ℝ {p : State I J × (K → Fin τ → ℝ) |
      ∃ allocs, IsFeasibleMultistagePlan sc p.1 p.2 allocs} := by
  rintro ⟨s₁, x₁⟩ ⟨allocs₁, h₁⟩ ⟨s₂, x₂⟩ ⟨allocs₂, h₂⟩ u v hu hv huv
  exact ⟨u • allocs₁ + v • allocs₂, h₁.convex_comb hu hv huv h₂⟩

/-- Canonical lane-supported feasible multistage plan set
`{allocs | IsFeasibleMultistagePlan sc s₁ x allocs ∧ IsPlanSupportedOnLanes sc.lanes allocs}` in
`Fin τ → K → I × J → ℝ`. -/
def feasibleMultistageSupportSet (sc : DrayageScenario I J K τ) (s₁ : State I J)
    (x : K → Fin τ → ℝ) : Set (Fin τ → K → I × J → ℝ) :=
  {allocs | IsFeasibleMultistagePlan sc s₁ x allocs ∧ IsPlanSupportedOnLanes sc.lanes allocs}

theorem feasibleMultistageSupportSet_def (sc : DrayageScenario I J K τ) (s₁ : State I J)
    (x : K → Fin τ → ℝ) :
    feasibleMultistageSupportSet sc s₁ x =
      {allocs | IsFeasibleMultistagePlan sc s₁ x allocs ∧ IsPlanSupportedOnLanes sc.lanes allocs} :=
  rfl

@[simp]
theorem mem_feasibleMultistageSupportSet_iff {sc : DrayageScenario I J K τ} {s₁ : State I J}
    {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ} :
    allocs ∈ feasibleMultistageSupportSet sc s₁ x ↔
      IsFeasibleMultistagePlan sc s₁ x allocs ∧ IsPlanSupportedOnLanes sc.lanes allocs :=
  Iff.rfl

private lemma continuous_joint_multistageStates (flows : Fin τ → FlowRealization I J)
    (lanes : K → Finset (I × J)) (r : Fin (τ + 1)) :
    (∀ i : I, Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      (multistageStates (stateEquivProd.symm p.1) flows lanes p.2 r).entry i)) ∧
    (∀ j : J, Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      (multistageStates (stateEquivProd.symm p.1) flows lanes p.2 r).exit j)) := by
  induction r using Fin.induction with
  | zero =>
    constructor
    · intro i
      simp only [multistageStates_zero, stateEquivProd_symm_apply]
      exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    · intro j
      simp only [multistageStates_zero, stateEquivProd_symm_apply]
      exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  | succ t ih =>
    constructor
    · intro i
      simp only [multistageStates_succ, nextState_entry, aggregateLaneFlow_apply]
      refine ((ih.1 i).sub ?_).add continuous_const
      refine continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_finset_sum_real Finset.univ _ fun k _ ↦ ?_
      exact (continuous_plan_restrict lanes t k (i, j)).comp continuous_snd
    · intro j
      simp only [multistageStates_succ, nextState_exit, aggregateLaneFlow_apply]
      refine ((ih.2 j).add ?_).sub continuous_const
      refine continuous_finset_sum_real Finset.univ _ fun i _ ↦
        continuous_finset_sum_real Finset.univ _ fun k _ ↦ ?_
      exact (continuous_plan_restrict lanes t k (i, j)).comp continuous_snd

/-- The joint set of `(stateEquivProd s₁, allocs)` pairs where `allocs` is a feasible
lane-supported multistage plan from initial state `s₁` under capacity schedule `x` is closed in
the product topology on `((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ)`. -/
theorem isClosed_joint_feasibleMultistageSupportSet (sc : DrayageScenario I J K τ)
    (x : K → Fin τ → ℝ) :
    IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      IsFeasibleMultistagePlan sc (stateEquivProd.symm p.1) x p.2 ∧
        IsPlanSupportedOnLanes sc.lanes p.2} := by
  have hcap : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, ∀ k : K, ∑ q ∈ sc.lanes k, p.2 t k q ≤ x k t} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real (sc.lanes k) _ fun q _ ↦
      (continuous_plan_eval (τ := τ) t k q).comp continuous_snd
  have hfrom : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, ∀ i : I,
        (∑ k : K, ∑ j : J, restrictToLanes sc.lanes (p.2 t) k (i, j)) ≤
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 t.castSucc).entry i +
            (sc.flows t).inflow i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun i ↦ isClosed_le ?_ ?_
    · exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
        continuous_finset_sum_real Finset.univ _ fun j _ ↦
          (continuous_plan_restrict sc.lanes t k (i, j)).comp continuous_snd
    · exact ((continuous_joint_multistageStates sc.flows sc.lanes t.castSucc).1 i).add
        continuous_const
  have hto : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, ∀ j : J,
        (∑ k : K, ∑ i : I, restrictToLanes sc.lanes (p.2 t) k (i, j)) ≤
          sc.exitUpper j -
            (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2
              t.castSucc).exit j} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ isClosed_le ?_ ?_
    · exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
        continuous_finset_sum_real Finset.univ _ fun i _ ↦
          (continuous_plan_restrict sc.lanes t k (i, j)).comp continuous_snd
    · exact continuous_const.sub
        ((continuous_joint_multistageStates sc.flows sc.lanes t.castSucc).2 j)
  have hnn : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, ∀ k : K, ∀ q ∈ sc.lanes k, 0 ≤ p.2 t k q} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const ((continuous_plan_eval (τ := τ) t k q).comp continuous_snd)
  have hmax : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, (∑ k : K, ∑ q ∈ sc.lanes k, p.2 t k q) ≤ sc.maxVol} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
      continuous_finset_sum_real (sc.lanes k) _ fun q _ ↦
        (continuous_plan_eval (τ := τ) t k q).comp continuous_snd
  have hentry : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ r : Fin (τ + 1), ∀ i : I,
        0 ≤ (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).entry i ∧
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).entry i ≤
          sc.entryCap i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun i ↦ ?_
    have hc := (continuous_joint_multistageStates sc.flows sc.lanes r).1 i
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hexit : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ r : Fin (τ + 1), ∀ j : J,
        -sc.exitLower j ≤
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).exit j ∧
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).exit j ≤
          sc.exitUpper j} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ ?_
    have hc := (continuous_joint_multistageStates sc.flows sc.lanes r).2 j
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hsupp : IsClosed {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
      ∀ t : Fin τ, ∀ k : K, ∀ q : I × J, q ∉ sc.lanes k → p.2 t k q = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((continuous_plan_eval (τ := τ) t k q).comp continuous_snd) continuous_const
  have heq :
      {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
        IsFeasibleMultistagePlan sc (stateEquivProd.symm p.1) x p.2 ∧
          IsPlanSupportedOnLanes sc.lanes p.2} =
      {p | ∀ t : Fin τ, ∀ k : K, ∑ q ∈ sc.lanes k, p.2 t k q ≤ x k t} ∩
      ({p | ∀ t : Fin τ, ∀ i : I,
        (∑ k : K, ∑ j : J, restrictToLanes sc.lanes (p.2 t) k (i, j)) ≤
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 t.castSucc).entry i +
            (sc.flows t).inflow i} ∩
      ({p | ∀ t : Fin τ, ∀ j : J,
        (∑ k : K, ∑ i : I, restrictToLanes sc.lanes (p.2 t) k (i, j)) ≤
          sc.exitUpper j -
            (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 t.castSucc).exit j} ∩
      ({p | ∀ t : Fin τ, ∀ k : K, ∀ q ∈ sc.lanes k, 0 ≤ p.2 t k q} ∩
      ({p | ∀ t : Fin τ, (∑ k : K, ∑ q ∈ sc.lanes k, p.2 t k q) ≤ sc.maxVol} ∩
      ({p | ∀ r : Fin (τ + 1), ∀ i : I,
        0 ≤ (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).entry i ∧
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).entry i ≤
          sc.entryCap i} ∩
      ({p | ∀ r : Fin (τ + 1), ∀ j : J,
        -sc.exitLower j ≤
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).exit j ∧
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 r).exit j ≤
          sc.exitUpper j} ∩
      {p | ∀ t : Fin τ, ∀ k : K, ∀ q : I × J, q ∉ sc.lanes k → p.2 t k q = 0})))))) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isFeasibleMultistagePlan_iff,
      isFeasibleAllocation_iff, isStateInBounds_iff, isPlanSupportedOnLanes_iff,
      isSupportedOnLanes_iff, true_and]
    constructor
    · rintro ⟨⟨ht, hr⟩, hsp⟩
      exact ⟨fun t ↦ (ht t).1.1, fun t ↦ (ht t).1.2.1, fun t ↦ (ht t).1.2.2.1,
        fun t ↦ (ht t).1.2.2.2, fun t ↦ (ht t).2, fun r ↦ (hr r).1, fun r ↦ (hr r).2, hsp⟩
    · rintro ⟨hc, hf, ht', hn, hm, he, hx', hsp⟩
      exact ⟨⟨fun t ↦ ⟨⟨hc t, hf t, ht' t, hn t⟩, hm t⟩, fun r ↦ ⟨he r, hx' r⟩⟩, hsp⟩
  rw [heq]
  exact hcap.inter (hfrom.inter (hto.inter (hnn.inter (hmax.inter (hentry.inter
    (hexit.inter hsupp))))))

/-- `feasibleMultistageSupportSet` is closed in the product topology on
`Fin τ → K → I × J → ℝ`. -/
theorem isClosed_feasibleMultistageSupportSet (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) :
    IsClosed (feasibleMultistageSupportSet sc s₁ x) := by
  have hpre :
      feasibleMultistageSupportSet sc s₁ x =
        (fun allocs ↦ (stateEquivProd s₁, allocs)) ⁻¹'
          {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
            IsFeasibleMultistagePlan sc (stateEquivProd.symm p.1) x p.2 ∧
              IsPlanSupportedOnLanes sc.lanes p.2} := by
    ext allocs
    simp [feasibleMultistageSupportSet_def]
  rw [hpre]
  exact (isClosed_joint_feasibleMultistageSupportSet sc x).preimage
    (continuous_const.prodMk continuous_id)

/-- `feasibleMultistageSupportSet` is compact in `Fin τ → K → I × J → ℝ` because it is a closed
subset of the compact box `∏ t, ∏ k, ∏ p, [0, max (x k t) 0]`. -/
theorem isCompact_feasibleMultistageSupportSet (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) :
    IsCompact (feasibleMultistageSupportSet sc s₁ x) := by
  let box : Set (Fin τ → K → I × J → ℝ) :=
    Set.univ.pi fun t ↦ Set.univ.pi fun k ↦ Set.univ.pi fun _p ↦ Set.Icc 0 (max (x k t) 0)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _t ↦ isCompact_univ_pi fun _k ↦ isCompact_univ_pi fun _p ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleMultistageSupportSet sc s₁ x) ?_
  intro allocs ⟨hfeas, hsupp⟩ t _ k _ p _
  by_cases hp : p ∈ sc.lanes k
  · exact ⟨(hfeas.1 t).1.2.2.2.2 k p hp, (hfeas.alloc_le_cap t hp).trans (le_max_left (x k t) 0)⟩
  · rw [hsupp t k p hp]
    exact ⟨le_rfl, le_max_right (x k t) 0⟩

end FeasibleMultistagePlan

/-! ### 3. Multistage operational cost, optimal value `V_1^*(s_1, x)`, and attainment -/

section ConvexStateContinuity

variable {I J : Type*} [Finite I] [Finite J]

/-- Any convex real-valued function on `State I J` pulls back via `stateEquivProd.symm` to a
continuous function on the finite-dimensional product space `(I → ℝ) × (J → ℝ)`. -/
theorem continuous_of_convexOn_termCost {f : State I J → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Continuous (f ∘ stateEquivProd.symm) := by
  have hFI : Fintype I := Fintype.ofFinite I
  have hFJ : Fintype J := Fintype.ofFinite J
  have hconv : ConvexOn ℝ Set.univ (f ∘ stateEquivProd.symm) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : stateEquivProd.symm (a • x + b • y) =
        a • stateEquivProd.symm x + b • stateEquivProd.symm y := by
      rw [map_add, map_smul, map_smul]
    simp only [Function.comp_apply, hlin]
    exact hf.2 trivial trivial ha hb hab
  exact hconv.locallyLipschitz.continuous

end ConvexStateContinuity

section MultistageOptimalValue

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}

/-- Total multistage operational cost over horizon `Fin τ`: cumulative stage holding and carrier
execution costs plus terminal inventory valuation cost `sc.termCost (s (Fin.last τ))`. -/
noncomputable def multistageOperationalCost (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (allocs : Fin τ → K → I × J → ℝ) : ℝ :=
  (∑ t : Fin τ,
    (totalHoldingCost sc.entryHolding sc.exitHolding
      (multistageStates s₁ sc.flows sc.lanes allocs t.castSucc) +
      executionCost sc.lanes (sc.execCost t) (allocs t))) +
    sc.termCost (multistageStates s₁ sc.flows sc.lanes allocs (Fin.last τ))

theorem multistageOperationalCost_def (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (allocs : Fin τ → K → I × J → ℝ) :
    multistageOperationalCost sc s₁ allocs =
      (∑ t : Fin τ,
        (totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates s₁ sc.flows sc.lanes allocs t.castSucc) +
          executionCost sc.lanes (sc.execCost t) (allocs t))) +
        sc.termCost (multistageStates s₁ sc.flows sc.lanes allocs (Fin.last τ)) :=
  rfl

/-- Restricting a multistage plan to covered lanes leaves `multistageOperationalCost` unchanged. -/
@[simp]
theorem multistageOperationalCost_restrictPlanToLanes (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (allocs : Fin τ → K → I × J → ℝ) :
    multistageOperationalCost sc s₁ (restrictPlanToLanes sc.lanes allocs) =
      multistageOperationalCost sc s₁ allocs := by
  simp only [multistageOperationalCost_def, restrictPlanToLanes_def,
    multistageStates_restrictToLanes, executionCost_restrictToLanes]

/-- Joint convexity of `multistageOperationalCost` in `(s₁, allocs)` whenever all entry holding
costs `sc.entryHolding i`, exit holding/backorder costs `sc.exitHolding j`, and terminal cost
`sc.termCost` are convex. -/
theorem multistageOperationalCost_convex_comb {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (s₁ s₂ : State I J) (allocs₁ allocs₂ : Fin τ → K → I × J → ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    multistageOperationalCost sc (u • s₁ + v • s₂) (u • allocs₁ + v • allocs₂) ≤
      u * multistageOperationalCost sc s₁ allocs₁ +
        v * multistageOperationalCost sc s₂ allocs₂ := by
  simp only [multistageOperationalCost_def]
  have hsum :
      ∑ t : Fin τ,
        (totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates (u • s₁ + v • s₂) sc.flows sc.lanes
            (u • allocs₁ + v • allocs₂) t.castSucc) +
          executionCost sc.lanes (sc.execCost t) ((u • allocs₁ + v • allocs₂) t)) ≤
      u * (∑ t : Fin τ,
        (totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates s₁ sc.flows sc.lanes allocs₁ t.castSucc) +
          executionCost sc.lanes (sc.execCost t) (allocs₁ t))) +
      v * (∑ t : Fin τ,
        (totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates s₂ sc.flows sc.lanes allocs₂ t.castSucc) +
          executionCost sc.lanes (sc.execCost t) (allocs₂ t))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [multistageStates_convex_comb s₁ s₂ sc.flows sc.lanes allocs₁ allocs₂ huv t.castSucc]
    have hhold : totalHoldingCost sc.entryHolding sc.exitHolding
        (u • multistageStates s₁ sc.flows sc.lanes allocs₁ t.castSucc +
          v • multistageStates s₂ sc.flows sc.lanes allocs₂ t.castSucc) ≤
        u * totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates s₁ sc.flows sc.lanes allocs₁ t.castSucc) +
        v * totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates s₂ sc.flows sc.lanes allocs₂ t.castSucc) := by
      simpa only [smul_eq_mul] using
        (convexOn_totalHoldingCost hhI hhJ).2 trivial trivial hu hv huv
    have ha : (u • allocs₁ + v • allocs₂) t = u • allocs₁ t + v • allocs₂ t := rfl
    rw [ha, executionCost_add, executionCost_smul, executionCost_smul]
    linarith
  have ht : sc.termCost
      (multistageStates (u • s₁ + v • s₂) sc.flows sc.lanes
        (u • allocs₁ + v • allocs₂) (Fin.last τ)) ≤
      u * sc.termCost (multistageStates s₁ sc.flows sc.lanes allocs₁ (Fin.last τ)) +
        v * sc.termCost (multistageStates s₂ sc.flows sc.lanes allocs₂ (Fin.last τ)) := by
    rw [multistageStates_convex_comb s₁ s₂ sc.flows sc.lanes allocs₁ allocs₂ huv (Fin.last τ)]
    simpa only [smul_eq_mul] using hterm.2 trivial trivial hu hv huv
  linarith

/-- Scenario optimal value function `V_1^*(s_1, x)`: supremum of negative multistage operational
cost over all feasible multistage plans for `(s₁, x)`. -/
noncomputable def multistageOptimalValue (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) : ℝ :=
  sSup ((fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
    {allocs | IsFeasibleMultistagePlan sc s₁ x allocs})

theorem multistageOptimalValue_def (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) :
    multistageOptimalValue sc s₁ x =
      sSup ((fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
        {allocs | IsFeasibleMultistagePlan sc s₁ x allocs}) :=
  rfl

/-- The image of `-multistageOperationalCost` over all feasible multistage plans coincides with
its image over the compact lane-supported subset `feasibleMultistageSupportSet`. -/
theorem image_neg_multistageOperationalCost_eq_support (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) :
    (fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
        {allocs | IsFeasibleMultistagePlan sc s₁ x allocs} =
      (fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
        feasibleMultistageSupportSet sc s₁ x := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_feasibleMultistageSupportSet_iff]
  constructor
  · rintro ⟨allocs, hfeas, rfl⟩
    exact ⟨restrictPlanToLanes sc.lanes allocs,
      ⟨(isFeasibleMultistagePlan_restrictPlanToLanes_iff sc s₁ x allocs).mpr hfeas,
        isPlanSupportedOnLanes_restrictPlanToLanes sc.lanes allocs⟩,
      by rw [multistageOperationalCost_restrictPlanToLanes]⟩
  · rintro ⟨allocs, ⟨hfeas, _⟩, rfl⟩
    exact ⟨allocs, hfeas, rfl⟩

/-- Joint continuity of `multistageOperationalCost` in `(stateEquivProd s₁, allocs)` whenever
all entry holding costs, exit holding/backorder costs, and the terminal cost are continuous. -/
theorem continuous_joint_multistageOperationalCost (sc : DrayageScenario I J K τ)
    (hI_cont : ∀ i, Continuous (sc.entryHolding i))
    (hJ_cont : ∀ j, Continuous (sc.exitHolding j))
    (hterm_cont : Continuous (sc.termCost ∘ stateEquivProd.symm)) :
    Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      multistageOperationalCost sc (stateEquivProd.symm p.1) p.2) := by
  have hsum : Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      ∑ t : Fin τ,
        (totalHoldingCost sc.entryHolding sc.exitHolding
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 t.castSucc) +
          executionCost sc.lanes (sc.execCost t) (p.2 t))) := by
    refine continuous_finset_sum_real Finset.univ _ fun t _ ↦ ?_
    refine Continuous.add ?_ ?_
    · simp only [totalHoldingCost_def]
      refine Continuous.add ?_ ?_
      · exact continuous_finset_sum_real Finset.univ _ fun i _ ↦
          (hI_cont i).comp ((continuous_joint_multistageStates sc.flows sc.lanes t.castSucc).1 i)
      · exact continuous_finset_sum_real Finset.univ _ fun j _ ↦
          (hJ_cont j).comp ((continuous_joint_multistageStates sc.flows sc.lanes t.castSucc).2 j)
    · simp only [executionCost_def]
      exact continuous_finset_sum_real Finset.univ _ fun k _ ↦
        continuous_finset_sum_real (sc.lanes k) _ fun q _ ↦
          continuous_const.mul ((continuous_plan_eval (τ := τ) t k q).comp continuous_snd)
  have hlast_prod : Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      stateEquivProd
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 (Fin.last τ))) := by
    simp only [stateEquivProd_apply]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i ↦
        (continuous_joint_multistageStates sc.flows sc.lanes (Fin.last τ)).1 i
    · exact continuous_pi fun j ↦
        (continuous_joint_multistageStates sc.flows sc.lanes (Fin.last τ)).2 j
  have hlast : Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      sc.termCost
        (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 (Fin.last τ))) := by
    have hcomp : Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
        sc.termCost (stateEquivProd.symm (stateEquivProd
          (multistageStates (stateEquivProd.symm p.1) sc.flows sc.lanes p.2 (Fin.last τ))))) :=
      hterm_cont.comp hlast_prod
    simpa only [LinearEquiv.symm_apply_apply] using hcomp
  simp only [multistageOperationalCost_def]
  exact hsum.add hlast

private lemma continuous_multistageOperationalCost (sc : DrayageScenario I J K τ)
    (s₁ : State I J)
    (hI_cont : ∀ i, Continuous (sc.entryHolding i))
    (hJ_cont : ∀ j, Continuous (sc.exitHolding j))
    (hterm_cont : Continuous (sc.termCost ∘ stateEquivProd.symm)) :
    Continuous (fun allocs ↦ multistageOperationalCost sc s₁ allocs) := by
  have h := continuous_joint_multistageOperationalCost sc hI_cont hJ_cont hterm_cont
  have hpair : Continuous (fun allocs : Fin τ → K → I × J → ℝ ↦ (stateEquivProd s₁, allocs)) :=
    continuous_const.prodMk continuous_id
  have hcomp : Continuous (fun allocs : Fin τ → K → I × J → ℝ ↦
      multistageOperationalCost sc (stateEquivProd.symm (stateEquivProd s₁)) allocs) :=
    h.comp hpair
  simpa only [LinearEquiv.symm_apply_apply] using hcomp

/-- The image of `-multistageOperationalCost` over feasible plans is bounded above whenever the
holding and terminal costs are continuous. -/
theorem bddAbove_image_neg_multistageOperationalCost_of_continuous (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ)
    (hI_cont : ∀ i, Continuous (sc.entryHolding i))
    (hJ_cont : ∀ j, Continuous (sc.exitHolding j))
    (hterm_cont : Continuous (sc.termCost ∘ stateEquivProd.symm)) :
    BddAbove ((fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
      {allocs | IsFeasibleMultistagePlan sc s₁ x allocs}) := by
  rw [image_neg_multistageOperationalCost_eq_support]
  exact ((isCompact_feasibleMultistageSupportSet sc s₁ x).image
    (continuous_multistageOperationalCost sc s₁ hI_cont hJ_cont hterm_cont).neg).bddAbove

/-- The image of `-multistageOperationalCost` over feasible plans is bounded above whenever all
holding costs and the terminal cost are convex on `ℝ`/`State I J`. -/
theorem bddAbove_image_neg_multistageOperationalCost (sc : DrayageScenario I J K τ)
    (s₁ : State I J) (x : K → Fin τ → ℝ)
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost) :
    BddAbove ((fun allocs ↦ -multistageOperationalCost sc s₁ allocs) ''
      {allocs | IsFeasibleMultistagePlan sc s₁ x allocs}) :=
  bddAbove_image_neg_multistageOperationalCost_of_continuous sc s₁ x
    (fun i ↦ (hhI i).locallyLipschitz.continuous)
    (fun j ↦ (hhJ j).locallyLipschitz.continuous)
    (continuous_of_convexOn_termCost hterm)

/-- Attainment of `multistageOptimalValue` under continuous holding and terminal costs: whenever a
feasible multistage plan exists, there is an optimal lane-supported feasible plan attaining
`multistageOptimalValue sc s₁ x`. -/
theorem multistageOptimalValue_attained_of_continuous {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ}
    (hI_cont : ∀ i, Continuous (sc.entryHolding i))
    (hJ_cont : ∀ j, Continuous (sc.exitHolding j))
    (hterm_cont : Continuous (sc.termCost ∘ stateEquivProd.symm))
    (hfeas : ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs ∧
      IsPlanSupportedOnLanes sc.lanes allocs ∧
      -multistageOperationalCost sc s₁ allocs = multistageOptimalValue sc s₁ x := by
  obtain ⟨allocs₀, hallocs₀⟩ := hfeas
  have hne : (feasibleMultistageSupportSet sc s₁ x).Nonempty :=
    ⟨restrictPlanToLanes sc.lanes allocs₀,
      (isFeasibleMultistagePlan_restrictPlanToLanes_iff sc s₁ x allocs₀).mpr hallocs₀,
      isPlanSupportedOnLanes_restrictPlanToLanes sc.lanes allocs₀⟩
  have hcont : Continuous (fun allocs ↦ -multistageOperationalCost sc s₁ allocs) :=
    (continuous_multistageOperationalCost sc s₁ hI_cont hJ_cont hterm_cont).neg
  obtain ⟨allocsStar, ⟨hfStar, hsStar⟩, hmax⟩ :=
    (isCompact_feasibleMultistageSupportSet sc s₁ x).exists_isMaxOn hne hcont.continuousOn
  refine ⟨allocsStar, hfStar, hsStar, ?_⟩
  rw [multistageOptimalValue_def, image_neg_multistageOperationalCost_eq_support]
  refine le_antisymm ?_ ?_
  · exact le_csSup ((isCompact_feasibleMultistageSupportSet sc s₁ x).image hcont).bddAbove
      ⟨allocsStar, ⟨hfStar, hsStar⟩, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨allocs, hallocs, rfl⟩
    exact hmax hallocs

/-- Attainment of `multistageOptimalValue` under convex holding and terminal costs: whenever a
feasible multistage plan exists, there is an optimal lane-supported feasible plan attaining
`multistageOptimalValue sc s₁ x`. -/
theorem multistageOptimalValue_attained {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (hfeas : ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs ∧
      IsPlanSupportedOnLanes sc.lanes allocs ∧
      -multistageOperationalCost sc s₁ allocs = multistageOptimalValue sc s₁ x :=
  multistageOptimalValue_attained_of_continuous
    (fun i ↦ (hhI i).locallyLipschitz.continuous)
    (fun j ↦ (hhJ j).locallyLipschitz.continuous)
    (continuous_of_convexOn_termCost hterm) hfeas

/-- Any feasible multistage plan gives a lower bound on `multistageOptimalValue`. -/
theorem neg_multistageOperationalCost_le_multistageOptimalValue {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (h : IsFeasibleMultistagePlan sc s₁ x allocs) :
    -multistageOperationalCost sc s₁ allocs ≤ multistageOptimalValue sc s₁ x :=
  le_csSup (bddAbove_image_neg_multistageOperationalCost sc s₁ x hhI hhJ hterm) ⟨allocs, h, rfl⟩

/-- To prove `multistageOptimalValue sc s₁ x ≤ c`, it suffices to exhibit feasibility and show that
every feasible plan achieves `-multistageOperationalCost sc s₁ allocs ≤ c`. -/
theorem multistageOptimalValue_le_of_forall_le {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ} {c : ℝ}
    (hfeas : ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs)
    (hle : ∀ allocs, IsFeasibleMultistagePlan sc s₁ x allocs →
      -multistageOperationalCost sc s₁ allocs ≤ c) :
    multistageOptimalValue sc s₁ x ≤ c := by
  obtain ⟨allocs₀, hallocs₀⟩ := hfeas
  refine csSup_le ⟨-multistageOperationalCost sc s₁ allocs₀, allocs₀, hallocs₀, rfl⟩ ?_
  rintro _ ⟨allocs, hallocs, rfl⟩
  exact hle allocs hallocs

/-- Monotonicity of `multistageOptimalValue` in reserved carrier capacities: increasing capacities
`x₁ ≤ x₂` relaxes the carrier capacity constraints and cannot decrease `V_1^*(s_1, x)` (provided
`x₁` admits a feasible multistage plan). -/
theorem multistageOptimalValue_mono_cap {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x₁ x₂ : K → Fin τ → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (hx : ∀ k t, x₁ k t ≤ x₂ k t)
    (hfeas : ∃ allocs, IsFeasibleMultistagePlan sc s₁ x₁ allocs) :
    multistageOptimalValue sc s₁ x₁ ≤ multistageOptimalValue sc s₁ x₂ :=
  multistageOptimalValue_le_of_forall_le hfeas fun _ hallocs ↦
    neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm (hallocs.mono_cap hx)

end MultistageOptimalValue

end Papers.arxiv_2505_01808.DrayageProcurement

end
