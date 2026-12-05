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

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2505_01808.CardinalityAndComplexity
public import Papers.arxiv_2505_01808.MultistageProgram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Strategic Capacity Optimization, Concavity, Quadratic Parameterization, and Non-Uniqueness

This module formalizes the strategic capacity optimization problem, concavity of the scenario,
expected, and initial-state-maximized value
functions and capacity objectives under both unrestricted capacity schedules and the Section 5.3
quadratic parameterization, existence and convex argmax set properties, strict-concavity uniqueness
repairs, and standing-assumption-compliant counterexamples to the Section 4.2 uniqueness claim.

## Main declarations

- **Headline concavity theorems (`\label{eq:strategic}` and Section 5.3)**:
  `DrayageProcurement.multistageOptimalValue_convex_comb`,
  `DrayageProcurement.concaveOn_multistageOptimalValue`,
  `DrayageProcurement.concaveOn_multistageOptimalValue_cap`,
  `DrayageProcurement.expectedMultistageOptimalValue`,
  `DrayageProcurement.concaveOn_expectedMultistageOptimalValue`,
  `DrayageProcurement.strategicCapacityObjective`,
  `DrayageProcurement.expectedStrategicCapacityObjective`,
  `DrayageProcurement.concaveOn_strategicCapacityObjective`,
  `DrayageProcurement.concaveOn_strategicCapacityObjective_linear`,
  `DrayageProcurement.concaveOn_expectedStrategicCapacityObjective`,
  `DrayageProcurement.maxInitStateValue`,
  `DrayageProcurement.maxInitStateValue_eq_sSup_image`,
  `DrayageProcurement.bddAbove_image_maxInitStateValue`,
  `DrayageProcurement.maxInitStateValue_attained`,
  `DrayageProcurement.concaveOn_maxInitStateValue`,
  `DrayageProcurement.maxInitStateObjective`,
  `DrayageProcurement.concaveOn_maxInitStateObjective`,
  `DrayageProcurement.concaveOn_quadraticCapacityObjective`,
  `DrayageProcurement.concaveOn_expectedQuadraticCapacityObjective`,
  `DrayageProcurement.concaveOn_maxInitStateQuadraticObjective`.
- **Existence, convex argmax set, and strict-concavity uniqueness repair**:
  `DrayageProcurement.optimalCapacitySet`,
  `DrayageProcurement.convex_optimalCapacitySet`,
  `DrayageProcurement.convex_argmax_strategicCapacityObjective`,
  `DrayageProcurement.convex_argmax_expectedStrategicCapacityObjective`,
  `DrayageProcurement.exists_max_of_continuousOn_compact`,
  `DrayageProcurement.exists_max_of_upperSemicontinuousOn_compact`,
  `DrayageProcurement.exists_optimalCapacity_of_concaveOn_open`,
  `DrayageProcurement.unique_argmax_of_strictConcaveOn`,
  `DrayageProcurement.strictConcaveOn_strategicCapacityObjective_of_strictConvexOn`,
  `DrayageProcurement.unique_optimalCapacity_of_strictConvexOn`,
  `DrayageProcurement.existsUnique_optimalCapacity_of_strictConvexOn`.
- **Section 4.2 uniqueness erratum counterexamples and multi-period witness**:
  `DrayageProcurement.erratumBox`, `DrayageProcurement.convex_erratumBox`,
  `DrayageProcurement.isCompact_erratumBox`, `DrayageProcurement.erratumLanes`,
  `DrayageProcurement.erratumUnusedSpotScenario`, `DrayageProcurement.erratumUnusedSpotResRate`,
  `DrayageProcurement.erratumUnusedSpotContract`,
  `DrayageProcurement.erratumUnusedSpotContract_standingAssumptions`,
  `DrayageProcurement.erratum_strategic_capacity_not_unique`,
  `DrayageProcurement.erratumPosSpotScenario`, `DrayageProcurement.erratumPosSpotInitState`,
  `DrayageProcurement.erratumPosSpotResRate`,
  `DrayageProcurement.erratum_strategic_capacity_not_unique_pos_spot`,
  `DrayageProcurement.twoPeriodWitnessLanes`, `DrayageProcurement.sampleTwoPeriodScenario`,
  `DrayageProcurement.sampleTwoPeriodPlan`,
  `DrayageProcurement.isFeasibleMultistagePlan_sampleTwoPeriod`,
  `DrayageProcurement.concaveOn_sampleTwoPeriod_strategicCapacityObjective`.

## Source correspondence

Formalizes Section 4.2 (`\label{eq:capvec}`, lines 424–448), the
initial-state-maximized value function `V_1^*(x) = \max_{s_1} V_1^*(s_1, x)` of Section 5.2.2
(line 523), and the concavity preservation under the quadratic capacity parameterization of
Section 5.3 (lines 592–604) of `draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

In Section 4.2 (line 434 of `arXiv:2505.01808v1`), the text infers from concavity of the
capacity optimization problem `\max\{V_1^*(s_1, x) - v(x) : x \in \mathcal{X}\}` that "there
exists a unique solution for selecting the optimal capacities". Concavity alone guarantees only
that the set of global maximizers is convex (`convex_argmax_strategicCapacityObjective`), while
strict concavity (for example, when the reservation cost `v` is strictly convex) is required for
uniqueness (`unique_argmax_of_strictConcaveOn`, `unique_optimalCapacity_of_strictConvexOn`).
Under the paper's own standing assumptions—convex feasible box `0 ≤ x_t^k ≤ 10`, linear
reservation cost `v`, and zero spot-carrier reservation premium `v_t^{\mathrm{spot}} = 0` from
Section 3.1.2 (line 283)—distinct capacity schedules can both globally maximize
`V_1^*(s_1, x) - v(x)`: both via unused spot-market buffer capacity
(`erratum_strategic_capacity_not_unique`) and via excess spot capacity above the exit-hub cap
`exitCap - s_1.exit` when spot usage is strictly positive
(`erratum_strategic_capacity_not_unique_pos_spot`).
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### Headline concavity theorems (`\label{eq:strategic}` and Section 5.3) -/

section StrategicConcavity

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}

/-- Pointwise joint concavity inequality for `multistageOptimalValue` in `(s₁, x)`. -/
theorem multistageOptimalValue_convex_comb {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {s₁ s₂ : State I J} {x₁ x₂ : K → Fin τ → ℝ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hfeas₁ : ∃ allocs, IsFeasibleMultistagePlan sc s₁ x₁ allocs)
    (hfeas₂ : ∃ allocs, IsFeasibleMultistagePlan sc s₂ x₂ allocs) :
    u * multistageOptimalValue sc s₁ x₁ + v * multistageOptimalValue sc s₂ x₂ ≤
      multistageOptimalValue sc (u • s₁ + v • s₂) (u • x₁ + v • x₂) := by
  obtain ⟨a₁, ha₁, -, heq₁⟩ := multistageOptimalValue_attained hhI hhJ hterm hfeas₁
  obtain ⟨a₂, ha₂, -, heq₂⟩ := multistageOptimalValue_attained hhI hhJ hterm hfeas₂
  rw [← heq₁, ← heq₂]
  have hcost := multistageOperationalCost_convex_comb hhI hhJ hterm s₁ s₂ a₁ a₂ hu hv huv
  have hle := neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm
    (ha₁.convex_comb hu hv huv ha₂)
  linarith

/-- Joint concavity of `V_1^*(s_1, x)` in `(s_1, x)` on any convex domain `D` where every pair
`(s_1, x) ∈ D` admits a feasible multistage plan. -/
theorem concaveOn_multistageOptimalValue {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {D : Set (State I J × (K → Fin τ → ℝ))} (hD : Convex ℝ D)
    (hfeas : ∀ p ∈ D, ∃ allocs, IsFeasibleMultistagePlan sc p.1 p.2 allocs) :
    ConcaveOn ℝ D (fun p ↦ multistageOptimalValue sc p.1 p.2) := by
  refine ⟨hD, fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
  simpa only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    multistageOptimalValue_convex_comb hhI hhJ hterm hu hv huv (hfeas p₁ hp₁) (hfeas p₂ hp₂)

/-- Concavity of `x ↦ V_1^*(s_1, x)` in the capacity schedule `x` for a fixed initial state `s_1`
on any convex feasible capacity set `X`. -/
theorem concaveOn_multistageOptimalValue_cap {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (s₁ : State I J) {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ X (fun x ↦ multistageOptimalValue sc s₁ x) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
  have hs : u • s₁ + v • s₁ = s₁ := by
    rw [← add_smul, huv, one_smul]
  have h := multistageOptimalValue_convex_comb hhI hhJ hterm hu hv huv
    (hfeas x₁ hx₁) (hfeas x₂ hx₂)
  rw [hs] at h
  simpa only [smul_eq_mul] using h

/-- Finite-scenario weighted expected optimal value `∑_{ω : Ω} p ω * V_1^*(s_1, x; ω)`. -/
noncomputable def expectedMultistageOptimalValue {Ω : Type*} [Fintype Ω]
    (sc : Ω → DrayageScenario I J K τ) (p : Ω → ℝ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * multistageOptimalValue (sc ω) s₁ x

theorem expectedMultistageOptimalValue_def {Ω : Type*} [Fintype Ω]
    (sc : Ω → DrayageScenario I J K τ) (p : Ω → ℝ)
    (s₁ : State I J) (x : K → Fin τ → ℝ) :
    expectedMultistageOptimalValue sc p s₁ x =
      ∑ ω : Ω, p ω * multistageOptimalValue (sc ω) s₁ x :=
  rfl

/-- Concavity of the finite-scenario expected optimal value `x ↦ ∑_ω p ω * V_1^*(s_1, x; ω)` for
any nonnegative scenario weights `p ω ≥ 0`. -/
theorem concaveOn_expectedMultistageOptimalValue {Ω : Type*} [Fintype Ω]
    {sc : Ω → DrayageScenario I J K τ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hhI : ∀ ω i, ConvexOn ℝ Set.univ ((sc ω).entryHolding i))
    (hhJ : ∀ ω j, ConvexOn ℝ Set.univ ((sc ω).exitHolding j))
    (hterm : ∀ ω, ConvexOn ℝ Set.univ (sc ω).termCost)
    (s₁ : State I J) {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X)
    (hfeas : ∀ ω, ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan (sc ω) s₁ x allocs) :
    ConcaveOn ℝ X (fun x ↦ expectedMultistageOptimalValue sc p s₁ x) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
  simp only [expectedMultistageOptimalValue_def, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hω := (concaveOn_multistageOptimalValue_cap (hhI ω) (hhJ ω) (hterm ω) s₁ hX (hfeas ω)).2
    hx₁ hx₂ hu hv huv
  simp only [smul_eq_mul] at hω
  have hmul := mul_le_mul_of_nonneg_left hω (hp ω)
  linarith

/-- Strategic capacity optimization objective `V_1^*(s_1, x) - v(x)` for
a single scenario `sc` and capacity reservation cost function `v`. -/
noncomputable def strategicCapacityObjective (sc : DrayageScenario I J K τ)
    (v : (K → Fin τ → ℝ) → ℝ) (s₁ : State I J) (x : K → Fin τ → ℝ) : ℝ :=
  multistageOptimalValue sc s₁ x - v x

theorem strategicCapacityObjective_def (sc : DrayageScenario I J K τ)
    (v : (K → Fin τ → ℝ) → ℝ) (s₁ : State I J) (x : K → Fin τ → ℝ) :
    strategicCapacityObjective sc v s₁ x = multistageOptimalValue sc s₁ x - v x :=
  rfl

/-- Expected strategic capacity optimization objective
`(∑_ω p ω * V_1^*(s_1, x; ω)) - v(x)` across a finite family of scenarios `Ω`. -/
noncomputable def expectedStrategicCapacityObjective {Ω : Type*} [Fintype Ω]
    (sc : Ω → DrayageScenario I J K τ) (p : Ω → ℝ)
    (v : (K → Fin τ → ℝ) → ℝ) (s₁ : State I J) (x : K → Fin τ → ℝ) : ℝ :=
  expectedMultistageOptimalValue sc p s₁ x - v x

theorem expectedStrategicCapacityObjective_def {Ω : Type*} [Fintype Ω]
    (sc : Ω → DrayageScenario I J K τ) (p : Ω → ℝ)
    (v : (K → Fin τ → ℝ) → ℝ) (s₁ : State I J) (x : K → Fin τ → ℝ) :
    expectedStrategicCapacityObjective sc p v s₁ x =
      expectedMultistageOptimalValue sc p s₁ x - v x :=
  rfl

private lemma concaveOn_sub_of_concaveOn_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f v : E → ℝ} (hf : ConcaveOn ℝ X f) (hv : ConvexOn ℝ X v) :
    ConcaveOn ℝ X (fun x ↦ f x - v x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Headline Section 4.2 concavity theorem: for any convex capacity
reservation cost `v : (K → Fin τ → ℝ) → ℝ`, the strategic capacity objective
`x ↦ V_1^*(s_1, x) - v(x)` is concave on `X`. -/
theorem concaveOn_strategicCapacityObjective {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ X (strategicCapacityObjective sc v s₁) :=
  concaveOn_sub_of_concaveOn_convexOn
    (concaveOn_multistageOptimalValue_cap hhI hhJ hterm s₁ hv.1 hfeas) hv

/-- Specialization of `concaveOn_strategicCapacityObjective` to the linear capacity reservation
cost `v(x) = ∑_t ∑_k v_t^k x_t^k`. -/
theorem concaveOn_strategicCapacityObjective_linear {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (vUnit : K → Fin τ → ℝ) (s₁ : State I J) {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ X (strategicCapacityObjective sc (linearReservationCost vUnit) s₁) :=
  concaveOn_strategicCapacityObjective hhI hhJ hterm s₁
    (convexOn_linearReservationCost vUnit hX) hfeas

/-- Concavity of the expected strategic capacity objective
`x ↦ (∑_ω p ω * V_1^*(s_1, x; ω)) - v(x)` for nonnegative scenario weights `p` and any convex
reservation cost `v`. -/
theorem concaveOn_expectedStrategicCapacityObjective {Ω : Type*} [Fintype Ω]
    {sc : Ω → DrayageScenario I J K τ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hhI : ∀ ω i, ConvexOn ℝ Set.univ ((sc ω).entryHolding i))
    (hhJ : ∀ ω j, ConvexOn ℝ Set.univ ((sc ω).exitHolding j))
    (hterm : ∀ ω, ConvexOn ℝ Set.univ (sc ω).termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ ω, ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan (sc ω) s₁ x allocs) :
    ConcaveOn ℝ X (expectedStrategicCapacityObjective sc p v s₁) :=
  concaveOn_sub_of_concaveOn_convexOn
    (concaveOn_expectedMultistageOptimalValue hp hhI hhJ hterm s₁ hv.1 hfeas) hv

/-- Initial-state-maximized optimal value `V_1^*(x) = sup_{s_1 ∈ S, feasible} V_1^*(s_1, x)`
(Section 5.2.2, line 523), restricted to initial states `s_1 ∈ S` that admit a feasible multistage
plan for capacity schedule `x`. -/
noncomputable def maxInitStateValue (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (x : K → Fin τ → ℝ) : ℝ :=
  sSup ((fun s₁ ↦ multistageOptimalValue sc s₁ x) ''
    {s₁ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs})

theorem maxInitStateValue_def (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (x : K → Fin τ → ℝ) :
    maxInitStateValue sc S x =
      sSup ((fun s₁ ↦ multistageOptimalValue sc s₁ x) ''
        {s₁ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs}) :=
  rfl

/-- When every initial state `s₁ ∈ S` admits a feasible plan for `x`, `maxInitStateValue sc S x`
equals `sSup ((fun s₁ ↦ multistageOptimalValue sc s₁ x) '' S)`. -/
theorem maxInitStateValue_eq_sSup_image (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (x : K → Fin τ → ℝ)
    (hfeas : ∀ s₁ ∈ S, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    maxInitStateValue sc S x = sSup ((fun s₁ ↦ multistageOptimalValue sc s₁ x) '' S) := by
  rw [maxInitStateValue_def]
  congr 2
  ext s₁
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact hfeas s₁

section JointSupportBox

variable {I J K : Type*} {τ : ℕ}

private def jointSupportBox (sc : DrayageScenario I J K τ) (x : K → Fin τ → ℝ) :
    Set (((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ)) :=
  ((Set.univ.pi fun i ↦ Set.Icc 0 (sc.entryCap i)) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (-sc.exitLower j) (sc.exitUpper j))) ×ˢ
    (Set.univ.pi fun t ↦ Set.univ.pi fun k ↦ Set.univ.pi fun _p ↦ Set.Icc 0 (max (x k t) 0))

private lemma isCompact_jointSupportBox (sc : DrayageScenario I J K τ) (x : K → Fin τ → ℝ) :
    IsCompact (jointSupportBox sc x) :=
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)

end JointSupportBox

private lemma mem_jointSupportBox_of_feasible {sc : DrayageScenario I J K τ}
    {s₁ : State I J} {x : K → Fin τ → ℝ} {allocs : Fin τ → K → I × J → ℝ}
    (hfeas : IsFeasibleMultistagePlan sc s₁ x allocs)
    (hsupp : IsPlanSupportedOnLanes sc.lanes allocs) :
    (stateEquivProd s₁, allocs) ∈ jointSupportBox sc x := by
  simp only [jointSupportBox, Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc,
    stateEquivProd_apply]
  refine ⟨⟨fun i ↦ hfeas.initState_inBounds.1 i, fun j ↦ hfeas.initState_inBounds.2 j⟩,
    fun t k q ↦ ?_⟩
  by_cases hq : q ∈ sc.lanes k
  · exact ⟨(hfeas.1 t).1.2.2.2.2 k q hq, (hfeas.alloc_le_cap t hq).trans (le_max_left (x k t) 0)⟩
  · rw [hsupp t k q hq]
    exact ⟨le_rfl, le_max_right (x k t) 0⟩

private lemma continuous_neg_joint_cost (sc : DrayageScenario I J K τ)
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost) :
    Continuous (fun p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) ↦
      -multistageOperationalCost sc (stateEquivProd.symm p.1) p.2) :=
  (continuous_joint_multistageOperationalCost sc
    (fun i ↦ (hhI i).locallyLipschitz.continuous)
    (fun j ↦ (hhJ j).locallyLipschitz.continuous)
    (continuous_of_convexOn_termCost hterm)).neg

private lemma bddAbove_joint_box_neg_cost (sc : DrayageScenario I J K τ) (x : K → Fin τ → ℝ)
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost) :
    ∃ M : ℝ, ∀ s₁ : State I J, ∀ allocs : Fin τ → K → I × J → ℝ,
      IsFeasibleMultistagePlan sc s₁ x allocs →
        -multistageOperationalCost sc s₁ allocs ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_jointSupportBox sc x).image
    (continuous_neg_joint_cost sc hhI hhJ hterm)).bddAbove
  refine ⟨M, fun s₁ allocs hfeas ↦ ?_⟩
  let a' := restrictPlanToLanes sc.lanes allocs
  have hmem := mem_jointSupportBox_of_feasible
    ((isFeasibleMultistagePlan_restrictPlanToLanes_iff sc s₁ x allocs).mpr hfeas)
    (isPlanSupportedOnLanes_restrictPlanToLanes sc.lanes allocs)
  have hval := hM ⟨(stateEquivProd s₁, a'), hmem, rfl⟩
  simpa [a'] using hval

/-- The set of scenario optimal values `{V_1^*(s_1, x) | s_1 ∈ S feasible}` is always bounded
above under convex holding and terminal costs (because feasible initial states lie in the compact
state box `stateBoundsSet`). -/
theorem bddAbove_image_maxInitStateValue (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (x : K → Fin τ → ℝ)
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost) :
    BddAbove ((fun s₁ ↦ multistageOptimalValue sc s₁ x) ''
      {s₁ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs}) := by
  obtain ⟨M, hM⟩ := bddAbove_joint_box_neg_cost sc x hhI hhJ hterm
  refine ⟨M, ?_⟩
  rintro _ ⟨s₁, ⟨_, hfeas⟩, rfl⟩
  exact multistageOptimalValue_le_of_forall_le hfeas fun allocs hallocs ↦ hM s₁ allocs hallocs

/-- Attainment of `maxInitStateValue sc S x` when `stateEquivProd '' S` is closed (in particular
for `S = stateBoundsSet sc.entryCap sc.exitLower sc.exitUpper` or `S = Set.univ`) and at least
one `(s₁, allocs)` with `s₁ ∈ S` is feasible. -/
theorem maxInitStateValue_attained {sc : DrayageScenario I J K τ}
    {S : Set (State I J)} {x : K → Fin τ → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    (hS_closed : IsClosed (stateEquivProd '' S))
    (hfeas : ∃ s₁ ∈ S, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ∃ s₁ ∈ S, (∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) ∧
      multistageOptimalValue sc s₁ x = maxInitStateValue sc S x := by
  let jointSet : Set (((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ)) :=
    {p | p.1 ∈ stateEquivProd '' S ∧
      IsFeasibleMultistagePlan sc (stateEquivProd.symm p.1) x p.2 ∧
      IsPlanSupportedOnLanes sc.lanes p.2}
  have hclosed : IsClosed jointSet := by
    have heq : jointSet = (Prod.fst ⁻¹' (stateEquivProd '' S)) ∩
        {p : ((I → ℝ) × (J → ℝ)) × (Fin τ → K → I × J → ℝ) |
          IsFeasibleMultistagePlan sc (stateEquivProd.symm p.1) x p.2 ∧
            IsPlanSupportedOnLanes sc.lanes p.2} := by
      ext p
      simp [jointSet]
    rw [heq]
    exact (hS_closed.preimage continuous_fst).inter
      (isClosed_joint_feasibleMultistageSupportSet sc x)
  have hcomp : IsCompact jointSet :=
    (isCompact_jointSupportBox sc x).of_isClosed_subset hclosed
      fun ⟨pS, allocs⟩ ⟨_, hpf, hsupp⟩ ↦ by
        simpa only [LinearEquiv.apply_symm_apply] using
          mem_jointSupportBox_of_feasible hpf hsupp
  obtain ⟨s₀, hs₀, a₀, ha₀⟩ := hfeas
  have hne : jointSet.Nonempty :=
    ⟨(stateEquivProd s₀, restrictPlanToLanes sc.lanes a₀),
      ⟨s₀, hs₀, rfl⟩,
      by simpa using (isFeasibleMultistagePlan_restrictPlanToLanes_iff sc s₀ x a₀).mpr ha₀,
      isPlanSupportedOnLanes_restrictPlanToLanes sc.lanes a₀⟩
  obtain ⟨⟨pStar, aStar⟩, ⟨⟨sStar, hsStar, hpStar⟩, hfStar, _⟩, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_neg_joint_cost sc hhI hhJ hterm).continuousOn
  subst hpStar
  have hfStar' : IsFeasibleMultistagePlan sc sStar x aStar := by simpa using hfStar
  refine ⟨sStar, hsStar, ⟨aStar, hfStar'⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_csSup (bddAbove_image_maxInitStateValue sc S x hhI hhJ hterm)
      ⟨sStar, ⟨hsStar, ⟨aStar, hfStar'⟩⟩, rfl⟩
  · refine csSup_le ⟨multistageOptimalValue sc s₀ x, s₀, ⟨hs₀, ⟨a₀, ha₀⟩⟩, rfl⟩ ?_
    rintro _ ⟨s₁, ⟨hs₁, hfs₁⟩, rfl⟩
    refine multistageOptimalValue_le_of_forall_le hfs₁ fun allocs hallocs ↦ ?_
    have hmem : (stateEquivProd s₁, restrictPlanToLanes sc.lanes allocs) ∈ jointSet :=
      ⟨⟨s₁, hs₁, rfl⟩,
        by simpa only [LinearEquiv.symm_apply_apply] using
          (isFeasibleMultistagePlan_restrictPlanToLanes_iff sc s₁ x allocs).mpr hallocs,
        isPlanSupportedOnLanes_restrictPlanToLanes sc.lanes allocs⟩
    have hle1 : -multistageOperationalCost sc s₁ allocs ≤
        -multistageOperationalCost sc sStar aStar := by
      simpa using hmax hmem
    exact hle1.trans
      (neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm hfStar')

/-- Concavity of the initial-state-maximized optimal value `x ↦ V_1^*(x)` for any convex initial
state set `S` and convex capacity set `X` where each `x ∈ X` admits at least one feasible initial
state `s₁ ∈ S` and multistage plan. -/
theorem concaveOn_maxInitStateValue {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {S : Set (State I J)} (hS : Convex ℝ S)
    {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X)
    (hfeas : ∀ x ∈ X, ∃ s₁ ∈ S, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ X (maxInitStateValue sc S) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
  let x := u • x₁ + v • x₂
  have hbdd := bddAbove_image_maxInitStateValue sc S x hhI hhJ hterm
  have hpair : ∀ s₁ ∈ S, (∃ a₁, IsFeasibleMultistagePlan sc s₁ x₁ a₁) →
      ∀ s₂ ∈ S, (∃ a₂, IsFeasibleMultistagePlan sc s₂ x₂ a₂) →
        u * multistageOptimalValue sc s₁ x₁ + v * multistageOptimalValue sc s₂ x₂ ≤
          maxInitStateValue sc S x := by
    intro s₁ hs₁ hf₁ s₂ hs₂ hf₂
    obtain ⟨a₁, ha₁⟩ := hf₁
    obtain ⟨a₂, ha₂⟩ := hf₂
    have hcomb_feas : ∃ a, IsFeasibleMultistagePlan sc (u • s₁ + v • s₂) x a :=
      ⟨u • a₁ + v • a₂, ha₁.convex_comb hu hv huv ha₂⟩
    have hcomb_S : u • s₁ + v • s₂ ∈ S := hS hs₁ hs₂ hu hv huv
    calc
      u * multistageOptimalValue sc s₁ x₁ + v * multistageOptimalValue sc s₂ x₂
        ≤ multistageOptimalValue sc (u • s₁ + v • s₂) x :=
          multistageOptimalValue_convex_comb hhI hhJ hterm hu hv huv ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      _ ≤ maxInitStateValue sc S x :=
          le_csSup hbdd ⟨u • s₁ + v • s₂, ⟨hcomb_S, hcomb_feas⟩, rfl⟩
  obtain ⟨s₁₀, hs₁₀, hf₁₀⟩ := hfeas x₁ hx₁
  obtain ⟨s₂₀, hs₂₀, hf₂₀⟩ := hfeas x₂ hx₂
  have hne₁ : ((fun s₁ ↦ multistageOptimalValue sc s₁ x₁) ''
      {s₁ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₁ x₁ allocs}).Nonempty :=
    ⟨multistageOptimalValue sc s₁₀ x₁, s₁₀, ⟨hs₁₀, hf₁₀⟩, rfl⟩
  have hne₂ : ((fun s₂ ↦ multistageOptimalValue sc s₂ x₂) ''
      {s₂ ∈ S | ∃ allocs, IsFeasibleMultistagePlan sc s₂ x₂ allocs}).Nonempty :=
    ⟨multistageOptimalValue sc s₂₀ x₂, s₂₀, ⟨hs₂₀, hf₂₀⟩, rfl⟩
  simp only [smul_eq_mul]
  have hstep1 : ∀ s₂ ∈ S, (∃ a₂, IsFeasibleMultistagePlan sc s₂ x₂ a₂) →
      u * maxInitStateValue sc S x₁ + v * multistageOptimalValue sc s₂ x₂ ≤
        maxInitStateValue sc S x := by
    intro s₂ hs₂ hf₂
    rcases hu.eq_or_lt with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using hpair s₁₀ hs₁₀ hf₁₀ s₂ hs₂ hf₂
    · have hle : maxInitStateValue sc S x₁ ≤
          (maxInitStateValue sc S x - v * multistageOptimalValue sc s₂ x₂) / u := by
        refine csSup_le hne₁ ?_
        rintro _ ⟨s₁, ⟨hs₁, hf₁⟩, rfl⟩
        rw [le_div_iff₀ hu_pos]
        linarith [hpair s₁ hs₁ hf₁ s₂ hs₂ hf₂]
      have hmul := (le_div_iff₀ hu_pos).mp hle
      linarith
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    subst hu1
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, le_rfl]
  · have hle : maxInitStateValue sc S x₂ ≤
        (maxInitStateValue sc S x - u * maxInitStateValue sc S x₁) / v := by
      refine csSup_le hne₂ ?_
      rintro _ ⟨s₂, ⟨hs₂, hf₂⟩, rfl⟩
      rw [le_div_iff₀ hv_pos]
      linarith [hstep1 s₂ hs₂ hf₂]
    have hmul := (le_div_iff₀ hv_pos).mp hle
    linarith

/-- Initial-state-maximized strategic capacity objective `V_1^*(x) - v(x)`. -/
noncomputable def maxInitStateObjective (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (v : (K → Fin τ → ℝ) → ℝ) (x : K → Fin τ → ℝ) : ℝ :=
  maxInitStateValue sc S x - v x

theorem maxInitStateObjective_def (sc : DrayageScenario I J K τ)
    (S : Set (State I J)) (v : (K → Fin τ → ℝ) → ℝ) (x : K → Fin τ → ℝ) :
    maxInitStateObjective sc S v x = maxInitStateValue sc S x - v x :=
  rfl

/-- Concavity of the initial-state-maximized strategic capacity objective `x ↦ V_1^*(x) - v(x)` for
any convex initial state set `S` and convex reservation cost `v`. -/
theorem concaveOn_maxInitStateObjective {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {S : Set (State I J)} (hS : Convex ℝ S)
    {v : (K → Fin τ → ℝ) → ℝ} {X : Set (K → Fin τ → ℝ)} (hv : ConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ s₁ ∈ S, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ X (maxInitStateObjective sc S v) :=
  concaveOn_sub_of_concaveOn_convexOn
    (concaveOn_maxInitStateValue hhI hhJ hterm hS hv.1 hfeas) hv

end StrategicConcavity

section QuadraticConcavity

private lemma concaveOn_comp_quadraticCapacityMap {K : Type*} {τ : ℕ}
    {F : (K → Fin τ → ℝ) → ℝ} {X : Set (K → Fin τ → ℝ)} (hF : ConcaveOn ℝ X F) :
    ConcaveOn ℝ ((quadraticCapacityMap K τ) ⁻¹' X)
      (fun β ↦ F (quadraticCapacityMap K τ β)) := by
  refine ⟨convex_preimage_quadraticCapacityMap hF.1, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [map_add, map_smul, map_smul]
  exact hF.2 hβ₁ hβ₂ ha hb hab

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}

/-- Concavity preservation under the Section 5.3 quadratic capacity parameterization: composing
`strategicCapacityObjective` with `quadraticCapacityMap K τ` yields a concave function of the
`3 * |K|` quadratic parameters `β : K → Fin 3 → ℝ`. -/
theorem concaveOn_quadraticCapacityObjective {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ ((quadraticCapacityMap K τ) ⁻¹' X)
      (fun β ↦ strategicCapacityObjective sc v s₁ (quadraticCapacityMap K τ β)) :=
  concaveOn_comp_quadraticCapacityMap
    (concaveOn_strategicCapacityObjective hhI hhJ hterm s₁ hv hfeas)

/-- Concavity preservation under `quadraticCapacityMap K τ` for the finite-scenario expected
strategic capacity objective. -/
theorem concaveOn_expectedQuadraticCapacityObjective {Ω : Type*} [Fintype Ω]
    {sc : Ω → DrayageScenario I J K τ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hhI : ∀ ω i, ConvexOn ℝ Set.univ ((sc ω).entryHolding i))
    (hhJ : ∀ ω j, ConvexOn ℝ Set.univ ((sc ω).exitHolding j))
    (hterm : ∀ ω, ConvexOn ℝ Set.univ (sc ω).termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ ω, ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan (sc ω) s₁ x allocs) :
    ConcaveOn ℝ ((quadraticCapacityMap K τ) ⁻¹' X)
      (fun β ↦ expectedStrategicCapacityObjective sc p v s₁ (quadraticCapacityMap K τ β)) :=
  concaveOn_comp_quadraticCapacityMap
    (concaveOn_expectedStrategicCapacityObjective hp hhI hhJ hterm s₁ hv hfeas)

/-- Concavity preservation under `quadraticCapacityMap K τ` for the initial-state-maximized
strategic capacity objective `V_1^*(x) - v(x)`. -/
theorem concaveOn_maxInitStateQuadraticObjective {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {S : Set (State I J)} (hS : Convex ℝ S)
    {v : (K → Fin τ → ℝ) → ℝ} {X : Set (K → Fin τ → ℝ)} (hv : ConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ s₁ ∈ S, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    ConcaveOn ℝ ((quadraticCapacityMap K τ) ⁻¹' X)
      (fun β ↦ maxInitStateObjective sc S v (quadraticCapacityMap K τ β)) :=
  concaveOn_comp_quadraticCapacityMap
    (concaveOn_maxInitStateObjective hhI hhJ hterm hS hv hfeas)

end QuadraticConcavity

/-! ### Existence, convex argmax set, and strict-concavity uniqueness repair -/

section ExistenceAndUniqueness

/-- Set of global maximizers `{x ∈ X | ∀ y ∈ X, F y ≤ F x}` of an objective `F` over a feasible
set `X`. -/
def optimalCapacitySet {α : Type*} (X : Set α) (F : α → ℝ) : Set α :=
  {x ∈ X | ∀ y ∈ X, F y ≤ F x}

theorem optimalCapacitySet_def {α : Type*} (X : Set α) (F : α → ℝ) :
    optimalCapacitySet X F = {x ∈ X | ∀ y ∈ X, F y ≤ F x} :=
  rfl

@[simp, grind =]
theorem mem_optimalCapacitySet_iff {α : Type*} {X : Set α} {F : α → ℝ} {x : α} :
    x ∈ optimalCapacitySet X F ↔ x ∈ X ∧ ∀ y ∈ X, F y ≤ F x :=
  Iff.rfl

/-- The set of global maximizers of any concave function `F` over a convex set `X` is convex. -/
theorem convex_optimalCapacitySet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {F : E → ℝ} (hF : ConcaveOn ℝ X F) :
    Convex ℝ (optimalCapacitySet X F) := by
  rintro x₁ ⟨hx₁X, hx₁max⟩ x₂ ⟨hx₂X, hx₂max⟩ u v hu hv huv
  refine ⟨hF.1 hx₁X hx₂X hu hv huv, fun y hy ↦ ?_⟩
  have hconc := hF.2 hx₁X hx₂X hu hv huv
  simp only [smul_eq_mul] at hconc
  have h1 := mul_le_mul_of_nonneg_left (hx₁max y hy) hu
  have h2 := mul_le_mul_of_nonneg_left (hx₂max y hy) hv
  have hFy : F y = u * F y + v * F y := by linear_combination -(F y) * huv
  linarith

/-- Convexity of the argmax set of `strategicCapacityObjective` on `X`. -/
theorem convex_argmax_strategicCapacityObjective {I J K : Type*} [Fintype I] [Fintype J]
    [Fintype K] {τ : ℕ} {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    Convex ℝ (optimalCapacitySet X (strategicCapacityObjective sc v s₁)) :=
  convex_optimalCapacitySet (concaveOn_strategicCapacityObjective hhI hhJ hterm s₁ hv hfeas)

/-- Convexity of the argmax set of `expectedStrategicCapacityObjective` on `X`. -/
theorem convex_argmax_expectedStrategicCapacityObjective {I J K Ω : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype Ω] {τ : ℕ}
    {sc : Ω → DrayageScenario I J K τ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hhI : ∀ ω i, ConvexOn ℝ Set.univ ((sc ω).entryHolding i))
    (hhJ : ∀ ω j, ConvexOn ℝ Set.univ ((sc ω).exitHolding j))
    (hterm : ∀ ω, ConvexOn ℝ Set.univ (sc ω).termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : ConvexOn ℝ X v)
    (hfeas : ∀ ω, ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan (sc ω) s₁ x allocs) :
    Convex ℝ (optimalCapacitySet X (expectedStrategicCapacityObjective sc p v s₁)) :=
  convex_optimalCapacitySet
    (concaveOn_expectedStrategicCapacityObjective hp hhI hhJ hterm s₁ hv hfeas)

/-- Existence of a global maximizer of a continuous objective `F` on a nonempty compact feasible
set `X`. -/
theorem exists_max_of_continuousOn_compact {α : Type*} [TopologicalSpace α]
    {X : Set α} {F : α → ℝ} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hF_cont : ContinuousOn F X) :
    (optimalCapacitySet X F).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hX_comp.exists_isMaxOn hX_ne hF_cont
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Existence of a global maximizer of an upper semicontinuous objective `F` on a nonempty compact
feasible set `X`. -/
theorem exists_max_of_upperSemicontinuousOn_compact {α : Type*} [TopologicalSpace α]
    {X : Set α} {F : α → ℝ} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hF_usc : UpperSemicontinuousOn F X) :
    (optimalCapacitySet X F).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hF_usc.exists_isMaxOn hX_ne hX_comp
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Existence of an optimal capacity schedule on a nonempty compact set `X` whenever the concave
capacity objective extends to a concave function on an open neighborhood `U ⊇ X` in the finite-
dimensional capacity space `K → Fin τ → ℝ`. -/
theorem exists_optimalCapacity_of_concaveOn_open {K : Type*} [Finite K] {τ : ℕ}
    {X U : Set (K → Fin τ → ℝ)} {F : (K → Fin τ → ℝ) → ℝ}
    (hXU : X ⊆ U) (hU_open : IsOpen U) (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hF : ConcaveOn ℝ U F) :
    (optimalCapacitySet X F).Nonempty := by
  have hFK : Fintype K := Fintype.ofFinite K
  exact exists_max_of_continuousOn_compact hX_comp hX_ne ((hF.continuousOn hU_open).mono hXU)

/-- Uniqueness of the global maximizer under strict concavity: if `F` is `StrictConcaveOn ℝ X`,
then any two elements of `optimalCapacitySet X F` coincide. -/
theorem unique_argmax_of_strictConcaveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {F : E → ℝ} (hF : StrictConcaveOn ℝ X F)
    {x₁ x₂ : E} (h₁ : x₁ ∈ optimalCapacitySet X F) (h₂ : x₂ ∈ optimalCapacitySet X F) :
    x₁ = x₂ := by
  by_contra hne
  have hm_mem : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ∈ X :=
    hF.1 h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hF.2 h₁.1 h₂.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle₁ : F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤ F x₁ := h₁.2 _ hm_mem
  have hle₂ : F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤ F x₂ := h₂.2 _ hm_mem
  linarith

/-- Strict concavity of `strategicCapacityObjective sc v s₁` whenever the capacity reservation cost
`v` is strictly convex on `X` (e.g., strictly convex reservation premiums or quadratic
regularization). -/
theorem strictConcaveOn_strategicCapacityObjective_of_strictConvexOn
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}
    {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : StrictConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs) :
    StrictConcaveOn ℝ X (strategicCapacityObjective sc v s₁) := by
  have hV := concaveOn_multistageOptimalValue_cap hhI hhJ hterm s₁ hv.1 hfeas
  refine ⟨hv.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := hV.2 hx hy ha.le hb.le hab
  have h2 := hv.2 hx hy hxy ha hb hab
  simp only [strategicCapacityObjective_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Repaired Section 4.2 uniqueness theorem: when the reservation cost `v` is strictly convex on
`X`, any two optimal capacity schedules maximizing `V_1^*(s_1, x) - v(x)` over `X` are equal. -/
theorem unique_optimalCapacity_of_strictConvexOn
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}
    {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hv : StrictConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs)
    {x₁ x₂ : K → Fin τ → ℝ}
    (h₁ : x₁ ∈ optimalCapacitySet X (strategicCapacityObjective sc v s₁))
    (h₂ : x₂ ∈ optimalCapacitySet X (strategicCapacityObjective sc v s₁)) :
    x₁ = x₂ :=
  unique_argmax_of_strictConcaveOn
    (strictConcaveOn_strategicCapacityObjective_of_strictConvexOn hhI hhJ hterm s₁ hv hfeas)
    h₁ h₂

/-- Combined existence and uniqueness repair for `\label{eq:strategic}`: on a nonempty compact
convex set `X` with strictly convex `v` and continuous objective `V_1^*(s_1, ·) - v(·)`, there
exists a unique optimal capacity schedule `x* ∈ X`. -/
theorem existsUnique_optimalCapacity_of_strictConvexOn
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {τ : ℕ}
    {sc : DrayageScenario I J K τ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (sc.entryHolding i))
    (hhJ : ∀ j, ConvexOn ℝ Set.univ (sc.exitHolding j))
    (hterm : ConvexOn ℝ Set.univ sc.termCost)
    {v : (K → Fin τ → ℝ) → ℝ} (s₁ : State I J) {X : Set (K → Fin τ → ℝ)}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hv : StrictConvexOn ℝ X v)
    (hfeas : ∀ x ∈ X, ∃ allocs, IsFeasibleMultistagePlan sc s₁ x allocs)
    (hcont : ContinuousOn (strategicCapacityObjective sc v s₁) X) :
    ∃! x, x ∈ optimalCapacitySet X (strategicCapacityObjective sc v s₁) := by
  obtain ⟨xStar, hxStar⟩ := exists_max_of_continuousOn_compact hX_comp hX_ne hcont
  exact ⟨xStar, hxStar, fun y hy ↦
    unique_optimalCapacity_of_strictConvexOn hhI hhJ hterm s₁ hv hfeas hy hxStar⟩

end ExistenceAndUniqueness

/-! ### Section 4.2 uniqueness erratum counterexamples and multi-period witness -/

section NonUniquenessCounterexamples

/-- Feasible capacity box `X = {x | ∀ k t, 0 ≤ x k t ≤ 10}` matching the illustrative 2-carrier
setting of Section 5.2 (1 strategic carrier `0`, 1 spot carrier `1`, 1 period). -/
def erratumBox : Set (Fin 2 → Fin 1 → ℝ) :=
  {x | ∀ k t, 0 ≤ x k t ∧ x k t ≤ 10}

theorem erratumBox_def :
    erratumBox = {x : Fin 2 → Fin 1 → ℝ | ∀ k t, 0 ≤ x k t ∧ x k t ≤ 10} :=
  rfl

/-- `erratumBox` is convex in `Fin 2 → Fin 1 → ℝ`. -/
theorem convex_erratumBox : Convex ℝ erratumBox := by
  intro x hx y hy a b ha hb hab k t
  have h10 : (10 : ℝ) = a * 10 + b * 10 := by linear_combination -10 * hab
  have hxa := mul_le_mul_of_nonneg_left (hx k t).2 ha
  have hyb := mul_le_mul_of_nonneg_left (hy k t).2 hb
  exact ⟨add_nonneg (mul_nonneg ha (hx k t).1) (mul_nonneg hb (hy k t).1), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith⟩

/-- `erratumBox` is compact in `Fin 2 → Fin 1 → ℝ`. -/
theorem isCompact_erratumBox : IsCompact erratumBox := by
  have heq : erratumBox = Set.univ.pi fun _k : Fin 2 ↦ Set.univ.pi fun _t : Fin 1 ↦
      Set.Icc (0 : ℝ) 10 := by
    ext x
    simp only [erratumBox_def, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Complete lane coverage on the single-lane 2-carrier network (`I = J = Fin 1`, `K = Fin 2`). -/
def erratumLanes : Fin 2 → Finset (Fin 1 × Fin 1) :=
  fun _ ↦ {(0, 0)}

/-- 1-period, 1-lane, 2-carrier drayage scenario (carrier `0` strategic with execution rate `3`,
carrier `1` spot with execution rate `20`, standard Boujemaa holding/terminal costs `CW = 15`,
`CD = 12`, `CB = 24`, inflow `4`, outflow `4`) witnessing non-uniqueness via unused spot buffer. -/
def erratumUnusedSpotScenario : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 1 where
  flows _ := ⟨fun _ ↦ 4, fun _ ↦ 4⟩
  lanes := erratumLanes
  execCost _ k _ := if k = 0 then 3 else 20
  entryHolding _ := linearEntryHolding 15
  exitHolding _ := piecewiseExitHolding 12 24
  termCost := standardHoldingCost (fun _ ↦ 15) (fun _ ↦ 12) (fun _ ↦ 24)
  entryCap _ := 10
  exitLower _ := 10
  exitUpper _ := 10
  maxVol := 10

/-- Linear capacity reservation rates for `erratumUnusedSpotScenario`: strategic carrier `0` has
unit premium `5`, and spot carrier `1` has zero premium (`v_spot = 0`, Section 3.1.2 line 283). -/
def erratumUnusedSpotResRate : Fin 2 → Fin 1 → ℝ :=
  fun k _ ↦ if k = 0 then 5 else 0

/-- Portfolio contract representation of `erratumUnusedSpotScenario`, witnessing complete lane
coverage and the paper's zero-premium spot-carrier assumption. -/
def erratumUnusedSpotContract : PortfolioContract (Fin 1) (Fin 1) (Fin 2) 1 where
  lanes := erratumLanes
  isSpot k := k = 1
  premium k t cap := erratumUnusedSpotResRate k t * cap
  execCost k t p := erratumUnusedSpotScenario.execCost t k p

/-- Verification that `erratumUnusedSpotContract` and `erratumUnusedSpotResRate` satisfy all
standing assumptions of the paper: complete lane coverage, carrier `1` is a spot source with zero
reservation premium, all unit reservation rates are nonnegative, and `linearReservationCost` is
convex on `erratumBox`. -/
theorem erratumUnusedSpotContract_standingAssumptions :
    IsCompleteCover erratumUnusedSpotContract ∧
      erratumUnusedSpotContract.isSpot 1 ∧
      (∀ k, erratumUnusedSpotContract.isSpot k → ∀ t, erratumUnusedSpotResRate k t = 0) ∧
      (∀ k t, 0 ≤ erratumUnusedSpotResRate k t) ∧
      ConvexOn ℝ erratumBox (linearReservationCost erratumUnusedSpotResRate) := by
  refine ⟨?_, rfl, ?_, ?_, convexOn_linearReservationCost _ convex_erratumBox⟩
  · rw [isCompleteCover_iff]
    rintro ⟨i, j⟩
    refine ⟨0, ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact Finset.mem_singleton_self (0, 0)
  · intro k hk t
    subst hk
    simp [erratumUnusedSpotResRate]
  · intro k t
    fin_cases k <;> simp [erratumUnusedSpotResRate]

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin3_eq (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma erratum_resCost (r : ℝ) (x : Fin 2 → Fin 1 → ℝ) :
    linearReservationCost (fun k (_ : Fin 1) ↦ if k = 0 then r else 0) x = r * x 0 0 := by
  rw [linearReservationCost_def, Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_two]
  simp

private lemma erratum_singleLane_plan_bounds (sc : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 1)
    (hlanes : sc.lanes = erratumLanes) (s₁ : State (Fin 1) (Fin 1)) (x : Fin 2 → Fin 1 → ℝ)
    (allocs : Fin 1 → Fin 2 → Fin 1 × Fin 1 → ℝ)
    (hfeas : IsFeasibleMultistagePlan sc s₁ x allocs) :
    0 ≤ allocs 0 0 (0, 0) ∧ 0 ≤ allocs 0 1 (0, 0) ∧
      allocs 0 0 (0, 0) ≤ x 0 0 ∧ allocs 0 1 (0, 0) ≤ x 1 0 ∧
      allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ s₁.entry 0 + (sc.flows 0).inflow 0 ∧
      allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ sc.exitUpper 0 - s₁.exit 0 := by
  have hf := (hfeas.1 0).1
  rw [isFeasibleAllocation_iff_ite] at hf
  have hmem0 : (0, 0) ∈ sc.lanes 0 := by rw [hlanes]; exact Finset.mem_singleton_self _
  have hmem1 : (0, 0) ∈ sc.lanes 1 := by rw [hlanes]; exact Finset.mem_singleton_self _
  have hcap0 : allocs 0 0 (0, 0) ≤ x 0 0 := by
    have h := hf.2.1 0
    rw [hlanes] at h
    simpa [erratumLanes] using h
  have hcap1 : allocs 0 1 (0, 0) ≤ x 1 0 := by
    have h := hf.2.1 1
    rw [hlanes] at h
    simpa [erratumLanes] using h
  have hst : multistageStates s₁ sc.flows sc.lanes allocs (0 : Fin 1).castSucc = s₁ :=
    multistageStates_zero s₁ sc.flows sc.lanes allocs
  have hfrom : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ s₁.entry 0 + (sc.flows 0).inflow 0 := by
    have h := hf.2.2.1 0
    rw [hst, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique, hlanes] at h
    simpa [erratumLanes] using h
  have hto : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ sc.exitUpper 0 - s₁.exit 0 := by
    have h := hf.2.2.2.1 0
    rw [hst, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique, hlanes] at h
    simpa [erratumLanes] using h
  exact ⟨hf.2.2.2.2 0 (0, 0) hmem0, hf.2.2.2.2 1 (0, 0) hmem1, hcap0, hcap1, hfrom, hto⟩

private lemma erratum_singleLane_state_last (sc : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 1)
    (hlanes : sc.lanes = erratumLanes) (s₁ : State (Fin 1) (Fin 1))
    (allocs : Fin 1 → Fin 2 → Fin 1 × Fin 1 → ℝ) :
    (multistageStates s₁ sc.flows sc.lanes allocs (Fin.last 1)).entry 0 =
        s₁.entry 0 - (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) + (sc.flows 0).inflow 0 ∧
      (multistageStates s₁ sc.flows sc.lanes allocs (Fin.last 1)).exit 0 =
        s₁.exit 0 + (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) - (sc.flows 0).outflow 0 := by
  have hlast : Fin.last 1 = (0 : Fin 1).succ := rfl
  rw [hlast, multistageStates_succ, Fin.castSucc_zero, multistageStates_zero]
  constructor <;>
    simp only [nextState_entry, nextState_exit, Fintype.sum_unique, Fin.default_eq_zero,
      aggregateLaneFlow_apply, Fin.sum_univ_two, restrictToLanes_apply, hlanes, erratumLanes,
      Finset.mem_singleton, ↓reduceIte]

private lemma erratum_singleLane_feasible_mk (sc : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 1)
    (hlanes : sc.lanes = erratumLanes) (s₁ : State (Fin 1) (Fin 1)) (x : Fin 2 → Fin 1 → ℝ)
    (a₀ a₁ : ℝ) (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (hx0 : a₀ ≤ x 0 0) (hx1 : a₁ ≤ x 1 0)
    (hfrom : a₀ + a₁ ≤ s₁.entry 0 + (sc.flows 0).inflow 0)
    (hto : a₀ + a₁ ≤ sc.exitUpper 0 - s₁.exit 0)
    (hmax : a₀ + a₁ ≤ sc.maxVol)
    (hs1 : IsStateInBounds sc.entryCap sc.exitLower sc.exitUpper s₁)
    (he2 : s₁.entry 0 - (a₀ + a₁) + (sc.flows 0).inflow 0 ≤ sc.entryCap 0)
    (hx2lo : -sc.exitLower 0 ≤ s₁.exit 0 + (a₀ + a₁) - (sc.flows 0).outflow 0)
    (hx2hi : s₁.exit 0 + (a₀ + a₁) - (sc.flows 0).outflow 0 ≤ sc.exitUpper 0) :
    IsFeasibleMultistagePlan sc s₁ x (fun _ k _ ↦ if k = 0 then a₀ else a₁) := by
  let plan : Fin 1 → Fin 2 → Fin 1 × Fin 1 → ℝ := fun _ k _ ↦ if k = 0 then a₀ else a₁
  have hlast_eq := erratum_singleLane_state_last sc hlanes s₁ plan
  rw [show plan 0 0 (0, 0) = a₀ from rfl, show plan 0 1 (0, 0) = a₁ from rfl] at hlast_eq
  rw [isFeasibleMultistagePlan_iff]
  refine ⟨fun t ↦ ?_, fun r ↦ ?_⟩
  · rw [Subsingleton.elim t 0]
    have hst : multistageStates s₁ sc.flows sc.lanes plan (0 : Fin 1).castSucc = s₁ :=
      multistageStates_zero s₁ sc.flows sc.lanes plan
    have htot : ∑ k : Fin 2, ∑ p ∈ sc.lanes k, plan 0 k p = a₀ + a₁ := by
      rw [Fin.sum_univ_two, hlanes]; simp [erratumLanes, plan]
    constructor
    · rw [isFeasibleAllocation_iff_ite, hst]
      refine ⟨rfl, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k p _ ↦ ?_⟩
      · rcases fin2_eq k with rfl | rfl <;> rw [hlanes]
        · simpa [erratumLanes, plan] using hx0
        · simpa [erratumLanes, plan] using hx1
      · rw [Subsingleton.elim i 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique,
          hlanes]
        simpa [erratumLanes, plan] using hfrom
      · rw [Subsingleton.elim j 0, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique,
          hlanes]
        simpa [erratumLanes, plan] using hto
      · rcases fin2_eq k with rfl | rfl <;> simp [h0, h1]
    · rw [htot]; exact hmax
  · rcases fin2_eq r with rfl | rfl
    · simpa [multistageStates_zero] using hs1
    · rw [isStateInBounds_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [Subsingleton.elim i 0]
        change 0 ≤ (multistageStates s₁ sc.flows sc.lanes plan (Fin.last 1)).entry 0 ∧
          (multistageStates s₁ sc.flows sc.lanes plan (Fin.last 1)).entry 0 ≤ sc.entryCap 0
        rw [hlast_eq.1]; exact ⟨by linarith, he2⟩
      · rw [Subsingleton.elim j 0]
        change -sc.exitLower 0 ≤ (multistageStates s₁ sc.flows sc.lanes plan (Fin.last 1)).exit 0 ∧
          (multistageStates s₁ sc.flows sc.lanes plan (Fin.last 1)).exit 0 ≤ sc.exitUpper 0
        rw [hlast_eq.2]; exact ⟨hx2lo, hx2hi⟩

private lemma erratumUnusedSpot_feasible_mk (x : Fin 2 → Fin 1 → ℝ) (a₀ a₁ : ℝ)
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (hx0 : a₀ ≤ x 0 0) (hx1 : a₁ ≤ x 1 0) (h4 : a₀ + a₁ ≤ 4) :
    IsFeasibleMultistagePlan erratumUnusedSpotScenario 0 x
      (fun _ k _ ↦ if k = 0 then a₀ else a₁) := by
  refine erratum_singleLane_feasible_mk erratumUnusedSpotScenario rfl 0 x a₀ a₁ h0 h1 hx0 hx1
    (by change a₀ + a₁ ≤ 0 + 4; linarith) (by change a₀ + a₁ ≤ 10 - 0; linarith)
    (by change a₀ + a₁ ≤ 10; linarith) ?_ (by change 0 - (a₀ + a₁) + 4 ≤ 10; linarith)
    (by change -(10 : ℝ) ≤ 0 + (a₀ + a₁) - 4; linarith)
    (by change 0 + (a₀ + a₁) - 4 ≤ 10; linarith)
  rw [isStateInBounds_iff]
  exact ⟨fun _ ↦ ⟨le_rfl, by change (0 : ℝ) ≤ 10; norm_num⟩,
    fun _ ↦ ⟨by change -(10 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 10; norm_num⟩⟩

private lemma erratumUnusedSpot_cost_eval (allocs : Fin 1 → Fin 2 → Fin 1 × Fin 1 → ℝ)
    (hsum : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 4) :
    multistageOperationalCost erratumUnusedSpotScenario 0 allocs =
      156 - 36 * allocs 0 0 (0, 0) - 19 * allocs 0 1 (0, 0) := by
  have hlast := erratum_singleLane_state_last erratumUnusedSpotScenario rfl 0 allocs
  simp only [zero_entry, zero_exit, zero_sub, zero_add] at hlast
  have hexit_nonpos :
      (multistageStates 0 erratumUnusedSpotScenario.flows erratumUnusedSpotScenario.lanes
        allocs (Fin.last 1)).exit 0 ≤ 0 := by
    rw [hlast.2]; change allocs 0 0 (0, 0) + allocs 0 1 (0, 0) - 4 ≤ 0; linarith
  rw [multistageOperationalCost_def, Fintype.sum_unique, Fin.default_eq_zero, Fin.castSucc_zero,
    multistageStates_zero]
  have hh0 : totalHoldingCost erratumUnusedSpotScenario.entryHolding
      erratumUnusedSpotScenario.exitHolding 0 = 0 := by
    simp [totalHoldingCost_def, erratumUnusedSpotScenario, linearEntryHolding_def,
      piecewiseExitHolding_def]
  have hexec : executionCost erratumUnusedSpotScenario.lanes
      (erratumUnusedSpotScenario.execCost 0) (allocs 0) =
      3 * allocs 0 0 (0, 0) + 20 * allocs 0 1 (0, 0) := by
    rw [executionCost_def, Fin.sum_univ_two]; simp [erratumUnusedSpotScenario, erratumLanes]
  have hterm : erratumUnusedSpotScenario.termCost
      (multistageStates 0 erratumUnusedSpotScenario.flows erratumUnusedSpotScenario.lanes
        allocs (Fin.last 1)) =
      15 * (-(allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) + 4) +
        24 * -(allocs 0 0 (0, 0) + allocs 0 1 (0, 0) - 4) := by
    change standardHoldingCost (fun _ ↦ 15) (fun _ ↦ 12) (fun _ ↦ 24) _ = _
    rw [standardHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique, Fin.default_eq_zero,
      linearEntryHolding_def, piecewiseExitHolding_def,
      posPart_eq_zero_of_nonpos hexit_nonpos, negPart_eq_neg_of_nonpos hexit_nonpos,
      hlast.1, hlast.2]
    change 15 * (-(allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) + 4) +
      (12 * 0 + 24 * -(allocs 0 0 (0, 0) + allocs 0 1 (0, 0) - 4)) = _
    ring
  rw [hh0, hexec, hterm]; ring

private lemma erratumUnusedSpot_obj_le (x : Fin 2 → Fin 1 → ℝ) (hx : x ∈ erratumBox) :
    strategicCapacityObjective erratumUnusedSpotScenario
      (linearReservationCost erratumUnusedSpotResRate) 0 x ≤ -32 := by
  have hzero_feas := erratumUnusedSpot_feasible_mk x 0 0 le_rfl le_rfl (hx 0 0).1 (hx 1 0).1
    (by norm_num)
  have hres : linearReservationCost erratumUnusedSpotResRate x = 5 * x 0 0 := erratum_resCost 5 x
  rw [strategicCapacityObjective_def, hres]
  have hV : multistageOptimalValue erratumUnusedSpotScenario 0 x ≤ -32 + 5 * x 0 0 := by
    refine multistageOptimalValue_le_of_forall_le ⟨_, hzero_feas⟩ fun allocs hallocs ↦ ?_
    obtain ⟨_, hnn1, hcap0, -, hfrom, -⟩ :=
      erratum_singleLane_plan_bounds erratumUnusedSpotScenario rfl 0 x allocs hallocs
    have hfrom' : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 4 := by
      simpa [erratumUnusedSpotScenario] using hfrom
    rw [erratumUnusedSpot_cost_eval allocs hfrom']; linarith
  linarith

/-- Standing-assumption-compliant counterexample to the Section 4.2 uniqueness claim
(`arXiv:2505.01808v1`, line 434): on the genuine 1-period, 1-lane, 2-carrier (strategic + spot)
drayage scenario `erratumUnusedSpotScenario` with zero spot reservation premium (`v_spot = 0`) and
convex compact capacity box `erratumBox`, the two distinct capacity schedules `(4, 0)` and `(4, 5)`
(differing in unused spot buffer capacity) both belong to `erratumBox` and both globally maximize
`V_1^*(s_1, x) - v(x)` over all `x ∈ erratumBox` (attaining the optimal value `-32`). -/
theorem erratum_strategic_capacity_not_unique :
    let x₁ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 else 0
    let x₂ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 else 5
    x₁ ≠ x₂ ∧
      x₁ ∈ optimalCapacitySet erratumBox
        (strategicCapacityObjective erratumUnusedSpotScenario
          (linearReservationCost erratumUnusedSpotResRate) 0) ∧
      x₂ ∈ optimalCapacitySet erratumBox
        (strategicCapacityObjective erratumUnusedSpotScenario
          (linearReservationCost erratumUnusedSpotResRate) 0) := by
  intro x₁ x₂
  have hhI : ∀ i, ConvexOn ℝ Set.univ (erratumUnusedSpotScenario.entryHolding i) :=
    fun _ ↦ convexOn_linearEntryHolding 15
  have hhJ : ∀ j, ConvexOn ℝ Set.univ (erratumUnusedSpotScenario.exitHolding j) :=
    fun _ ↦ convexOn_piecewiseExitHolding (by norm_num) (by norm_num)
  have hterm : ConvexOn ℝ Set.univ erratumUnusedSpotScenario.termCost :=
    convexOn_standardHoldingCost _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hopt_at : ∀ c : ℝ, 0 ≤ c → c ≤ 10 →
      (fun k (_ : Fin 1) ↦ if k = 0 then (4 : ℝ) else c) ∈
        optimalCapacitySet erratumBox
          (strategicCapacityObjective erratumUnusedSpotScenario
            (linearReservationCost erratumUnusedSpotResRate) 0) := by
    intro c hc0 hc10
    let xc : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 else c
    have hxc_mem : xc ∈ erratumBox := by
      intro k t
      rcases fin2_eq k with rfl | rfl
      · simp [xc]; norm_num
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [xc, h10, ↓reduceIte]
        exact ⟨hc0, hc10⟩
    have hplan := erratumUnusedSpot_feasible_mk xc 4 0 (by norm_num) le_rfl
      (by simp [xc]) (by simp [xc, hc0]) (by norm_num)
    have hcost : multistageOperationalCost erratumUnusedSpotScenario 0
        (fun _ k _ ↦ if k = 0 then 4 else 0) = 12 := by
      rw [erratumUnusedSpot_cost_eval _ (by norm_num)]; norm_num
    have hres_xc : linearReservationCost erratumUnusedSpotResRate xc = 5 * xc 0 0 :=
      erratum_resCost 5 xc
    have hres : linearReservationCost erratumUnusedSpotResRate xc = 20 := by
      rw [hres_xc]; simp [xc]; norm_num
    have hge : -32 ≤ strategicCapacityObjective erratumUnusedSpotScenario
        (linearReservationCost erratumUnusedSpotResRate) 0 xc := by
      rw [strategicCapacityObjective_def, hres]
      have hV := neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm hplan
      rw [hcost] at hV; linarith
    exact ⟨hxc_mem, fun y hy ↦ (erratumUnusedSpot_obj_le y hy).trans hge⟩
  refine ⟨?_, hopt_at 0 le_rfl (by norm_num), hopt_at 5 (by norm_num) (by norm_num)⟩
  intro heq
  have hval := congr_fun (congr_fun heq 1) 0
  simp [x₁, x₂] at hval

/-- 1-period, 1-lane, 2-carrier drayage scenario (carrier `0` strategic with execution rate `15`,
carrier `1` spot with cheaper execution rate `7`, standard Boujemaa holding/terminal costs
`CW = 15`, `CD = 12`, `CB = 24`, inflow `4`, outflow `10`) witnessing non-uniqueness even under
strictly positive spot usage when spot capacity exceeds the exit-hub remaining capacity
`exitUpper - s₁.exit = 4`. -/
def erratumPosSpotScenario : DrayageScenario (Fin 1) (Fin 1) (Fin 2) 1 where
  flows _ := ⟨fun _ ↦ 4, fun _ ↦ 10⟩
  lanes := erratumLanes
  execCost _ k _ := if k = 0 then 15 else 7
  entryHolding _ := linearEntryHolding 15
  exitHolding _ := piecewiseExitHolding 12 24
  termCost := standardHoldingCost (fun _ ↦ 15) (fun _ ↦ 12) (fun _ ↦ 24)
  entryCap _ := 10
  exitLower _ := 10
  exitUpper _ := 10
  maxVol := 10

/-- Initial state `(6, 6)` for `erratumPosSpotScenario`, yielding exit remaining capacity
`exitUpper 0 - exit 0 = 4`. -/
def erratumPosSpotInitState : State (Fin 1) (Fin 1) :=
  ⟨fun _ ↦ 6, fun _ ↦ 6⟩

/-- Linear reservation rates for `erratumPosSpotScenario`: strategic carrier `0` has unit premium
`8`, and spot carrier `1` has zero premium (`v_spot = 0`). -/
def erratumPosSpotResRate : Fin 2 → Fin 1 → ℝ :=
  fun k _ ↦ if k = 0 then 8 else 0

private lemma erratumPosSpot_feasible_mk (x : Fin 2 → Fin 1 → ℝ) (a₀ a₁ : ℝ)
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (hx0 : a₀ ≤ x 0 0) (hx1 : a₁ ≤ x 1 0) (h4 : a₀ + a₁ ≤ 4) :
    IsFeasibleMultistagePlan erratumPosSpotScenario erratumPosSpotInitState x
      (fun _ k _ ↦ if k = 0 then a₀ else a₁) := by
  refine erratum_singleLane_feasible_mk erratumPosSpotScenario rfl erratumPosSpotInitState x a₀ a₁
    h0 h1 hx0 hx1 (by change a₀ + a₁ ≤ 6 + 4; linarith) (by change a₀ + a₁ ≤ 10 - 6; linarith)
    (by change a₀ + a₁ ≤ 10; linarith) ?_ (by change 6 - (a₀ + a₁) + 4 ≤ 10; linarith)
    (by change -(10 : ℝ) ≤ 6 + (a₀ + a₁) - 10; linarith)
    (by change 6 + (a₀ + a₁) - 10 ≤ 10; linarith)
  rw [isStateInBounds_iff]
  exact ⟨fun _ ↦ ⟨by change (0 : ℝ) ≤ 6; norm_num, by change (6 : ℝ) ≤ 10; norm_num⟩,
    fun _ ↦ ⟨by change -(10 : ℝ) ≤ 6; norm_num, by change (6 : ℝ) ≤ 10; norm_num⟩⟩

private lemma erratumPosSpot_cost_eval (allocs : Fin 1 → Fin 2 → Fin 1 × Fin 1 → ℝ)
    (hsum : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 4) :
    multistageOperationalCost erratumPosSpotScenario erratumPosSpotInitState allocs =
      408 - 24 * allocs 0 0 (0, 0) - 32 * allocs 0 1 (0, 0) := by
  have hlast := erratum_singleLane_state_last erratumPosSpotScenario rfl
    erratumPosSpotInitState allocs
  have hexit_nonpos :
      (multistageStates erratumPosSpotInitState erratumPosSpotScenario.flows
        erratumPosSpotScenario.lanes allocs (Fin.last 1)).exit 0 ≤ 0 := by
    rw [hlast.2]; change 6 + (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) - 10 ≤ 0; linarith
  rw [multistageOperationalCost_def, Fintype.sum_unique, Fin.default_eq_zero, Fin.castSucc_zero,
    multistageStates_zero]
  have hh0 : totalHoldingCost erratumPosSpotScenario.entryHolding
      erratumPosSpotScenario.exitHolding erratumPosSpotInitState = 162 := by
    rw [totalHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique, Fin.default_eq_zero]
    change linearEntryHolding 15 6 + piecewiseExitHolding 12 24 6 = 162
    rw [linearEntryHolding_def, piecewiseExitHolding_def,
      posPart_eq_self_of_nonneg (by norm_num), negPart_eq_zero_of_nonneg (by norm_num)]
    norm_num
  have hexec : executionCost erratumPosSpotScenario.lanes
      (erratumPosSpotScenario.execCost 0) (allocs 0) =
      15 * allocs 0 0 (0, 0) + 7 * allocs 0 1 (0, 0) := by
    rw [executionCost_def, Fin.sum_univ_two]; simp [erratumPosSpotScenario, erratumLanes]
  have hterm : erratumPosSpotScenario.termCost
      (multistageStates erratumPosSpotInitState erratumPosSpotScenario.flows
        erratumPosSpotScenario.lanes allocs (Fin.last 1)) =
      15 * (6 - (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) + 4) +
        24 * -(6 + (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) - 10) := by
    change standardHoldingCost (fun _ ↦ 15) (fun _ ↦ 12) (fun _ ↦ 24) _ = _
    rw [standardHoldingCost_def, Fintype.sum_unique, Fintype.sum_unique, Fin.default_eq_zero,
      linearEntryHolding_def, piecewiseExitHolding_def,
      posPart_eq_zero_of_nonpos hexit_nonpos, negPart_eq_neg_of_nonpos hexit_nonpos,
      hlast.1, hlast.2]
    change 15 * (6 - (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) + 4) +
      (12 * 0 + 24 * -(6 + (allocs 0 0 (0, 0) + allocs 0 1 (0, 0)) - 10)) = _
    ring
  rw [hh0, hexec, hterm]; ring

private lemma erratumPosSpot_obj_le (x : Fin 2 → Fin 1 → ℝ) (hx : x ∈ erratumBox) :
    strategicCapacityObjective erratumPosSpotScenario
      (linearReservationCost erratumPosSpotResRate) erratumPosSpotInitState x ≤ -280 := by
  have hzero_feas := erratumPosSpot_feasible_mk x 0 0 le_rfl le_rfl (hx 0 0).1 (hx 1 0).1
    (by norm_num)
  have hres : linearReservationCost erratumPosSpotResRate x = 8 * x 0 0 := erratum_resCost 8 x
  rw [strategicCapacityObjective_def, hres]
  have hV : multistageOptimalValue erratumPosSpotScenario erratumPosSpotInitState x ≤
      -280 + 8 * x 0 0 := by
    refine multistageOptimalValue_le_of_forall_le ⟨_, hzero_feas⟩ fun allocs hallocs ↦ ?_
    obtain ⟨hnn0, -, -, -, -, hto⟩ :=
      erratum_singleLane_plan_bounds erratumPosSpotScenario rfl erratumPosSpotInitState x
        allocs hallocs
    have hto' : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 4 := by
      change allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 10 - 6 at hto; linarith
    have hx0_nn : 0 ≤ x 0 0 := (hx 0 0).1
    rw [erratumPosSpot_cost_eval allocs hto']; linarith
  linarith

/-- Non-uniqueness of optimal capacities even under strictly positive spot usage: on
`erratumPosSpotScenario` with initial state `(6, 6)` (exit remaining capacity
`exitUpper 0 - exit 0 = 4`), both `x₁ = (0, 5)` and `x₂ = (0, 9)` (distinct, both exceeding the
exit cap `4`) globally maximize `V_1^*(s_1, x) - v(x)` over `erratumBox`, and every optimal plan
attaining `V_1^*(s_1, x)` at any global maximizer `x` uses the strictly positive spot volume
`allocs 0 1 (0, 0) = 4`. -/
theorem erratum_strategic_capacity_not_unique_pos_spot :
    let x₁ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else 5
    let x₂ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else 9
    let F := strategicCapacityObjective erratumPosSpotScenario
      (linearReservationCost erratumPosSpotResRate) erratumPosSpotInitState
    x₁ ≠ x₂ ∧
      erratumPosSpotScenario.exitUpper 0 - erratumPosSpotInitState.exit 0 < x₁ 1 0 ∧
      erratumPosSpotScenario.exitUpper 0 - erratumPosSpotInitState.exit 0 < x₂ 1 0 ∧
      x₁ ∈ optimalCapacitySet erratumBox F ∧
      x₂ ∈ optimalCapacitySet erratumBox F ∧
      ∀ x ∈ optimalCapacitySet erratumBox F,
        ∀ allocs, IsFeasibleMultistagePlan erratumPosSpotScenario erratumPosSpotInitState x allocs →
          -multistageOperationalCost erratumPosSpotScenario erratumPosSpotInitState allocs =
            multistageOptimalValue erratumPosSpotScenario erratumPosSpotInitState x →
          allocs 0 1 (0, 0) = 4 := by
  intro x₁ x₂ F
  have hhI : ∀ i, ConvexOn ℝ Set.univ (erratumPosSpotScenario.entryHolding i) :=
    fun _ ↦ convexOn_linearEntryHolding 15
  have hhJ : ∀ j, ConvexOn ℝ Set.univ (erratumPosSpotScenario.exitHolding j) :=
    fun _ ↦ convexOn_piecewiseExitHolding (by norm_num) (by norm_num)
  have hterm : ConvexOn ℝ Set.univ erratumPosSpotScenario.termCost :=
    convexOn_standardHoldingCost _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hopt_at : ∀ c : ℝ, 4 ≤ c → c ≤ 10 →
      (fun k (_ : Fin 1) ↦ if k = 0 then (0 : ℝ) else c) ∈ optimalCapacitySet erratumBox F ∧
        F (fun k (_ : Fin 1) ↦ if k = 0 then (0 : ℝ) else c) = -280 := by
    intro c hc4 hc10
    let xc : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else c
    have hxc_mem : xc ∈ erratumBox := by
      intro k t
      rcases fin2_eq k with rfl | rfl
      · simp [xc]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [xc, h10, ↓reduceIte]
        exact ⟨by linarith, hc10⟩
    have hplan := erratumPosSpot_feasible_mk xc 0 4 le_rfl (by norm_num)
      (by simp [xc]) (by simp [xc, hc4]) (by norm_num)
    have hcost : multistageOperationalCost erratumPosSpotScenario erratumPosSpotInitState
        (fun _ k _ ↦ if k = 0 then 0 else 4) = 280 := by
      rw [erratumPosSpot_cost_eval _ (by norm_num)]; norm_num
    have hres_xc : linearReservationCost erratumPosSpotResRate xc = 8 * xc 0 0 :=
      erratum_resCost 8 xc
    have hres : linearReservationCost erratumPosSpotResRate xc = 0 := by rw [hres_xc]; simp [xc]
    have hge : -280 ≤ F xc := by
      change -280 ≤ multistageOptimalValue erratumPosSpotScenario erratumPosSpotInitState xc -
        linearReservationCost erratumPosSpotResRate xc
      rw [hres]
      have hV := neg_multistageOperationalCost_le_multistageOptimalValue hhI hhJ hterm hplan
      rw [hcost] at hV; linarith
    have hle : F xc ≤ -280 := erratumPosSpot_obj_le xc hxc_mem
    exact ⟨⟨hxc_mem, fun y hy ↦ (erratumPosSpot_obj_le y hy).trans hge⟩, le_antisymm hle hge⟩
  obtain ⟨hx1_opt, hx1_val⟩ := hopt_at 5 (by norm_num) (by norm_num)
  obtain ⟨hx2_opt, _⟩ := hopt_at 9 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, hx1_opt, hx2_opt, ?_⟩
  · intro heq; have hval := congr_fun (congr_fun heq 1) 0; simp [x₁, x₂] at hval
  · change (10 : ℝ) - 6 < 5; norm_num
  · change (10 : ℝ) - 6 < 9; norm_num
  · intro x hx_opt allocs hallocs hatt
    have hge : -280 ≤ F x := by rw [← hx1_val]; exact hx_opt.2 x₁ hx1_opt.1
    have hres : linearReservationCost erratumPosSpotResRate x = 8 * x 0 0 := erratum_resCost 8 x
    have hcost_ge : -280 ≤ -multistageOperationalCost erratumPosSpotScenario
        erratumPosSpotInitState allocs - 8 * x 0 0 := by
      change -280 ≤ multistageOptimalValue erratumPosSpotScenario erratumPosSpotInitState x -
        linearReservationCost erratumPosSpotResRate x at hge
      rw [← hatt, hres] at hge; exact hge
    obtain ⟨hnn0, -, -, -, -, hto⟩ :=
      erratum_singleLane_plan_bounds erratumPosSpotScenario rfl erratumPosSpotInitState x
        allocs hallocs
    have hto' : allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 4 := by
      change allocs 0 0 (0, 0) + allocs 0 1 (0, 0) ≤ 10 - 6 at hto; linarith
    have hx0_nn : 0 ≤ x 0 0 := (hx_opt.1 0 0).1
    rw [erratumPosSpot_cost_eval allocs hto'] at hcost_ge; linarith

/-- Two-entry, one-exit, two-carrier lane coverage for the non-vacuity multi-period witness:
strategic carrier `0` covers lane `(0, 0)`, and spot carrier `1` covers both `(0, 0)` and
`(1, 0)`. -/
def twoPeriodWitnessLanes : Fin 2 → Finset (Fin 2 × Fin 1)
  | 0 => {(0, 0)}
  | 1 => Finset.univ

/-- Concrete 2-period, 2-entry, 1-exit, 2-carrier drayage scenario instantiating
`DrayageScenario` on a multi-period, multi-lane network with partial strategic lane coverage. -/
def sampleTwoPeriodScenario : DrayageScenario (Fin 2) (Fin 1) (Fin 2) 2 where
  flows _ := ⟨fun _ ↦ 2, fun _ ↦ 3⟩
  lanes := twoPeriodWitnessLanes
  execCost _ k _ := if k = 0 then 4 else 10
  entryHolding _ := linearEntryHolding 5
  exitHolding _ := piecewiseExitHolding 4 12
  termCost := standardHoldingCost (fun _ ↦ 5) (fun _ ↦ 4) (fun _ ↦ 12)
  entryCap _ := 10
  exitLower _ := 10
  exitUpper _ := 10
  maxVol := 6

/-- Concrete 2-period lane-supported carrier-lane allocation shipping `2` units on `(0, 0)` via
carrier `0` and `1` unit on `(1, 0)` via carrier `1` in each period. -/
def sampleTwoPeriodPlan : Fin 2 → Fin 2 → Fin 2 × Fin 1 → ℝ
  | _, 0, (0, 0) => 2
  | _, 0, (1, 0) => 0
  | _, 1, (0, 0) => 0
  | _, 1, (1, 0) => 1

private lemma sampleTwoPeriodPlan_states :
    let s₁ : State (Fin 2) (Fin 1) := ⟨fun _ ↦ 2, fun _ ↦ 2⟩
    multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
        sampleTwoPeriodPlan 0 = s₁ ∧
      multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
        sampleTwoPeriodPlan 1 = ⟨fun i ↦ if i = 0 then 2 else 3, fun _ ↦ 2⟩ ∧
      multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
        sampleTwoPeriodPlan 2 = ⟨fun i ↦ if i = 0 then 2 else 4, fun _ ↦ 2⟩ := by
  intro s₁
  have hstep : ∀ s : State (Fin 2) (Fin 1), ∀ t : Fin 2,
      (nextState s (aggregateLaneFlow sampleTwoPeriodScenario.lanes (sampleTwoPeriodPlan t))
        (sampleTwoPeriodScenario.flows t)).entry =
          (fun i : Fin 2 ↦ if i = 0 then s.entry 0 else s.entry 1 + 1) ∧
      (nextState s (aggregateLaneFlow sampleTwoPeriodScenario.lanes (sampleTwoPeriodPlan t))
        (sampleTwoPeriodScenario.flows t)).exit = (fun _ : Fin 1 ↦ s.exit 0) := by
    intro s t
    constructor
    · ext i
      rcases fin2_eq i with rfl | rfl
      · simp only [nextState_entry, Fintype.sum_unique, Fin.default_eq_zero,
          aggregateLaneFlow_apply, Fin.sum_univ_two, restrictToLanes_apply, twoPeriodWitnessLanes,
          Finset.mem_singleton, ↓reduceIte, Finset.mem_univ, sampleTwoPeriodPlan,
          sampleTwoPeriodScenario]; ring
      · simp only [nextState_entry, Fintype.sum_unique, Fin.default_eq_zero,
          aggregateLaneFlow_apply, Fin.sum_univ_two, restrictToLanes_apply, twoPeriodWitnessLanes,
          Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte,
          Finset.mem_univ, sampleTwoPeriodPlan, sampleTwoPeriodScenario]; ring
    · ext j
      rw [Subsingleton.elim j 0]
      simp only [nextState_exit, Fin.sum_univ_two, aggregateLaneFlow_apply, restrictToLanes_apply,
        twoPeriodWitnessLanes, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, false_and,
        and_self, ↓reduceIte, Finset.mem_univ, sampleTwoPeriodPlan, sampleTwoPeriodScenario]; ring
  have hs0 : multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
      sampleTwoPeriodPlan 0 = s₁ := multistageStates_zero _ _ _ _
  have hs1 : multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
      sampleTwoPeriodPlan 1 = ⟨fun i ↦ if i = 0 then 2 else 3, fun _ ↦ 2⟩ := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, multistageStates_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, hs0]
    ext i
    · rw [congr_fun (hstep s₁ 0).1 i]
      rcases fin2_eq i with rfl | rfl <;> dsimp [s₁]; norm_num
    · rw [congr_fun (hstep s₁ 0).2 i]
  have hs2 : multistageStates s₁ sampleTwoPeriodScenario.flows sampleTwoPeriodScenario.lanes
      sampleTwoPeriodPlan 2 = ⟨fun i ↦ if i = 0 then 2 else 4, fun _ ↦ 2⟩ := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, multistageStates_succ,
      show (1 : Fin 2).castSucc = 1 from rfl, hs1]
    ext i
    · rw [congr_fun (hstep ⟨fun i ↦ if i = 0 then 2 else 3, fun _ ↦ 2⟩ 1).1 i]
      rcases fin2_eq i with rfl | rfl <;> norm_num
    · rw [congr_fun (hstep ⟨fun i ↦ if i = 0 then 2 else 3, fun _ ↦ 2⟩ 1).2 i]
  exact ⟨hs0, hs1, hs2⟩

/-- Non-vacuity witness on a genuine 2-period, 2-entry, 1-exit, 2-carrier drayage instance:
`sampleTwoPeriodPlan` is feasible and lane-supported from initial state `⟨fun _ ↦ 2, fun _ ↦ 2⟩`
under capacity schedule `x = (3, 3)`, and `multistageOptimalValue` is attained. -/
theorem isFeasibleMultistagePlan_sampleTwoPeriod :
    let s₁ : State (Fin 2) (Fin 1) := ⟨fun _ ↦ 2, fun _ ↦ 2⟩
    let x : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3
    IsFeasibleMultistagePlan sampleTwoPeriodScenario s₁ x sampleTwoPeriodPlan ∧
      IsPlanSupportedOnLanes sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan ∧
      ∃ allocs, IsFeasibleMultistagePlan sampleTwoPeriodScenario s₁ x allocs ∧
        IsPlanSupportedOnLanes sampleTwoPeriodScenario.lanes allocs ∧
        -multistageOperationalCost sampleTwoPeriodScenario s₁ allocs =
          multistageOptimalValue sampleTwoPeriodScenario s₁ x := by
  intro s₁ x
  obtain ⟨hs0, hs1, hs2⟩ := sampleTwoPeriodPlan_states
  have hfeas : IsFeasibleMultistagePlan sampleTwoPeriodScenario s₁ x sampleTwoPeriodPlan := by
    rw [isFeasibleMultistagePlan_iff]
    refine ⟨fun t ↦ ?_, fun r ↦ ?_⟩
    · have htot : ∑ k : Fin 2, ∑ p ∈ sampleTwoPeriodScenario.lanes k, sampleTwoPeriodPlan t k p =
          3 := by
        rw [Fin.sum_univ_two, show sampleTwoPeriodScenario.lanes 0 = {(0, 0)} from rfl,
          show sampleTwoPeriodScenario.lanes 1 = Finset.univ from rfl, Finset.sum_singleton,
          Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
        simp [sampleTwoPeriodPlan]; norm_num
      constructor
      · rw [isFeasibleAllocation_iff_ite]
        refine ⟨rfl, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun k p _ ↦ ?_⟩
        · rcases fin2_eq k with rfl | rfl
          · rw [show sampleTwoPeriodScenario.lanes 0 = {(0, 0)} from rfl, Finset.sum_singleton]
            simp [sampleTwoPeriodPlan, x]; norm_num
          · rw [show sampleTwoPeriodScenario.lanes 1 = Finset.univ from rfl, Fintype.sum_prod_type,
              Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
            simp [sampleTwoPeriodPlan, x]
        · have hs_ge : 2 ≤ (multistageStates s₁ sampleTwoPeriodScenario.flows
              sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan t.castSucc).entry i := by
            rcases fin2_eq t with rfl | rfl
            · change 2 ≤ (multistageStates s₁ sampleTwoPeriodScenario.flows
                sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan 0).entry i
              rw [hs0]
            · change 2 ≤ (multistageStates s₁ sampleTwoPeriodScenario.flows
                sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan 1).entry i
              rw [hs1]; rcases fin2_eq i with rfl | rfl <;> norm_num
          simp only [sampleTwoPeriodScenario] at hs_ge
          rcases fin2_eq i with rfl | rfl
          · rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
            simp only [Fin.default_eq_zero, Fin.isValue, sampleTwoPeriodScenario,
              twoPeriodWitnessLanes, Finset.mem_singleton, ↓reduceIte, Finset.mem_univ,
              sampleTwoPeriodPlan]; linarith
          · rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
            simp only [Fin.default_eq_zero, Fin.isValue, sampleTwoPeriodScenario,
              twoPeriodWitnessLanes, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, false_and,
              ↓reduceIte, Finset.mem_univ, sampleTwoPeriodPlan]; linarith
        · have hs_exit : (multistageStates s₁ sampleTwoPeriodScenario.flows
              sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan t.castSucc).exit j = 2 := by
            rcases fin2_eq t with rfl | rfl
            · change (multistageStates s₁ sampleTwoPeriodScenario.flows
                sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan 0).exit j = 2; rw [hs0]
            · change (multistageStates s₁ sampleTwoPeriodScenario.flows
                sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan 1).exit j = 2; rw [hs1]
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hs_exit, Subsingleton.elim j 0]
          simp only [Fin.isValue, sampleTwoPeriodScenario, twoPeriodWitnessLanes,
            Finset.mem_singleton, ↓reduceIte, Finset.mem_univ, Prod.mk.injEq, Fin.reduceEq,
            false_and, sampleTwoPeriodPlan]; norm_num
        · rcases p with ⟨i, j⟩; rw [Subsingleton.elim j 0]
          rcases fin2_eq k with rfl | rfl <;> rcases fin2_eq i with rfl | rfl <;>
            dsimp [sampleTwoPeriodPlan] <;> norm_num
      · rw [htot]; change (3 : ℝ) ≤ 6; norm_num
    · rcases fin3_eq r with rfl | rfl | rfl
      · rw [hs0, isStateInBounds_iff]; dsimp [sampleTwoPeriodScenario]
        exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
      · rw [hs1, isStateInBounds_iff]; dsimp [sampleTwoPeriodScenario]
        exact ⟨fun i ↦ by rcases fin2_eq i with rfl | rfl <;> norm_num,
          fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
      · rw [hs2, isStateInBounds_iff]; dsimp [sampleTwoPeriodScenario]
        exact ⟨fun i ↦ by rcases fin2_eq i with rfl | rfl <;> norm_num,
          fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hsupp : IsPlanSupportedOnLanes sampleTwoPeriodScenario.lanes sampleTwoPeriodPlan := by
    intro t k p hp; rcases p with ⟨i, j⟩; rw [Subsingleton.elim j 0] at hp ⊢
    rcases fin2_eq k with rfl | rfl <;> rcases fin2_eq i with rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) hp
    · rfl
    · exact absurd (Finset.mem_univ _) hp
    · exact absurd (Finset.mem_univ _) hp
  refine ⟨hfeas, hsupp, multistageOptimalValue_attained
    (fun _ ↦ convexOn_linearEntryHolding 5)
    (fun _ ↦ convexOn_piecewiseExitHolding (by norm_num) (by norm_num))
    (convexOn_standardHoldingCost _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
    ⟨sampleTwoPeriodPlan, hfeas⟩⟩

/-- Concavity of the strategic capacity objective on the genuine multi-period,
partial-lane-coverage `sampleTwoPeriodScenario` over the convex capacity box
`{x | ∀ k t, 3 ≤ x k t}`. -/
theorem concaveOn_sampleTwoPeriod_strategicCapacityObjective :
    let s₁ : State (Fin 2) (Fin 1) := ⟨fun _ ↦ 2, fun _ ↦ 2⟩
    let resRate : Fin 2 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then 5 else 0
    let X : Set (Fin 2 → Fin 2 → ℝ) := {x | ∀ k t, 3 ≤ x k t}
    ConcaveOn ℝ X
      (strategicCapacityObjective sampleTwoPeriodScenario (linearReservationCost resRate) s₁) := by
  intro s₁ resRate X
  have hX : Convex ℝ X := fun x hx y hy a b ha hb hab k t ↦ by
    have h3 : (3 : ℝ) = a * 3 + b * 3 := by linear_combination -3 * hab
    have h1 := mul_le_mul_of_nonneg_left (hx k t) ha
    have h2 := mul_le_mul_of_nonneg_left (hy k t) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hfeas_base : IsFeasibleMultistagePlan sampleTwoPeriodScenario s₁ (fun _ _ ↦ 3)
      sampleTwoPeriodPlan := isFeasibleMultistagePlan_sampleTwoPeriod.1
  exact concaveOn_strategicCapacityObjective_linear
    (fun _ ↦ convexOn_linearEntryHolding 5)
    (fun _ ↦ convexOn_piecewiseExitHolding (by norm_num) (by norm_num))
    (convexOn_standardHoldingCost _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
    resRate s₁ hX fun x hx ↦ ⟨sampleTwoPeriodPlan, hfeas_base.mono_cap hx⟩

end NonUniquenessCounterexamples

end Papers.arxiv_2505_01808.DrayageProcurement

end
