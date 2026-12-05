module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin,
   "Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint
   Dispatch of Cascaded Hydropower and Renewables", arXiv:2510.11998,
   https://arxiv.org/abs/2510.11998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11998.TemporalAggregationMPC
public import PaperLib.Optimization.PrimalDual.DualDecomposition.ConsensusLagrangian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consensus ADMM Scenario Decomposition and Lagrangian Lower Bounds

Formalizes the temporally aggregated distributed stochastic MPC scheme (`\label{subsec:DSMPC_TSA}`
of `cas-sc-template.tex`, `arXiv:2510.11998`), bridging the temporally aggregated non-anticipative
dispatch problem to `Optimization.consensusFeasibleSet` and proving weak duality and dual balance
invariance under standard Lean axioms.

## Main declarations

- **Coupling vector bridge**: `CouplingIdx`, `toCouplingVec`, `toCouplingVec_injective`,
  `toCouplingVec_surjective`, `inner_toCouplingVec`, `norm_sq_toCouplingVec`,
  `tsaScenarioFeasibleSet`, `tsaScenarioFirstStage`, `tsaFeasible_iff_consensus`.
- **Consensus ADMM Steps I--VI (`\label{ADMM_step1}`--`\label{ADMM_step6_2}`)**:
  `admmSubproblemObj`, `IsAdmmStep1Minimizer`, `admmGlobalUpdateH`, `admmGlobalUpdateVRES`,
  `admmDualUpdateH`, `admmDualUpdateVRES`, `admmPrimalResidualSq`, `admmDualResidualSq`,
  `admmPenaltyUpdate`, `admmLagrangianSubproblemObj`, `admmLagrangianSubproblemVal`,
  `admmLagrangianLB`, `admmLagrangianLB_eq_consensusDualLB`, `admmLagrangianLBEReal`.
- **Dual balance & barrage multiplier zeroing**: `IsTsaDualBalanced`, `AdmmIterate`,
  `AdmmStepRelation`, `AdmmSequence`, `isTsaDualBalanced_of_admmSequence`,
  `bddBelow_admmLagrangianSubproblem_of_nonneg_br`, `admmStep1_barrage_dual_zero`,
  `admmSequence_barrage_dual_zero`, `bddBelow_admmLagrangianSubproblem_of_admmSequence`.
- **Lower bounds (`F^{ADMM,LB} \le \bar{F} \le F`)**: `admmLagrangianLB_le_tsaObj`,
  `admmLagrangianLB_le_tsaOptVal`, `admmLagrangianLB_le_fullScaleObj`,
  `admmLagrangianLB_le_fullScaleOptVal`, `admmLagrangianLBEReal_le_fullScaleObj`, and
  iterate-indexed sequence corollaries.

## Formalization Notes

None for the consensus ADMM decomposition.
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization
open PaperLib.Optimization
open scoped InnerProductSpace

/-! ### 1. Coupling vector bridge and consensus reformulation -/

section CouplingBridge

/-- Finite index type for first-stage coupling vectors: `N` hydropower `(barrage, turbine)`
pairs plus the vRES `(wind, solar)` pair. -/
abbrev CouplingIdx (N : ℕ) := (Fin N × Fin 2) ⊕ Fin 2

/-- Embeds first-stage control coordinates `((uH n).1, (uH n).2)` and `(uVRES.1, uVRES.2)` into
`EuclideanSpace ℝ (CouplingIdx N)`. -/
noncomputable def toCouplingVec (N : ℕ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    EuclideanSpace ℝ (CouplingIdx N) :=
  WithLp.toLp 2 fun
    | Sum.inl (n, j) => if j = 0 then (v.1 n).1 else (v.1 n).2
    | Sum.inr j => if j = 0 then v.2.1 else v.2.2

lemma toCouplingVec_def (N : ℕ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    toCouplingVec N v = WithLp.toLp 2 (fun
      | Sum.inl (n, j) => if j = 0 then (v.1 n).1 else (v.1 n).2
      | Sum.inr j => if j = 0 then v.2.1 else v.2.2) := by rfl

@[simp, grind =] lemma toCouplingVec_apply_inl (N : ℕ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ))
    (n : Fin N) (j : Fin 2) :
    toCouplingVec N v (Sum.inl (n, j)) = if j = 0 then (v.1 n).1 else (v.1 n).2 := by rfl

@[simp, grind =] lemma toCouplingVec_apply_inr (N : ℕ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ))
    (j : Fin 2) : toCouplingVec N v (Sum.inr j) = if j = 0 then v.2.1 else v.2.2 := by rfl

/-- Injectivity of `toCouplingVec N`. -/
theorem toCouplingVec_injective {N : ℕ} : Function.Injective (toCouplingVec N) := by
  intro u v h
  have hi := fun i ↦ congrArg (fun x : EuclideanSpace ℝ (CouplingIdx N) ↦ x i) h
  ext n
  · simpa using hi (Sum.inl (n, 0))
  · simpa using hi (Sum.inl (n, 1))
  · simpa using hi (Sum.inr 0)
  · simpa using hi (Sum.inr 1)

/-- Surjectivity of `toCouplingVec N`. -/
theorem toCouplingVec_surjective {N : ℕ} : Function.Surjective (toCouplingVec N) := by
  intro x
  refine ⟨(fun n ↦ (x (Sum.inl (n, 0)), x (Sum.inl (n, 1))), (x (Sum.inr 0), x (Sum.inr 1))), ?_⟩
  ext i; rcases i with ⟨n, j⟩ | j <;> fin_cases j <;> simp

/-- `toCouplingVec N` maps zero to zero. -/
@[simp] theorem toCouplingVec_zero (N : ℕ) : toCouplingVec N 0 = 0 := by
  ext i; rcases i with ⟨n, j⟩ | j <;> fin_cases j <;> simp

/-- Additivity of `toCouplingVec N`. -/
@[simp] theorem toCouplingVec_add (N : ℕ) (u v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    toCouplingVec N (u + v) = toCouplingVec N u + toCouplingVec N v := by
  ext i; rcases i with ⟨n, j⟩ | j <;> fin_cases j <;> simp

/-- Subtraction preservation of `toCouplingVec N`. -/
@[simp] theorem toCouplingVec_sub (N : ℕ) (u v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    toCouplingVec N (u - v) = toCouplingVec N u - toCouplingVec N v := by
  ext i; rcases i with ⟨n, j⟩ | j <;> fin_cases j <;> simp

/-- Scalar multiplication preservation of `toCouplingVec N`. -/
@[simp] theorem toCouplingVec_smul (N : ℕ) (c : ℝ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    toCouplingVec N (c • v) = c • toCouplingVec N v := by
  ext i; rcases i with ⟨n, j⟩ | j <;> fin_cases j <;> simp

/-- Finite-sum preservation of `toCouplingVec N`. -/
theorem toCouplingVec_sum {ι : Type*} (N : ℕ) (s : Finset ι)
    (f : ι → (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    toCouplingVec N (∑ k ∈ s, f k) = ∑ k ∈ s, toCouplingVec N (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toCouplingVec_add, ih]

private lemma sum_pair_eq {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α) (g : ι → β) :
    ∑ k ∈ s, (f k, g k) = (∑ k ∈ s, f k, ∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinate formula for the Euclidean inner product of two embedded coupling vectors. -/
theorem inner_toCouplingVec (N : ℕ) (u v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    ⟪toCouplingVec N u, toCouplingVec N v⟫_ℝ =
      (∑ n : Fin N, ((u.1 n).1 * (v.1 n).1 + (u.1 n).2 * (v.1 n).2)) +
        (u.2.1 * v.2.1 + u.2.2 * v.2.2) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, toCouplingVec_apply_inl,
    toCouplingVec_apply_inr, ↓reduceIte, Fin.isValue, one_ne_zero]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  · ring

/-- Coordinate formula for the squared Euclidean norm of an embedded coupling vector. -/
theorem norm_sq_toCouplingVec (N : ℕ) (v : (Fin N → ℝ × ℝ) × (ℝ × ℝ)) :
    ‖toCouplingVec N v‖ ^ 2 =
      (∑ n : Fin N, ((v.1 n).1 ^ 2 + (v.1 n).2 ^ 2)) + (v.2.1 ^ 2 + v.2.2 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

variable {N Ω K R : ℕ}

/-- Scenario-local temporally aggregated feasible set `\Gamma_\omega(\theta_\omega)`. -/
def tsaScenarioFeasibleSet (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) : Set (AggregatedScenarioDecision N R) := {s | IsTsaScenarioFeasible d C ω s}
lemma tsaScenarioFeasibleSet_def (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K))
    (ω : Fin Ω) : tsaScenarioFeasibleSet d C ω = {s | IsTsaScenarioFeasible d C ω s} := by rfl
@[simp, grind =] lemma mem_tsaScenarioFeasibleSet_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {ω : Fin Ω} {s : AggregatedScenarioDecision N R} :
    s ∈ tsaScenarioFeasibleSet d C ω ↔ IsTsaScenarioFeasible d C ω s := by exact Iff.rfl

/-- Extracts the first-stage `(r = 0)` hydropower and vRES control actions from `s`. -/
def tsaScenarioFirstStage (hr : 0 < R) (s : AggregatedScenarioDecision N R) :
    (Fin N → ℝ × ℝ) × (ℝ × ℝ) :=
  (fun n ↦ (s.qBr n ⟨0, hr⟩, s.qTr n ⟨0, hr⟩), (s.pW ⟨0, hr⟩, s.pS ⟨0, hr⟩))
lemma tsaScenarioFirstStage_def (hr : 0 < R) : tsaScenarioFirstStage (N := N) hr =
    fun s ↦ (fun n ↦ (s.qBr n ⟨0, hr⟩, s.qTr n ⟨0, hr⟩), (s.pW ⟨0, hr⟩, s.pS ⟨0, hr⟩)) := by rfl
@[simp, grind =] lemma tsaScenarioFirstStage_apply (hr : 0 < R)
    (s : AggregatedScenarioDecision N R) : tsaScenarioFirstStage hr s =
      (fun n ↦ (s.qBr n ⟨0, hr⟩, s.qTr n ⟨0, hr⟩), (s.pW ⟨0, hr⟩, s.pS ⟨0, hr⟩)) := by rfl

/-- Equivalence between `IsTsaFeasible d C z` and membership of `z.scen` in
`Optimization.consensusFeasibleSet` with consensus value matching `(z.uH, z.uVRES)`. -/
theorem tsaFeasible_iff_consensus {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) (z : AggregatedDecision N Ω R) : IsTsaFeasible d C z ↔
      z.scen ∈ consensusFeasibleSet (tsaScenarioFeasibleSet d C)
          (fun _ s ↦ toCouplingVec N (tsaScenarioFirstStage hr s)) ∧
        ∀ ω : Fin Ω, toCouplingVec N (tsaScenarioFirstStage hr (z.scen ω)) =
          toCouplingVec N (z.uH, z.uVRES) := by
  rw [isTsaFeasible_iff, isTsaNonAnticipative_def, consensusFeasibleSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hScen, hNA⟩; obtain ⟨hH, hV⟩ := hNA hr
    have hMatch : ∀ ω : Fin Ω, toCouplingVec N (tsaScenarioFirstStage hr (z.scen ω)) =
        toCouplingVec N (z.uH, z.uVRES) := fun ω ↦ by
      congr 1; ext n <;> [exact congrArg Prod.fst (hH n ω); exact congrArg Prod.snd (hH n ω);
        exact congrArg Prod.fst (hV ω); exact congrArg Prod.snd (hV ω)]
    exact ⟨⟨fun ω ↦ mem_tsaScenarioFeasibleSet_iff.mpr (hScen ω),
      ⟨toCouplingVec N (z.uH, z.uVRES), hMatch⟩⟩, hMatch⟩
  · rintro ⟨⟨hScen, _⟩, hMatch⟩
    refine ⟨fun ω ↦ mem_tsaScenarioFeasibleSet_iff.mp (hScen ω), fun _ ↦ ?_⟩
    have hStage : ∀ ω, tsaScenarioFirstStage hr (z.scen ω) = (z.uH, z.uVRES) :=
      fun ω ↦ toCouplingVec_injective (hMatch ω)
    refine ⟨fun n ω ↦ ?_, fun ω ↦ ?_⟩
    · simpa [tsaScenarioFirstStage_apply] using congrArg (fun v ↦ v.1 n) (hStage ω)
    · simpa [tsaScenarioFirstStage_apply] using congrArg Prod.snd (hStage ω)

/-- Existence of `(uH, uVRES)` making `⟨uH, uVRES, x⟩` TSA-feasible is equivalent to membership
of `x` in `Optimization.consensusFeasibleSet`. -/
theorem mem_consensusFeasibleSet_iff_exists_tsaFeasible {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R) (x : Fin Ω → AggregatedScenarioDecision N R) :
    x ∈ consensusFeasibleSet (tsaScenarioFeasibleSet d C)
        (fun _ s ↦ toCouplingVec N (tsaScenarioFirstStage hr s)) ↔
      ∃ (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ), IsTsaFeasible d C ⟨uH, uVRES, x⟩ := by
  constructor
  · intro hx; have hx' := hx; rw [consensusFeasibleSet_def, Set.mem_ofPred_eq] at hx'
    obtain ⟨_, u, hu⟩ := hx'
    obtain ⟨⟨uH, uVRES⟩, huv⟩ := toCouplingVec_surjective u
    exact ⟨uH, uVRES, (tsaFeasible_iff_consensus hr ⟨uH, uVRES, x⟩).mpr
      ⟨hx, fun ω ↦ (hu ω).trans huv.symm⟩⟩
  · rintro ⟨uH, uVRES, hz⟩; exact ((tsaFeasible_iff_consensus hr ⟨uH, uVRES, x⟩).mp hz).1

end CouplingBridge

/-! ### 2. Consensus ADMM Steps I--VI -/

section AdmmSteps

variable {N Ω K R : ℕ}

section Step1Def
variable (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) (hr : 0 < R) (ω : Fin Ω)
  (uH : Fin N → ℝ × ℝ) (uVRES : ℝ × ℝ) (lamH : Fin N → ℝ × ℝ) (lamVRES : ℝ × ℝ) (ρ : ℝ)

/-- Augmented-Lagrangian scenario subproblem objective minimized in ADMM Step I. -/
noncomputable def admmSubproblemObj (s : AggregatedScenarioDecision N R) : ℝ :=
  d.pi ω * tsaScenarioObj d C s +
    (∑ n : Fin N, ((lamH n).1 * s.qBr n ⟨0, hr⟩ + (lamH n).2 * s.qTr n ⟨0, hr⟩)) +
    (lamVRES.1 * s.pW ⟨0, hr⟩ + lamVRES.2 * s.pS ⟨0, hr⟩) +
    (ρ / 2) * ((∑ n : Fin N,
        ((s.qBr n ⟨0, hr⟩ - (uH n).1) ^ 2 + (s.qTr n ⟨0, hr⟩ - (uH n).2) ^ 2)) +
      ((s.pW ⟨0, hr⟩ - uVRES.1) ^ 2 + (s.pS ⟨0, hr⟩ - uVRES.2) ^ 2))
lemma admmSubproblemObj_def : admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ = fun s ↦
    d.pi ω * tsaScenarioObj d C s +
      (∑ n : Fin N, ((lamH n).1 * s.qBr n ⟨0, hr⟩ + (lamH n).2 * s.qTr n ⟨0, hr⟩)) +
      (lamVRES.1 * s.pW ⟨0, hr⟩ + lamVRES.2 * s.pS ⟨0, hr⟩) + (ρ / 2) * ((∑ n : Fin N,
        ((s.qBr n ⟨0, hr⟩ - (uH n).1) ^ 2 + (s.qTr n ⟨0, hr⟩ - (uH n).2) ^ 2)) +
        ((s.pW ⟨0, hr⟩ - uVRES.1) ^ 2 + (s.pS ⟨0, hr⟩ - uVRES.2) ^ 2)) := by rfl
@[simp, grind =] lemma admmSubproblemObj_apply (s : AggregatedScenarioDecision N R) :
    admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ s = d.pi ω * tsaScenarioObj d C s +
      (∑ n : Fin N, ((lamH n).1 * s.qBr n ⟨0, hr⟩ + (lamH n).2 * s.qTr n ⟨0, hr⟩)) +
      (lamVRES.1 * s.pW ⟨0, hr⟩ + lamVRES.2 * s.pS ⟨0, hr⟩) + (ρ / 2) * ((∑ n : Fin N,
        ((s.qBr n ⟨0, hr⟩ - (uH n).1) ^ 2 + (s.qTr n ⟨0, hr⟩ - (uH n).2) ^ 2)) +
        ((s.pW ⟨0, hr⟩ - uVRES.1) ^ 2 + (s.pS ⟨0, hr⟩ - uVRES.2) ^ 2)) := by rfl

/-- Expresses `admmSubproblemObj` in terms of `toCouplingVec` inner products and squared norms. -/
theorem admmSubproblemObj_eq_inner_norm (s : AggregatedScenarioDecision N R) :
    admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ s = d.pi ω * tsaScenarioObj d C s +
      ⟪toCouplingVec N (lamH, lamVRES), toCouplingVec N (tsaScenarioFirstStage hr s)⟫_ℝ +
      (ρ / 2) * ‖toCouplingVec N (tsaScenarioFirstStage hr s) -
        toCouplingVec N (uH, uVRES)‖ ^ 2 := by
  rw [admmSubproblemObj_apply, inner_toCouplingVec, ← toCouplingVec_sub, norm_sq_toCouplingVec]
  simp only [tsaScenarioFirstStage_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

/-- Predicate stating that `s` solves the ADMM Step I subproblem for scenario `\omega`. -/
def IsAdmmStep1Minimizer (s : AggregatedScenarioDecision N R) : Prop :=
  s ∈ tsaScenarioFeasibleSet d C ω ∧
    IsMinOn (admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ) (tsaScenarioFeasibleSet d C ω) s
lemma isAdmmStep1Minimizer_def : IsAdmmStep1Minimizer d C hr ω uH uVRES lamH lamVRES ρ = fun s ↦
    s ∈ tsaScenarioFeasibleSet d C ω ∧ IsMinOn (admmSubproblemObj d C hr ω uH uVRES lamH
      lamVRES ρ) (tsaScenarioFeasibleSet d C ω) s := by rfl
@[simp, grind =] lemma isAdmmStep1Minimizer_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {ω : Fin Ω} {uH : Fin N → ℝ × ℝ}
    {uVRES : ℝ × ℝ} {lamH : Fin N → ℝ × ℝ} {lamVRES : ℝ × ℝ} {ρ : ℝ}
    {s : AggregatedScenarioDecision N R} :
    IsAdmmStep1Minimizer d C hr ω uH uVRES lamH lamVRES ρ s ↔
      s ∈ tsaScenarioFeasibleSet d C ω ∧ IsMinOn (admmSubproblemObj d C hr ω uH uVRES lamH
        lamVRES ρ) (tsaScenarioFeasibleSet d C ω) s := by exact Iff.rfl
lemma IsAdmmStep1Minimizer.mem {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {ω : Fin Ω} {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {lamH : Fin N → ℝ × ℝ}
    {lamVRES : ℝ × ℝ} {ρ : ℝ} {s : AggregatedScenarioDecision N R}
    (h : IsAdmmStep1Minimizer d C hr ω uH uVRES lamH lamVRES ρ s) :
    s ∈ tsaScenarioFeasibleSet d C ω := (isAdmmStep1Minimizer_iff.mp h).1
lemma IsAdmmStep1Minimizer.isMinOn {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {ω : Fin Ω} {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ} {lamH : Fin N → ℝ × ℝ}
    {lamVRES : ℝ × ℝ} {ρ : ℝ} {s : AggregatedScenarioDecision N R}
    (h : IsAdmmStep1Minimizer d C hr ω uH uVRES lamH lamVRES ρ s) :
    IsMinOn (admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ)
      (tsaScenarioFeasibleSet d C ω) s := (isAdmmStep1Minimizer_iff.mp h).2
end Step1Def

/-- Global hydropower consensus update in ADMM Step II. -/
noncomputable def admmGlobalUpdateH (hr : 0 < R)
    (s : Fin Ω → AggregatedScenarioDecision N R) (n : Fin N) : ℝ × ℝ :=
  ((∑ ω : Fin Ω, (s ω).qBr n ⟨0, hr⟩) / (Ω : ℝ), (∑ ω : Fin Ω, (s ω).qTr n ⟨0, hr⟩) / (Ω : ℝ))
lemma admmGlobalUpdateH_def (hr : 0 < R) (s : Fin Ω → AggregatedScenarioDecision N R) :
    admmGlobalUpdateH hr s = fun n ↦ ((∑ ω : Fin Ω, (s ω).qBr n ⟨0, hr⟩) / (Ω : ℝ),
      (∑ ω : Fin Ω, (s ω).qTr n ⟨0, hr⟩) / (Ω : ℝ)) := by rfl
@[simp, grind =] lemma admmGlobalUpdateH_apply (hr : 0 < R)
    (s : Fin Ω → AggregatedScenarioDecision N R) (n : Fin N) : admmGlobalUpdateH hr s n =
      ((∑ ω : Fin Ω, (s ω).qBr n ⟨0, hr⟩) / (Ω : ℝ),
       (∑ ω : Fin Ω, (s ω).qTr n ⟨0, hr⟩) / (Ω : ℝ)) := by rfl

/-- Global vRES consensus update in ADMM Step II. -/
noncomputable def admmGlobalUpdateVRES (hr : 0 < R)
    (s : Fin Ω → AggregatedScenarioDecision N R) : ℝ × ℝ :=
  ((∑ ω : Fin Ω, (s ω).pW ⟨0, hr⟩) / (Ω : ℝ), (∑ ω : Fin Ω, (s ω).pS ⟨0, hr⟩) / (Ω : ℝ))
lemma admmGlobalUpdateVRES_def (hr : 0 < R) : admmGlobalUpdateVRES (N := N) (Ω := Ω) hr =
    fun s ↦ ((∑ ω : Fin Ω, (s ω).pW ⟨0, hr⟩) / (Ω : ℝ),
      (∑ ω : Fin Ω, (s ω).pS ⟨0, hr⟩) / (Ω : ℝ)) := by rfl
@[simp, grind =] lemma admmGlobalUpdateVRES_apply (hr : 0 < R)
    (s : Fin Ω → AggregatedScenarioDecision N R) : admmGlobalUpdateVRES hr s =
      ((∑ ω : Fin Ω, (s ω).pW ⟨0, hr⟩) / (Ω : ℝ),
       (∑ ω : Fin Ω, (s ω).pS ⟨0, hr⟩) / (Ω : ℝ)) := by rfl

/-- The global Step II averages embed via `toCouplingVec` to `TauCeti.finiteMean ℝ`. -/
theorem toCouplingVec_admmGlobalUpdate (hr : 0 < R)
    (s : Fin Ω → AggregatedScenarioDecision N R) :
    toCouplingVec N (admmGlobalUpdateH hr s, admmGlobalUpdateVRES hr s) =
      TauCeti.finiteMean ℝ (fun ω ↦ toCouplingVec N (tsaScenarioFirstStage hr (s ω))) := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, ← toCouplingVec_sum, ← toCouplingVec_smul]
  simp only [tsaScenarioFirstStage_apply, sum_pair_eq]
  congr 1; rw [Prod.smul_mk, Prod.ext_iff]; refine ⟨funext fun n ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, Finset.sum_apply, sum_pair_eq, Prod.smul_mk, smul_eq_mul,
      admmGlobalUpdateH_apply, Fintype.card_fin, div_eq_inv_mul]
  · simp only [Prod.smul_mk, smul_eq_mul, admmGlobalUpdateVRES_apply, Fintype.card_fin,
      div_eq_inv_mul]

/-- Hydropower dual multiplier update in ADMM Step III. -/
noncomputable def admmDualUpdateH (hr : 0 < R) (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uHNext : Fin N → ℝ × ℝ) (ρ : ℝ)
    (ω : Fin Ω) (n : Fin N) : ℝ × ℝ :=
  lamH ω n + ρ • (((s ω).qBr n ⟨0, hr⟩, (s ω).qTr n ⟨0, hr⟩) - uHNext n)
lemma admmDualUpdateH_def (hr : 0 < R) (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uHNext : Fin N → ℝ × ℝ) (ρ : ℝ) :
    admmDualUpdateH hr lamH s uHNext ρ = fun ω n ↦
      lamH ω n + ρ • (((s ω).qBr n ⟨0, hr⟩, (s ω).qTr n ⟨0, hr⟩) - uHNext n) := by rfl
@[simp, grind =] lemma admmDualUpdateH_apply (hr : 0 < R) (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uHNext : Fin N → ℝ × ℝ) (ρ : ℝ)
    (ω : Fin Ω) (n : Fin N) : admmDualUpdateH hr lamH s uHNext ρ ω n =
      lamH ω n + ρ • (((s ω).qBr n ⟨0, hr⟩, (s ω).qTr n ⟨0, hr⟩) - uHNext n) := by rfl

/-- vRES dual multiplier update in ADMM Step III. -/
noncomputable def admmDualUpdateVRES (hr : 0 < R) (lamVRES : Fin Ω → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uVRESNext : ℝ × ℝ) (ρ : ℝ)
    (ω : Fin Ω) : ℝ × ℝ :=
  lamVRES ω + ρ • (((s ω).pW ⟨0, hr⟩, (s ω).pS ⟨0, hr⟩) - uVRESNext)
lemma admmDualUpdateVRES_def (hr : 0 < R) (lamVRES : Fin Ω → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uVRESNext : ℝ × ℝ) (ρ : ℝ) :
    admmDualUpdateVRES hr lamVRES s uVRESNext ρ = fun ω ↦
      lamVRES ω + ρ • (((s ω).pW ⟨0, hr⟩, (s ω).pS ⟨0, hr⟩) - uVRESNext) := by rfl
@[simp, grind =] lemma admmDualUpdateVRES_apply (hr : 0 < R) (lamVRES : Fin Ω → ℝ × ℝ)
    (s : Fin Ω → AggregatedScenarioDecision N R) (uVRESNext : ℝ × ℝ) (ρ : ℝ) (ω : Fin Ω) :
    admmDualUpdateVRES hr lamVRES s uVRESNext ρ ω =
      lamVRES ω + ρ • (((s ω).pW ⟨0, hr⟩, (s ω).pS ⟨0, hr⟩) - uVRESNext) := by rfl

/-- Coupling-vector bridge identifying Steps II--III with `Optimization.centeredDualStep`. -/
theorem toCouplingVec_admmDualUpdate (hr : 0 < R) (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) (s : Fin Ω → AggregatedScenarioDecision N R) (ρ : ℝ)
    (ω : Fin Ω) : toCouplingVec N
        (admmDualUpdateH hr lamH s (admmGlobalUpdateH hr s) ρ ω,
         admmDualUpdateVRES hr lamVRES s (admmGlobalUpdateVRES hr s) ρ ω) =
      centeredDualStep (fun ω' ↦ toCouplingVec N (lamH ω', lamVRES ω'))
        (fun ω' ↦ toCouplingVec N (tsaScenarioFirstStage hr (s ω'))) ρ ω := by
  rw [centeredDualStep_def]; dsimp only
  rw [← toCouplingVec_admmGlobalUpdate, ← toCouplingVec_sub,
    ← toCouplingVec_smul, ← toCouplingVec_add]
  congr 1

section ResidualsAndPenalty
variable (hr : 0 < R) (uHNext : Fin N → ℝ × ℝ) (uVRESNext : ℝ × ℝ)
  (s : Fin Ω → AggregatedScenarioDecision N R)

/-- Squared Euclidean norm of the ADMM primal residual in Step IV. -/
noncomputable def admmPrimalResidualSq : ℝ :=
  (∑ n : Fin N, ∑ ω : Fin Ω, (((uHNext n).1 - (s ω).qBr n ⟨0, hr⟩) ^ 2 +
    ((uHNext n).2 - (s ω).qTr n ⟨0, hr⟩) ^ 2)) +
    ∑ ω : Fin Ω, ((uVRESNext.1 - (s ω).pW ⟨0, hr⟩) ^ 2 + (uVRESNext.2 - (s ω).pS ⟨0, hr⟩) ^ 2)
lemma admmPrimalResidualSq_def : admmPrimalResidualSq (N := N) (Ω := Ω) hr =
    fun uHNext uVRESNext s ↦ (∑ n : Fin N, ∑ ω : Fin Ω,
      (((uHNext n).1 - (s ω).qBr n ⟨0, hr⟩) ^ 2 + ((uHNext n).2 - (s ω).qTr n ⟨0, hr⟩) ^ 2)) +
      ∑ ω : Fin Ω, ((uVRESNext.1 - (s ω).pW ⟨0, hr⟩) ^ 2 +
        (uVRESNext.2 - (s ω).pS ⟨0, hr⟩) ^ 2) := by rfl
@[simp, grind =] lemma admmPrimalResidualSq_apply : admmPrimalResidualSq hr uHNext uVRESNext s =
    (∑ n : Fin N, ∑ ω : Fin Ω, (((uHNext n).1 - (s ω).qBr n ⟨0, hr⟩) ^ 2 +
      ((uHNext n).2 - (s ω).qTr n ⟨0, hr⟩) ^ 2)) + ∑ ω : Fin Ω,
      ((uVRESNext.1 - (s ω).pW ⟨0, hr⟩) ^ 2 + (uVRESNext.2 - (s ω).pS ⟨0, hr⟩) ^ 2) := by rfl

/-- Nonnegativity of `admmPrimalResidualSq`. -/
theorem admmPrimalResidualSq_nonneg : 0 ≤ admmPrimalResidualSq hr uHNext uVRESNext s := by
  rw [admmPrimalResidualSq_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Expresses `admmPrimalResidualSq` as the scenario sum of squared Euclidean distances. -/
theorem admmPrimalResidualSq_eq_sum_norm_sq : admmPrimalResidualSq hr uHNext uVRESNext s =
    ∑ ω : Fin Ω, ‖toCouplingVec N (uHNext, uVRESNext) -
      toCouplingVec N (tsaScenarioFirstStage hr (s ω))‖ ^ 2 := by
  rw [admmPrimalResidualSq_apply]
  simp only [← toCouplingVec_sub, norm_sq_toCouplingVec, Finset.sum_add_distrib,
    tsaScenarioFirstStage_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  rw [Finset.sum_comm (f := fun n ω ↦ ((uHNext n).1 - (s ω).qBr n ⟨0, hr⟩) ^ 2),
    Finset.sum_comm (f := fun n ω ↦ ((uHNext n).2 - (s ω).qTr n ⟨0, hr⟩) ^ 2)]
end ResidualsAndPenalty

/-- Squared Euclidean norm of the ADMM dual residual in Step IV. -/
noncomputable def admmDualResidualSq (ρ : ℝ) (uHNext uH : Fin N → ℝ × ℝ)
    (uVRESNext uVRES : ℝ × ℝ) : ℝ :=
  ρ ^ 2 * ((∑ n : Fin N, (((uHNext n).1 - (uH n).1) ^ 2 + ((uHNext n).2 - (uH n).2) ^ 2)) +
    ((uVRESNext.1 - uVRES.1) ^ 2 + (uVRESNext.2 - uVRES.2) ^ 2))
lemma admmDualResidualSq_def (ρ : ℝ) : admmDualResidualSq (N := N) ρ = fun uHNext uH uVRESNext
    uVRES ↦ ρ ^ 2 * ((∑ n : Fin N, (((uHNext n).1 - (uH n).1) ^ 2 +
      ((uHNext n).2 - (uH n).2) ^ 2)) +
      ((uVRESNext.1 - uVRES.1) ^ 2 + (uVRESNext.2 - uVRES.2) ^ 2)) := by rfl
@[simp, grind =] lemma admmDualResidualSq_apply (ρ : ℝ) (uHNext uH : Fin N → ℝ × ℝ)
    (uVRESNext uVRES : ℝ × ℝ) : admmDualResidualSq ρ uHNext uH uVRESNext uVRES =
      ρ ^ 2 * ((∑ n : Fin N, (((uHNext n).1 - (uH n).1) ^ 2 + ((uHNext n).2 - (uH n).2) ^ 2)) +
        ((uVRESNext.1 - uVRES.1) ^ 2 + (uVRESNext.2 - uVRES.2) ^ 2)) := by rfl

/-- Nonnegativity of `admmDualResidualSq`. -/
theorem admmDualResidualSq_nonneg (ρ : ℝ) (uHNext uH : Fin N → ℝ × ℝ)
    (uVRESNext uVRES : ℝ × ℝ) : 0 ≤ admmDualResidualSq ρ uHNext uH uVRESNext uVRES := by
  rw [admmDualResidualSq_apply]
  refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Expresses `admmDualResidualSq` in terms of `toCouplingVec`. -/
theorem admmDualResidualSq_eq_norm_sq (ρ : ℝ) (uHNext uH : Fin N → ℝ × ℝ)
    (uVRESNext uVRES : ℝ × ℝ) : admmDualResidualSq ρ uHNext uH uVRESNext uVRES =
      ρ ^ 2 * ‖toCouplingVec N (uHNext, uVRESNext) - toCouplingVec N (uH, uVRES)‖ ^ 2 := by
  rw [admmDualResidualSq_apply, ← toCouplingVec_sub, norm_sq_toCouplingVec]; rfl

/-- Adaptive ADMM penalty parameter update in Step V. -/
noncomputable def admmPenaltyUpdate (ρ τ μ rP rD : ℝ) : ℝ :=
  if rP > μ * rD then τ * ρ else if rD > μ * rP then ρ / τ else ρ
lemma admmPenaltyUpdate_def (ρ τ μ rP : ℝ) : admmPenaltyUpdate ρ τ μ rP =
    fun rD ↦ if rP > μ * rD then τ * ρ else if rD > μ * rP then ρ / τ else ρ := by rfl
@[simp, grind =] lemma admmPenaltyUpdate_apply (ρ τ μ rP rD : ℝ) :
    admmPenaltyUpdate ρ τ μ rP rD =
      if rP > μ * rD then τ * ρ else if rD > μ * rP then ρ / τ else ρ := by rfl

/-- Positivity preservation for `admmPenaltyUpdate` when `0 < \rho` and `1 < \tau`. -/
theorem admmPenaltyUpdate_pos {ρ τ μ rP rD : ℝ} (hρ : 0 < ρ) (hτ : 1 < τ) :
    0 < admmPenaltyUpdate ρ τ μ rP rD := by
  have hτPos : 0 < τ := by linarith
  rw [admmPenaltyUpdate_apply]; split_ifs <;> positivity

section Step6Defs
variable (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) (hr : 0 < R)

/-- Scenario Lagrangian subproblem objective minimized in ADMM Step VI. -/
noncomputable def admmLagrangianSubproblemObj (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) (s : AggregatedScenarioDecision N R) : ℝ :=
  d.pi ω * tsaScenarioObj d C s +
    (∑ n : Fin N, ((lamHω n).1 * s.qBr n ⟨0, hr⟩ + (lamHω n).2 * s.qTr n ⟨0, hr⟩)) +
    (lamVRESω.1 * s.pW ⟨0, hr⟩ + lamVRESω.2 * s.pS ⟨0, hr⟩)
lemma admmLagrangianSubproblemObj_def (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ) (lamVRESω : ℝ × ℝ) :
    admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω = fun s ↦ d.pi ω * tsaScenarioObj d C s +
      (∑ n : Fin N, ((lamHω n).1 * s.qBr n ⟨0, hr⟩ + (lamHω n).2 * s.qTr n ⟨0, hr⟩)) +
      (lamVRESω.1 * s.pW ⟨0, hr⟩ + lamVRESω.2 * s.pS ⟨0, hr⟩) := by rfl
@[simp, grind =] lemma admmLagrangianSubproblemObj_apply (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) (s : AggregatedScenarioDecision N R) :
    admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω s = d.pi ω * tsaScenarioObj d C s +
      (∑ n : Fin N, ((lamHω n).1 * s.qBr n ⟨0, hr⟩ + (lamHω n).2 * s.qTr n ⟨0, hr⟩)) +
      (lamVRESω.1 * s.pW ⟨0, hr⟩ + lamVRESω.2 * s.pS ⟨0, hr⟩) := by rfl

/-- Expresses `admmLagrangianSubproblemObj` via `toCouplingVec` inner product. -/
theorem admmLagrangianSubproblemObj_eq_inner (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) (s : AggregatedScenarioDecision N R) :
    admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω s = d.pi ω * tsaScenarioObj d C s +
      ⟪toCouplingVec N (lamHω, lamVRESω), toCouplingVec N (tsaScenarioFirstStage hr s)⟫_ℝ := by
  rw [admmLagrangianSubproblemObj_apply, inner_toCouplingVec]
  simp only [tsaScenarioFirstStage_apply]; ring

/-- Scenario-level Lagrangian dual subproblem value `F^{ADMM,LB}_\omega`. -/
noncomputable def admmLagrangianSubproblemVal (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) : ℝ :=
  sInf (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω '' tsaScenarioFeasibleSet d C ω)
lemma admmLagrangianSubproblemVal_def (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ) :
    admmLagrangianSubproblemVal d C hr ω lamHω = fun lamVRESω ↦
      sInf (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω ''
        tsaScenarioFeasibleSet d C ω) := by rfl
@[simp, grind =] lemma admmLagrangianSubproblemVal_apply (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) : admmLagrangianSubproblemVal d C hr ω lamHω lamVRESω =
      sInf (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω ''
        tsaScenarioFeasibleSet d C ω) := by rfl

/-- Global ADMM Lagrangian lower bound `F^{ADMM,LB}`. -/
noncomputable def admmLagrangianLB (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : ℝ :=
  ∑ ω : Fin Ω, admmLagrangianSubproblemVal d C hr ω (lamH ω) (lamVRES ω)
lemma admmLagrangianLB_def (lamH : Fin Ω → Fin N → ℝ × ℝ) : admmLagrangianLB d C hr lamH =
    fun lamVRES ↦ ∑ ω : Fin Ω, admmLagrangianSubproblemVal d C hr ω (lamH ω) (lamVRES ω) := by rfl
@[simp, grind =] lemma admmLagrangianLB_apply (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : admmLagrangianLB d C hr lamH lamVRES =
      ∑ ω : Fin Ω, admmLagrangianSubproblemVal d C hr ω (lamH ω) (lamVRES ω) := by rfl

/-- Bridges `admmLagrangianLB` directly to `Optimization.consensusDualLB`. -/
theorem admmLagrangianLB_eq_consensusDualLB (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : admmLagrangianLB d C hr lamH lamVRES =
      consensusDualLB (fun ω s ↦ d.pi ω * tsaScenarioObj d C s)
        (fun _ s ↦ toCouplingVec N (tsaScenarioFirstStage hr s))
        (tsaScenarioFeasibleSet d C) (fun ω ↦ toCouplingVec N (lamH ω, lamVRES ω)) := by
  rw [admmLagrangianLB_apply, consensusDualLB_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [admmLagrangianSubproblemVal_apply, consensusSubproblemDual_def]
  have hFun : admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) = fun s ↦
      d.pi ω * tsaScenarioObj d C s + ⟪toCouplingVec N (lamH ω, lamVRES ω),
        toCouplingVec N (tsaScenarioFirstStage hr s)⟫_ℝ := by
    ext s; exact admmLagrangianSubproblemObj_eq_inner d C hr ω (lamH ω) (lamVRES ω) s
  rw [hFun]

/-- Extended-real scenario-level Lagrangian dual subproblem value. -/
noncomputable def admmLagrangianSubproblemValEReal (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ)
    (lamVRESω : ℝ × ℝ) : EReal :=
  ⨅ s ∈ tsaScenarioFeasibleSet d C ω,
    (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω s : EReal)
lemma admmLagrangianSubproblemValEReal_def (ω : Fin Ω) (lamHω : Fin N → ℝ × ℝ) :
    admmLagrangianSubproblemValEReal d C hr ω lamHω = fun lamVRESω ↦
      ⨅ s ∈ tsaScenarioFeasibleSet d C ω,
        (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω s : EReal) := by rfl
@[simp, grind =] lemma admmLagrangianSubproblemValEReal_apply (ω : Fin Ω)
    (lamHω : Fin N → ℝ × ℝ) (lamVRESω : ℝ × ℝ) :
    admmLagrangianSubproblemValEReal d C hr ω lamHω lamVRESω =
      ⨅ s ∈ tsaScenarioFeasibleSet d C ω,
        (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω s : EReal) := by rfl

/-- Extended-real global ADMM Lagrangian lower bound across all scenarios. -/
noncomputable def admmLagrangianLBEReal (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : EReal :=
  ∑ ω : Fin Ω, admmLagrangianSubproblemValEReal d C hr ω (lamH ω) (lamVRES ω)
lemma admmLagrangianLBEReal_def (lamH : Fin Ω → Fin N → ℝ × ℝ) :
    admmLagrangianLBEReal d C hr lamH = fun lamVRES ↦
      ∑ ω : Fin Ω, admmLagrangianSubproblemValEReal d C hr ω (lamH ω) (lamVRES ω) := by rfl
@[simp, grind =] lemma admmLagrangianLBEReal_apply (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : admmLagrangianLBEReal d C hr lamH lamVRES =
      ∑ ω : Fin Ω, admmLagrangianSubproblemValEReal d C hr ω (lamH ω) (lamVRES ω) := by rfl

/-- Bridges `admmLagrangianLBEReal` directly to `Optimization.consensusDualLBEReal`. -/
theorem admmLagrangianLBEReal_eq_consensusDualLBEReal (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : admmLagrangianLBEReal d C hr lamH lamVRES =
      consensusDualLBEReal (fun ω s ↦ d.pi ω * tsaScenarioObj d C s)
        (fun _ s ↦ toCouplingVec N (tsaScenarioFirstStage hr s))
        (tsaScenarioFeasibleSet d C) (fun ω ↦ toCouplingVec N (lamH ω, lamVRES ω)) := by
  rw [admmLagrangianLBEReal_apply, consensusDualLBEReal_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [admmLagrangianSubproblemValEReal_apply, consensusSubproblemDualEReal_def]
  refine iInf_congr fun s ↦ iInf_congr fun _ ↦ ?_; rw [admmLagrangianSubproblemObj_eq_inner]

/-- Agreement between `admmLagrangianLB` and `admmLagrangianLBEReal` when every scenario
feasible set is nonempty and every Lagrangian subproblem is bounded below. -/
theorem coe_admmLagrangianLB_eq_EReal {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    (hNe : ∀ ω, (tsaScenarioFeasibleSet d C ω).Nonempty)
    (hBdd : ∀ ω, BddBelow (admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω)) :
    (admmLagrangianLB d C hr lamH lamVRES : EReal) =
      admmLagrangianLBEReal d C hr lamH lamVRES := by
  rw [admmLagrangianLB_eq_consensusDualLB, admmLagrangianLBEReal_eq_consensusDualLBEReal]
  refine coe_consensusDualLB_eq_EReal hNe fun ω ↦ ?_
  have hFun : (fun s ↦ d.pi ω * tsaScenarioObj d C s + ⟪toCouplingVec N (lamH ω, lamVRES ω),
      toCouplingVec N (tsaScenarioFirstStage hr s)⟫_ℝ) =
      admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) := by
    ext s; exact (admmLagrangianSubproblemObj_eq_inner d C hr ω (lamH ω) (lamVRES ω) s).symm
  rw [hFun]; exact hBdd ω
end Step6Defs

end AdmmSteps

/-! ### 3. Dual balance invariance, lower-boundedness, and barrage multiplier zeroing -/

section BalanceAndBarrage

variable {N Ω K R : ℕ}

/-- Dual balance condition stating that scenario dual multipliers sum to zero across `Fin Ω`. -/
def IsTsaDualBalanced (lamH : Fin Ω → Fin N → ℝ × ℝ) (lamVRES : Fin Ω → ℝ × ℝ) : Prop :=
  (∀ n : Fin N, ∑ ω : Fin Ω, lamH ω n = 0) ∧ ∑ ω : Fin Ω, lamVRES ω = 0
lemma isTsaDualBalanced_def (lamH : Fin Ω → Fin N → ℝ × ℝ) : IsTsaDualBalanced lamH =
    fun lamVRES ↦ (∀ n : Fin N, ∑ ω : Fin Ω, lamH ω n = 0) ∧ ∑ ω : Fin Ω, lamVRES ω = 0 := by rfl
@[simp, grind =] lemma isTsaDualBalanced_iff {lamH : Fin Ω → Fin N → ℝ × ℝ}
    {lamVRES : Fin Ω → ℝ × ℝ} : IsTsaDualBalanced lamH lamVRES ↔
      (∀ n : Fin N, ∑ ω : Fin Ω, lamH ω n = 0) ∧ ∑ ω : Fin Ω, lamVRES ω = 0 := by exact Iff.rfl

/-- Bridges `IsTsaDualBalanced` to `Optimization.IsBalancedDual` via `toCouplingVec`. -/
theorem isTsaDualBalanced_iff_isBalancedDual (lamH : Fin Ω → Fin N → ℝ × ℝ)
    (lamVRES : Fin Ω → ℝ × ℝ) : IsTsaDualBalanced lamH lamVRES ↔
      IsBalancedDual (fun ω ↦ toCouplingVec N (lamH ω, lamVRES ω)) := by
  rw [isTsaDualBalanced_iff, isBalancedDual_def, ← toCouplingVec_sum, ← toCouplingVec_zero N,
    toCouplingVec_injective.eq_iff, sum_pair_eq (f := lamH) (g := lamVRES)]
  simp only [Prod.mk_eq_zero, funext_iff, Finset.sum_apply, Pi.zero_apply]

/-- Zero dual multipliers are balanced. -/
theorem isTsaDualBalanced_zero :
    IsTsaDualBalanced (0 : Fin Ω → Fin N → ℝ × ℝ) (0 : Fin Ω → ℝ × ℝ) := by
  rw [isTsaDualBalanced_iff]; exact ⟨fun _ ↦ by simp, by simp⟩

/-- Steps II and III preserve `IsTsaDualBalanced`. -/
theorem isTsaDualBalanced_admmDualUpdate (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ}
    {lamVRES : Fin Ω → ℝ × ℝ} (hBal : IsTsaDualBalanced lamH lamVRES)
    (s : Fin Ω → AggregatedScenarioDecision N R) (ρ : ℝ) : IsTsaDualBalanced
      (admmDualUpdateH hr lamH s (admmGlobalUpdateH hr s) ρ)
      (admmDualUpdateVRES hr lamVRES s (admmGlobalUpdateVRES hr s) ρ) := by
  rw [isTsaDualBalanced_iff_isBalancedDual] at hBal ⊢
  have hFun : (fun ω ↦ toCouplingVec N
      (admmDualUpdateH hr lamH s (admmGlobalUpdateH hr s) ρ ω,
       admmDualUpdateVRES hr lamVRES s (admmGlobalUpdateVRES hr s) ρ ω)) =
      centeredDualStep (fun ω' ↦ toCouplingVec N (lamH ω', lamVRES ω'))
        (fun ω' ↦ toCouplingVec N (tsaScenarioFirstStage hr (s ω'))) ρ :=
    funext fun ω ↦ toCouplingVec_admmDualUpdate hr lamH lamVRES s ρ ω
  rw [hFun]; exact isBalancedDual_centeredDualStep hBal

/-- State of the consensus ADMM iteration: global iterates, dual multipliers, and penalty. -/
@[ext]
structure AdmmIterate (N Ω : ℕ) where
  /-- Global hydropower consensus iterate `\bar{u}^{\mathrm{h}}`. -/
  uH : Fin N → ℝ × ℝ
  /-- Global vRES consensus iterate `\bar{u}^{\mathrm{vRES}}`. -/
  uVRES : ℝ × ℝ
  /-- Hydropower consensus dual multipliers `\bar{\lambda}^{\mathrm{h}}`. -/
  lamH : Fin Ω → Fin N → ℝ × ℝ
  /-- vRES consensus dual multipliers `\bar{\lambda}^{\mathrm{vRES}}`. -/
  lamVRES : Fin Ω → ℝ × ℝ
  /-- ADMM penalty parameter `\rho`. -/
  rho : ℝ

/-- Zero-initialized ADMM state `(0, 0, 0, 0, \rho_0)`. -/
def AdmmIterate.init (N Ω : ℕ) (ρ₀ : ℝ) : AdmmIterate N Ω where
  uH := 0; uVRES := 0; lamH := 0; lamVRES := 0; rho := ρ₀
lemma AdmmIterate.init_def (N Ω : ℕ) (ρ₀ : ℝ) : AdmmIterate.init N Ω ρ₀ = ⟨0, 0, 0, 0, ρ₀⟩ := by rfl
@[simp, grind =] lemma AdmmIterate.init_uH (N Ω : ℕ) (ρ₀ : ℝ) :
    (AdmmIterate.init N Ω ρ₀).uH = 0 := by rfl
@[simp, grind =] lemma AdmmIterate.init_uVRES (N Ω : ℕ) (ρ₀ : ℝ) :
    (AdmmIterate.init N Ω ρ₀).uVRES = 0 := by rfl
@[simp, grind =] lemma AdmmIterate.init_lamH (N Ω : ℕ) (ρ₀ : ℝ) :
    (AdmmIterate.init N Ω ρ₀).lamH = 0 := by rfl
@[simp, grind =] lemma AdmmIterate.init_lamVRES (N Ω : ℕ) (ρ₀ : ℝ) :
    (AdmmIterate.init N Ω ρ₀).lamVRES = 0 := by rfl
@[simp, grind =] lemma AdmmIterate.init_rho (N Ω : ℕ) (ρ₀ : ℝ) :
    (AdmmIterate.init N Ω ρ₀).rho = ρ₀ := by rfl

section AdmmSeqDefs
variable (d : CascadeDispatch N Ω K) (C : Fin R → Finset (Fin K)) (hr : 0 < R) (τ μ : ℝ)

/-- Single-iteration consensus ADMM transition relation executing Steps I--V. -/
def AdmmStepRelation (st st' : AdmmIterate N Ω) (s : Fin Ω → AggregatedScenarioDecision N R) :
    Prop :=
  (∀ ω : Fin Ω,
      IsAdmmStep1Minimizer d C hr ω st.uH st.uVRES (st.lamH ω) (st.lamVRES ω) st.rho (s ω)) ∧
    st'.uH = admmGlobalUpdateH hr s ∧ st'.uVRES = admmGlobalUpdateVRES hr s ∧
    st'.lamH = admmDualUpdateH hr st.lamH s st'.uH st.rho ∧
    st'.lamVRES = admmDualUpdateVRES hr st.lamVRES s st'.uVRES st.rho ∧
    st'.rho = admmPenaltyUpdate st.rho τ μ (admmPrimalResidualSq hr st'.uH st'.uVRES s)
      (admmDualResidualSq st.rho st'.uH st.uH st'.uVRES st.uVRES)
lemma admmStepRelation_def (st st' : AdmmIterate N Ω) : AdmmStepRelation d C hr τ μ st st' =
    fun s ↦ (∀ ω : Fin Ω, IsAdmmStep1Minimizer d C hr ω st.uH st.uVRES (st.lamH ω)
        (st.lamVRES ω) st.rho (s ω)) ∧
      st'.uH = admmGlobalUpdateH hr s ∧ st'.uVRES = admmGlobalUpdateVRES hr s ∧
      st'.lamH = admmDualUpdateH hr st.lamH s st'.uH st.rho ∧
      st'.lamVRES = admmDualUpdateVRES hr st.lamVRES s st'.uVRES st.rho ∧
      st'.rho = admmPenaltyUpdate st.rho τ μ (admmPrimalResidualSq hr st'.uH st'.uVRES s)
        (admmDualResidualSq st.rho st'.uH st.uH st'.uVRES st.uVRES) := by rfl
@[simp, grind =] lemma admmStepRelation_iff {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ : ℝ} {st st' : AdmmIterate N Ω}
    {s : Fin Ω → AggregatedScenarioDecision N R} : AdmmStepRelation d C hr τ μ st st' s ↔
      (∀ ω : Fin Ω, IsAdmmStep1Minimizer d C hr ω st.uH st.uVRES (st.lamH ω)
          (st.lamVRES ω) st.rho (s ω)) ∧
        st'.uH = admmGlobalUpdateH hr s ∧ st'.uVRES = admmGlobalUpdateVRES hr s ∧
        st'.lamH = admmDualUpdateH hr st.lamH s st'.uH st.rho ∧
        st'.lamVRES = admmDualUpdateVRES hr st.lamVRES s st'.uVRES st.rho ∧
        st'.rho = admmPenaltyUpdate st.rho τ μ (admmPrimalResidualSq hr st'.uH st'.uVRES s)
          (admmDualResidualSq st.rho st'.uH st.uH st'.uVRES st.uVRES) := by exact Iff.rfl

/-- Trajectory predicate stating that `seq` starts at `AdmmIterate.init` and evolves via
`AdmmStepRelation`. -/
def AdmmSequence (ρ₀ : ℝ) (seq : ℕ → AdmmIterate N Ω)
    (scens : ℕ → Fin Ω → AggregatedScenarioDecision N R) : Prop :=
  seq 0 = AdmmIterate.init N Ω ρ₀ ∧
    ∀ i : ℕ, AdmmStepRelation d C hr τ μ (seq i) (seq (i + 1)) (scens i)
lemma admmSequence_def (ρ₀ : ℝ) (seq : ℕ → AdmmIterate N Ω) : AdmmSequence d C hr τ μ ρ₀ seq =
    fun scens ↦ seq 0 = AdmmIterate.init N Ω ρ₀ ∧
      ∀ i : ℕ, AdmmStepRelation d C hr τ μ (seq i) (seq (i + 1)) (scens i) := by rfl
@[simp, grind =] lemma admmSequence_iff {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} : AdmmSequence d C hr τ μ ρ₀ seq scens ↔
      seq 0 = AdmmIterate.init N Ω ρ₀ ∧
        ∀ i : ℕ, AdmmStepRelation d C hr τ μ (seq i) (seq (i + 1)) (scens i) := by exact Iff.rfl
end AdmmSeqDefs

/-- Dual balance holds at every iterate of an `AdmmSequence`. -/
theorem isTsaDualBalanced_of_admmSequence {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R}
    (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ) :
    IsTsaDualBalanced (seq i).lamH (seq i).lamVRES := by
  obtain ⟨h0, hStep⟩ := admmSequence_iff.mp hSeq
  induction i with
  | zero => rw [h0, AdmmIterate.init_lamH, AdmmIterate.init_lamVRES]; exact isTsaDualBalanced_zero
  | succ i ih =>
    obtain ⟨_, huH, huV, hlamH, hlamV, _⟩ := admmStepRelation_iff.mp (hStep i)
    rw [hlamH, hlamV, huH, huV]
    exact isTsaDualBalanced_admmDualUpdate hr ih (scens i) (seq i).rho

/-- Penalty parameter positivity along an `AdmmSequence` when `0 < \rho_0` and `1 < \tau`. -/
theorem admmSequence_rho_pos {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ) : 0 < (seq i).rho := by
  obtain ⟨h0, hStep⟩ := admmSequence_iff.mp hSeq
  induction i with
  | zero => rw [h0, AdmmIterate.init_rho]; exact hρ
  | succ i ih =>
    obtain ⟨_, _, _, _, _, hRho⟩ := admmStepRelation_iff.mp (hStep i)
    rw [hRho]; exact admmPenaltyUpdate_pos ih hτ

private lemma linear_term_bddBelow_of_interval {a x l u : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    min (a * l) (a * u) ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlx ha)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hxu ha)

private lemma b_unit_interval_of_binaryAverage {C : Fin R → Finset (Fin K)}
    {s : AggregatedScenarioDecision N R} (hBin : IsTsaBinaryAverage C s)
    (n : Fin N) (r : Fin R) : 0 ≤ s.b n r ∧ s.b n r ≤ 1 := by
  rw [isTsaBinaryAverage_def] at hBin; obtain ⟨m, hmLe, hmEq⟩ := hBin n r; rw [hmEq]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases h0 : (C r).card = 0
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr (Nat.cast_le.mpr hmLe)

private lemma qTr_bounds_of_feasible {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {ω : Fin Ω} {s : AggregatedScenarioDecision N R}
    (hs : IsTsaScenarioFeasible d C ω s) (n : Fin N) (r : Fin R) :
    min 0 (d.plants n).minDischarge ≤ s.qTr n r ∧
      s.qTr n r ≤ max 0 (d.plants n).maxDischarge := by
  have hOp := hs.operationalBounds; rw [isTsaOperationalBounds_def] at hOp
  obtain ⟨hb0, hb1⟩ := b_unit_interval_of_binaryAverage hs.binaryAverage n r
  obtain ⟨hqMin, hqMax⟩ := (hOp n r).1
  refine ⟨le_trans ?_ hqMin, le_trans hqMax ?_⟩
  · rcases le_total 0 (d.plants n).minDischarge with hMin | hMin
    · exact (min_le_left _ _).trans (mul_nonneg hb0 hMin)
    · have := mul_le_mul_of_nonpos_right hb1 hMin
      rw [one_mul] at this; exact (min_le_right _ _).trans this
  · rcases le_total 0 (d.plants n).maxDischarge with hMax | hMax
    · have := mul_le_mul_of_nonneg_left hb1 hMax
      rw [mul_one] at this; exact this.trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hMax hb0).trans (le_max_left _ _)

/-- Boundedness below of `admmLagrangianSubproblemObj` over `tsaScenarioFeasibleSet d C \omega`
whenever `\pi_\omega \ge 0` and all barrage dual multipliers `(lamH\omega n).1 \ge 0`. -/
theorem bddBelow_admmLagrangianSubproblem_of_nonneg_br {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R) {ω : Fin Ω}
    {lamHω : Fin N → ℝ × ℝ} {lamVRESω : ℝ × ℝ}
    (hpi : 0 ≤ d.pi ω) (hBr : ∀ n : Fin N, 0 ≤ (lamHω n).1) :
    BddBelow (admmLagrangianSubproblemObj d C hr ω lamHω lamVRESω ''
      tsaScenarioFeasibleSet d C ω) := by
  let r0 : Fin R := ⟨0, hr⟩
  let bTr : Fin N → ℝ := fun n ↦ min ((lamHω n).2 * min 0 (d.plants n).minDischarge)
    ((lamHω n).2 * max 0 (d.plants n).maxDischarge)
  let bW : ℝ := min 0
    (lamVRESω.1 * ((d.windCapacity / ((C r0).card : ℝ)) * ∑ k ∈ C r0, d.windFactor ω k))
  let bS : ℝ := min 0
    (lamVRESω.2 * ((d.solarCapacity / ((C r0).card : ℝ)) * ∑ k ∈ C r0, d.solarFactor ω k))
  refine ⟨(∑ n : Fin N, ((lamHω n).1 * (d.plants n).minBarrage + bTr n)) + (bW + bS), ?_⟩
  rintro _ ⟨s, hs, rfl⟩; rw [mem_tsaScenarioFeasibleSet_iff] at hs
  have hObj : 0 ≤ d.pi ω * tsaScenarioObj d C s := mul_nonneg hpi (tsaScenarioObj_nonneg d C s)
  have hOp := hs.operationalBounds; rw [isTsaOperationalBounds_def] at hOp
  have hVB := hs.vresAndBalance; rw [isTsaVRESAndBalance_def] at hVB
  have hSumH : ∑ n : Fin N, ((lamHω n).1 * (d.plants n).minBarrage + bTr n) ≤
      ∑ n : Fin N, ((lamHω n).1 * s.qBr n r0 + (lamHω n).2 * s.qTr n r0) := by
    refine Finset.sum_le_sum fun n _ ↦ add_le_add
      (mul_le_mul_of_nonneg_left (hOp n r0).2.2.2 (hBr n)) ?_
    obtain ⟨hqL, hqU⟩ := qTr_bounds_of_feasible hs n r0
    exact linear_term_bddBelow_of_interval hqL hqU
  have hW : bW ≤ lamVRESω.1 * s.pW r0 := by
    simpa only [mul_zero] using linear_term_bddBelow_of_interval (hVB.1 r0).1 (hVB.1 r0).2
  have hS : bS ≤ lamVRESω.2 * s.pS r0 := by
    simpa only [mul_zero] using linear_term_bddBelow_of_interval (hVB.2.1 r0).1 (hVB.2.1 r0).2
  rw [admmLagrangianSubproblemObj_apply]; linarith

private noncomputable def replaceQBrAtZero {N Ω K R : ℕ} (d : CascadeDispatch N Ω K)
    (C : Fin R → Finset (Fin K)) (hr : 0 < R) (ω : Fin Ω) (n : Fin N) (qVal : ℝ)
    (s : AggregatedScenarioDecision N R) : AggregatedScenarioDecision N R where
  p := s.p; pH := s.pH; pW := s.pW; pS := s.pS; l := s.l
  qIn m r := if m.1 = n.1 + 1 ∧ r = ⟨0, hr⟩
    then qVal + s.qTr n ⟨0, hr⟩ + clusterExtInflowMean d C m ω r else s.qIn m r
  qOut m r := if m = n ∧ r = ⟨0, hr⟩ then qVal + s.qTr n ⟨0, hr⟩ else s.qOut m r
  qTr := s.qTr; qBr m r := if m = n ∧ r = ⟨0, hr⟩ then qVal else s.qBr m r
  h := s.h; b := s.b

private lemma isTsaScenarioFeasible_replaceQBrAtZero {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R) {ω : Fin Ω} {n : Fin N} {qVal : ℝ}
    (hq : (d.plants n).minBarrage ≤ qVal) {s : AggregatedScenarioDecision N R}
    (hs : s ∈ tsaScenarioFeasibleSet d C ω) :
    replaceQBrAtZero d C hr ω n qVal s ∈ tsaScenarioFeasibleSet d C ω := by
  rw [mem_tsaScenarioFeasibleSet_iff] at hs ⊢; rw [isTsaScenarioFeasible_iff]
  have hB := hs.waterLevelBoundary; rw [isTsaWaterLevelBoundary_def] at hB
  have hR := hs.ramping; rw [isTsaRamping_def] at hR
  have hH := hs.head; rw [isTsaHead_def] at hH
  have hM := hs.mcCormick; rw [isTsaMcCormick_def] at hM
  have hV := hs.vresAndBalance; rw [isTsaVRESAndBalance_def] at hV
  have hBi := hs.binaryAverage; rw [isTsaBinaryAverage_def] at hBi
  refine ⟨?_, by rw [isTsaWaterLevelBoundary_def]; exact hB, ?_, ?_,
    by rw [isTsaRamping_def]; exact hR, ?_, by rw [isTsaHead_def]; exact hH,
    by rw [isTsaMcCormick_def]; exact hM, by rw [isTsaVRESAndBalance_def]; exact hV,
    by rw [isTsaBinaryAverage_def]; exact hBi⟩
  · have hDyn := hs.waterLevelDyn; rw [isTsaWaterLevelDyn_def] at hDyn ⊢
    intro m r hrPos
    have hrNe : r ≠ ⟨0, hr⟩ := fun hEq ↦ by have h0 : r.1 = 0 := congrArg Fin.val hEq; omega
    simpa [replaceQBrAtZero, hrNe] using hDyn m r hrPos
  · have hIn := hs.inflow; rw [isTsaInflow_def] at hIn ⊢
    intro m r; refine ⟨fun hm ↦ ?_, fun hm0 ↦ ?_⟩
    · by_cases hEq : m.1 = n.1 + 1 ∧ r = ⟨0, hr⟩
      · obtain ⟨hmEq, hrEq⟩ := hEq
        have hPrev : (⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 1) m.2⟩ : Fin N) = n := by
          ext; dsimp only; omega
        rw [hPrev]; simp [replaceQBrAtZero, hmEq, hrEq]
      · have hPrevNe : (⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 1) m.2⟩ : Fin N) ≠ n ∨
            r ≠ ⟨0, hr⟩ := by
          by_cases hrEq : r = ⟨0, hr⟩
          · left; intro hPrev; apply hEq; refine ⟨?_, hrEq⟩
            have := congrArg Fin.val hPrev; dsimp only at this; omega
          · right; exact hrEq
        simp only [replaceQBrAtZero, hEq, ↓reduceIte]; have hOrig := (hIn m r).1 hm
        rcases hPrevNe with hPrev | hrNe <;> [simp [hPrev, hOrig]; simp [hrNe, hOrig]]
    · have hNe : ¬ (m.1 = n.1 + 1 ∧ r = ⟨0, hr⟩) := fun hEq ↦ by omega
      simp only [replaceQBrAtZero, hNe, ↓reduceIte]; exact (hIn m r).2 hm0
  · have hOut := hs.outflow; rw [isTsaOutflow_def] at hOut ⊢
    intro m r; by_cases hEq : m = n ∧ r = ⟨0, hr⟩
    · obtain ⟨hmEq, hrEq⟩ := hEq; subst hmEq hrEq; simp [replaceQBrAtZero]
    · simp [replaceQBrAtZero, hEq, hOut m r]
  · have hOp := hs.operationalBounds; rw [isTsaOperationalBounds_def] at hOp ⊢
    intro m r; refine ⟨(hOp m r).1, (hOp m r).2.1, (hOp m r).2.2.1, ?_⟩
    by_cases hEq : m = n ∧ r = ⟨0, hr⟩
    · obtain ⟨hmEq, hrEq⟩ := hEq; subst hmEq hrEq; simpa [replaceQBrAtZero] using hq
    · simpa [replaceQBrAtZero, hEq] using (hOp m r).2.2.2

private lemma eq_max_of_sq_sub_le {L u q qStar : ℝ} (hLq : L ≤ q) (hqStar : qStar = max L u)
    (hSq : (q - u) ^ 2 ≤ (qStar - u) ^ 2) : q = qStar := by
  subst hqStar; rcases le_total u L with huL | hLu
  · rw [max_eq_left huL] at hSq ⊢
    have ha : 0 ≤ q - L := sub_nonneg.mpr hLq
    have hb : 0 ≤ L - u := sub_nonneg.mpr huL
    have hDiff : (q - L) ^ 2 ≤ 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp (le_antisymm hDiff (sq_nonneg _))]
  · rw [max_eq_right hLu] at hSq ⊢; rw [sub_self, zero_pow two_ne_zero] at hSq
    linarith [sq_eq_zero_iff.mp (le_antisymm hSq (sq_nonneg _))]

/-- Any ADMM Step I minimizer with zero barrage multiplier `(lamH n).1 = 0` and `0 < \rho` fixes
the first-stage barrage discharge at `max (d.plants n).minBarrage (uH n).1`. -/
theorem admmStep1_qBr_eq_max {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {ω : Fin Ω} {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ}
    {lamH : Fin N → ℝ × ℝ} {lamVRES : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {s₀ : AggregatedScenarioDecision N R}
    (hMin : IsAdmmStep1Minimizer d C hr ω uH uVRES lamH lamVRES ρ s₀)
    {n : Fin N} (hLam : (lamH n).1 = 0) :
    s₀.qBr n ⟨0, hr⟩ = max (d.plants n).minBarrage (uH n).1 := by
  let qStar : ℝ := max (d.plants n).minBarrage (uH n).1
  let s₁ := replaceQBrAtZero d C hr ω n qStar s₀
  have hLe : admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ s₀ ≤
      admmSubproblemObj d C hr ω uH uVRES lamH lamVRES ρ s₁ :=
    hMin.isMinOn (isTsaScenarioFeasible_replaceQBrAtZero hr (le_max_left _ _) hMin.mem)
  have hLin :
      (∑ m : Fin N, ((lamH m).1 * s₁.qBr m ⟨0, hr⟩ + (lamH m).2 * s₁.qTr m ⟨0, hr⟩)) =
      ∑ m : Fin N, ((lamH m).1 * s₀.qBr m ⟨0, hr⟩ + (lamH m).2 * s₀.qTr m ⟨0, hr⟩) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = n <;> simp [s₁, replaceQBrAtZero, hm, hLam]
  have hQuad :
      (∑ m : Fin N, ((s₁.qBr m ⟨0, hr⟩ - (uH m).1) ^ 2 + (s₁.qTr m ⟨0, hr⟩ - (uH m).2) ^ 2)) -
      (∑ m : Fin N, ((s₀.qBr m ⟨0, hr⟩ - (uH m).1) ^ 2 + (s₀.qTr m ⟨0, hr⟩ - (uH m).2) ^ 2)) =
      (qStar - (uH n).1) ^ 2 - (s₀.qBr n ⟨0, hr⟩ - (uH n).1) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
    · simp [s₁, replaceQBrAtZero]
    · intro m _ hm; simp [s₁, replaceQBrAtZero, hm]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hObj : tsaScenarioObj d C s₁ = tsaScenarioObj d C s₀ := by
    simp only [tsaScenarioObj_apply]; rfl
  have hPW : s₁.pW = s₀.pW := rfl; have hPS : s₁.pS = s₀.pS := rfl
  rw [admmSubproblemObj_apply, admmSubproblemObj_apply, hObj, hPW, hPS, hLin, mul_add, mul_add]
    at hLe
  have hSumLe : (ρ / 2) * ∑ m : Fin N, ((s₀.qBr m ⟨0, hr⟩ - (uH m).1) ^ 2 +
      (s₀.qTr m ⟨0, hr⟩ - (uH m).2) ^ 2) ≤ (ρ / 2) * ∑ m : Fin N,
      ((s₁.qBr m ⟨0, hr⟩ - (uH m).1) ^ 2 + (s₁.qTr m ⟨0, hr⟩ - (uH m).2) ^ 2) := by linarith
  have hQuadLe := le_of_mul_le_mul_left hSumLe (half_pos hρ)
  have hSq : (s₀.qBr n ⟨0, hr⟩ - (uH n).1) ^ 2 ≤ (qStar - (uH n).1) ^ 2 := by
    linarith [hQuadLe, hQuad]
  have hOp := (mem_tsaScenarioFeasibleSet_iff.mp hMin.mem).operationalBounds
  rw [isTsaOperationalBounds_def] at hOp
  exact eq_max_of_sq_sub_le (hOp n ⟨0, hr⟩).2.2.2 rfl hSq

/-- When all scenario barrage dual multipliers vanish and `0 < \rho`, every ADMM Step I minimizer
matches `max (d.plants n).minBarrage (uH n).1`, so the updated barrage dual stays zero. -/
theorem admmStep1_barrage_dual_zero {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    {hr : 0 < R} {uH : Fin N → ℝ × ℝ} {uVRES : ℝ × ℝ}
    {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {s : Fin Ω → AggregatedScenarioDecision N R}
    (hMin : ∀ ω : Fin Ω, IsAdmmStep1Minimizer d C hr ω uH uVRES (lamH ω) (lamVRES ω) ρ (s ω))
    {n : Fin N} (hLam : ∀ ω : Fin Ω, (lamH ω n).1 = 0) :
    (∀ ω : Fin Ω, (s ω).qBr n ⟨0, hr⟩ = max (d.plants n).minBarrage (uH n).1) ∧
      ∀ ω : Fin Ω, (admmDualUpdateH hr lamH s (admmGlobalUpdateH hr s) ρ ω n).1 = 0 := by
  have hEq : ∀ ω : Fin Ω, (s ω).qBr n ⟨0, hr⟩ = max (d.plants n).minBarrage (uH n).1 :=
    fun ω ↦ admmStep1_qBr_eq_max hρ (hMin ω) (hLam ω)
  refine ⟨hEq, fun ω ↦ ?_⟩
  have hΩPos : (0 : ℝ) < (Ω : ℝ) := Nat.cast_pos.mpr (Fin.pos ω)
  have hMean : (admmGlobalUpdateH hr s n).1 = max (d.plants n).minBarrage (uH n).1 := by
    rw [admmGlobalUpdateH_apply]; dsimp only
    rw [Finset.sum_congr rfl fun ω' _ ↦ hEq ω', Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hΩPos.ne']
  rw [admmDualUpdateH_apply]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hLam ω, hEq ω, hMean,
    sub_self, mul_zero, add_zero]

/-- Along any `AdmmSequence` with `0 < \rho_0` and `1 < \tau`, all barrage dual multipliers
vanish identically at every iteration `i`. -/
theorem admmSequence_barrage_dual_zero {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ) (ω : Fin Ω) (n : Fin N) :
    ((seq i).lamH ω n).1 = 0 := by
  obtain ⟨h0, hStep⟩ := admmSequence_iff.mp hSeq
  induction i generalizing ω with
  | zero => simp [h0]
  | succ i ih =>
    obtain ⟨hMin, huH, _, hlamH, _, _⟩ := admmStepRelation_iff.mp (hStep i)
    rw [hlamH, huH]
    exact (admmStep1_barrage_dual_zero (admmSequence_rho_pos hρ hτ hSeq i) hMin
      fun ω' ↦ ih ω').2 ω

/-- Every Lagrangian subproblem along an `AdmmSequence` with `0 < \rho_0`, `1 < \tau`, and
nonnegative scenario probabilities `\pi_\omega \ge 0` is bounded below. -/
theorem bddBelow_admmLagrangianSubproblem_of_admmSequence {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hpi : ∀ ω, 0 ≤ d.pi ω) (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ) (ω : Fin Ω) :
    BddBelow (admmLagrangianSubproblemObj d C hr ω ((seq i).lamH ω) ((seq i).lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω) :=
  bddBelow_admmLagrangianSubproblem_of_nonneg_br hr (hpi ω)
    fun n ↦ (admmSequence_barrage_dual_zero hρ hτ hSeq i ω n).ge

end BalanceAndBarrage

/-! ### 4. Weak-duality lower bounds against TSA and full-scale MPC -/

section WeakDualityBounds

variable {N Ω K R : ℕ}

/-- Weak duality against any feasible temporally aggregated solution:
`F^{ADMM,LB} \le \bar{F}(\bar{z})`. -/
theorem admmLagrangianLB_le_tsaObj {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    (hBal : IsTsaDualBalanced lamH lamVRES)
    (hBdd : ∀ ω : Fin Ω, BddBelow (admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω))
    {zBar : AggregatedDecision N Ω R} (hz : IsTsaFeasible d C zBar) :
    admmLagrangianLB d C hr lamH lamVRES ≤ tsaObj d C zBar := by
  rw [admmLagrangianLB_eq_consensusDualLB, tsaObj_apply]
  refine consensusDualLB_le_sum_of_feasible
    ((isTsaDualBalanced_iff_isBalancedDual lamH lamVRES).mp hBal) (fun ω ↦ ?_)
    ((tsaFeasible_iff_consensus hr zBar).mp hz).1
  have hFun : (fun s ↦ d.pi ω * tsaScenarioObj d C s + ⟪toCouplingVec N (lamH ω, lamVRES ω),
      toCouplingVec N (tsaScenarioFirstStage hr s)⟫_ℝ) =
      admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) := by
    ext s; exact (admmLagrangianSubproblemObj_eq_inner d C hr ω (lamH ω) (lamVRES ω) s).symm
  rw [hFun]; exact hBdd ω

/-- Weak duality against the temporally aggregated optimal value `\bar{F}^{\star}`. -/
theorem admmLagrangianLB_le_tsaOptVal {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    (hBal : IsTsaDualBalanced lamH lamVRES)
    (hBdd : ∀ ω : Fin Ω, BddBelow (admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω))
    (hNe : (tsaFeasibleSet d C).Nonempty) :
    admmLagrangianLB d C hr lamH lamVRES ≤ tsaOptVal d C := by
  rw [tsaOptVal_def]; refine le_csInf (hNe.image _) ?_; rintro _ ⟨z, hz, rfl⟩
  exact admmLagrangianLB_le_tsaObj hr hBal hBdd (mem_tsaFeasibleSet_iff.mp hz)

/-- Combined lower-bound chain `F^{ADMM,LB} \le \bar{F}(\bar{z}) \le F(z)` linking Step VI to
`proposition_main_result` for any feasible full-scale solution `z`. -/
theorem admmLagrangianLB_le_fullScaleObj {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    {z : FullScaleDecision N Ω K} (hd : IsPhysicalDispatch d)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    (hBal : IsTsaDualBalanced lamH lamVRES)
    (hBdd : ∀ ω : Fin Ω, BddBelow (admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω))
    (hz : IsFullScaleFeasible d z) :
    admmLagrangianLB d C hr lamH lamVRES ≤
        tsaObj d C (aggregateDecision C hPart.nonempty z) ∧
      tsaObj d C (aggregateDecision C hPart.nonempty z) ≤ fullScaleObj d z := by
  obtain ⟨hTsaFeas, hTsaObj⟩ := proposition_main_result hd hPart hEnd hz
  exact ⟨admmLagrangianLB_le_tsaObj hr hBal hBdd hTsaFeas, hTsaObj⟩

/-- Optimal-value lower bound `F^{ADMM,LB} \le F^{\star}` against the full-scale problem. -/
theorem admmLagrangianLB_le_fullScaleOptVal {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R)
    {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    (hd : IsPhysicalDispatch d) (hPart : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) (hBal : IsTsaDualBalanced lamH lamVRES)
    (hBdd : ∀ ω : Fin Ω, BddBelow (admmLagrangianSubproblemObj d C hr ω (lamH ω) (lamVRES ω) ''
      tsaScenarioFeasibleSet d C ω))
    (hNe : (fullScaleFeasibleSet d).Nonempty) :
    admmLagrangianLB d C hr lamH lamVRES ≤ fullScaleOptVal d := by
  rw [fullScaleOptVal_def]; refine le_csInf (hNe.image _) ?_; rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hLB, hUB⟩ := admmLagrangianLB_le_fullScaleObj hr hd hPart hEnd hBal hBdd
    (mem_fullScaleFeasibleSet_iff.mp hz)
  exact hLB.trans hUB

/-- Unconditional extended-real weak duality against any feasible TSA solution. -/
theorem admmLagrangianLBEReal_le_tsaObj {d : CascadeDispatch N Ω K} {C : Fin R → Finset (Fin K)}
    (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ} {lamVRES : Fin Ω → ℝ × ℝ}
    (hBal : IsTsaDualBalanced lamH lamVRES) {zBar : AggregatedDecision N Ω R}
    (hz : IsTsaFeasible d C zBar) :
    admmLagrangianLBEReal d C hr lamH lamVRES ≤ (tsaObj d C zBar : EReal) := by
  rw [admmLagrangianLBEReal_eq_consensusDualLBEReal, tsaObj_apply]
  exact consensusDualLBEReal_le_sum_of_feasible
    ((isTsaDualBalanced_iff_isBalancedDual lamH lamVRES).mp hBal)
    ((tsaFeasible_iff_consensus hr zBar).mp hz).1

/-- Unconditional extended-real lower-bound chain against any feasible full-scale solution `z`. -/
theorem admmLagrangianLBEReal_le_fullScaleObj {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ}
    {lamVRES : Fin Ω → ℝ × ℝ} {z : FullScaleDecision N Ω K} (hd : IsPhysicalDispatch d)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    (hBal : IsTsaDualBalanced lamH lamVRES) (hz : IsFullScaleFeasible d z) :
    admmLagrangianLBEReal d C hr lamH lamVRES ≤
        (tsaObj d C (aggregateDecision C hPart.nonempty z) : EReal) ∧
      (tsaObj d C (aggregateDecision C hPart.nonempty z) : EReal) ≤
        (fullScaleObj d z : EReal) := by
  obtain ⟨hTsaFeas, hTsaObj⟩ := proposition_main_result hd hPart hEnd hz
  exact ⟨admmLagrangianLBEReal_le_tsaObj hr hBal hTsaFeas, EReal.coe_le_coe_iff.mpr hTsaObj⟩

/-- Unconditional extended-real lower bound against the full-scale infimum. -/
theorem admmLagrangianLBEReal_le_iInf_fullScale {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} (hr : 0 < R) {lamH : Fin Ω → Fin N → ℝ × ℝ}
    {lamVRES : Fin Ω → ℝ × ℝ} (hd : IsPhysicalDispatch d)
    (hPart : IsChronologicalPartition C) (hEnd : HasSingletonEndpoints C)
    (hBal : IsTsaDualBalanced lamH lamVRES) :
    admmLagrangianLBEReal d C hr lamH lamVRES ≤
      ⨅ z ∈ fullScaleFeasibleSet d, (fullScaleObj d z : EReal) := by
  refine le_iInf fun z ↦ le_iInf fun hz ↦ ?_
  obtain ⟨hLB, hUB⟩ := admmLagrangianLBEReal_le_fullScaleObj hr hd hPart hEnd hBal
    (mem_fullScaleFeasibleSet_iff.mp hz)
  exact hLB.trans hUB

/-- At every iteration `i` of a zero-initialized `AdmmSequence`, `admmLagrangianLB` bounds every
feasible TSA objective from below without external dual-balance or boundedness hypotheses. -/
theorem admmLagrangianLB_le_tsaObj_of_admmSequence {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hpi : ∀ ω, 0 ≤ d.pi ω) (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ)
    {zBar : AggregatedDecision N Ω R} (hz : IsTsaFeasible d C zBar) :
    admmLagrangianLB d C hr (seq i).lamH (seq i).lamVRES ≤ tsaObj d C zBar :=
  admmLagrangianLB_le_tsaObj hr (isTsaDualBalanced_of_admmSequence hSeq i)
    (bddBelow_admmLagrangianSubproblem_of_admmSequence hρ hτ hpi hSeq i) hz

/-- At every iteration `i` of a zero-initialized `AdmmSequence`, the two-stage lower-bound chain
`F^{ADMM,LB^{(i)}} \le \bar{F}(\bar{z}) \le F(z)` holds automatically. -/
theorem admmLagrangianLB_le_fullScaleObj_of_admmSequence {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hd : IsPhysicalDispatch d) (hPart : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ)
    {z : FullScaleDecision N Ω K} (hz : IsFullScaleFeasible d z) :
    admmLagrangianLB d C hr (seq i).lamH (seq i).lamVRES ≤
        tsaObj d C (aggregateDecision C hPart.nonempty z) ∧
      tsaObj d C (aggregateDecision C hPart.nonempty z) ≤ fullScaleObj d z :=
  admmLagrangianLB_le_fullScaleObj hr hd hPart hEnd (isTsaDualBalanced_of_admmSequence hSeq i)
    (bddBelow_admmLagrangianSubproblem_of_admmSequence hρ hτ hd.pi_nonneg hSeq i) hz

/-- At every iteration `i` of a zero-initialized `AdmmSequence`, `F^{ADMM,LB^{(i)}} \le F^{\star}`
whenever `fullScaleFeasibleSet d` is nonempty. -/
theorem admmLagrangianLB_le_fullScaleOptVal_of_admmSequence {d : CascadeDispatch N Ω K}
    {C : Fin R → Finset (Fin K)} {hr : 0 < R} {τ μ ρ₀ : ℝ} {seq : ℕ → AdmmIterate N Ω}
    {scens : ℕ → Fin Ω → AggregatedScenarioDecision N R} (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hd : IsPhysicalDispatch d) (hPart : IsChronologicalPartition C)
    (hEnd : HasSingletonEndpoints C) (hSeq : AdmmSequence d C hr τ μ ρ₀ seq scens) (i : ℕ)
    (hNe : (fullScaleFeasibleSet d).Nonempty) :
    admmLagrangianLB d C hr (seq i).lamH (seq i).lamVRES ≤ fullScaleOptVal d :=
  admmLagrangianLB_le_fullScaleOptVal hr hd hPart hEnd (isTsaDualBalanced_of_admmSequence hSeq i)
    (bddBelow_admmLagrangianSubproblem_of_admmSequence hρ hτ hd.pi_nonneg hSeq i) hNe

end WeakDualityBounds

end Papers.arxiv_2510_11998
