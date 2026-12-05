module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip de Bruin, Marjan van den Akker,
   Kunal Kumar, Lisanne Heuseveldt, "Integrated Airline Fleet and Crew Recovery through Local
   Search", arXiv:2505.04274, https://arxiv.org/abs/2505.04274. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Scheduling.Sequencing
public import Papers.arxiv_2505_04274.ProblemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A: Connection-Network Tail Recovery MIP Formulation (`arXiv:2505.04274`)

Formalization of Appendix A (`7_tail_mip.tex`, Eqs. (3)–(12)) for the tail-only
mixed-integer program on an extended connection network over `Bool ⊕ (F ⊕ M)` with source and sink
nodes (`Scheduling.sourceNode`, `Scheduling.sinkNode`), together with Big-$M$ exactness/sharpness
and counterexamples for the literal $V$-only summations and unbound tail index in
Eqs. (4), (7), and (8).

## Main declarations

- **MIP objective and feasibility predicates (`7_tail_mip.tex`, Eqs. (3)–(12))**:
  `tailMipObjective`, `tailMipObjective_eq_totalCost`, `IsTailMipArcSupported`, `IsTailMipFlow`,
  `IsTailMipFlightAssign`, `IsTailMipMaintenance`, `IsTailMipTurnaroundBigM`, `IsTailMipPaxBigM`,
  `IsTailMipFeasible`.
- **Big-$M$ exactness and sharpness**: `tailMipTurnaroundBigM_exact_on_active`,
  `tailMipTurnaroundBigM_vacuous_of_ge`, `not_tailMipTurnaroundBigM_of_lt`,
  `exists_tailMipTurnaroundBigM_sharp`, `tailMipPaxBigM_forces_broken`,
  `tailMipPaxBigM_optimal_zero_when_unbroken`.
- **Literal $V$-only summation and unbound Eq. (8) counterexamples**: `LiteralVOnlyFlow`,
  `LiteralEq8Unbound`, `exists_two_flight_chain_literalVOnly_infeasible`,
  `exists_maintenance_chain_literalVOnly_infeasible`,
  `exists_one_flight_literalVOnly_forces_cancel`, `exists_literalEq8Unbound_infeasible`.

## Source correspondence

- `7_tail_mip.tex`: lines 6–78, Appendix A, Eqs. (3)–(12) (connection network, Eq. (3)
  objective, Eqs. (4)–(6) flow conservation, Eqs. (7)–(8) flight and maintenance assignment,
  Eq. (9) turnaround Big-$M$, Eqs. (10)–(12) passenger connection Big-$M$).

## Formalization notes

- Appendix A (`7_tail_mip.tex`, lines 6 and 10, Eqs. (4), (7), and (8)) defines $V$ as the
  activity set and extends $G$ with $s$ and $t$, but writes predecessor/successor summations
  literally over $f' \in V$ in Eqs. (4), (7), and (8), omitting $s$ and $t$
  (`LiteralVOnlyFlow`). The formalized constraints sum over `Bool ⊕ (F ⊕ M)`.
- Line 47 of `7_tail_mip.tex` writes $t \in T$ in prose (colliding with sink $t$), line 48 refers
  to tail $r$, and Eq. (8) quantifies only $\forall m \in M$ without binding $r = m_t$
  (`LiteralEq8Unbound`, `exists_literalEq8Unbound_infeasible`). `IsTailMipMaintenance` binds
  `r = (inst.maint m).tail`.
-/

@[expose] public section

namespace Papers.arxiv_2505_04274

/-! ### Connection Network Objective and MIP Feasibility Constraints -/

section TailMipFormulation

variable {F T C M P : Type*}

/-- Appendix A tail recovery MIP objective (`7_tail_mip.tex`, Eq. (3)). -/
def tailMipObjective [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    (inst : RecoveryInstance F T C M P)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ)
    (y : (F ⊕ M) → ℝ) (d : F → ℝ) (z : P → ℝ) : ℝ :=
  (∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), ∑ f : F,
    x r u (Sum.inr (Sum.inl f)) * (inst.opCost f r + inst.reassignCost f r)) +
  (∑ f : F, y (Sum.inl f) * inst.cancelCost f) +
  (∑ f : F, inst.delayCost f (d f)) +
  (∑ p : P, z p * (inst.pax p).missedCost)

lemma tailMipObjective_def [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    (inst : RecoveryInstance F T C M P)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ)
    (y : (F ⊕ M) → ℝ) (d : F → ℝ) (z : P → ℝ) :
    tailMipObjective inst x y d z =
      (∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), ∑ f : F,
        x r u (Sum.inr (Sum.inl f)) * (inst.opCost f r + inst.reassignCost f r)) +
      (∑ f : F, y (Sum.inl f) * inst.cancelCost f) +
      (∑ f : F, inst.delayCost f (d f)) +
      (∑ p : P, z p * (inst.pax p).missedCost) := rfl

/-- When MIP decision variables agree with a recovery schedule `sched`, `tailMipObjective` equals
`totalCost inst sched`. -/
theorem tailMipObjective_eq_totalCost [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    (inst : RecoveryInstance F T C M P) (sched : RecoverySchedule F T C M P)
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ}
    (hx : ∀ r f, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = sched.tailInd r f)
    (hy : ∀ f, y (Sum.inl f) = sched.cancelInd f)
    (hd : ∀ f, d f = sched.delay f)
    (hz : ∀ p, z p = sched.brokenInd p) :
    tailMipObjective inst x y d z = totalCost inst sched := by
  rw [tailMipObjective_def, totalCost_def, operationalAssignCost_def, cancelPenaltyTotal_def,
    delayPenaltyTotal_def, missedPaxTotal_def]
  have hop :
      (∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), ∑ f : F,
        x r u (Sum.inr (Sum.inl f)) * (inst.opCost f r + inst.reassignCost f r)) =
      ∑ f : F, ∑ r : T, sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r) := by
    calc (∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), ∑ f : F,
          x r u (Sum.inr (Sum.inl f)) * (inst.opCost f r + inst.reassignCost f r))
        = ∑ r : T, ∑ f : F, ∑ u : Bool ⊕ (F ⊕ M),
            x r u (Sum.inr (Sum.inl f)) * (inst.opCost f r + inst.reassignCost f r) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : T, ∑ f : F,
            (∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f))) *
              (inst.opCost f r + inst.reassignCost f r) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.sum_mul _ _ _).symm
      _ = ∑ r : T, ∑ f : F, sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r) := by
          simp_rw [hx]
      _ = ∑ f : F, ∑ r : T, sched.tailInd r f * (inst.opCost f r + inst.reassignCost f r) :=
          Finset.sum_comm
  have hcan : (∑ f : F, y (Sum.inl f) * inst.cancelCost f) =
      ∑ f : F, sched.cancelInd f * inst.cancelCost f :=
    Finset.sum_congr rfl fun f _ ↦ by rw [hy f]
  have hdel : (∑ f : F, inst.delayCost f (d f)) = ∑ f : F, inst.delayCost f (sched.delay f) :=
    Finset.sum_congr rfl fun f _ ↦ by rw [hd f]
  have hpax : (∑ p : P, z p * (inst.pax p).missedCost) =
      ∑ p : P, sched.brokenInd p * (inst.pax p).missedCost :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hz p]
  rw [hop, hcan, hdel, hpax]

/-- Arc-support constraint: nonzero flow occurs only on permitted connection-network arcs `arcs`. -/
def IsTailMipArcSupported
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) : Prop :=
  ∀ (r : T) (u v : Bool ⊕ (F ⊕ M)), x r u v ≠ 0 → arcs u v

@[simp, grind =]
lemma isTailMipArcSupported_iff
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} :
    IsTailMipArcSupported arcs x ↔
      ∀ (r : T) (u v : Bool ⊕ (F ⊕ M)), x r u v ≠ 0 → arcs u v := Iff.rfl

/-- Connection-network unit flow constraints (`7_tail_mip.tex`, Eqs. (4)–(6)): binary arc
variables supported on `arcs`, with pure arc-flow conservation on `Bool ⊕ (F ⊕ M)` for every
tail `r : T`. -/
def IsTailMipFlow [Fintype F] [Fintype M]
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) : Prop :=
  (∀ (r : T) (u v : Bool ⊕ (F ⊕ M)), Optimization.IsBinary (x r u v)) ∧
    IsTailMipArcSupported arcs x ∧
    (∀ r : T, Scheduling.IsPureArcFlow (x r))

@[simp, grind =]
lemma isTailMipFlow_iff [Fintype F] [Fintype M]
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} :
    IsTailMipFlow arcs x ↔
      (∀ (r : T) (u v : Bool ⊕ (F ⊕ M)), Optimization.IsBinary (x r u v)) ∧
        IsTailMipArcSupported arcs x ∧ (∀ r : T, Scheduling.IsPureArcFlow (x r)) := Iff.rfl

/-- Flight assignment-or-cancellation constraint (`7_tail_mip.tex`, Eq. (7) on flights `F`). -/
def IsTailMipFlightAssign [Fintype F] [Fintype T] [Fintype M]
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) (y : (F ⊕ M) → ℝ) : Prop :=
  (∀ f : F, Optimization.IsBinary (y (Sum.inl f))) ∧
    ∀ f : F, y (Sum.inl f) + ∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = 1

@[simp, grind =]
lemma isTailMipFlightAssign_iff [Fintype F] [Fintype T] [Fintype M]
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} {y : (F ⊕ M) → ℝ} :
    IsTailMipFlightAssign x y ↔
      (∀ f : F, Optimization.IsBinary (y (Sum.inl f))) ∧ ∀ f : F,
        y (Sum.inl f) + ∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inl f)) = 1 := Iff.rfl

/-- Fixed maintenance assignment constraints (`7_tail_mip.tex`, line 47 and Eqs. (7) & (8)):
maintenance cannot be cancelled (`y (Sum.inr m) = 0`), receives total incoming flow `1` across
all tails (Eq. (7) on `M`), and is executed by `(inst.maint m).tail` (Eq. (8)). -/
def IsTailMipMaintenance [Fintype F] [Fintype T] [Fintype M]
    (inst : RecoveryInstance F T C M P)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) (y : (F ⊕ M) → ℝ) : Prop :=
  (∀ m : M, y (Sum.inr m) = 0) ∧
    (∀ m : M,
      y (Sum.inr m) + ∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inr m)) = 1) ∧
    (∀ m : M, ∑ u : Bool ⊕ (F ⊕ M), x (inst.maint m).tail u (Sum.inr (Sum.inr m)) = 1)

@[simp, grind =]
lemma isTailMipMaintenance_iff [Fintype F] [Fintype T] [Fintype M]
    {inst : RecoveryInstance F T C M P}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} {y : (F ⊕ M) → ℝ} :
    IsTailMipMaintenance inst x y ↔
      (∀ m : M, y (Sum.inr m) = 0) ∧
        (∀ m : M,
          y (Sum.inr m) + ∑ r : T, ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inr m)) = 1) ∧
        (∀ m : M,
          ∑ u : Bool ⊕ (F ⊕ M), x (inst.maint m).tail u (Sum.inr (Sum.inr m)) = 1) := Iff.rfl

/-- Turnaround Big-$M$ delay constraints (`7_tail_mip.tex`, line 16 and Eq. (9)), quantified over
connection arcs `(f, f') ∈ A`. -/
def IsTailMipTurnaroundBigM [Fintype T]
    (inst : RecoveryInstance F T C M P)
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (bigM : ℝ) (tConn : F → F → ℕ → ℝ)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) (d : F → ℝ) : Prop :=
  (∀ f : F, 0 ≤ d f ∧ d f ≤ 180) ∧
    ∀ f f' : F, arcs (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) → ∀ s : ℕ,
      (inst.flight f').dep + d f' - ((inst.flight f).arr + d f) ≥
        tConn f f' s - bigM * (1 -
          ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
            x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')))

@[simp, grind =]
lemma isTailMipTurnaroundBigM_iff [Fintype T]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} {d : F → ℝ} :
    IsTailMipTurnaroundBigM inst arcs bigM tConn x d ↔
      (∀ f : F, 0 ≤ d f ∧ d f ≤ 180) ∧
        ∀ f f' : F, arcs (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) → ∀ s : ℕ,
          (inst.flight f').dep + d f' - ((inst.flight f).arr + d f) ≥
            tConn f f' s - bigM * (1 -
              ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
                x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f'))) := Iff.rfl

/-- Missed passenger connection Big-$M$ constraints (`7_tail_mip.tex`, Eqs. (10)–(12)). -/
def IsTailMipPaxBigM
    (inst : RecoveryInstance F T C M P) (bigM : ℝ)
    (y : (F ⊕ M) → ℝ) (d : F → ℝ) (z : P → ℝ) : Prop :=
  (∀ p : P, Optimization.IsBinary (z p)) ∧
    ∀ p : P,
      let c := inst.pax p
      (inst.flight c.second).dep + d c.second - ((inst.flight c.first).arr + d c.first) ≥
        c.minConnTime - bigM * z p ∧
        z p ≥ y (Sum.inl c.first) ∧ z p ≥ y (Sum.inl c.second)

@[simp, grind =]
lemma isTailMipPaxBigM_iff
    {inst : RecoveryInstance F T C M P} {bigM : ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ} :
    IsTailMipPaxBigM inst bigM y d z ↔
      (∀ p : P, Optimization.IsBinary (z p)) ∧ ∀ p : P,
        let c := inst.pax p
        (inst.flight c.second).dep + d c.second - ((inst.flight c.first).arr + d c.first) ≥
          c.minConnTime - bigM * z p ∧
          z p ≥ y (Sum.inl c.first) ∧ z p ≥ y (Sum.inl c.second) := Iff.rfl

/-- Combined feasibility of the Appendix A tail recovery MIP (`7_tail_mip.tex`, Eqs. (4)–(12)). -/
def IsTailMipFeasible [Fintype F] [Fintype T] [Fintype M]
    (inst : RecoveryInstance F T C M P)
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (bigM : ℝ) (tConn : F → F → ℕ → ℝ)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ)
    (y : (F ⊕ M) → ℝ) (d : F → ℝ) (z : P → ℝ) : Prop :=
  IsTailMipFlow arcs x ∧ IsTailMipFlightAssign x y ∧ IsTailMipMaintenance inst x y ∧
    IsTailMipTurnaroundBigM inst arcs bigM tConn x d ∧ IsTailMipPaxBigM inst bigM y d z

@[simp, grind =]
lemma isTailMipFeasible_iff [Fintype F] [Fintype T] [Fintype M]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ} :
    IsTailMipFeasible inst arcs bigM tConn x y d z ↔
      IsTailMipFlow arcs x ∧ IsTailMipFlightAssign x y ∧ IsTailMipMaintenance inst x y ∧
        IsTailMipTurnaroundBigM inst arcs bigM tConn x d ∧
        IsTailMipPaxBigM inst bigM y d z := Iff.rfl

end TailMipFormulation

/-! ### Big-$M$ Exactness, Sharpness, and Optimality Properties -/

section BigMExactness

variable {F T C M P : Type*}

/-- When the subtype arc sum equals `1` on an arc `(f, f') ∈ A`, `IsTailMipTurnaroundBigM`
enforces the exact turnaround separation
`(inst.flight f').dep + d f' - ((inst.flight f).arr + d f) ≥ tConn f f' s`. -/
theorem tailMipTurnaroundBigM_exact_on_active [Fintype T]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} {d : F → ℝ}
    (hTurn : IsTailMipTurnaroundBigM inst arcs bigM tConn x d)
    {f f' : F} {s : ℕ}
    (hArc : arcs (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')))
    (hAct : ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
      x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) = 1) :
    (inst.flight f').dep + d f' - ((inst.flight f).arr + d f) ≥ tConn f f' s := by
  have h := (isTailMipTurnaroundBigM_iff.mp hTurn).2 f f' hArc s
  rw [hAct, sub_self, mul_zero, sub_zero] at h
  exact h

/-- When the subtype arc sum vanishes and `bigM ≥ tConn f f' s - (f'_d - (f_a + 180))`,
the turnaround Big-$M$ inequality holds for every delay assignment in `[0, 180]`. -/
theorem tailMipTurnaroundBigM_vacuous_of_ge [Fintype T]
    {inst : RecoveryInstance F T C M P} {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ} {d : F → ℝ}
    (hd : ∀ g : F, 0 ≤ d g ∧ d g ≤ 180)
    {f f' : F} {s : ℕ}
    (hZero : ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
      x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) = 0)
    (hBigM : tConn f f' s - ((inst.flight f').dep - ((inst.flight f).arr + 180)) ≤ bigM) :
    (inst.flight f').dep + d f' - ((inst.flight f).arr + d f) ≥
      tConn f f' s - bigM * (1 -
        ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
          x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f'))) := by
  rw [hZero, sub_zero, mul_one]
  linarith [(hd f).2, (hd f').1]

/-- Below the threshold `tConn f f' s - (f'_d - (f_a + 180))` on an arc `(f, f') ∈ A`, valid
delays `d f = 180` and `d f' = 0` violate Eq. (9) whenever the subtype arc sum is `0`. -/
theorem not_tailMipTurnaroundBigM_of_lt [Fintype T]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ}
    {f f' : F} {s : ℕ}
    (hArc : arcs (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')))
    (hZero : ∑ r ∈ Finset.univ.filter (fun r : T ↦ (inst.tail r).subtype = s),
      x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) = 0)
    (hSmall : bigM < tConn f f' s - ((inst.flight f').dep - ((inst.flight f).arr + 180)))
    {d : F → ℝ} (hdf : d f = 180) (hdf' : d f' = 0) :
    ¬ IsTailMipTurnaroundBigM inst arcs bigM tConn x d := by
  intro hTurn
  have h := (isTailMipTurnaroundBigM_iff.mp hTurn).2 f f' hArc s
  rw [hZero, sub_zero, mul_one, hdf, hdf'] at h
  linarith

/-- Sharp Big-$M$ threshold witness for Eq. (9): on a 1-tail, 2-flight instance with
turnaround `30`, flights `[100, 200]` and `[100, 200]`, and empty route flow, `bigM ≥ 310`
makes `IsTailMipTurnaroundBigM` hold for all delays in `[0, 180]`, whereas every `bigM < 310`
rejects the valid delay choice `(180, 0)`. -/
theorem exists_tailMipTurnaroundBigM_sharp :
    ∃ (inst : RecoveryInstance (Fin 2) (Fin 1) (Fin 0) (Fin 0) (Fin 0))
      (tConn : Fin 2 → Fin 2 → ℕ → ℝ)
      (x : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ)
      (y : (Fin 2 ⊕ Fin 0) → ℝ),
      IsTailMipFlow (fun _ _ ↦ True) x ∧
      IsTailMipFlightAssign x y ∧
      (∀ bigM : ℝ, 310 ≤ bigM →
        ∀ d : Fin 2 → ℝ, (∀ f, 0 ≤ d f ∧ d f ≤ 180) →
          IsTailMipTurnaroundBigM inst (fun _ _ ↦ True) bigM tConn x d) ∧
      (∀ bigM : ℝ, bigM < 310 →
        ∃ d : Fin 2 → ℝ, (∀ f, 0 ≤ d f ∧ d f ≤ 180) ∧
          ¬ IsTailMipTurnaroundBigM inst (fun _ _ ↦ True) bigM tConn x d) := by
  let inst : RecoveryInstance (Fin 2) (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
    { flight := fun _ ↦ ⟨100, 200, 0, 0, 0, 0, false⟩
      tail := fun _ ↦ ⟨0, 0, 100, {0}, 0, 0⟩
      crew := fun c ↦ c.elim0
      maint := fun m ↦ m.elim0
      pax := fun p ↦ p.elim0
      hub := 0
      opCost := fun _ _ ↦ 0
      reassignCost := fun _ _ ↦ 0
      cancelCost := fun _ ↦ 0
      delayCost := fun _ _ ↦ 0
      dMax := 180
      tailTurnMin := fun _ ↦ 30
      crewSameTailMin := 30
      crewSwitchTailMin := 45
      maxDutyDur := fun _ ↦ 600
      minRestDur := fun _ ↦ 600
      initTailOf := fun _ ↦ none }
  let tConn : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ ↦ 30
  let x : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ :=
    fun _ ↦ Scheduling.yOfChain ([] : List (Fin 2 ⊕ Fin 0))
  let y : (Fin 2 ⊕ Fin 0) → ℝ := fun v ↦ match v with | Sum.inl _ => 1 | Sum.inr m => m.elim0
  have hflow : IsTailMipFlow (fun _ _ ↦ True) x := by
    refine ⟨fun _ u v ↦ Scheduling.isBinary_yOfChain _ u v, fun _ _ _ _ ↦ trivial, fun _ ↦ ?_⟩
    exact (Scheduling.isImmediateFlow_xOfChain_yOfChain List.nodup_nil).isPureArcFlow
  have hzero : ∀ f f' : Fin 2, ∀ s : ℕ,
      ∑ r ∈ Finset.univ.filter (fun r : Fin 1 ↦ (inst.tail r).subtype = s),
        x r (Sum.inr (Sum.inl f)) (Sum.inr (Sum.inl f')) = 0 := by
    intro f f' s
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Scheduling.yOfChain_eq_zero_iff]
    intro harc
    exact Scheduling.inr_ne_sourceNode (Sum.inl f) (Scheduling.isChainArc_nil_iff.mp harc).1
  have hassign : IsTailMipFlightAssign x y := by
    refine ⟨fun _ ↦ Optimization.isBinary_one, fun f ↦ ?_⟩
    have hsum : ∀ r : Fin 1, ∑ u : Bool ⊕ (Fin 2 ⊕ Fin 0), x r u (Sum.inr (Sum.inl f)) = 0 := by
      intro r
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [Scheduling.yOfChain_eq_zero_iff]
      intro harc
      exact Scheduling.inr_ne_sinkNode (Sum.inl f) (Scheduling.isChainArc_nil_iff.mp harc).2
    simp [y, hsum]
  refine ⟨inst, tConn, x, y, hflow, hassign, ?_, ?_⟩
  · intro bigM hM d hd
    refine ⟨hd, fun f f' _ s ↦ ?_⟩
    exact tailMipTurnaroundBigM_vacuous_of_ge hd (hzero f f' s) (by simp [inst, tConn]; linarith)
  · intro bigM hM
    let d : Fin 2 → ℝ := fun f ↦ if f = 0 then 180 else 0
    refine ⟨d, fun f ↦ ?_, ?_⟩
    · fin_cases f <;> simp [d]
    · exact not_tailMipTurnaroundBigM_of_lt trivial (hzero 0 1 0) (by simp [inst, tConn]; linarith)
        (by simp [d]) (by simp [d])

/-- Eqs. (10)–(12) force `z p = 1` whenever either connecting leg is cancelled or the effective
connection slack falls strictly below `minConnTime`. -/
theorem tailMipPaxBigM_forces_broken
    {inst : RecoveryInstance F T C M P} {bigM : ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ}
    (hpax : IsTailMipPaxBigM inst bigM y d z) (p : P)
    (hbreak :
      y (Sum.inl (inst.pax p).first) = 1 ∨
      y (Sum.inl (inst.pax p).second) = 1 ∨
      (inst.flight (inst.pax p).second).dep + d (inst.pax p).second -
        ((inst.flight (inst.pax p).first).arr + d (inst.pax p).first) <
        (inst.pax p).minConnTime) :
    z p = 1 := by
  have hzbin := (isTailMipPaxBigM_iff.mp hpax).1 p
  obtain ⟨hslack, h1, h2⟩ := (isTailMipPaxBigM_iff.mp hpax).2 p
  refine hzbin.eq_one_of_ne_zero fun hz0 ↦ ?_
  rw [hz0, mul_zero, sub_zero] at hslack
  rw [hz0] at h1 h2
  rcases hbreak with hy1 | hy2 | hlt <;> linarith

/-- When neither leg of passenger connection `p` is cancelled, the effective slack meets
`minConnTime`, and `(inst.pax p).missedCost > 0`, resetting `z p` to `0` preserves MIP feasibility
and strictly decreases `tailMipObjective` if `z p = 1`; hence any MIP-optimal solution satisfies
`z p = 0`. -/
theorem tailMipPaxBigM_optimal_zero_when_unbroken [Fintype F] [Fintype T] [Fintype M] [Fintype P]
    {inst : RecoveryInstance F T C M P}
    {arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop}
    {bigM : ℝ} {tConn : F → F → ℕ → ℝ}
    {x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ}
    {y : (F ⊕ M) → ℝ} {d : F → ℝ} {z : P → ℝ}
    (hFeas : IsTailMipFeasible inst arcs bigM tConn x y d z) (p : P)
    (hy1 : y (Sum.inl (inst.pax p).first) = 0)
    (hy2 : y (Sum.inl (inst.pax p).second) = 0)
    (hslk : (inst.pax p).minConnTime ≤
      (inst.flight (inst.pax p).second).dep + d (inst.pax p).second -
        ((inst.flight (inst.pax p).first).arr + d (inst.pax p).first))
    (hcost : 0 < (inst.pax p).missedCost) :
    (∃ z' : P → ℝ, z' p = 0 ∧ (∀ q, q ≠ p → z' q = z q) ∧
        IsTailMipFeasible inst arcs bigM tConn x y d z' ∧
        (z p = 1 → tailMipObjective inst x y d z' < tailMipObjective inst x y d z)) ∧
      ((∀ z' : P → ℝ, IsTailMipFeasible inst arcs bigM tConn x y d z' →
        tailMipObjective inst x y d z ≤ tailMipObjective inst x y d z') → z p = 0) := by
  classical
  let z' : P → ℝ := fun q ↦ if q = p then 0 else z q
  have hFeas' : IsTailMipFeasible inst arcs bigM tConn x y d z' := by
    rcases (isTailMipFeasible_iff.mp hFeas) with ⟨hF, hA, hM, hT, hP⟩
    refine isTailMipFeasible_iff.mpr ⟨hF, hA, hM, hT, ?_⟩
    rw [isTailMipPaxBigM_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · by_cases hqp : q = p
      · simp only [z', hqp, ite_true]
        exact Optimization.isBinary_zero
      · simp only [z', hqp, ite_false]
        exact (isTailMipPaxBigM_iff.mp hP).1 q
    · by_cases hqp : q = p
      · subst hqp
        simp only [z', ite_true, mul_zero, sub_zero, ge_iff_le]
        exact ⟨hslk, by linarith, by linarith⟩
      · simpa [z', hqp] using (isTailMipPaxBigM_iff.mp hP).2 q
  have hlt : z p = 1 → tailMipObjective inst x y d z' < tailMipObjective inst x y d z := by
    intro hzp
    rw [tailMipObjective_def, tailMipObjective_def]
    have hdiff : ∑ q : P, z' q * (inst.pax q).missedCost <
        ∑ q : P, z q * (inst.pax q).missedCost := by
      refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨p, Finset.mem_univ p, ?_⟩
      · by_cases hqp : q = p
        · subst hqp
          simp only [z', ite_true, zero_mul, hzp, one_mul]
          exact hcost.le
        · simp [z', hqp]
      · simp only [z', ite_true, zero_mul, hzp, one_mul]
        exact hcost
    linarith
  refine ⟨⟨z', by simp [z'], fun q hqp ↦ by simp [z', hqp], hFeas', hlt⟩, fun hopt ↦ ?_⟩
  have hzbin := (isTailMipPaxBigM_iff.mp (isTailMipFeasible_iff.mp hFeas).2.2.2.2).1 p
  refine hzbin.eq_zero_of_ne_one fun hzp ↦ ?_
  linarith [hlt hzp, hopt z' hFeas']

end BigMExactness

/-! ### Literal `V`-Only Summation & Unbound Eq. (8) Discrepancy Counterexamples -/

section LiteralVOnly

variable {F T C M P : Type*}

/-- Literal reading of Eqs. (4)–(7) (`7_tail_mip.tex`, lines 34–46) when the inner
predecessor/successor summations in Eqs. (4) and (7) range only over activity nodes `V = F ⊕ M`
(omitting `sourceNode` and `sinkNode`), while Eqs. (5)–(6) keep the source/sink sums. -/
def LiteralVOnlyFlow [Fintype F] [Fintype T] [Fintype M]
    (arcs : (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → Prop)
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) (y : (F ⊕ M) → ℝ) : Prop := by
  classical
  exact
    (∀ (r : T) (v : F ⊕ M),
      (∑ u' ∈ Finset.univ.filter (fun u' : F ⊕ M ↦ arcs (Sum.inr u') (Sum.inr v)),
        x r (Sum.inr u') (Sum.inr v)) =
      (∑ v' ∈ Finset.univ.filter (fun v' : F ⊕ M ↦ arcs (Sum.inr v) (Sum.inr v')),
        x r (Sum.inr v) (Sum.inr v'))) ∧
    (∀ r : T,
      ∑ v ∈ Finset.univ.filter (fun v : F ⊕ M ↦ arcs Scheduling.sourceNode (Sum.inr v)),
        x r Scheduling.sourceNode (Sum.inr v) = 1) ∧
    (∀ r : T,
      ∑ u ∈ Finset.univ.filter (fun u : F ⊕ M ↦ arcs (Sum.inr u) Scheduling.sinkNode),
        x r (Sum.inr u) Scheduling.sinkNode = 1) ∧
    (∀ v : F ⊕ M,
      y v + ∑ r : T,
        ∑ u' ∈ Finset.univ.filter (fun u' : F ⊕ M ↦ arcs (Sum.inr u') (Sum.inr v)),
          x r (Sum.inr u') (Sum.inr v) = 1)

/-- Literal reading of Eq. (8) (`7_tail_mip.tex`, lines 50–54) when the free tail variable `r` is
universally quantified across all `r : T` rather than bound to `r = (inst.maint m).tail`. -/
def LiteralEq8Unbound [Fintype F] [Fintype M]
    (x : T → (Bool ⊕ (F ⊕ M)) → (Bool ⊕ (F ⊕ M)) → ℝ) : Prop :=
  ∀ (m : M) (r : T), ∑ u : Bool ⊕ (F ⊕ M), x r u (Sum.inr (Sum.inr m)) = 1

private def twoFlightInst : RecoveryInstance (Fin 2) (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
  { flight := fun f ↦ match f with
      | 0 => ⟨100, 200, 0, 1, 0, 0, false⟩ | 1 => ⟨240, 340, 1, 0, 0, 0, false⟩,
    tail := fun _ ↦ ⟨0, 0, 100, {0, 1}, 0, 0⟩, crew := fun c ↦ c.elim0,
    maint := fun m ↦ m.elim0, pax := fun p ↦ p.elim0, hub := 0, opCost := fun _ _ ↦ 100,
    reassignCost := fun _ _ ↦ 0, cancelCost := fun _ ↦ 1000, delayCost := fun _ _ ↦ 0,
    dMax := 180, tailTurnMin := fun _ ↦ 30, crewSameTailMin := 30, crewSwitchTailMin := 45,
    maxDutyDur := fun _ ↦ 600, minRestDur := fun _ ↦ 600, initTailOf := fun _ ↦ some 0 }

private def twoFlightChainArcs (u v : Bool ⊕ (Fin 2 ⊕ Fin 0)) : Prop :=
  (u = Scheduling.sourceNode ∧ v = Sum.inr (Sum.inl 0)) ∨
  (u = Sum.inr (Sum.inl 0) ∧ v = Sum.inr (Sum.inl 1)) ∨
  (u = Sum.inr (Sum.inl 1) ∧ v = Scheduling.sinkNode)

/-- Discrepancy counterexample on a 1-tail, 2-flight connection chain `s → f₀ → f₁ → t`: the
canonical chain flow satisfies `IsTailMipFeasible`, whereas `LiteralVOnlyFlow` forces the
connecting arc `f₀ → f₁` to vanish (`0 = 1` on any `IsTailMipFlow` or non-cancelled solution) and
forces both flights cancelled (`y f₀ = 1`, `y f₁ = 1`) despite unit boundary arcs `s → f₀` and
`f₁ → t`. -/
theorem exists_two_flight_chain_literalVOnly_infeasible :
    ∃ (inst : RecoveryInstance (Fin 2) (Fin 1) (Fin 0) (Fin 0) (Fin 0))
      (arcs : (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → Prop)
      (bigM : ℝ) (tConn : Fin 2 → Fin 2 → ℕ → ℝ)
      (x₀ : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ)
      (y₀ : (Fin 2 ⊕ Fin 0) → ℝ) (d₀ : Fin 2 → ℝ) (z₀ : Fin 0 → ℝ),
      IsTailMipFeasible inst arcs bigM tConn x₀ y₀ d₀ z₀ ∧
      ¬ LiteralVOnlyFlow arcs x₀ y₀ ∧
      (∀ (x : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ)
         (y : (Fin 2 ⊕ Fin 0) → ℝ),
        LiteralVOnlyFlow arcs x y →
        x 0 Scheduling.sourceNode (Sum.inr (Sum.inl 0)) = 1 ∧
        x 0 (Sum.inr (Sum.inl 1)) Scheduling.sinkNode = 1 ∧
        x 0 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) = 0 ∧
        y (Sum.inl 0) = 1 ∧ y (Sum.inl 1) = 1) ∧
      (∀ (x : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ)
         (y : (Fin 2 ⊕ Fin 0) → ℝ),
        (y (Sum.inl 0) = 0 ∨ y (Sum.inl 1) = 0 ∨ IsTailMipFlow arcs x) →
        ¬ LiteralVOnlyFlow arcs x y) := by
  classical
  let sched : RecoverySchedule (Fin 2) (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
    { cancelled := fun _ ↦ false, delay := fun _ ↦ 0, tailOf := fun _ ↦ some 0,
      crewOf := fun _ ↦ ∅, brokenConn := fun p ↦ p.elim0,
      tailSeq := fun _ ↦ [Sum.inl 0, Sum.inl 1], crewDuties := fun c ↦ c.elim0 }
  let tConn : Fin 2 → Fin 2 → ℕ → ℝ := fun _ _ _ ↦ 30
  let x₀ : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ :=
    fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
  let y₀ : (Fin 2 ⊕ Fin 0) → ℝ := fun v ↦ match v with
    | Sum.inl f => sched.cancelInd f
    | Sum.inr _ => 0
  have hFlow0 : IsTailMipFlow twoFlightChainArcs x₀ := by
    refine ⟨fun r u v ↦ ?_, fun r u v hne ↦ ?_, fun r ↦ ?_⟩
    · simp only [x₀, Scheduling.chainToFlow_snd]; exact Scheduling.isBinary_yOfChain _ u v
    · simp only [x₀, Scheduling.chainToFlow_snd] at hne
      have harc := Scheduling.yOfChain_eq_one_iff.mp
        ((Scheduling.isBinary_yOfChain (sched.tailSeq r) u v).eq_one_of_ne_zero hne)
      rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨a, rfl⟩
      · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨b, rfl⟩
        · exact (Scheduling.not_isChainArc_self (by simp [sched]) _ harc).elim
        · exact (Scheduling.sinkNode_ne_inr _
            (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)).elim
        · rw [Sum.inr.inj (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)]
          exact Or.inl ⟨rfl, rfl⟩
      · exact (Scheduling.not_isChainArc_sinkNode_left _ v harc).elim
      · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨b, rfl⟩
        · exact (Scheduling.not_isChainArc_sourceNode_right _ _ harc).elim
        · rw [Sum.inr.inj
            ((Scheduling.isChainArc_sinkNode_iff_of_ne_nil (by simp [sched])).mp harc)]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · obtain ⟨l₁, _, hl⟩ := Scheduling.isChainArc_inr_inr_iff.mp harc
          cases l₁ with
          | nil =>
            simp only [sched, List.nil_append, List.cons_append, List.cons.injEq] at hl
            rw [← hl.1, ← hl.2.1]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | cons _ l₁' => cases l₁' <;> simp [sched] at hl
    · simpa only [x₀, Scheduling.chainToFlow_snd] using
        (Scheduling.isImmediateFlow_xOfChain_yOfChain
          (by simp [sched] : (sched.tailSeq r).Nodup)).isPureArcFlow
  have hAssign0 : IsTailMipFlightAssign x₀ y₀ := by
    refine ⟨fun f ↦ by simp [y₀, RecoverySchedule.cancelInd_apply, sched],
      fun f ↦ ?_⟩
    rw [Fin.sum_univ_one]
    have hsum := (Scheduling.isImmediateFlow_xOfChain_yOfChain
      (by simp [sched] : (sched.tailSeq 0).Nodup)).sum_in_task (Sum.inl f)
    simp only [x₀, Scheduling.chainToFlow_snd] at hsum ⊢
    rw [hsum]
    fin_cases f <;> simp [y₀, RecoverySchedule.cancelInd_apply, sched]
  have hFeas : IsTailMipFeasible twoFlightInst twoFlightChainArcs 500 tConn x₀ y₀
      sched.delay sched.brokenInd := by
    refine isTailMipFeasible_iff.mpr ⟨hFlow0, hAssign0,
      ⟨fun m ↦ m.elim0, fun m ↦ m.elim0, fun m ↦ m.elim0⟩,
      ⟨fun f ↦ by simp [sched], fun f f' harc s ↦ ?_⟩, ⟨fun p ↦ p.elim0, fun p ↦ p.elim0⟩⟩
    rcases harc with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact (Scheduling.inr_ne_sourceNode _ h1).elim
    · obtain ⟨rfl⟩ := Sum.inl.inj (Sum.inr.inj h1)
      obtain ⟨rfl⟩ := Sum.inl.inj (Sum.inr.inj h2)
      have hact : ∑ r ∈ Finset.univ.filter (fun r : Fin 1 ↦ (twoFlightInst.tail r).subtype = s),
          x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) ≤ 1 := by
        calc ∑ r ∈ Finset.univ.filter (fun r : Fin 1 ↦ (twoFlightInst.tail r).subtype = s),
                x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1))
            ≤ ∑ r : Fin 1, x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) :=
              Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hFlow0.1 r _ _).nonneg
          _ = x₀ 0 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) := Fin.sum_univ_one _
          _ ≤ 1 := (hFlow0.1 0 _ _).le_one
      have hsub_nn : 0 ≤ 1 - ∑ r ∈ Finset.univ.filter (fun r : Fin 1 ↦ 0 = s),
          x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) := by
        have hsub' : 0 ≤ 1 - ∑ r ∈ Finset.univ.filter
            (fun r : Fin 1 ↦ (twoFlightInst.tail r).subtype = s),
            x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) := by linarith
        simpa [twoFlightInst] using hsub'
      have hmul : 0 ≤ 500 * (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin 1 ↦ 0 = s),
          x₀ r (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1))) :=
        mul_nonneg (by norm_num) hsub_nn
      simp only [twoFlightInst, sched, tConn, ge_iff_le, add_zero]
      norm_num at *
      linarith
    · exact (Scheduling.inr_ne_sinkNode _ h2).elim
  have hLitChar :
      ∀ (x : Fin 1 → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → (Bool ⊕ (Fin 2 ⊕ Fin 0)) → ℝ)
        (y : (Fin 2 ⊕ Fin 0) → ℝ),
      LiteralVOnlyFlow twoFlightChainArcs x y →
      x 0 Scheduling.sourceNode (Sum.inr (Sum.inl 0)) = 1 ∧
      x 0 (Sum.inr (Sum.inl 1)) Scheduling.sinkNode = 1 ∧
      x 0 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) = 0 ∧
      y (Sum.inl 0) = 1 ∧ y (Sum.inl 1) = 1 := by
    intro x y hlit
    rw [LiteralVOnlyFlow] at hlit; rcases hlit with ⟨h4, h5, h6, h7⟩
    have h01 : x 0 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) = 0 := by
      have h := h4 0 (Sum.inl 0); simp_rw [Finset.sum_filter] at h
      simpa [twoFlightChainArcs] using h.symm
    refine ⟨?_, ?_, h01, ?_, ?_⟩
    · have h := h5 0; rw [Finset.sum_filter] at h; simpa [twoFlightChainArcs] using h
    · have h := h6 0; rw [Finset.sum_filter] at h; simpa [twoFlightChainArcs] using h
    · have h := h7 (Sum.inl 0)
      rw [Fin.sum_univ_one, Finset.sum_filter] at h; simpa [twoFlightChainArcs] using h
    · have h := h7 (Sum.inl 1)
      rw [Fin.sum_univ_one, Finset.sum_filter] at h
      simpa [twoFlightChainArcs, h01, add_zero] using h
  refine ⟨twoFlightInst, twoFlightChainArcs, 500, tConn, x₀, y₀, sched.delay, sched.brokenInd,
    hFeas, fun hlit ↦ by
      have := (hLitChar x₀ y₀ hlit).2.2.2.1
      simp [y₀, RecoverySchedule.cancelInd_apply, sched] at this,
    hLitChar, fun x y hbad hlit ↦ ?_⟩
  obtain ⟨hsrc, _, h01, _, _⟩ := hLitChar x y hlit
  rcases hbad with hy0_zero | hy1_zero | hflow
  · linarith [(hLitChar x y hlit).2.2.2.1]
  · linarith [(hLitChar x y hlit).2.2.2.2]
  · have hPure := (isTailMipFlow_iff.mp hflow).2.2 0
    have hSupp := (isTailMipFlow_iff.mp hflow).2.1
    have hbal := (Scheduling.isPureArcFlow_iff.mp hPure).2.2.2.2.2 (Sum.inl 0)
    have h0out : ∑ v : Bool ⊕ (Fin 2 ⊕ Fin 0), x 0 (Sum.inr (Sum.inl 0)) v = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨b, rfl⟩
      · exact (Scheduling.isPureArcFlow_iff.mp hPure).2.1 _
      · by_contra hne; have := hSupp 0 _ _ hne; simp [twoFlightChainArcs] at this
      · rcases b with f' | m'
        · fin_cases f'
          · by_contra hne; have := hSupp 0 _ _ hne; simp [twoFlightChainArcs] at this
          · exact h01
        · exact m'.elim0
    have h0in : ∑ u : Bool ⊕ (Fin 2 ⊕ Fin 0), x 0 u (Sum.inr (Sum.inl 0)) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Scheduling.sourceNode)]
      rw [Finset.sum_eq_zero (fun u hu ↦ by
        by_contra hne
        rcases hSupp 0 _ _ hne with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Finset.ne_of_mem_erase hu rfl
        · simp at h2
        · simp at h2), add_zero, hsrc]
    linarith

private lemma singleton_chain_arc_support {J : Type*} (a : J) (u v : Bool ⊕ J)
    (harc : Scheduling.IsChainArc [a] u v) :
    (u = Scheduling.sourceNode ∧ v = Sum.inr a) ∨
      (u = Sum.inr a ∧ v = Scheduling.sinkNode) := by
  rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨x, rfl⟩
  · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨y, rfl⟩
    · exact (Scheduling.not_isChainArc_self (List.nodup_singleton a) _ harc).elim
    · exact (Scheduling.sinkNode_ne_inr a
        (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)).elim
    · rw [Sum.inr.inj (Scheduling.isChainArc_sourceNode_cons_iff.mp harc)]
      exact Or.inl ⟨rfl, rfl⟩
  · exact (Scheduling.not_isChainArc_sinkNode_left [a] v harc).elim
  · rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨y, rfl⟩
    · exact (Scheduling.not_isChainArc_sourceNode_right [a] _ harc).elim
    · have hlast := Sum.inr.inj
        ((Scheduling.isChainArc_sinkNode_iff_of_ne_nil (List.cons_ne_nil a [])).mp harc)
      rw [hlast]; exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨_, hi, _, _⟩ := Scheduling.isChainArc_inr_inr_iff_getElem.mp harc
      simp at hi

/-- Discrepancy counterexample on a 1-tail, 1-maintenance chain `s → m₀ → t`: the canonical
path flow satisfies `IsTailMipFeasible`, whereas no `(x, y)` at all satisfies `LiteralVOnlyFlow`
together with `y (Sum.inr 0) = 0` (`0 = 1`). -/
theorem exists_maintenance_chain_literalVOnly_infeasible :
    ∃ (inst : RecoveryInstance (Fin 0) (Fin 1) (Fin 0) (Fin 1) (Fin 0))
      (arcs : (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → Prop)
      (bigM : ℝ) (tConn : Fin 0 → Fin 0 → ℕ → ℝ)
      (x₀ : Fin 1 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ)
      (y₀ : (Fin 0 ⊕ Fin 1) → ℝ) (d₀ : Fin 0 → ℝ) (z₀ : Fin 0 → ℝ),
      IsTailMipFeasible inst arcs bigM tConn x₀ y₀ d₀ z₀ ∧
      ∀ (x : Fin 1 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ)
        (y : (Fin 0 ⊕ Fin 1) → ℝ),
        y (Sum.inr 0) = 0 → ¬ LiteralVOnlyFlow arcs x y := by
  classical
  let inst : RecoveryInstance (Fin 0) (Fin 1) (Fin 0) (Fin 1) (Fin 0) :=
    { flight := fun f ↦ f.elim0, tail := fun _ ↦ ⟨0, 0, 100, {0}, 0, 0⟩,
      crew := fun c ↦ c.elim0, maint := fun _ ↦ ⟨0, 100, 160, 0, false⟩,
      pax := fun p ↦ p.elim0, hub := 0, opCost := fun f _ ↦ f.elim0,
      reassignCost := fun f _ ↦ f.elim0, cancelCost := fun f ↦ f.elim0,
      delayCost := fun f _ ↦ f.elim0, dMax := 180, tailTurnMin := fun _ ↦ 30,
      crewSameTailMin := 30, crewSwitchTailMin := 45, maxDutyDur := fun _ ↦ 600,
      minRestDur := fun _ ↦ 600, initTailOf := fun f ↦ f.elim0 }
  let arcs : (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → Prop := fun u v ↦
    (u = Scheduling.sourceNode ∧ v = Sum.inr (Sum.inr 0)) ∨
    (u = Sum.inr (Sum.inr 0) ∧ v = Scheduling.sinkNode)
  let sched : RecoverySchedule (Fin 0) (Fin 1) (Fin 0) (Fin 1) (Fin 0) :=
    { cancelled := fun f ↦ f.elim0, delay := fun f ↦ f.elim0, tailOf := fun f ↦ f.elim0,
      crewOf := fun f ↦ f.elim0, brokenConn := fun p ↦ p.elim0,
      tailSeq := fun _ ↦ [Sum.inr 0], crewDuties := fun c ↦ c.elim0 }
  let tConn : Fin 0 → Fin 0 → ℕ → ℝ := fun f ↦ f.elim0
  let x₀ : Fin 1 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ :=
    fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
  let y₀ : (Fin 0 ⊕ Fin 1) → ℝ := fun v ↦ match v with
    | Sum.inl f => sched.cancelInd f
    | Sum.inr _ => 0
  have hFeas : IsTailMipFeasible inst arcs 500 tConn x₀ y₀ sched.delay sched.brokenInd := by
    refine isTailMipFeasible_iff.mpr ⟨?_, ⟨fun f ↦ f.elim0, fun f ↦ f.elim0⟩,
      ⟨fun _ ↦ rfl, fun m ↦ ?_, fun m ↦ ?_⟩,
      ⟨fun f ↦ f.elim0, fun f ↦ f.elim0⟩, ⟨fun p ↦ p.elim0, fun p ↦ p.elim0⟩⟩
    · refine ⟨fun r u v ↦ ?_, fun r u v hne ↦ ?_, fun r ↦ ?_⟩
      · simp only [x₀, Scheduling.chainToFlow_snd]; exact Scheduling.isBinary_yOfChain _ u v
      · simp only [x₀, Scheduling.chainToFlow_snd] at hne
        have harc := Scheduling.yOfChain_eq_one_iff.mp
          ((Scheduling.isBinary_yOfChain (sched.tailSeq r) u v).eq_one_of_ne_zero hne)
        exact singleton_chain_arc_support (Sum.inr 0) u v harc
      · simpa only [x₀, Scheduling.chainToFlow_snd] using
          (Scheduling.isImmediateFlow_xOfChain_yOfChain
            (by simp [sched] : (sched.tailSeq r).Nodup)).isPureArcFlow
    · have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      rw [Fin.sum_univ_one]
      have hsum := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [sched] : (sched.tailSeq 0).Nodup)).sum_in_task (Sum.inr 0)
      simp only [x₀, Scheduling.chainToFlow_snd, y₀] at hsum ⊢
      rw [hsum, Scheduling.xOfChain_eq_one_iff.mpr (by simp [sched]), zero_add]
    · have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      have hsum := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [sched] : (sched.tailSeq 0).Nodup)).sum_in_task (Sum.inr 0)
      simp only [inst, x₀, Scheduling.chainToFlow_snd] at hsum ⊢
      rw [hsum, Scheduling.xOfChain_eq_one_iff.mpr (by simp [sched])]
  refine ⟨inst, arcs, 500, tConn, x₀, y₀, sched.delay, sched.brokenInd, hFeas, ?_⟩
  intro x y hy0 hlit
  rw [LiteralVOnlyFlow] at hlit
  have h7 := hlit.2.2.2 (Sum.inr 0)
  rw [Fin.sum_univ_one, Finset.sum_filter] at h7
  simp [arcs, hy0] at h7

/-- On a 1-tail, 1-flight connection network `s → f₀ → t`, the canonical path flow with `y f₀ = 0`
satisfies `IsTailMipFeasible`, whereas any solution to `LiteralVOnlyFlow` satisfies
`x 0 sourceNode (Sum.inr (Sum.inl 0)) = 1` and yet is forced to set `y (Sum.inl 0) = 1`. -/
theorem exists_one_flight_literalVOnly_forces_cancel :
    ∃ (inst : RecoveryInstance (Fin 1) (Fin 1) (Fin 0) (Fin 0) (Fin 0))
      (arcs : (Bool ⊕ (Fin 1 ⊕ Fin 0)) → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → Prop)
      (bigM : ℝ) (tConn : Fin 1 → Fin 1 → ℕ → ℝ)
      (x₀ : Fin 1 → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → ℝ)
      (y₀ : (Fin 1 ⊕ Fin 0) → ℝ) (d₀ : Fin 1 → ℝ) (z₀ : Fin 0 → ℝ),
      IsTailMipFeasible inst arcs bigM tConn x₀ y₀ d₀ z₀ ∧
      y₀ (Sum.inl 0) = 0 ∧
      ∀ (x : Fin 1 → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → ℝ)
        (y : (Fin 1 ⊕ Fin 0) → ℝ),
        LiteralVOnlyFlow arcs x y →
        x 0 Scheduling.sourceNode (Sum.inr (Sum.inl 0)) = 1 ∧ y (Sum.inl 0) = 1 := by
  classical
  let inst : RecoveryInstance (Fin 1) (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
    { flight := fun _ ↦ ⟨100, 200, 0, 0, 0, 0, false⟩, tail := fun _ ↦ ⟨0, 0, 100, {0}, 0, 0⟩,
      crew := fun c ↦ c.elim0, maint := fun m ↦ m.elim0, pax := fun p ↦ p.elim0, hub := 0,
      opCost := fun _ _ ↦ 100, reassignCost := fun _ _ ↦ 0, cancelCost := fun _ ↦ 1000,
      delayCost := fun _ _ ↦ 0, dMax := 180, tailTurnMin := fun _ ↦ 30, crewSameTailMin := 30,
      crewSwitchTailMin := 45, maxDutyDur := fun _ ↦ 600, minRestDur := fun _ ↦ 600,
      initTailOf := fun _ ↦ some 0 }
  let arcs : (Bool ⊕ (Fin 1 ⊕ Fin 0)) → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → Prop := fun u v ↦
    (u = Scheduling.sourceNode ∧ v = Sum.inr (Sum.inl 0)) ∨
    (u = Sum.inr (Sum.inl 0) ∧ v = Scheduling.sinkNode)
  let sched : RecoverySchedule (Fin 1) (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
    { cancelled := fun _ ↦ false, delay := fun _ ↦ 0, tailOf := fun _ ↦ some 0,
      crewOf := fun _ ↦ ∅, brokenConn := fun p ↦ p.elim0,
      tailSeq := fun _ ↦ [Sum.inl 0], crewDuties := fun c ↦ c.elim0 }
  let tConn : Fin 1 → Fin 1 → ℕ → ℝ := fun _ _ _ ↦ 30
  let x₀ : Fin 1 → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → (Bool ⊕ (Fin 1 ⊕ Fin 0)) → ℝ :=
    fun r ↦ (Scheduling.chainToFlow (sched.tailSeq r)).2
  let y₀ : (Fin 1 ⊕ Fin 0) → ℝ := fun v ↦ match v with
    | Sum.inl f => sched.cancelInd f
    | Sum.inr _ => 0
  have hFeas : IsTailMipFeasible inst arcs 500 tConn x₀ y₀ sched.delay sched.brokenInd := by
    refine isTailMipFeasible_iff.mpr ⟨?_, ?_,
      ⟨fun m ↦ m.elim0, fun m ↦ m.elim0, fun m ↦ m.elim0⟩,
      ⟨fun f ↦ by simp [sched], fun f f' harc s ↦ ?_⟩, ⟨fun p ↦ p.elim0, fun p ↦ p.elim0⟩⟩
    · refine ⟨fun r u v ↦ ?_, fun r u v hne ↦ ?_, fun r ↦ ?_⟩
      · simp only [x₀, Scheduling.chainToFlow_snd]; exact Scheduling.isBinary_yOfChain _ u v
      · simp only [x₀, Scheduling.chainToFlow_snd] at hne
        have harc := Scheduling.yOfChain_eq_one_iff.mp
          ((Scheduling.isBinary_yOfChain (sched.tailSeq r) u v).eq_one_of_ne_zero hne)
        exact singleton_chain_arc_support (Sum.inl 0) u v harc
      · simpa only [x₀, Scheduling.chainToFlow_snd] using
          (Scheduling.isImmediateFlow_xOfChain_yOfChain
            (by simp [sched] : (sched.tailSeq r).Nodup)).isPureArcFlow
    · refine ⟨fun f ↦ by simp [y₀, RecoverySchedule.cancelInd_apply, sched],
        fun f ↦ ?_⟩
      have hf0 : f = 0 := Subsingleton.elim f 0
      subst hf0
      rw [Fin.sum_univ_one]
      have hsum := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [sched] : (sched.tailSeq 0).Nodup)).sum_in_task (Sum.inl 0)
      simp only [x₀, Scheduling.chainToFlow_snd, y₀, RecoverySchedule.cancelInd_apply] at hsum ⊢
      rw [hsum, Scheduling.xOfChain_eq_one_iff.mpr (by simp [sched])]
      simp [sched]
    · rcases harc with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (Scheduling.inr_ne_sourceNode _ h1).elim
      · exact (Scheduling.inr_ne_sinkNode _ h2).elim
  refine ⟨inst, arcs, 500, tConn, x₀, y₀, sched.delay, sched.brokenInd, hFeas,
    by simp [y₀, RecoverySchedule.cancelInd_apply, sched], ?_⟩
  intro x y hlit
  rw [LiteralVOnlyFlow] at hlit
  refine ⟨?_, ?_⟩
  · have h5 := hlit.2.1 0; rw [Finset.sum_filter] at h5; simpa [arcs] using h5
  · have h7 := hlit.2.2.2 (Sum.inl 0)
    rw [Fin.sum_univ_one, Finset.sum_filter] at h7; simpa [arcs] using h7

/-- Discrepancy counterexample on a 2-tail, 1-maintenance instance: a feasible solution
`(x₀, y₀, d₀, z₀)` exists under `IsTailMipFeasible`, whereas no `(x, y)` satisfies
`IsTailMipMaintenance` together with `LiteralEq8Unbound` (`0 + 2 = 1`). -/
theorem exists_literalEq8Unbound_infeasible :
    ∃ (inst : RecoveryInstance (Fin 0) (Fin 2) (Fin 0) (Fin 1) (Fin 0))
      (arcs : (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → Prop)
      (bigM : ℝ) (tConn : Fin 0 → Fin 0 → ℕ → ℝ)
      (x₀ : Fin 2 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ)
      (y₀ : (Fin 0 ⊕ Fin 1) → ℝ) (d₀ : Fin 0 → ℝ) (z₀ : Fin 0 → ℝ),
      IsTailMipFeasible inst arcs bigM tConn x₀ y₀ d₀ z₀ ∧
      ∀ (x : Fin 2 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ)
        (y : (Fin 0 ⊕ Fin 1) → ℝ),
        IsTailMipMaintenance inst x y → ¬ LiteralEq8Unbound x := by
  classical
  let inst : RecoveryInstance (Fin 0) (Fin 2) (Fin 0) (Fin 1) (Fin 0) :=
    { flight := fun f ↦ f.elim0, tail := fun _ ↦ ⟨0, 0, 100, {0}, 0, 0⟩,
      crew := fun c ↦ c.elim0, maint := fun _ ↦ ⟨0, 100, 160, 0, false⟩,
      pax := fun p ↦ p.elim0, hub := 0, opCost := fun f _ ↦ f.elim0,
      reassignCost := fun f _ ↦ f.elim0, cancelCost := fun f ↦ f.elim0,
      delayCost := fun f _ ↦ f.elim0, dMax := 180, tailTurnMin := fun _ ↦ 30,
      crewSameTailMin := 30, crewSwitchTailMin := 45, maxDutyDur := fun _ ↦ 600,
      minRestDur := fun _ ↦ 600, initTailOf := fun f ↦ f.elim0 }
  let arcs : (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → Prop := fun u v ↦
    (u = Scheduling.sourceNode ∧ v = Scheduling.sinkNode) ∨
    (u = Scheduling.sourceNode ∧ v = Sum.inr (Sum.inr 0)) ∨
    (u = Sum.inr (Sum.inr 0) ∧ v = Scheduling.sinkNode)
  let seq : Fin 2 → List (Fin 0 ⊕ Fin 1) := fun r ↦ if r = 0 then [Sum.inr 0] else []
  let x₀ : Fin 2 → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → (Bool ⊕ (Fin 0 ⊕ Fin 1)) → ℝ :=
    fun r ↦ (Scheduling.chainToFlow (seq r)).2
  let y₀ : (Fin 0 ⊕ Fin 1) → ℝ := fun _ ↦ 0
  have hFeas : IsTailMipFeasible inst arcs 500 (fun f ↦ f.elim0) x₀ y₀
      (fun f ↦ f.elim0) (fun p ↦ p.elim0) := by
    refine isTailMipFeasible_iff.mpr ⟨?_, ⟨fun f ↦ f.elim0, fun f ↦ f.elim0⟩,
      ⟨fun _ ↦ rfl, fun m ↦ ?_, fun m ↦ ?_⟩,
      ⟨fun f ↦ f.elim0, fun f ↦ f.elim0⟩, ⟨fun p ↦ p.elim0, fun p ↦ p.elim0⟩⟩
    · refine ⟨fun r u v ↦ ?_, fun r u v hne ↦ ?_, fun r ↦ ?_⟩
      · simp only [x₀, Scheduling.chainToFlow_snd]; exact Scheduling.isBinary_yOfChain _ u v
      · simp only [x₀, Scheduling.chainToFlow_snd] at hne
        have harc := Scheduling.yOfChain_eq_one_iff.mp
          ((Scheduling.isBinary_yOfChain (seq r) u v).eq_one_of_ne_zero hne)
        have hr01 : r = 0 ∨ r = 1 := by fin_cases r <;> simp
        rcases hr01 with rfl | rfl
        · simp only [seq, ↓reduceIte] at harc
          rcases singleton_chain_arc_support (Sum.inr 0) u v harc with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · simp only [seq] at harc
          exact Or.inl (Scheduling.isChainArc_nil_iff.mp harc)
      · have hnd : (seq r).Nodup := by fin_cases r <;> simp [seq]
        simpa only [x₀, Scheduling.chainToFlow_snd] using
          (Scheduling.isImmediateFlow_xOfChain_yOfChain hnd).isPureArcFlow
    · have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      rw [Fin.sum_univ_two]
      have h0 := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [seq] : (seq 0).Nodup)).sum_in_task (Sum.inr 0)
      have h1 := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [seq] : (seq 1).Nodup)).sum_in_task (Sum.inr 0)
      simp only [x₀, Scheduling.chainToFlow_snd, y₀] at h0 h1 ⊢
      rw [h0, h1, Scheduling.xOfChain_eq_one_iff.mpr (by simp [seq]),
        Scheduling.xOfChain_eq_zero_iff.mpr (by simp [seq])]
      norm_num
    · have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      have h0 := (Scheduling.isImmediateFlow_xOfChain_yOfChain
        (by simp [seq] : (seq 0).Nodup)).sum_in_task (Sum.inr 0)
      simp only [inst, x₀, Scheduling.chainToFlow_snd] at h0 ⊢
      rw [h0, Scheduling.xOfChain_eq_one_iff.mpr (by simp [seq])]
  refine ⟨inst, arcs, 500, fun f ↦ f.elim0, x₀, y₀, fun f ↦ f.elim0, fun p ↦ p.elim0, hFeas, ?_⟩
  intro x y hMaint hUnb
  have hy0 := (isTailMipMaintenance_iff.mp hMaint).1 0
  have hm := (isTailMipMaintenance_iff.mp hMaint).2.1 0
  rw [hy0, zero_add, Fin.sum_univ_two, hUnb 0 0, hUnb 0 1] at hm
  norm_num at hm

end LiteralVOnly

end Papers.arxiv_2505_04274
