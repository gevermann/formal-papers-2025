module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20889.Formulation
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IP Decomposition Subproblem (`SubProblemIP`) and Deterministic Equivalent (`DetEq`)

Formalization of the integer-programming subproblem `\label{SubProblemIP}` and the deterministic
equivalent formulations `\label{Deterministic}` (both MTZ and SCF variants), together with
counterexamples showing exact discrepancies in the published formulas and proofs that the repaired
formulations are equivalent to CC-PMSP feasibility under standard Lean axioms.

## Main declarations

- **Subproblem IP**: `MachineSchedulingProblem.IsLiteralSubproblemIPFeasible`,
  `MachineSchedulingProblem.IsRepairedSubproblemIPFeasible`,
  `MachineSchedulingProblem.isRepairedSubproblemIPFeasible_one_iff`,
  `MachineSchedulingProblem.exists_isRepairedSubproblemIPFeasible_zero`,
  `emptyMachine_fails_literalSubproblemIP`,
  `literalSubproblemIP_rejects_feasible_singleJob`.
- **Deterministic equivalent (`DetEq`)**: `MachineSchedulingProblem.IsLiteralDetEqMTZFeasible`,
  `MachineSchedulingProblem.IsLiteralDetEqSCFFeasible`,
  `MachineSchedulingProblem.IsRepairedDetEqMTZFeasible`,
  `MachineSchedulingProblem.IsRepairedDetEqSCFFeasible`,
  `MachineSchedulingProblem.isWeightedCCPFeasible_iff_exists_repairedDetEqSCF`,
  `MachineSchedulingProblem.isWeightedCCPFeasible_iff_exists_repairedDetEqMTZ`,
  `literalDetEqMTZ_rejects_feasible_uncoupled_z`,
  `literalDetEqSCF_accepts_infeasible_negative_source_flow`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex`.
- `sections-appendix.tex` (`\label{A:DeterministicModel}`,
  `\label{SCFConstr:1}`–`\label{SCFConstr:3}`).

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in `\label{SubProblemIP}` (dummy
summations excluding `0` and upper bound `T - t_j^\omega`) and `\label{Deterministic}`
(uncoupled `z^\omega` and `\label{SCFConstr:3}` excluding `0`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff)

section IPFormulations
variable {J M Ω : Type*}

namespace MachineSchedulingProblem

/-- Literal published IP subproblem `(SubProblemIP)` constraints (`sections-body.tex`). Notice
that the dummy source/sink degree sums run only over `J`
(omitting `none`) and the big-`M` arc bound uses `P.avail - exec` instead of `P.avail`. -/
def IsLiteralSubproblemIPFeasible [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) (y u : Option J → Option J → ℝ) (z : ℝ) : Prop :=
  (∀ u' v' : Option J, IsBinary (y u' v')) ∧
  (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
  (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
  (∑ k : J, y none (some k) = 1) ∧
  (∑ j : J, y (some j) none = 1) ∧
  (∀ j : J, y (some j) (some j) = 0) ∧
  (∀ a b : Option J,
    u a b - y a b * (P.avail - Option.elim a 0 (P.execTime ω)) ≤ P.bigM * (1 - z)) ∧
  (∀ j : J,
    (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
      ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
  (∀ a b : Option J, 0 ≤ u a b) ∧
  IsBinary z

lemma isLiteralSubproblemIPFeasible_def [Fintype J] (P : MachineSchedulingProblem J M Ω)
    (ω : Ω) (x : J → M → ℝ) (m : M) (y u : Option J → Option J → ℝ) (z : ℝ) :
    P.IsLiteralSubproblemIPFeasible ω x m y u z =
      ((∀ u' v' : Option J, IsBinary (y u' v')) ∧
        (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
        (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
        (∑ k : J, y none (some k) = 1) ∧
        (∑ j : J, y (some j) none = 1) ∧
        (∀ j : J, y (some j) (some j) = 0) ∧
        (∀ a b : Option J,
          u a b - y a b * (P.avail - Option.elim a 0 (P.execTime ω)) ≤ P.bigM * (1 - z)) ∧
        (∀ j : J,
          (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
            ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, 0 ≤ u a b) ∧
        IsBinary z) := rfl

@[simp, grind =]
theorem isLiteralSubproblemIPFeasible_iff [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} {y u : Option J → Option J → ℝ} {z : ℝ} :
    P.IsLiteralSubproblemIPFeasible ω x m y u z ↔
      (∀ u' v' : Option J, IsBinary (y u' v')) ∧
        (∀ j : J, ∑ k : Option J, y (some j) k = x j m) ∧
        (∀ k : J, ∑ j : Option J, y j (some k) = x k m) ∧
        (∑ k : J, y none (some k) = 1) ∧
        (∑ j : J, y (some j) none = 1) ∧
        (∀ j : J, y (some j) (some j) = 0) ∧
        (∀ a b : Option J,
          u a b - y a b * (P.avail - Option.elim a 0 (P.execTime ω)) ≤ P.bigM * (1 - z)) ∧
        (∀ j : J,
          (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
            ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, 0 ≤ u a b) ∧
        IsBinary z := Iff.rfl

/-- Repaired IP subproblem `(SubProblemIP)`: dummy sums run over `Option J` (`J ∪ {0}`) and
the big-`M` arc limit uses `P.avail * y a b`. -/
def IsRepairedSubproblemIPFeasible [Fintype J] (P : MachineSchedulingProblem J M Ω) (ω : Ω)
    (x : J → M → ℝ) (m : M) (y u : Option J → Option J → ℝ) (z : ℝ) : Prop :=
  IsSubproblemY x y m ∧
  (∀ j : J,
    (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
      ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
  (∀ a b : Option J, u a b ≤ P.avail * y a b + P.bigM * (1 - z)) ∧
  (∀ a b : Option J, 0 ≤ u a b) ∧
  IsBinary z

lemma isRepairedSubproblemIPFeasible_def [Fintype J] (P : MachineSchedulingProblem J M Ω)
    (ω : Ω) (x : J → M → ℝ) (m : M) (y u : Option J → Option J → ℝ) (z : ℝ) :
    P.IsRepairedSubproblemIPFeasible ω x m y u z =
      (IsSubproblemY x y m ∧
        (∀ j : J,
          (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
            ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, u a b ≤ P.avail * y a b + P.bigM * (1 - z)) ∧
        (∀ a b : Option J, 0 ≤ u a b) ∧
        IsBinary z) := rfl

@[simp, grind =]
theorem isRepairedSubproblemIPFeasible_iff [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} {y u : Option J → Option J → ℝ} {z : ℝ} :
    P.IsRepairedSubproblemIPFeasible ω x m y u z ↔
      IsSubproblemY x y m ∧
        (∀ j : J,
          (∑ k : Option J, u (some j) k) - (∑ k : Option J, u k (some j)) =
            ∑ k : Option J, y (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
        (∀ a b : Option J, u a b ≤ P.avail * y a b + P.bigM * (1 - z)) ∧
        (∀ a b : Option J, 0 ≤ u a b) ∧
        IsBinary z := Iff.rfl

/-- At `z = 1`, repaired IP subproblem feasibility is equivalent to SCF subproblem feasibility. -/
theorem isRepairedSubproblemIPFeasible_one_iff [Fintype J] {P : MachineSchedulingProblem J M Ω}
    {ω : Ω} {x : J → M → ℝ} {m : M} :
    (∃ y u : Option J → Option J → ℝ, P.IsRepairedSubproblemIPFeasible ω x m y u 1) ↔
      P.IsMachineSCFScheduleFeasible ω x m := by
  simp only [isRepairedSubproblemIPFeasible_iff, sub_self, mul_zero, add_zero, isBinary_one,
    and_true, isMachineSCFScheduleFeasible_iff, isSCFSubproblem_iff]

/-- Under nonnegativity, strict step positivity, and big-`M` dominance over sequences of `{j |
x j m = 1}`, the `z = 0` branch of the repaired IP subproblem is always feasible. -/
theorem exists_isRepairedSubproblemIPFeasible_zero [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : 0 ≤ P.bigM)
    (hbound : ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ x j m = 1) →
      seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail + P.bigM) :
    ∃ y u : Option J → Option J → ℝ, P.IsRepairedSubproblemIPFeasible ω x m y u 0 := by
  classical
  let P' : MachineSchedulingProblem J M Ω := { P with avail := P.avail + P.bigM }
  let L : List J := (Finset.univ.filter fun j : J ↦ x j m = 1).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLmem : ∀ j : J, j ∈ L ↔ x j m = 1 := fun j ↦ by simp [L]
  have hseq : P'.IsMachineSeqFeasible ω x m := ⟨L, hLnodup, hLmem, hbound L hLnodup hLmem⟩
  obtain ⟨y, u, hy, hu⟩ := (isMachineSCFScheduleFeasible_iff_seq (P := P') hx
    (add_nonneg hT hM) ht hd hpos).mpr hseq
  refine ⟨y, u, hy, hu.1, fun a b ↦ ?_, hu.2.2, isBinary_zero⟩
  have h1 : u a b ≤ (P.avail + P.bigM) * y a b := hu.2.1 a b
  have hybin : IsBinary (y a b) := (isSubproblemY_iff.mp hy).1 a b
  have hle1 : y a b ≤ 1 := hybin.le_one
  have hm : P.bigM * y a b ≤ P.bigM * (1 - 0) := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hle1 hM
  linarith

/-- Any valid binary assignment admits a feasible `(y, u, z)` tuple in the repaired IP subproblem
under standard positivity and big-`M` assumptions. -/
theorem exists_isRepairedSubproblemIPFeasible [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : 0 ≤ P.bigM)
    (hbound : ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ x j m = 1) →
      seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail + P.bigM) :
    ∃ (y u : Option J → Option J → ℝ) (z : ℝ),
      P.IsRepairedSubproblemIPFeasible ω x m y u z := by
  obtain ⟨y, u, h0⟩ :=
    P.exists_isRepairedSubproblemIPFeasible_zero hx hT ht hd hpos hM hbound
  exact ⟨y, u, 0, h0⟩

/-- Literal deterministic equivalent model `(DetEq)` with MTZ constraints
(`sections-appendix.tex`).
Notice `z^ω` is uncoupled from the MTZ constraints. -/
def IsLiteralDetEqMTZFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y : M → Ω → Option J → Option J → ℝ) (v : M → Ω → Option J → ℝ) : Prop :=
  P.IsMasterPairFeasible x z ∧
  ∀ (m : M) (ω : Ω), IsSubproblemY x (y m ω) m ∧ P.IsMTZSubproblem ω (y m ω) (v m ω)

lemma isLiteralDetEqMTZFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y : M → Ω → Option J → Option J → ℝ) (v : M → Ω → Option J → ℝ) :
    P.IsLiteralDetEqMTZFeasible x z y v =
      (P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω), IsSubproblemY x (y m ω) m ∧ P.IsMTZSubproblem ω (y m ω) (v m ω)) :=
  rfl

@[simp, grind =]
theorem isLiteralDetEqMTZFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    {y : M → Ω → Option J → Option J → ℝ} {v : M → Ω → Option J → ℝ} :
    P.IsLiteralDetEqMTZFeasible x z y v ↔
      P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω), IsSubproblemY x (y m ω) m ∧ P.IsMTZSubproblem ω (y m ω) (v m ω) :=
  Iff.rfl

/-- Literal deterministic equivalent model `(DetEq)` with SCF constraints
(`sections-appendix.tex`, `\label{SCFConstr:1}`–`\label{SCFConstr:3}`).
Notice `z^ω` is uncoupled from the SCF constraints and nonnegativity omits `none`. -/
def IsLiteralDetEqSCFFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y u : M → Ω → Option J → Option J → ℝ) : Prop :=
  P.IsMasterPairFeasible x z ∧
  ∀ (m : M) (ω : Ω),
    IsSubproblemY x (y m ω) m ∧
    (∀ a b : Option J, u m ω a b ≤ P.avail * y m ω a b) ∧
    (∀ j : J,
      (∑ k : Option J, u m ω (some j) k) - (∑ k : Option J, u m ω k (some j)) =
        ∑ k : Option J, y m ω (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
    (∀ j k : J, 0 ≤ u m ω (some j) (some k))

lemma isLiteralDetEqSCFFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y u : M → Ω → Option J → Option J → ℝ) :
    P.IsLiteralDetEqSCFFeasible x z y u =
      (P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω),
          IsSubproblemY x (y m ω) m ∧
          (∀ a b : Option J, u m ω a b ≤ P.avail * y m ω a b) ∧
          (∀ j : J,
            (∑ k : Option J, u m ω (some j) k) - (∑ k : Option J, u m ω k (some j)) =
              ∑ k : Option J, y m ω (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
          (∀ j k : J, 0 ≤ u m ω (some j) (some k))) := rfl

@[simp, grind =]
theorem isLiteralDetEqSCFFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    {y u : M → Ω → Option J → Option J → ℝ} :
    P.IsLiteralDetEqSCFFeasible x z y u ↔
      P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω),
          IsSubproblemY x (y m ω) m ∧
          (∀ a b : Option J, u m ω a b ≤ P.avail * y m ω a b) ∧
          (∀ j : J,
            (∑ k : Option J, u m ω (some j) k) - (∑ k : Option J, u m ω k (some j)) =
              ∑ k : Option J, y m ω (some j) k * (P.execTime ω j + P.setupTime ω j k)) ∧
          (∀ j k : J, 0 ≤ u m ω (some j) (some k)) := Iff.rfl

/-- Repaired deterministic equivalent model `(DetEq)` with SCF constraints: scenario time limits
are gated by `P.bigM * (1 - z ω)` and flow nonnegativity holds over `Option J × Option J`. -/
def IsRepairedDetEqSCFFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y u : M → Ω → Option J → Option J → ℝ) : Prop :=
  P.IsMasterPairFeasible x z ∧
  ∀ (m : M) (ω : Ω), P.IsRepairedSubproblemIPFeasible ω x m (y m ω) (u m ω) (z ω)

lemma isRepairedDetEqSCFFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y u : M → Ω → Option J → Option J → ℝ) :
    P.IsRepairedDetEqSCFFeasible x z y u =
      (P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω), P.IsRepairedSubproblemIPFeasible ω x m (y m ω) (u m ω) (z ω)) := rfl

@[simp, grind =]
theorem isRepairedDetEqSCFFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    {y u : M → Ω → Option J → Option J → ℝ} :
    P.IsRepairedDetEqSCFFeasible x z y u ↔
      P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω), P.IsRepairedSubproblemIPFeasible ω x m (y m ω) (u m ω) (z ω) := Iff.rfl

/-- Repaired deterministic equivalent model `(DetEq)` with MTZ constraints: scenario potential
bounds `v^{mω}_a ≤ T + M(1 - z^ω)` and `(MTZConstr:2)` big-`M` terms are activated by `z^ω`. -/
def IsRepairedDetEqMTZFeasible [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y : M → Ω → Option J → Option J → ℝ) (v : M → Ω → Option J → ℝ) : Prop :=
  P.IsMasterPairFeasible x z ∧
  ∀ (m : M) (ω : Ω),
    IsSubproblemY x (y m ω) m ∧
    (∀ (j : J) (k : Option J),
      v m ω (some j) - v m ω k + P.execTime ω j + P.setupTime ω j k ≤
        P.bigM * (2 - y m ω (some j) k - z ω)) ∧
    (∀ a : Option J, 0 ≤ v m ω a ∧ v m ω a ≤ P.avail + P.bigM * (1 - z ω))

lemma isRepairedDetEqMTZFeasible_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ)
    (y : M → Ω → Option J → Option J → ℝ) (v : M → Ω → Option J → ℝ) :
    P.IsRepairedDetEqMTZFeasible x z y v =
      (P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω),
          IsSubproblemY x (y m ω) m ∧
          (∀ (j : J) (k : Option J),
            v m ω (some j) - v m ω k + P.execTime ω j + P.setupTime ω j k ≤
              P.bigM * (2 - y m ω (some j) k - z ω)) ∧
          (∀ a : Option J, 0 ≤ v m ω a ∧ v m ω a ≤ P.avail + P.bigM * (1 - z ω))) := rfl

@[simp, grind =]
theorem isRepairedDetEqMTZFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    {y : M → Ω → Option J → Option J → ℝ} {v : M → Ω → Option J → ℝ} :
    P.IsRepairedDetEqMTZFeasible x z y v ↔
      P.IsMasterPairFeasible x z ∧
        ∀ (m : M) (ω : Ω),
          IsSubproblemY x (y m ω) m ∧
          (∀ (j : J) (k : Option J),
            v m ω (some j) - v m ω k + P.execTime ω j + P.setupTime ω j k ≤
              P.bigM * (2 - y m ω (some j) k - z ω)) ∧
          (∀ a : Option J, 0 ≤ v m ω a ∧ v m ω a ≤ P.avail + P.bigM * (1 - z ω)) := Iff.rfl

/-- Equivalence between weighted finite-scenario CC-PMSP feasibility `(5)` and existence of a
feasible solution to the repaired SCF deterministic equivalent model. -/
theorem isWeightedCCPFeasible_iff_exists_repairedDetEqSCF [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω) (hT : 0 ≤ P.avail)
    (ht : ∀ ω j, 0 ≤ P.execTime ω j) (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : 0 ≤ P.bigM)
    (hbound : ∀ (ω : Ω) (L : List J), L.Nodup → seqTime (P.execTime ω) (P.setupTime ω) L ≤
      P.avail + P.bigM)
    {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      ∃ (z : Ω → ℝ) (y u : M → Ω → Option J → Option J → ℝ),
        P.IsRepairedDetEqSCFFeasible x z y u := by
  classical
  rw [P.isWeightedCCPFeasible_iff_exists_masterPair hp]
  constructor
  · rintro ⟨z, hzPair, hzFeas⟩
    have hzSpec : ∀ (m : M) (ω : Ω), ∃ y u,
        P.IsRepairedSubproblemIPFeasible ω x m y u (z ω) := by
      intro m ω
      rcases (isMasterPairFeasible_iff.mp hzPair).2.1 ω with h0 | h1
      · rw [h0]
        exact P.exists_isRepairedSubproblemIPFeasible_zero
          (fun j ↦ (isMasterDetFeasible_iff.mp (isMasterPairFeasible_iff.mp hzPair).1).1 j m)
          hT (ht ω) (hd ω) (hpos ω) hM (fun L hL _ ↦ hbound ω L hL)
      · rw [h1, isRepairedSubproblemIPFeasible_one_iff]
        exact hzFeas ω h1 m
    choose y u hyu using hzSpec
    exact ⟨z, y, u, hzPair, hyu⟩
  · rintro ⟨z, y, u, hzPair, hyu⟩
    refine ⟨z, hzPair, fun ω hω m ↦ ?_⟩
    exact isRepairedSubproblemIPFeasible_one_iff.mp ⟨y m ω, u m ω, hω ▸ hyu m ω⟩

/-- Equivalence between weighted finite-scenario CC-PMSP feasibility `(5)` and existence of a
feasible solution to the repaired MTZ deterministic equivalent model. -/
theorem isWeightedCCPFeasible_iff_exists_repairedDetEqMTZ [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω) (hT : 0 ≤ P.avail)
    (ht : ∀ ω j, 0 ≤ P.execTime ω j) (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hM : ∀ (ω : Ω) (j : J) (k : Option J),
      P.avail + P.execTime ω j + P.setupTime ω j k ≤ P.bigM)
    (hM0 : 0 ≤ P.bigM)
    (hbound : ∀ (ω : Ω) (L : List J), L.Nodup → seqTime (P.execTime ω) (P.setupTime ω) L ≤
      P.avail + P.bigM)
    {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      ∃ (z : Ω → ℝ) (y : M → Ω → Option J → Option J → ℝ) (v : M → Ω → Option J → ℝ),
        P.IsRepairedDetEqMTZFeasible x z y v := by
  classical
  rw [P.isWeightedCCPFeasible_iff_exists_masterPair hp]
  constructor
  · rintro ⟨z, hzPair, hzFeas⟩
    have hxbin : ∀ j m, IsBinary (x j m) :=
      (isMasterDetFeasible_iff.mp (isMasterPairFeasible_iff.mp hzPair).1).1
    have hzSpec : ∀ (m : M) (ω : Ω),
        ∃ (y : Option J → Option J → ℝ) (v : Option J → ℝ),
          IsSubproblemY x y m ∧
          (∀ (j : J) (k : Option J),
            v (some j) - v k + P.execTime ω j + P.setupTime ω j k ≤
              P.bigM * (2 - y (some j) k - z ω)) ∧
          (∀ a : Option J, 0 ≤ v a ∧ v a ≤ P.avail + P.bigM * (1 - z ω)) := by
      intro m ω
      rcases (isMasterPairFeasible_iff.mp hzPair).2.1 ω with h0 | h1
      · rw [h0]
        let P' : MachineSchedulingProblem J M Ω :=
          { P with avail := P.avail + P.bigM, bigM := 2 * P.bigM }
        let L : List J := (Finset.univ.filter fun j : J ↦ x j m = 1).toList
        have hLnodup : L.Nodup := Finset.nodup_toList _
        have hLmem : ∀ j : J, j ∈ L ↔ x j m = 1 := fun j ↦ by simp [L]
        have hM' : ∀ (j : J) (k : Option J),
            P'.avail + P'.execTime ω j + P'.setupTime ω j k ≤ P'.bigM := fun j k ↦ by
          dsimp [P']; linarith [hM ω j k]
        obtain ⟨y, v, hy, hv⟩ := (isMachineMTZScheduleFeasible_iff_seq (P := P')
          (fun j ↦ hxbin j m) (add_nonneg hT hM0) (ht ω) (hd ω) (hpos ω) hM').mpr
          ⟨L, hLnodup, hLmem, hbound ω L hLnodup⟩
        refine ⟨y, v, hy, fun j k ↦ ?_, fun a ↦ ?_⟩
        · have hv1 := (isMTZSubproblem_iff.mp hv).1 j k
          have hy1 : y (some j) k = 0 ∨ y (some j) k = 1 := (isSubproblemY_iff.mp hy).1 _ _
          dsimp [P'] at hv1
          rcases hy1 with hy0 | hy1
          · rw [hy0] at hv1 ⊢; linarith [hM ω j k]
          · rw [hy1] at hv1 ⊢; linarith [hM ω j k]
        · simpa [P'] using (isMTZSubproblem_iff.mp hv).2 a
      · rw [h1]
        have hmtz : P.IsMachineMTZScheduleFeasible ω x m :=
          (isMachineSCFScheduleFeasible_iff_mtz (fun j ↦ hxbin j m) hT (ht ω) (hd ω)
            (hpos ω) (hM ω)).mp (hzFeas ω h1 m)
        obtain ⟨y, v, hy, hv⟩ := hmtz
        refine ⟨y, v, hy, fun j k ↦ ?_, fun a ↦ ?_⟩
        · simpa [show (2 : ℝ) - y (some j) k - 1 = 1 - y (some j) k by ring] using
            (isMTZSubproblem_iff.mp hv).1 j k
        · simpa using (isMTZSubproblem_iff.mp hv).2 a
    exact ⟨z, fun m ω ↦ (hzSpec m ω).choose, fun m ω ↦ (hzSpec m ω).choose_spec.choose,
      hzPair, fun m ω ↦ (hzSpec m ω).choose_spec.choose_spec⟩
  · rintro ⟨z, y, v, hzPair, hyv⟩
    refine ⟨z, hzPair, fun ω hω m ↦ ?_⟩
    have hxbin : ∀ j, IsBinary (x j m) :=
      fun j ↦ (isMasterDetFeasible_iff.mp (isMasterPairFeasible_iff.mp hzPair).1).1 j m
    refine (isMachineSCFScheduleFeasible_iff_mtz hxbin hT (ht ω) (hd ω) (hpos ω)
      (hM ω)).mpr ?_
    obtain ⟨hy, hv1, hv2⟩ := hyv m ω
    refine ⟨y m ω, v m ω, hy, fun j k ↦ ?_, fun a ↦ ?_⟩
    · simpa [hω, show (2 : ℝ) - y m ω (some j) k - 1 = 1 - y m ω (some j) k by ring] using
        hv1 j k
    · simpa [hω] using hv2 a

end MachineSchedulingProblem

/-! ### Counterexamples for Discrepancies in `SubProblemIP` and `DetEq` -/

section ErrataCounterexamples

/-- Counterexample 1 (`SubProblemIP` `(7d)-(7e)`): on an idle machine (`x = 0`), the literal
`(SubProblemIP)` constraints are infeasible even for `z = 0` because dummy arcs are summed
only over `J` (excluding `0`), whereas `(3)-(4)` is feasible. -/
theorem emptyMachine_fails_literalSubproblemIP :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1)) (x : Fin 1 → Fin 1 → ℝ),
      P.IsMasterDetFeasible x ∧
      0 ≤ P.avail ∧
      (∀ j, 0 ≤ P.execTime 0 j) ∧
      (∀ j k, 0 ≤ P.setupTime 0 j k) ∧
      (∀ j k : Fin 1, j ≠ k → 0 < P.execTime 0 j + P.setupTime 0 j (some k)) ∧
      P.IsMachineSCFScheduleFeasible 0 x 0 ∧
      ∀ (y u : Option (Fin 1) → Option (Fin 1) → ℝ) (z : ℝ),
        ¬ P.IsLiteralSubproblemIPFeasible 0 x 0 y u z := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1) :=
    { utility := fun _ ↦ 1
      execTime := fun _ _ ↦ 1
      setupTime := fun _ _ _ ↦ 0
      avail := 1
      capB := 1
      risk := 0
      prob := fun _ ↦ 1
      bigM := 2 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  refine ⟨P, x, ?_, by norm_num [P], fun _ ↦ by norm_num [P], fun _ _ ↦ by norm_num [P],
    fun j k hne ↦ absurd (Subsingleton.elim j k) hne, ?_, ?_⟩
  · simp [MachineSchedulingProblem.isMasterDetFeasible_iff, x, P]
  · refine ⟨fun a b ↦ if a = none ∧ b = none then 1 else 0, fun _ _ ↦ 0, ?_, ?_⟩
    · rw [isSubproblemY_iff]
      refine ⟨fun a b ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
      · rcases a with _ | a <;> rcases b with _ | b <;> simp [isBinary_iff]
      · simp [x]
      · simp [x]
      · simp
      · simp
      · simp
    · rw [MachineSchedulingProblem.isSCFSubproblem_iff]
      refine ⟨fun j ↦ ?_, fun a b ↦ ?_, fun a b ↦ le_rfl⟩
      · simp
      · rcases a with _ | a <;> rcases b with _ | b <;> norm_num [P]
  · intro y u z hlit
    obtain ⟨hybin, _, hsucc, hsrc, _⟩ := hlit
    have h0 : ∑ k : Fin 1, y none (some k) = 1 := hsrc
    have h1 : y none (some 0) = 1 := by simpa using h0
    have h2 : ∑ a : Option (Fin 1), y a (some 0) = x 0 0 := hsucc 0
    have h3 : y none (some 0) + y (some 0) (some 0) = 0 := by
      simpa [Fintype.sum_option, x] using h2
    have hnn : 0 ≤ y (some 0) (some 0) := (hybin (some 0) (some 0)).nonneg
    linarith

/-- Counterexample 2 (`SubProblemIP` `(7g)`): replacing `T * y_{jk}` with `(T - t_j) * y_{jk}`
falsely rejects a valid single-job schedule (`t_0 = 2`, `d = 0`, `T = 3`, `seqTime = 2 ≤ 3`)
for `z = 1`. -/
theorem literalSubproblemIP_rejects_feasible_singleJob :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1)) (x : Fin 1 → Fin 1 → ℝ),
      P.IsMasterDetFeasible x ∧
      0 ≤ P.avail ∧
      (∀ j, 0 ≤ P.execTime 0 j) ∧
      (∀ j k, 0 ≤ P.setupTime 0 j k) ∧
      (∀ j k : Fin 1, j ≠ k → 0 < P.execTime 0 j + P.setupTime 0 j (some k)) ∧
      P.IsMachineSCFScheduleFeasible 0 x 0 ∧
      ∀ (y u : Option (Fin 1) → Option (Fin 1) → ℝ),
        ¬ P.IsLiteralSubproblemIPFeasible 0 x 0 y u 1 := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1) :=
    { utility := fun _ ↦ 1
      execTime := fun _ _ ↦ 2
      setupTime := fun _ _ _ ↦ 0
      avail := 3
      capB := 1
      risk := 0
      prob := fun _ ↦ 1
      bigM := 5 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨P, x, ?_, by norm_num [P], fun _ ↦ by norm_num [P], fun _ _ ↦ by norm_num [P],
    fun j k hne ↦ absurd (Subsingleton.elim j k) hne, ?_, ?_⟩
  · simp [MachineSchedulingProblem.isMasterDetFeasible_iff, x, P]
  · refine ⟨fun a b ↦ if a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none then 1 else 0,
      fun a b ↦ if a = some 0 ∧ b = none then 2 else 0, ?_, ?_⟩
    · rw [isSubproblemY_iff]
      refine ⟨fun a b ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
      · rcases a with _ | a <;> rcases b with _ | b <;>
          simp [Fin.eq_zero, isBinary_iff]
      · fin_cases j; simp [x]
      · fin_cases k; simp [x]
      · simp
      · simp
      · fin_cases j; simp
    · rw [MachineSchedulingProblem.isSCFSubproblem_iff]
      refine ⟨fun j ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
      · fin_cases j; simp [P]
      · rcases a with _ | a <;> rcases b with _ | b <;>
          simp [Fin.eq_zero] <;> norm_num [P]
      · rcases a with _ | a <;> rcases b with _ | b
        · norm_num
        · norm_num
        · fin_cases a; norm_num
        · norm_num
  · intro y u hlit
    obtain ⟨_, hpred, _, _, _, hloop, hlim, hflow, hunn, _⟩ := hlit
    have hp0 : y (some 0) none + y (some 0) (some 0) = 1 := by
      simpa [Fintype.sum_option, x] using hpred 0
    have hl0 : y (some 0) (some 0) = 0 := hloop 0
    have hy0n : y (some 0) none = 1 := by linarith
    have hf0 := hflow 0
    simp only [Fintype.sum_option, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
      hy0n, hl0, P, add_zero, one_mul, zero_mul] at hf0
    have hu_in : 0 ≤ u none (some 0) := hunn none (some 0)
    have hu_out : u (some 0) none - y (some 0) none * (3 - 2) ≤ 0 := by
      simpa [P] using hlim (some 0) none
    linarith

/-- Counterexample 3 (`DetEq` uncoupled `z^ω`): because `z^ω` never enters `(MTZConstr:1)` or
`(MTZConstr:2)`, `IsLiteralDetEqMTZFeasible` enforces scheduling feasibility in every scenario `ω`
and falsely rejects an assignment that satisfies `1 - ε` of scenarios. -/
theorem literalDetEqMTZ_rejects_feasible_uncoupled_z :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 2)) (x : Fin 1 → Fin 1 → ℝ),
      (∀ ω, 0 ≤ P.prob ω) ∧
      0 ≤ P.avail ∧
      (∀ ω j, 0 ≤ P.execTime ω j) ∧
      (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
      (∀ ω, ∀ j k : Fin 1, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) ∧
      P.IsWeightedCCPFeasible x ∧
      ∀ (z : Fin 2 → ℝ) (y : Fin 1 → Fin 2 → Option (Fin 1) → Option (Fin 1) → ℝ)
        (v : Fin 1 → Fin 2 → Option (Fin 1) → ℝ),
        ¬ P.IsLiteralDetEqMTZFeasible x z y v := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 2) :=
    { utility := fun _ ↦ 1
      execTime := fun ω _ ↦ if ω = 0 then 1 else 2
      setupTime := fun _ _ _ ↦ 0
      avail := 1
      capB := 1
      risk := 1 / 2
      prob := fun _ ↦ 1 / 2
      bigM := 4 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨P, x, fun _ ↦ by norm_num [P], by norm_num [P],
    fun ω _ ↦ by fin_cases ω <;> norm_num [P], fun _ _ _ ↦ by norm_num [P],
    fun _ j k hne ↦ absurd (Subsingleton.elim j k) hne, ?_, ?_⟩
  · rw [P.isWeightedCCPFeasible_iff_exists_masterPair (fun _ ↦ by norm_num [P])]
    refine ⟨fun ω ↦ if ω = 0 then 1 else 0, ⟨?_, fun ω ↦ ?_, ?_⟩, fun ω hω m ↦ ?_⟩
    · simp [MachineSchedulingProblem.isMasterDetFeasible_iff, x, P]
    · fin_cases ω <;> simp [isBinary_iff]
    · simp [P]; norm_num
    · have hω0 : ω = 0 := by fin_cases ω <;> simp_all
      subst hω0
      refine ⟨fun a b ↦ if a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none then 1 else 0,
        fun a b ↦ if a = some 0 ∧ b = none then 1 else 0, ?_, ?_⟩
      · rw [isSubproblemY_iff]
        refine ⟨fun a b ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
        · rcases a with _ | a <;> rcases b with _ | b <;>
            simp [Fin.eq_zero, isBinary_iff]
        · fin_cases j; simp [x]
        · fin_cases k; simp [x]
        · simp
        · simp
        · fin_cases j; simp
      · rw [MachineSchedulingProblem.isSCFSubproblem_iff]
        refine ⟨fun j ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
        · fin_cases j; simp [P]
        · rcases a with _ | a <;> rcases b with _ | b <;>
            simp [Fin.eq_zero] <;> norm_num [P]
        · rcases a with _ | a <;> rcases b with _ | b
          · norm_num
          · norm_num
          · fin_cases a; norm_num
          · norm_num
  · intro z y v hlit
    obtain ⟨_, hsub⟩ := hlit
    obtain ⟨hy, hv⟩ := hsub 0 1
    rw [isSubproblemY_iff] at hy
    have hp0 : y 0 1 (some 0) none + y 0 1 (some 0) (some 0) = 1 := by
      simpa [Fintype.sum_option, x] using hy.2.1 0
    have hl0 : y 0 1 (some 0) (some 0) = 0 := hy.2.2.2.2.2 0
    have hy0n : y 0 1 (some 0) none = 1 := by linarith
    have hmtz := (MachineSchedulingProblem.isMTZSubproblem_iff.mp hv).1 0 none
    rw [hy0n, sub_self, mul_zero] at hmtz
    have hv0 := (MachineSchedulingProblem.isMTZSubproblem_iff.mp hv).2 (some 0)
    have hvn := (MachineSchedulingProblem.isMTZSubproblem_iff.mp hv).2 none
    dsimp [P] at hmtz hv0 hvn
    norm_num at hmtz
    linarith [hv0.1, hvn.2]

/-- Counterexample 4 (`(SCFConstr:3)` omitting dummy node `0`): because nonnegativity in
`(SCFConstr:3)` quantifies only over `j, k ∈ J`, negative flow `u_{0,j} < 0` on arcs incident to
the dummy node `0` violates the time limit `T` (`t_0 = 5 > T = 1`) while satisfying literal
`IsLiteralDetEqSCFFeasible` at `ε = 0`. -/
theorem literalDetEqSCF_accepts_infeasible_negative_source_flow :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1)) (x : Fin 1 → Fin 1 → ℝ)
      (z : Fin 1 → ℝ) (y u : Fin 1 → Fin 1 → Option (Fin 1) → Option (Fin 1) → ℝ),
      (∀ ω, 0 ≤ P.prob ω) ∧
      0 ≤ P.avail ∧
      (∀ ω j, 0 ≤ P.execTime ω j) ∧
      (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
      (∀ ω, ∀ j k : Fin 1, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) ∧
      P.IsLiteralDetEqSCFFeasible x z y u ∧
      ¬ P.IsWeightedCCPFeasible x := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1) :=
    { utility := fun _ ↦ 1
      execTime := fun _ _ ↦ 5
      setupTime := fun _ _ _ ↦ 0
      avail := 1
      capB := 1
      risk := 0
      prob := fun _ ↦ 1
      bigM := 10 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → Fin 1 → Option (Fin 1) → Option (Fin 1) → ℝ :=
    fun _ _ a b ↦ if a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none then 1 else 0
  let u : Fin 1 → Fin 1 → Option (Fin 1) → Option (Fin 1) → ℝ :=
    fun _ _ a b ↦ if a = none ∧ b = some 0 then -5 else 0
  refine ⟨P, x, z, y, u, fun _ ↦ by norm_num [P], by norm_num [P],
    fun _ _ ↦ by norm_num [P], fun _ _ _ ↦ by norm_num [P],
    fun _ j k hne ↦ absurd (Subsingleton.elim j k) hne, ?_, ?_⟩
  · rw [MachineSchedulingProblem.isLiteralDetEqSCFFeasible_iff]
    refine ⟨⟨?_, fun _ ↦ isBinary_one, ?_⟩, fun m ω ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [MachineSchedulingProblem.isMasterDetFeasible_iff, x, P]
    · simp [z, P]
    · rw [isSubproblemY_iff]
      refine ⟨fun a b ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
      · dsimp [y]; rcases a with _ | a <;> rcases b with _ | b <;>
          simp [Fin.eq_zero, isBinary_iff]
      · fin_cases j; simp [y, x]
      · fin_cases k; simp [y, x]
      · simp [y]
      · simp [y]
      · fin_cases j; simp [y]
    · intro a b
      dsimp [u, y, P]
      (rcases a with _ | a <;> rcases b with _ | b <;> simp [Fin.eq_zero]); norm_num
    · intro j
      fin_cases j
      simp [u, y, P]
    · intro j k
      fin_cases j; fin_cases k
      simp [u]
  · intro hfeas
    rw [P.isWeightedCCPFeasible_iff_exists_masterPair (fun _ ↦ by norm_num [P])] at hfeas
    obtain ⟨z', hzPair, hzFeas⟩ := hfeas
    have hz1 : z' 0 = 1 := by
      have hbin := (MachineSchedulingProblem.isMasterPairFeasible_iff.mp hzPair).2.1 0
      have hsum := (MachineSchedulingProblem.isMasterPairFeasible_iff.mp hzPair).2.2
      simp only [Fin.sum_univ_one, P] at hsum
      rcases hbin with h0 | h1
      · linarith
      · exact h1
    have hscf := hzFeas 0 hz1 0
    obtain ⟨y', u', hy', hu'⟩ := hscf
    have hp0 : y' (some 0) none + y' (some 0) (some 0) = 1 := by
      simpa [Fintype.sum_option, x] using (isSubproblemY_iff.mp hy').2.1 0
    have hl0 : y' (some 0) (some 0) = 0 := (isSubproblemY_iff.mp hy').2.2.2.2.2 0
    have hy0n : y' (some 0) none = 1 := by linarith
    have hf0 := (MachineSchedulingProblem.isSCFSubproblem_iff.mp hu').1 0
    simp only [Fintype.sum_option, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
      hy0n, hl0, P, add_zero, one_mul, zero_mul] at hf0
    have hu_in : 0 ≤ u' none (some 0) :=
      (MachineSchedulingProblem.isSCFSubproblem_iff.mp hu').2.2 none (some 0)
    have hu_out : u' (some 0) none ≤ 1 * y' (some 0) none :=
      (MachineSchedulingProblem.isSCFSubproblem_iff.mp hu').2.1 (some 0) none
    linarith

end ErrataCounterexamples

end IPFormulations

end Papers.arxiv_2504_20889
