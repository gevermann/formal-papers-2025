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
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.ChanceConstrained.Partition
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valid Inequalities and Symmetry Breaking for the CC-PMSP Master Problem

Formalization of the master-problem valid inequalities and candidate-solution improvements for
the Chance-Constrained Parallel Machine Scheduling Problem (CC-PMSP):

1. **Machine symmetry-breaking constraints** (`\label{SymmetryConstr}`, §4.1) and the `5 × 3`
   worked example (`\label{A:SymmetryExample}`, Appendix C): machine-permutation invariance,
   bridge to `Optimization.isMinOn_symmetryBroken_of_isMinOn` via negated minimum assigned job
   index, deduction of `IsSymmetryBrokenAssign`, and optimality preservation.
2. **Scenario relaxation inequality** (`\label{eq:scenario-relaxation}`, §4.1): literal
   `min_{k ∈ J}` (`minJobSetup`, under `d_{jj}^ω = 0` and nonnegativity), unconditional
   `min_{k ∈ Option J}` (`minOptSetup`), and a compiling `d_{jj}^ω > 0` sharpness witness.
3. **Master Scenarios and Optimistic Scenario** (`\label{A:ImprovementsToSolution}`, Appendix D):
   validity of `\label{MasterScenarios:1}`, counterexample to literal `\label{MasterScenarios:2}`,
   repaired `z^ω`-gated `\label{MasterScenarios:2}`, and validity of `\label{Optimistic:1}` via
   monotonic transfer of sequence feasibility to `optimisticProblem`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex` (§4.1).
- `sections-appendix.tex` (App. C; App. D).
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff)

/-! ### 1. Machine-Permutation Invariance and Symmetry-Breaking Constraints -/

section MachinePermutations

variable {J M Ω : Type*}

/-- Permute machine columns of an assignment matrix `x : J → M → ℝ` by `π : Equiv.Perm M`. -/
def permuteMachines (x : J → M → ℝ) (π : Equiv.Perm M) : J → M → ℝ := fun j m ↦ x j (π m)

lemma permuteMachines_def (x : J → M → ℝ) (π : Equiv.Perm M) :
    permuteMachines x π = fun j m ↦ x j (π m) := rfl

@[simp, grind =] theorem permuteMachines_apply (x : J → M → ℝ) (π : Equiv.Perm M) (j : J)
    (m : M) : permuteMachines x π j m = x j (π m) := rfl

@[simp] theorem permuteMachines_refl (x : J → M → ℝ) :
    permuteMachines x (Equiv.refl M) = x := rfl

theorem permuteMachines_trans (x : J → M → ℝ) (π₁ π₂ : Equiv.Perm M) :
    permuteMachines (permuteMachines x π₁) π₂ = permuteMachines x (π₂.trans π₁) := rfl

/-- View an assignment matrix `Fin n → Fin m → ℝ` by its machine columns `Fin m → Fin n → ℝ`. -/
def toCols {n m : ℕ} (x : Fin n → Fin m → ℝ) : Fin m → Fin n → ℝ := fun mIdx j ↦ x j mIdx

lemma toCols_def {n m : ℕ} (x : Fin n → Fin m → ℝ) : toCols x = fun mIdx j ↦ x j mIdx := rfl

@[simp, grind =] theorem toCols_apply {n m : ℕ} (x : Fin n → Fin m → ℝ) (mIdx : Fin m)
    (j : Fin n) : toCols x mIdx j = x j mIdx := rfl

/-- Reconstruct an assignment matrix `Fin n → Fin m → ℝ` from machine columns. -/
def ofCols {n m : ℕ} (u : Fin m → Fin n → ℝ) : Fin n → Fin m → ℝ := fun j mIdx ↦ u mIdx j

lemma ofCols_def {n m : ℕ} (u : Fin m → Fin n → ℝ) : ofCols u = fun j mIdx ↦ u mIdx j := rfl

@[simp, grind =] theorem ofCols_apply {n m : ℕ} (u : Fin m → Fin n → ℝ) (j : Fin n)
    (mIdx : Fin m) : ofCols u j mIdx = u mIdx j := rfl

@[simp] theorem toCols_ofCols {n m : ℕ} (u : Fin m → Fin n → ℝ) : toCols (ofCols u) = u := rfl

@[simp] theorem ofCols_toCols {n m : ℕ} (x : Fin n → Fin m → ℝ) : ofCols (toCols x) = x := rfl

theorem ofCols_comp_perm {n m : ℕ} (u : Fin m → Fin n → ℝ) (π : Equiv.Perm (Fin m)) :
    ofCols (u ∘ π) = permuteMachines (ofCols u) π := rfl

theorem toCols_permuteMachines {n m : ℕ} (x : Fin n → Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    toCols (permuteMachines x π) = toCols x ∘ π := rfl

/-- Subproblem routing `IsSubproblemY` on machine `m` under `permuteMachines x π` equals
`IsSubproblemY` on machine `π m` under `x`. -/
theorem isSubproblemY_permuteMachines_iff [Fintype J] {x : J → M → ℝ}
    {y : Option J → Option J → ℝ} {π : Equiv.Perm M} {m : M} :
    IsSubproblemY (permuteMachines x π) y m ↔ IsSubproblemY x y (π m) := Iff.rfl

namespace MachineSchedulingProblem

/-- The CC-PMSP objective is invariant under machine permutations. -/
theorem ccObjective_permuteMachines [Fintype J] [Fintype M]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (π : Equiv.Perm M) :
    P.ccObjective (permuteMachines x π) = P.ccObjective x := by
  simp only [ccObjective_apply, permuteMachines_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp π (fun m ↦ P.utility j * x j m)

/-- Deterministic master feasibility is invariant under machine permutations. -/
theorem isMasterDetFeasible_permuteMachines_iff [Fintype J] [Fintype M]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {π : Equiv.Perm M} :
    P.IsMasterDetFeasible (permuteMachines x π) ↔ P.IsMasterDetFeasible x := by
  simp only [isMasterDetFeasible_iff, permuteMachines_apply]
  refine and_congr ⟨fun h j m ↦ by simpa using h j (π.symm m), fun h j m ↦ h j (π m)⟩ ?_
  refine and_congr ?_ ⟨fun h m ↦ by simpa using h (π.symm m), fun h m ↦ h (π m)⟩
  exact forall_congr' fun j ↦ by rw [Equiv.sum_comp π (fun m ↦ x j m)]

/-- Subproblem SCF feasibility on machine `m` under `permuteMachines x π` reduces to machine
`π m` under `x`. -/
theorem isMachineSCFScheduleFeasible_permuteMachines_iff [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ}
    {π : Equiv.Perm M} {m : M} :
    P.IsMachineSCFScheduleFeasible ω (permuteMachines x π) m ↔
      P.IsMachineSCFScheduleFeasible ω x (π m) := Iff.rfl

/-- Scenario feasibility set `scfScenarioSet` is invariant under machine permutations. -/
theorem scfScenarioSet_permuteMachines_iff [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {π : Equiv.Perm M} :
    permuteMachines x π ∈ P.scfScenarioSet ω ↔ x ∈ P.scfScenarioSet ω := by
  simp only [mem_scfScenarioSet_iff, isMachineSCFScheduleFeasible_permuteMachines_iff]
  exact ⟨fun h m ↦ by simpa using h (π.symm m), fun h m ↦ h (π m)⟩

/-- The finite set of feasible scenarios is invariant under machine permutations. -/
theorem feasibleScenarios_permuteMachines [Fintype J] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (π : Equiv.Perm M) :
    ChanceConstrained.feasibleScenarios P.scfScenarioSet (permuteMachines x π) =
      ChanceConstrained.feasibleScenarios P.scfScenarioSet x := by
  ext ω
  simp only [ChanceConstrained.mem_feasibleScenarios_iff, scfScenarioSet_permuteMachines_iff]

/-- Weighted finite-scenario CC-PMSP feasibility is invariant under machine permutations. -/
theorem isWeightedCCPFeasible_permuteMachines_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {π : Equiv.Perm M} :
    P.IsWeightedCCPFeasible (permuteMachines x π) ↔ P.IsWeightedCCPFeasible x := by
  simp only [isWeightedCCPFeasible_iff, isMasterDetFeasible_permuteMachines_iff,
    feasibleScenarios_permuteMachines]

/-- Measure-theoretic CC-PMSP feasibility is invariant under machine permutations. -/
theorem isMeasureCCPFeasible_permuteMachines_iff [Fintype J] [Fintype M] [MeasurableSpace Ω]
    {P : MachineSchedulingProblem J M Ω} {μ : MeasureTheory.Measure Ω}
    {x : J → M → ℝ} {π : Equiv.Perm M} :
    P.IsMeasureCCPFeasible μ (permuteMachines x π) ↔ P.IsMeasureCCPFeasible μ x := by
  simp only [isMeasureCCPFeasible_iff, isMasterDetFeasible_permuteMachines_iff]
  have hev : {ω | ∀ m : M, P.IsMachineSCFScheduleFeasible ω (permuteMachines x π) m} =
      {ω | ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m} := by
    ext ω; simp only [Set.mem_ofPred_eq, isMachineSCFScheduleFeasible_permuteMachines_iff]
    exact ⟨fun h m ↦ by simpa using h (π.symm m), fun h m ↦ h (π m)⟩
  rw [hev]

/-- Master feasible pairs `(x, z)` are invariant under machine permutations of `x`. -/
theorem isMasterPairFeasible_permuteMachines_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ} {π : Equiv.Perm M} :
    P.IsMasterPairFeasible (permuteMachines x π) z ↔ P.IsMasterPairFeasible x z := by
  simp only [isMasterPairFeasible_iff, isMasterDetFeasible_permuteMachines_iff]

/-- Single-orbit `Optimization.IsClassPermInvariant` bridge for deterministic master feasibility
and negated CC-PMSP objective. -/
theorem isClassPermInvariant_masterDet {n m : ℕ}
    (P : MachineSchedulingProblem (Fin n) (Fin m) Ω) :
    Optimization.IsClassPermInvariant (fun _ : Fin m ↦ ())
      (fun u : Fin m → Fin n → ℝ ↦ P.IsMasterDetFeasible (ofCols u))
      (fun u : Fin m → Fin n → ℝ ↦ -P.ccObjective (ofCols u)) := fun u π _ ↦ by
  dsimp only; rw [ofCols_comp_perm]
  exact ⟨P.isMasterDetFeasible_permuteMachines_iff,
    congrArg Neg.neg (P.ccObjective_permuteMachines (ofCols u) π)⟩

/-- Single-orbit `Optimization.IsClassPermInvariant` bridge for weighted finite-scenario CC-PMSP
feasibility and negated objective. -/
theorem isClassPermInvariant_weightedCCP [Fintype Ω] {n m : ℕ}
    (P : MachineSchedulingProblem (Fin n) (Fin m) Ω) :
    Optimization.IsClassPermInvariant (fun _ : Fin m ↦ ())
      (fun u : Fin m → Fin n → ℝ ↦ P.IsWeightedCCPFeasible (ofCols u))
      (fun u : Fin m → Fin n → ℝ ↦ -P.ccObjective (ofCols u)) := fun u π _ ↦ by
  dsimp only; rw [ofCols_comp_perm]
  exact ⟨P.isWeightedCCPFeasible_permuteMachines_iff,
    congrArg Neg.neg (P.ccObjective_permuteMachines (ofCols u) π)⟩

/-- Single-orbit `Optimization.IsClassPermInvariant` bridge for measure-theoretic CC-PMSP
feasibility and negated objective. -/
theorem isClassPermInvariant_measureCCP [MeasurableSpace Ω] {n m : ℕ}
    (P : MachineSchedulingProblem (Fin n) (Fin m) Ω) (μ : MeasureTheory.Measure Ω) :
    Optimization.IsClassPermInvariant (fun _ : Fin m ↦ ())
      (fun u : Fin m → Fin n → ℝ ↦ P.IsMeasureCCPFeasible μ (ofCols u))
      (fun u : Fin m → Fin n → ℝ ↦ -P.ccObjective (ofCols u)) := fun u π _ ↦ by
  dsimp only; rw [ofCols_comp_perm]
  exact ⟨P.isMeasureCCPFeasible_permuteMachines_iff,
    congrArg Neg.neg (P.ccObjective_permuteMachines (ofCols u) π)⟩

end MachineSchedulingProblem

end MachinePermutations

section SymmetryBreaking

variable {Ω : Type*}

/-- Lexicographic machine-index symmetry-breaking constraints on binary assignment matrices:
no job `j` is assigned to a machine `mIdx` with index strictly larger than `j`, and assigning
job `j` to machine `mIdx + 1` requires some strictly smaller job `k < j` on machine `mIdx`. -/
def IsSymmetryBrokenAssign {n m : ℕ} (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ j : Fin n, ∀ mIdx : Fin m, j.val < mIdx.val → x j mIdx = 0) ∧
  (∀ j : Fin n, ∀ mIdx : Fin m, (hm : mIdx.val + 1 < m) →
    x j ⟨mIdx.val + 1, hm⟩ ≤ ∑ k : Fin n with k.val < j.val, x k mIdx)

lemma isSymmetryBrokenAssign_def {n m : ℕ} (x : Fin n → Fin m → ℝ) :
    IsSymmetryBrokenAssign x =
      ((∀ j : Fin n, ∀ mIdx : Fin m, j.val < mIdx.val → x j mIdx = 0) ∧
        (∀ j : Fin n, ∀ mIdx : Fin m, (hm : mIdx.val + 1 < m) →
          x j ⟨mIdx.val + 1, hm⟩ ≤ ∑ k : Fin n with k.val < j.val, x k mIdx)) := rfl

@[simp, grind =] theorem isSymmetryBrokenAssign_iff {n m : ℕ} {x : Fin n → Fin m → ℝ} :
    IsSymmetryBrokenAssign x ↔
      (∀ j : Fin n, ∀ mIdx : Fin m, j.val < mIdx.val → x j mIdx = 0) ∧
      (∀ j : Fin n, ∀ mIdx : Fin m, (hm : mIdx.val + 1 < m) →
        x j ⟨mIdx.val + 1, hm⟩ ≤ ∑ k : Fin n with k.val < j.val, x k mIdx) := Iff.rfl

/-- Least assigned job index in a single machine column `col : Fin n → ℝ`, returning `n` when
no job is assigned (`col j = 1` for no `j`). -/
noncomputable def minJobOfCol {n : ℕ} (col : Fin n → ℝ) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun j : Fin n ↦ col j = 1).Nonempty
    then ((Finset.univ.filter fun j : Fin n ↦ col j = 1).min' h).val else n

lemma minJobOfCol_def {n : ℕ} (col : Fin n → ℝ) :
    minJobOfCol col = (by classical
      exact if h : (Finset.univ.filter fun j : Fin n ↦ col j = 1).Nonempty
        then ((Finset.univ.filter fun j : Fin n ↦ col j = 1).min' h).val else n) := rfl

/-- Least job index assigned to machine `mIdx` under assignment matrix `x`. -/
noncomputable def minJobOfMachine {n m : ℕ} (x : Fin n → Fin m → ℝ) (mIdx : Fin m) : ℕ :=
  minJobOfCol (toCols x mIdx)

lemma minJobOfMachine_def {n m : ℕ} (x : Fin n → Fin m → ℝ) (mIdx : Fin m) :
    minJobOfMachine x mIdx = minJobOfCol (toCols x mIdx) := rfl

@[simp, grind =] theorem minJobOfMachine_apply {n m : ℕ} (x : Fin n → Fin m → ℝ)
    (mIdx : Fin m) : minJobOfMachine x mIdx = minJobOfCol (toCols x mIdx) := rfl

theorem minJobOfCol_le_n {n : ℕ} (col : Fin n → ℝ) : minJobOfCol col ≤ n := by
  classical
  rw [minJobOfCol_def]; split_ifs with h
  · exact Nat.le_of_lt ((Finset.univ.filter fun j : Fin n ↦ col j = 1).min' h).isLt
  · exact le_rfl

theorem minJobOfCol_le_of_eq_one {n : ℕ} {col : Fin n → ℝ} {j : Fin n} (hj : col j = 1) :
    minJobOfCol col ≤ j.val := by
  classical
  have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ col k = 1 := by simp [hj]
  rw [minJobOfCol_def, dite_eq_left ⟨j, hmem⟩]
  exact Fin.le_def.mp (Finset.min'_le _ j hmem)

theorem exists_eq_one_of_minJobOfCol_lt {n : ℕ} {col : Fin n → ℝ}
    (hlt : minJobOfCol col < n) : ∃ j : Fin n, col j = 1 ∧ j.val = minJobOfCol col := by
  classical
  rw [minJobOfCol_def] at hlt ⊢
  by_cases hne : (Finset.univ.filter fun k : Fin n ↦ col k = 1).Nonempty
  · rw [dite_eq_left hne] at hlt ⊢
    exact ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, rfl⟩
  · rw [dite_eq_right hne] at hlt; exact absurd hlt (lt_irrefl n)

theorem minJobOfMachine_le_of_eq_one {n m : ℕ} {x : Fin n → Fin m → ℝ}
    {j : Fin n} {mIdx : Fin m} (hx : x j mIdx = 1) : minJobOfMachine x mIdx ≤ j.val :=
  minJobOfCol_le_of_eq_one (col := toCols x mIdx) hx

/-- Under `IsMasterDetFeasible`, any two distinct machines where at least one is nonempty
have strictly distinct minimum assigned job indices. -/
theorem minJobOfMachine_ne_of_lt_n {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x) {i k : Fin m} (hik : i ≠ k)
    (hk : minJobOfMachine x k < n) : minJobOfMachine x i ≠ minJobOfMachine x k := by
  intro heq
  obtain ⟨ji, hji1, hjival⟩ := exists_eq_one_of_minJobOfCol_lt (heq ▸ hk)
  obtain ⟨jk, hjk1, hkval⟩ := exists_eq_one_of_minJobOfCol_lt hk
  have hj : ji = jk := Fin.ext (hjival.trans (heq.trans hkval.symm))
  subst hj
  have hsum : ∑ mIdx : Fin m, x ji mIdx ≤ 1 := hx.2.1 ji
  have hpair : x ji i + x ji k ≤ ∑ mIdx : Fin m, x ji mIdx :=
    Finset.add_le_sum (fun mIdx _ ↦ (hx.1 ji mIdx).nonneg) (Finset.mem_univ i)
      (Finset.mem_univ k) hik
  have hji' : x ji i = 1 := hji1
  have hjk' : x ji k = 1 := hjk1
  linarith

private lemma minJob_le_of_score_broken {n m : ℕ} {x : Fin n → Fin m → ℝ}
    (hSB : Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
      (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ))) {i k : Fin m} (hik : i ≤ k) :
    minJobOfMachine x i ≤ minJobOfMachine x k := by
  have hle := hSB i k rfl hik
  dsimp only at hle
  exact_mod_cast (by linarith : (minJobOfCol (toCols x i) : ℝ) ≤ minJobOfCol (toCols x k))

private lemma minJob_lt_of_lt_of_lt_n {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x)
    (hSB : Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
      (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ)))
    {i k : Fin m} (hik : i < k) (hk : minJobOfMachine x k < n) :
    minJobOfMachine x i < minJobOfMachine x k :=
  lt_of_le_of_ne (minJob_le_of_score_broken hSB hik.le)
    (minJobOfMachine_ne_of_lt_n hx hik.ne hk)

private lemma val_le_minJob_of_lt_n {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x)
    (hSB : Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
      (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ))) :
    ∀ (r : ℕ) (hr : r < m), minJobOfMachine x ⟨r, hr⟩ < n → r ≤ minJobOfMachine x ⟨r, hr⟩
  | 0, _, _ => Nat.zero_le _
  | r + 1, hr, hlt => by
    have hr' : r < m := Nat.lt_of_succ_lt hr
    have hltM : (⟨r, hr'⟩ : Fin m) < ⟨r + 1, hr⟩ := Fin.lt_def.mpr (Nat.lt_succ_self r)
    have hstep := minJob_lt_of_lt_of_lt_n hx hSB hltM hlt
    have ih := val_le_minJob_of_lt_n hx hSB r hr' (lt_trans hstep hlt)
    omega

/-- Any `IsMasterDetFeasible` assignment whose negated `minJobOfCol` score satisfies
`Optimization.IsSymmetryBroken` satisfies the paper's symmetry-breaking constraints. -/
theorem isSymmetryBrokenAssign_of_isSymmetryBroken {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x)
    (hSB : Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
      (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ))) :
    IsSymmetryBrokenAssign x := by
  refine ⟨fun j mIdx hjm ↦ ?_, fun j mIdx hm ↦ ?_⟩
  · refine (hx.1 j mIdx).eq_zero_of_ne_one fun hx1 ↦ ?_
    have hmj := minJobOfMachine_le_of_eq_one hx1
    have hrm : mIdx.val ≤ minJobOfMachine x mIdx :=
      val_le_minJob_of_lt_n hx hSB mIdx.val mIdx.isLt (lt_of_le_of_lt hmj j.isLt)
    omega
  · rcases hx.1 j ⟨mIdx.val + 1, hm⟩ with hx0 | hx1
    · rw [hx0]; exact Finset.sum_nonneg fun k _ ↦ (hx.1 k mIdx).nonneg
    · rw [hx1]
      have hnextLt := minJobOfMachine_le_of_eq_one hx1
      have hstep := minJob_lt_of_lt_of_lt_n hx hSB (Fin.lt_def.mpr (Nat.lt_succ_self mIdx.val))
        (lt_of_le_of_lt hnextLt j.isLt)
      obtain ⟨k0, hk01, hk0val⟩ :=
        exists_eq_one_of_minJobOfCol_lt (lt_trans hstep (lt_of_le_of_lt hnextLt j.isLt))
      dsimp only [minJobOfMachine] at hstep hnextLt
      have hmem : k0 ∈ Finset.univ.filter fun k : Fin n ↦ k.val < j.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k0, by omega⟩
      have hle := Finset.single_le_sum (fun k _ ↦ (hx.1 k mIdx).nonneg) hmem
      have hk0' : x k0 mIdx = 1 := hk01
      linarith

/-- Conversely, under `IsMasterDetFeasible`, `IsSymmetryBrokenAssign` implies
`Optimization.IsSymmetryBroken` on the negated `minJobOfCol` score. -/
theorem isSymmetryBroken_of_isSymmetryBrokenAssign {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x) (hAssign : IsSymmetryBrokenAssign x) :
    Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
      (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ)) := by
  have hadj : ∀ (r : ℕ) (hr : r + 1 < m),
      minJobOfMachine x ⟨r, Nat.lt_of_succ_lt hr⟩ ≤ minJobOfMachine x ⟨r + 1, hr⟩ := by
    intro r hr
    by_cases hlt : minJobOfMachine x ⟨r + 1, hr⟩ < n
    · obtain ⟨j, hj1, hjval⟩ := exists_eq_one_of_minJobOfCol_lt hlt
      have hle := hAssign.2 j ⟨r, Nat.lt_of_succ_lt hr⟩ hr
      have hj1' : x j ⟨r + 1, hr⟩ = 1 := hj1
      rw [hj1'] at hle
      by_contra hnot
      have hzero : ∑ k : Fin n with k.val < j.val, x k ⟨r, Nat.lt_of_succ_lt hr⟩ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k.val < j.val := (Finset.mem_filter.mp hk).2
        refine (hx.1 k ⟨r, Nat.lt_of_succ_lt hr⟩).eq_zero_of_ne_one fun hk1 ↦ ?_
        have hmle := minJobOfMachine_le_of_eq_one hk1
        dsimp at hmle hnot; omega
      linarith
    · exact le_trans (minJobOfCol_le_n _) (Nat.le_of_not_lt hlt)
  have hmono : ∀ (d r : ℕ) (hdr : r + d < m),
      minJobOfMachine x ⟨r, by omega⟩ ≤ minJobOfMachine x ⟨r + d, hdr⟩ := by
    intro d; induction d with
    | zero => intro r hdr; exact le_rfl
    | succ d ih => intro r hdr; exact le_trans (ih r (by omega)) (hadj (r + d) hdr)
  intro i k _ hik
  dsimp only
  have hle : i.val ≤ k.val := Fin.le_def.mp hik
  have hk_eq : k = ⟨i.val + (k.val - i.val), by omega⟩ := Fin.ext (Nat.add_sub_of_le hle).symm
  have hnat : minJobOfMachine x i ≤ minJobOfMachine x k := by
    simpa [← hk_eq] using hmono (k.val - i.val) i.val (by omega)
  have hreal : (minJobOfCol (toCols x i) : ℝ) ≤ minJobOfCol (toCols x k) := by exact_mod_cast hnat
  linarith

/-- Under `IsMasterDetFeasible`, `IsSymmetryBrokenAssign` is equivalent to
`Optimization.IsSymmetryBroken` on the negated minimum assigned job index. -/
theorem isSymmetryBrokenAssign_iff_isSymmetryBroken {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x) :
    IsSymmetryBrokenAssign x ↔
      Optimization.IsSymmetryBroken (fun _ : Fin m ↦ ())
        (fun mIdx ↦ -(minJobOfCol (toCols x mIdx) : ℝ)) :=
  ⟨isSymmetryBroken_of_isSymmetryBrokenAssign hx,
    isSymmetryBrokenAssign_of_isSymmetryBroken hx⟩

namespace MachineSchedulingProblem

/-- **Symmetry-Breaking Optimality Theorem (Minimization Form)**: any optimal weighted
CC-PMSP solution `x` (minimizing `-P.ccObjective`) can be machine-permuted via
`Optimization.isMinOn_symmetryBroken_of_isMinOn` to a feasible, symmetry-broken assignment
preserving optimality over both the full feasible set and the symmetry-broken subset. -/
theorem isMinOn_symmetryBrokenAssign_of_isMinOn_weightedCCP [Fintype Ω] {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsWeightedCCPFeasible x)
    (hMin : IsMinOn (fun v ↦ -P.ccObjective v) {v | P.IsWeightedCCPFeasible v} x) :
    ∃ π : Equiv.Perm (Fin m),
      P.IsWeightedCCPFeasible (permuteMachines x π) ∧
      IsSymmetryBrokenAssign (permuteMachines x π) ∧
      P.ccObjective (permuteMachines x π) = P.ccObjective x ∧
      IsMinOn (fun v ↦ -P.ccObjective v) {v | P.IsWeightedCCPFeasible v}
        (permuteMachines x π) ∧
      IsMinOn (fun v ↦ -P.ccObjective v)
        {v | P.IsWeightedCCPFeasible v ∧ IsSymmetryBrokenAssign v}
        (permuteMachines x π) := by
  have hMinCols : IsMinOn (fun u : Fin m → Fin n → ℝ ↦ -P.ccObjective (ofCols u))
      {u | P.IsWeightedCCPFeasible (ofCols u)} (toCols x) := fun u hu ↦ hMin hu
  obtain ⟨π, _, hFeas, hSB, hObj, hMinAll, _⟩ :=
    Optimization.isMinOn_symmetryBroken_of_isMinOn (P.isClassPermInvariant_weightedCCP)
      (fun col : Fin n → ℝ ↦ -(minJobOfCol col : ℝ)) hx hMinCols
  have hx' : P.IsWeightedCCPFeasible (permuteMachines x π) := hFeas
  have hObj' : P.ccObjective (permuteMachines x π) = P.ccObjective x := by
    have hneg : -P.ccObjective (permuteMachines x π) = -P.ccObjective x := hObj; linarith
  have hMinFull : IsMinOn (fun v ↦ -P.ccObjective v) {v | P.IsWeightedCCPFeasible v}
      (permuteMachines x π) := fun v hv ↦ hMinAll hv
  exact ⟨π, hx', isSymmetryBrokenAssign_of_isSymmetryBroken hx'.1 hSB, hObj', hMinFull,
    fun v hv ↦ hMinFull hv.1⟩

/-- **Symmetry-Breaking Optimality Theorem (Maximization Form)**: any maximizer `x` of
`P.ccObjective` over weighted CC-PMSP feasible assignments admits a machine permutation
satisfying `IsSymmetryBrokenAssign` with equal objective value, remaining optimal over both
the full feasible set and the symmetry-broken feasible set. -/
theorem isMaxOn_symmetryBrokenAssign_of_isMaxOn_weightedCCP [Fintype Ω] {n m : ℕ}
    {P : MachineSchedulingProblem (Fin n) (Fin m) Ω} {x : Fin n → Fin m → ℝ}
    (hx : P.IsWeightedCCPFeasible x)
    (hMax : IsMaxOn P.ccObjective {v | P.IsWeightedCCPFeasible v} x) :
    ∃ π : Equiv.Perm (Fin m),
      P.IsWeightedCCPFeasible (permuteMachines x π) ∧
      IsSymmetryBrokenAssign (permuteMachines x π) ∧
      P.ccObjective (permuteMachines x π) = P.ccObjective x ∧
      IsMaxOn P.ccObjective {v | P.IsWeightedCCPFeasible v} (permuteMachines x π) ∧
      IsMaxOn P.ccObjective {v | P.IsWeightedCCPFeasible v ∧ IsSymmetryBrokenAssign v}
        (permuteMachines x π) := by
  have hMin : IsMinOn (fun v ↦ -P.ccObjective v) {v | P.IsWeightedCCPFeasible v} x :=
    fun v hv ↦ neg_le_neg (hMax hv)
  obtain ⟨π, hx', hSB, hObj, hMin1, hMin2⟩ :=
    P.isMinOn_symmetryBrokenAssign_of_isMinOn_weightedCCP hx hMin
  exact ⟨π, hx', hSB, hObj, fun v hv ↦ neg_le_neg_iff.mp (hMin1 hv),
    fun v hv ↦ neg_le_neg_iff.mp (hMin2 hv)⟩

/-- Every deterministic master-feasible assignment admits a machine permutation satisfying
`IsSymmetryBrokenAssign` with identical objective value. -/
theorem exists_perm_isSymmetryBrokenAssign_of_isMasterDetFeasible {n m : ℕ}
    (P : MachineSchedulingProblem (Fin n) (Fin m) Ω) {x : Fin n → Fin m → ℝ}
    (hx : P.IsMasterDetFeasible x) :
    ∃ π : Equiv.Perm (Fin m),
      P.IsMasterDetFeasible (permuteMachines x π) ∧
      IsSymmetryBrokenAssign (permuteMachines x π) ∧
      P.ccObjective (permuteMachines x π) = P.ccObjective x := by
  obtain ⟨π, _, hFeas, _, hSB⟩ := Optimization.exists_symmetryBroken_of_isClassPermInvariant
    (P.isClassPermInvariant_masterDet) (fun col : Fin n → ℝ ↦ -(minJobOfCol col : ℝ)) hx
  have hx' : P.IsMasterDetFeasible (permuteMachines x π) := hFeas
  exact ⟨π, hx', isSymmetryBrokenAssign_of_isSymmetryBroken hx' hSB,
    P.ccObjective_permuteMachines x π⟩

/-- Every weighted finite-scenario CC-PMSP feasible assignment admits a machine permutation
satisfying `IsSymmetryBrokenAssign` with identical objective value. -/
theorem exists_perm_isSymmetryBrokenAssign_of_isWeightedCCPFeasible [Fintype Ω] {n m : ℕ}
    (P : MachineSchedulingProblem (Fin n) (Fin m) Ω) {x : Fin n → Fin m → ℝ}
    (hx : P.IsWeightedCCPFeasible x) :
    ∃ π : Equiv.Perm (Fin m),
      P.IsWeightedCCPFeasible (permuteMachines x π) ∧
      IsSymmetryBrokenAssign (permuteMachines x π) ∧
      P.ccObjective (permuteMachines x π) = P.ccObjective x := by
  obtain ⟨π, _, hFeas, _, hSB⟩ := Optimization.exists_symmetryBroken_of_isClassPermInvariant
    (P.isClassPermInvariant_weightedCCP) (fun col : Fin n → ℝ ↦ -(minJobOfCol col : ℝ)) hx
  have hx' : P.IsWeightedCCPFeasible (permuteMachines x π) := hFeas
  exact ⟨π, hx', isSymmetryBrokenAssign_of_isSymmetryBroken hx'.1 hSB,
    P.ccObjective_permuteMachines x π⟩

/-- Every measure-theoretic CC-PMSP feasible assignment admits a machine permutation
satisfying `IsSymmetryBrokenAssign` with identical objective value. -/
theorem exists_perm_isSymmetryBrokenAssign_of_isMeasureCCPFeasible [MeasurableSpace Ω]
    {n m : ℕ} (P : MachineSchedulingProblem (Fin n) (Fin m) Ω)
    (μ : MeasureTheory.Measure Ω) {x : Fin n → Fin m → ℝ}
    (hx : P.IsMeasureCCPFeasible μ x) :
    ∃ π : Equiv.Perm (Fin m),
      P.IsMeasureCCPFeasible μ (permuteMachines x π) ∧
      IsSymmetryBrokenAssign (permuteMachines x π) ∧
      P.ccObjective (permuteMachines x π) = P.ccObjective x := by
  obtain ⟨π, _, hFeas, _, hSB⟩ := Optimization.exists_symmetryBroken_of_isClassPermInvariant
    (P.isClassPermInvariant_measureCCP μ) (fun col : Fin n → ℝ ↦ -(minJobOfCol col : ℝ)) hx
  have hx' : P.IsMeasureCCPFeasible μ (permuteMachines x π) := hFeas
  have hdet := (isMeasureCCPFeasible_iff.mp hx').1
  exact ⟨π, hx', isSymmetryBrokenAssign_of_isSymmetryBroken hdet hSB,
    P.ccObjective_permuteMachines x π⟩

end MachineSchedulingProblem

section SymmetryExample

/-- First candidate assignment `5 × 3` matrix in the worked symmetry-breaking example:
jobs `{0, 2}` on machine `0`, jobs `{1, 4}` on machine `1`, job `3` on machine `2`. -/
def symExampleX1 : Fin 5 → Fin 3 → ℝ
  | 0, 0 | 1, 1 | 2, 0 | 3, 2 | 4, 1 => 1
  | _, _ => 0

/-- Second candidate assignment `5 × 3` matrix obtained by swapping machines `0` and `2`
of `symExampleX1`: jobs `{0, 2}` on machine `2`, `{1, 4}` on `1`, job `3` on `0`. -/
def symExampleX2 : Fin 5 → Fin 3 → ℝ
  | 0, 2 | 1, 1 | 2, 2 | 3, 0 | 4, 1 => 1
  | _, _ => 0

/-- `symExampleX2` is obtained from `symExampleX1` by swapping machines `0` and `2`. -/
theorem symExampleX2_eq_permuteMachines :
    symExampleX2 = permuteMachines symExampleX1 (Equiv.swap (0 : Fin 3) 2) := by
  funext j mIdx
  fin_cases j <;> fin_cases mIdx <;>
    simp [symExampleX2, symExampleX1, permuteMachines, Equiv.swap_apply_def]

/-- `symExampleX1` satisfies `IsMasterDetFeasible` whenever machine capacity `capB ≥ 2`. -/
theorem symExampleX1_isMasterDetFeasible
    (P : MachineSchedulingProblem (Fin 5) (Fin 3) Ω) (hB : 2 ≤ P.capB) :
    P.IsMasterDetFeasible symExampleX1 := by
  rw [MachineSchedulingProblem.isMasterDetFeasible_iff]
  refine ⟨fun j mIdx ↦ ?_, fun j ↦ ?_, fun mIdx ↦ ?_⟩
  · fin_cases j <;> fin_cases mIdx <;> simp [symExampleX1, isBinary_iff]
  · fin_cases j <;> simp [Fin.sum_univ_three, symExampleX1]
  · have hB' : (2 : ℝ) ≤ P.capB := by exact_mod_cast hB
    fin_cases mIdx <;> simp [Fin.sum_univ_five, symExampleX1] <;> linarith

/-- `symExampleX2` also satisfies `IsMasterDetFeasible` when `capB ≥ 2`. -/
theorem symExampleX2_isMasterDetFeasible
    (P : MachineSchedulingProblem (Fin 5) (Fin 3) Ω) (hB : 2 ≤ P.capB) :
    P.IsMasterDetFeasible symExampleX2 := by
  rw [symExampleX2_eq_permuteMachines,
    MachineSchedulingProblem.isMasterDetFeasible_permuteMachines_iff]
  exact symExampleX1_isMasterDetFeasible P hB

/-- `symExampleX1` satisfies both symmetry-breaking constraint families. -/
theorem symExampleX1_isSymmetryBrokenAssign : IsSymmetryBrokenAssign symExampleX1 := by
  refine ⟨fun j mIdx hlt ↦ ?_, fun j mIdx hm ↦ ?_⟩
  · fin_cases j <;> fin_cases mIdx <;> simp_all [symExampleX1]
  · fin_cases j <;> fin_cases mIdx <;>
      simp only [Finset.sum_filter, Fin.sum_univ_five, symExampleX1] <;> norm_num

/-- `symExampleX2` violates the first symmetry-breaking constraint at `(j, m) = (0, 2)`. -/
theorem symExampleX2_fails_first_constr :
    (0 : Fin 5).val < (2 : Fin 3).val ∧ symExampleX2 0 2 ≠ 0 := by simp [symExampleX2]

/-- `symExampleX2` violates the second symmetry-breaking constraint at `(j, m) = (1, 0)`. -/
theorem symExampleX2_fails_second_constr :
    ∃ hm : (0 : Fin 3).val + 1 < 3,
      ¬ (symExampleX2 1 ⟨(0 : Fin 3).val + 1, hm⟩ ≤
        ∑ k : Fin 5 with k.val < (1 : Fin 5).val, symExampleX2 k 0) := by
  refine ⟨by decide, ?_⟩
  simp [Finset.sum_filter, symExampleX2]

/-- `symExampleX2` fails `IsSymmetryBrokenAssign`. -/
theorem symExampleX2_not_isSymmetryBrokenAssign : ¬ IsSymmetryBrokenAssign symExampleX2 :=
  fun h ↦ symExampleX2_fails_first_constr.2 (h.1 0 2 symExampleX2_fails_first_constr.1)

end SymmetryExample

end SymmetryBreaking

/-! ### 2. Scenario Relaxation Inequality -/

section ScenarioRelaxation

variable {J M Ω : Type*}

/-- Minimum setup time `min_{k ∈ J} d_{jk}` over nonempty job index type `J`. -/
noncomputable def minJobSetup [Fintype J] [Nonempty J]
    (setup : J → Option J → ℝ) (j : J) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : J ↦ setup j (some k))

lemma minJobSetup_def [Fintype J] [Nonempty J] (setup : J → Option J → ℝ) (j : J) :
    minJobSetup setup j = Finset.univ.inf' Finset.univ_nonempty (fun k : J ↦ setup j (some k)) :=
  rfl

theorem minJobSetup_le [Fintype J] [Nonempty J] (setup : J → Option J → ℝ) (j k : J) :
    minJobSetup setup j ≤ setup j (some k) :=
  Finset.inf'_le (fun k' : J ↦ setup j (some k')) (Finset.mem_univ k)

theorem le_minJobSetup_iff [Fintype J] [Nonempty J] (setup : J → Option J → ℝ)
    (j : J) {c : ℝ} : c ≤ minJobSetup setup j ↔ ∀ k : J, c ≤ setup j (some k) := by
  rw [minJobSetup_def, Finset.le_inf'_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Minimum setup time `min_{k ∈ Option J} d_{jk}` over jobs and dummy end node `none`. -/
noncomputable def minOptSetup [Fintype J] (setup : J → Option J → ℝ) (j : J) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Option J ↦ setup j k)

lemma minOptSetup_def [Fintype J] (setup : J → Option J → ℝ) (j : J) :
    minOptSetup setup j = Finset.univ.inf' Finset.univ_nonempty (fun k : Option J ↦ setup j k) :=
  rfl

theorem minOptSetup_le [Fintype J] (setup : J → Option J → ℝ) (j : J) (k : Option J) :
    minOptSetup setup j ≤ setup j k :=
  Finset.inf'_le (fun k' : Option J ↦ setup j k') (Finset.mem_univ k)

theorem le_minOptSetup_iff [Fintype J] (setup : J → Option J → ℝ) (j : J) {c : ℝ} :
    c ≤ minOptSetup setup j ↔ ∀ k : Option J, c ≤ setup j k := by
  rw [minOptSetup_def, Finset.le_inf'_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

theorem minJobSetup_eq_zero_of_self_zero_nonneg [Fintype J] [Nonempty J]
    {setup : J → Option J → ℝ} {j : J} (hself : setup j (some j) = 0)
    (hnonneg : ∀ k : J, 0 ≤ setup j (some k)) : minJobSetup setup j = 0 :=
  le_antisymm ((minJobSetup_le setup j j).trans_eq hself)
    ((le_minJobSetup_iff setup j).mpr hnonneg)

theorem minJobSetup_le_minOptSetup [Fintype J] [Nonempty J]
    {setup : J → Option J → ℝ} {j : J} (hself : setup j (some j) = 0)
    (hnone : 0 ≤ setup j none) : minJobSetup setup j ≤ minOptSetup setup j := by
  rw [le_minOptSetup_iff]
  rintro (_ | k)
  · exact (minJobSetup_le setup j j).trans (hself.symm ▸ hnone)
  · exact minJobSetup_le setup j k

private lemma sum_toFinset_eq_map_sum [DecidableEq J] (f : J → ℝ) :
    ∀ L : List J, L.Nodup → ∑ j ∈ L.toFinset, f j = (L.map f).sum
  | [], _ => by simp
  | a :: as, hnodup => by
    have hna : a ∉ as.toFinset := by simpa using (List.nodup_cons.mp hnodup).1
    rw [List.toFinset_cons, Finset.sum_insert hna,
      sum_toFinset_eq_map_sum f as (List.nodup_cons.mp hnodup).2]
    simp

private lemma sum_binary_eq_list_map_sum [Fintype J] {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) {L : List J} (hLnodup : L.Nodup)
    (hLmem : ∀ j : J, j ∈ L ↔ x j m = 1) (f : J → ℝ) :
    ∑ j : J, x j m * f j = (L.map f).sum := by
  classical
  rw [← sum_toFinset_eq_map_sum f L hLnodup, ← Finset.sum_subset (Finset.subset_univ L.toFinset)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hLmem j).mp (List.mem_toFinset.mp hj), one_mul]
  · intro j _ hjnot
    rw [(hx j).eq_zero_of_ne_one fun h1 ↦ hjnot (List.mem_toFinset.mpr ((hLmem j).mpr h1)),
      zero_mul]

private lemma map_exec_add_minOptSetup_sum_le_seqTime [Fintype J]
    (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ∀ L : List J, (L.map fun j ↦ exec j + minOptSetup setup j).sum ≤ seqTime exec setup L
  | [] => by simp only [List.map_nil, List.sum_nil, seqTime_nil, le_rfl]
  | [j] => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      seqTime_singleton]
    exact add_le_add le_rfl (minOptSetup_le setup j none)
  | a :: b :: rest => by
    have ih := map_exec_add_minOptSetup_sum_le_seqTime exec setup (b :: rest)
    simp only [List.map_cons, List.sum_cons, seqTime_cons_cons] at ih ⊢
    exact add_le_add (add_le_add le_rfl (minOptSetup_le setup a (some b))) ih

/-- Unconditional lower bound for the `Option J` minimum-setup sum against `seqTime`, requiring no
nonnegativity or `d_{jj} = 0` assumptions. -/
theorem sum_mul_exec_add_minOptSetup_le_seqTime [Fintype J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) {x : J → M → ℝ} {m : M} (hx : ∀ j : J, IsBinary (x j m))
    {L : List J} (hLnodup : L.Nodup) (hLmem : ∀ j : J, j ∈ L ↔ x j m = 1) :
    ∑ j : J, x j m * (exec j + minOptSetup setup j) ≤ seqTime exec setup L := by
  rw [sum_binary_eq_list_map_sum hx hLnodup hLmem]
  exact map_exec_add_minOptSetup_sum_le_seqTime exec setup L

/-- Under `d_{jj} = 0` and nonnegative return setups `0 ≤ d_{j, none}`, the `min_{k ∈ J}`
minimum-setup sum is also bounded above by `seqTime`. -/
theorem sum_mul_exec_add_minJobSetup_le_seqTime [Fintype J] [Nonempty J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) (hself : ∀ j : J, setup j (some j) = 0)
    (hnone : ∀ j : J, 0 ≤ setup j none) {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) {L : List J} (hLnodup : L.Nodup)
    (hLmem : ∀ j : J, j ∈ L ↔ x j m = 1) :
    ∑ j : J, x j m * (exec j + minJobSetup setup j) ≤ seqTime exec setup L :=
  (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (minJobSetup_le_minOptSetup (hself j) (hnone j))) (hx j).nonneg).trans
    (sum_mul_exec_add_minOptSetup_le_seqTime exec setup hx hLnodup hLmem)

namespace MachineSchedulingProblem

/-- Literal scenario relaxation constraint over `k ∈ J`:
`∑_{j ∈ J} x_{jm} (t_j^ω + min_{k ∈ J} d_{jk}^ω) ≤ T + M (1 - z^ω)`. -/
def IsScenarioRelaxationFeasible [Fintype J] [Nonempty J]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) : Prop :=
  ∀ (m : M) (ω : Ω),
    ∑ j : J, x j m * (P.execTime ω j + minJobSetup (P.setupTime ω) j) ≤
      P.avail + P.bigM * (1 - z ω)

lemma isScenarioRelaxationFeasible_def [Fintype J] [Nonempty J]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    P.IsScenarioRelaxationFeasible x z = (∀ (m : M) (ω : Ω),
      ∑ j : J, x j m * (P.execTime ω j + minJobSetup (P.setupTime ω) j) ≤
        P.avail + P.bigM * (1 - z ω)) := rfl

@[simp, grind =] theorem isScenarioRelaxationFeasible_iff [Fintype J] [Nonempty J]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ} :
    P.IsScenarioRelaxationFeasible x z ↔ ∀ (m : M) (ω : Ω),
      ∑ j : J, x j m * (P.execTime ω j + minJobSetup (P.setupTime ω) j) ≤
        P.avail + P.bigM * (1 - z ω) := Iff.rfl

/-- Generalized scenario relaxation constraint over `k ∈ Option J`:
`∑_{j ∈ J} x_{jm} (t_j^ω + min_{k ∈ Option J} d_{jk}^ω) ≤ T + M (1 - z^ω)`. -/
def IsOptScenarioRelaxationFeasible [Fintype J]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) : Prop :=
  ∀ (m : M) (ω : Ω),
    ∑ j : J, x j m * (P.execTime ω j + minOptSetup (P.setupTime ω) j) ≤
      P.avail + P.bigM * (1 - z ω)

lemma isOptScenarioRelaxationFeasible_def [Fintype J]
    (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    P.IsOptScenarioRelaxationFeasible x z = (∀ (m : M) (ω : Ω),
      ∑ j : J, x j m * (P.execTime ω j + minOptSetup (P.setupTime ω) j) ≤
        P.avail + P.bigM * (1 - z ω)) := rfl

@[simp, grind =] theorem isOptScenarioRelaxationFeasible_iff [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ} :
    P.IsOptScenarioRelaxationFeasible x z ↔ ∀ (m : M) (ω : Ω),
      ∑ j : J, x j m * (P.execTime ω j + minOptSetup (P.setupTime ω) j) ≤
        P.avail + P.bigM * (1 - z ω) := Iff.rfl

/-- Validity of the `Option J` scenario relaxation from sequence feasibility, with no `d_{jj} = 0`
or sign hypotheses on execution or setup times. -/
theorem isOptScenarioRelaxationFeasible_of_seq [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hxPair : P.IsMasterPairFeasible x z)
    (hseq : ∀ ω : Ω, z ω = 1 → ∀ m : M, P.IsMachineSeqFeasible ω x m)
    (hbigM : ∀ ω : Ω, z ω = 0 → ∀ m : M, ∀ L : List J, L.Nodup →
      (∀ j : J, j ∈ L ↔ x j m = 1) →
      seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail + P.bigM) :
    P.IsOptScenarioRelaxationFeasible x z := by
  classical
  intro m ω
  have hxbin : ∀ j : J, IsBinary (x j m) := fun j ↦ hxPair.1.1 j m
  rcases hxPair.2.1 ω with hz0 | hz1
  · rw [hz0, sub_zero, mul_one]
    let L : List J := (Finset.univ.filter fun j : J ↦ x j m = 1).toList
    have hLmem : ∀ j : J, j ∈ L ↔ x j m = 1 := fun j ↦ by simp [L]
    exact (sum_mul_exec_add_minOptSetup_le_seqTime (P.execTime ω) (P.setupTime ω)
      hxbin (Finset.nodup_toList _) hLmem).trans
      (hbigM ω hz0 m L (Finset.nodup_toList _) hLmem)
  · rw [hz1, sub_self, mul_zero, add_zero]
    obtain ⟨L, hLnodup, hLmem, hLseq⟩ := hseq ω hz1 m
    exact (sum_mul_exec_add_minOptSetup_le_seqTime (P.execTime ω) (P.setupTime ω)
      hxbin hLnodup hLmem).trans hLseq

/-- Validity of the `Option J` scenario relaxation from SCF subproblem feasibility. -/
theorem isOptScenarioRelaxationFeasible_of_scf [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hT : 0 ≤ P.avail) (ht : ∀ ω j, 0 ≤ P.execTime ω j)
    (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hxPair : P.IsMasterPairFeasible x z)
    (hscf : ∀ ω : Ω, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)
    (hbigM : ∀ ω : Ω, z ω = 0 → ∀ m : M, ∀ L : List J, L.Nodup →
      (∀ j : J, j ∈ L ↔ x j m = 1) →
      seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail + P.bigM) :
    P.IsOptScenarioRelaxationFeasible x z :=
  P.isOptScenarioRelaxationFeasible_of_seq hxPair
    (fun ω hω m ↦ (isMachineSCFScheduleFeasible_iff_seq (fun j ↦ hxPair.1.1 j m)
      hT (ht ω) (hd ω) (hpos ω)).mp (hscf ω hω m)) hbigM

/-- Every weighted finite-scenario CC-PMSP feasible assignment admits a master indicator `z`
satisfying the `Option J` scenario relaxation whenever `bigM` dominates inactive sequences. -/
theorem exists_isOptScenarioRelaxationFeasible_of_isWeightedCCPFeasible
    [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω)
    (hT : 0 ≤ P.avail) (ht : ∀ ω j, 0 ≤ P.execTime ω j)
    (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hbigM : ∀ ω : Ω, ∀ L : List J, L.Nodup →
      seqTime (P.execTime ω) (P.setupTime ω) L ≤ P.avail + P.bigM)
    {x : J → M → ℝ} (hx : P.IsWeightedCCPFeasible x) :
    ∃ z : Ω → ℝ, P.IsMasterPairFeasible x z ∧ P.IsOptScenarioRelaxationFeasible x z := by
  obtain ⟨z, hzPair, hzFeas⟩ := (P.isWeightedCCPFeasible_iff_exists_masterPair hp).mp hx
  exact ⟨z, hzPair, P.isOptScenarioRelaxationFeasible_of_scf hT ht hd hpos hzPair hzFeas
    fun ω _ _ L hL _ ↦ hbigM ω L hL⟩

/-- Validity of the literal `min_{k ∈ J}` scenario relaxation from sequence feasibility under
`d_{jj}^ω = 0` and nonnegative setup times. -/
theorem isScenarioRelaxationFeasible_of_seq [Fintype J] [Nonempty J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hd0 : ∀ ω j, P.setupTime ω j (some j) = 0)
    (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hxPair : P.IsMasterPairFeasible x z)
    (hseq : ∀ ω : Ω, z ω = 1 → ∀ m : M, P.IsMachineSeqFeasible ω x m)
    (hbigM : ∀ ω : Ω, z ω = 0 → ∀ m : M,
      ∑ j : J, x j m * P.execTime ω j ≤ P.avail + P.bigM) :
    P.IsScenarioRelaxationFeasible x z := by
  intro m ω
  rcases hxPair.2.1 ω with hz0 | hz1
  · rw [hz0, sub_zero, mul_one]
    have hmin0 : ∀ j : J, minJobSetup (P.setupTime ω) j = 0 := fun j ↦
      minJobSetup_eq_zero_of_self_zero_nonneg (hd0 ω j) fun k ↦ hd ω j (some k)
    simpa [hmin0] using hbigM ω hz0 m
  · rw [hz1, sub_self, mul_zero, add_zero]
    obtain ⟨L, hLnodup, hLmem, hLseq⟩ := hseq ω hz1 m
    exact (sum_mul_exec_add_minJobSetup_le_seqTime (P.execTime ω) (P.setupTime ω)
      (hd0 ω) (fun j ↦ hd ω j none) (fun j ↦ hxPair.1.1 j m) hLnodup hLmem).trans hLseq

/-- Validity of the literal `min_{k ∈ J}` scenario relaxation from SCF subproblem feasibility
under `d_{jj}^ω = 0`, nonnegativity, and the big-`M` bound for `z^ω = 0`. -/
theorem isScenarioRelaxationFeasible_of_scf [Fintype J] [Nonempty J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hT : 0 ≤ P.avail) (ht : ∀ ω j, 0 ≤ P.execTime ω j)
    (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hd0 : ∀ ω j, P.setupTime ω j (some j) = 0)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hxPair : P.IsMasterPairFeasible x z)
    (hscf : ∀ ω : Ω, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)
    (hbigM : ∀ ω : Ω, z ω = 0 → ∀ m : M,
      ∑ j : J, x j m * P.execTime ω j ≤ P.avail + P.bigM) :
    P.IsScenarioRelaxationFeasible x z :=
  P.isScenarioRelaxationFeasible_of_seq hd0 hd hxPair
    (fun ω hω m ↦ (isMachineSCFScheduleFeasible_iff_seq (fun j ↦ hxPair.1.1 j m)
      hT (ht ω) (hd ω) (hpos ω)).mp (hscf ω hω m)) hbigM

/-- Parameter-level big-`M` corollary for the literal scenario relaxation: when `bigM` upper
bounds total scenario execution time `∑ j, t_j^ω` and `0 ≤ avail`, every weighted CC-PMSP
feasible solution extends to satisfy `IsScenarioRelaxationFeasible`. -/
theorem exists_isScenarioRelaxationFeasible_of_isWeightedCCPFeasible
    [Fintype J] [Nonempty J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω)
    (hT : 0 ≤ P.avail) (ht : ∀ ω j, 0 ≤ P.execTime ω j)
    (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hd0 : ∀ ω j, P.setupTime ω j (some j) = 0)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hbigM : ∀ ω : Ω, ∑ j : J, P.execTime ω j ≤ P.bigM)
    {x : J → M → ℝ} (hx : P.IsWeightedCCPFeasible x) :
    ∃ z : Ω → ℝ, P.IsMasterPairFeasible x z ∧ P.IsScenarioRelaxationFeasible x z := by
  obtain ⟨z, hzPair, hzFeas⟩ := (P.isWeightedCCPFeasible_iff_exists_masterPair hp).mp hx
  refine ⟨z, hzPair, P.isScenarioRelaxationFeasible_of_scf hT ht hd hd0 hpos hzPair hzFeas ?_⟩
  intro ω _ m
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    mul_le_of_le_one_left (ht ω j) (hzPair.1.1 j m).le_one
  linarith [hbigM ω]

end MachineSchedulingProblem

/-- **Sharpness witness (`d_{jj} > 0`)**: on a single job and machine with `t_0 = 2`,
`d_{0, some 0} = 5`, `d_{0, none} = 0`, and `T = 2`, the assignment `x = 1` with `z = 1`
is SCF/sequence feasible and satisfies `IsOptScenarioRelaxationFeasible`, yet violates the
literal `min_{k ∈ J}` scenario relaxation `IsScenarioRelaxationFeasible`. -/
theorem seqFeasible_not_literalScenarioRelaxation_of_pos_selfSetup :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1))
      (x : Fin 1 → Fin 1 → ℝ) (z : Fin 1 → ℝ),
      (∀ ω, 0 ≤ P.prob ω) ∧
      0 ≤ P.avail ∧
      (∀ ω j, 0 ≤ P.execTime ω j) ∧
      (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
      (∀ ω, ∀ j k : Fin 1, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) ∧
      P.IsMasterPairFeasible x z ∧
      P.IsMachineSeqFeasible 0 x 0 ∧
      P.IsMachineSCFScheduleFeasible 0 x 0 ∧
      P.IsWeightedCCPFeasible x ∧
      P.IsOptScenarioRelaxationFeasible x z ∧
      ¬ P.IsScenarioRelaxationFeasible x z := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 1) :=
    { utility := fun _ ↦ 1, execTime := fun _ _ ↦ 2,
      setupTime := fun _ _ k ↦ match k with | none => 0 | some _ => 5,
      avail := 2, capB := 1, risk := 0, prob := fun _ ↦ 1, bigM := 7 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 1
  have hT : 0 ≤ P.avail := by norm_num [P]
  have ht : ∀ ω j, 0 ≤ P.execTime ω j := fun _ _ ↦ by norm_num [P]
  have hd : ∀ ω j k, 0 ≤ P.setupTime ω j k := fun _ _ k ↦ by cases k <;> norm_num [P]
  have hpos : ∀ ω, ∀ j k : Fin 1, j ≠ k →
      0 < P.execTime ω j + P.setupTime ω j (some k) :=
    fun _ j k hne ↦ absurd (Subsingleton.elim j k) hne
  have hseq : P.IsMachineSeqFeasible 0 x 0 :=
    ⟨[0], List.nodup_singleton 0, fun j ↦ by fin_cases j; simp [x], by simp [P]⟩
  have hscf : P.IsMachineSCFScheduleFeasible 0 x 0 :=
    (isMachineSCFScheduleFeasible_iff_seq (P := P) (ω := 0) (m := 0)
      (fun _ ↦ isBinary_one) hT (ht 0) (hd 0) (hpos 0)).mpr hseq
  have hpair : P.IsMasterPairFeasible x z :=
    ⟨⟨fun _ _ ↦ isBinary_one, fun _ ↦ by simp [x], fun _ ↦ by simp [x, P]⟩,
      fun _ ↦ isBinary_one, by simp [z, P]⟩
  have hwccp : P.IsWeightedCCPFeasible x := by
    rw [P.isWeightedCCPFeasible_iff_exists_masterPair (fun _ ↦ by norm_num [P])]
    exact ⟨z, hpair, fun ω _ m ↦ by fin_cases ω; fin_cases m; exact hscf⟩
  have hopt : P.IsOptScenarioRelaxationFeasible x z := by
    intro m ω; fin_cases m; fin_cases ω
    have hmin : minOptSetup (P.setupTime 0) 0 ≤ 0 := by
      simpa [P] using minOptSetup_le (P.setupTime 0) 0 none
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x, one_mul, z,
      sub_self, mul_zero, add_zero]
    dsimp [P] at hmin ⊢; linarith
  have hnot : ¬ P.IsScenarioRelaxationFeasible x z := fun h ↦ by
    have h0 := h 0 0
    have hmin : (5 : ℝ) ≤ minJobSetup (P.setupTime 0) 0 :=
      (le_minJobSetup_iff _ _).mpr fun _ ↦ by norm_num [P]
    simp [x, z, P] at h0; linarith
  exact ⟨P, x, z, fun _ ↦ by norm_num [P], hT, ht, hd, hpos, hpair, hseq, hscf, hwccp, hopt, hnot⟩

end ScenarioRelaxation

/-! ### 3. Master Scenarios and Optimistic Scenario Valid Inequalities -/

section AppendixD

section MasterScenarios

variable {J M Ω : Type*}

namespace MachineSchedulingProblem

/-- Master Scenarios probability inequality on subset `Ω_MS : Finset Ω`:
`1 - ε - ∑_{ω ∈ Ω \ Ω_MS} p^ω ≤ ∑_{ω ∈ Ω_MS} p^ω z^ω`. -/
def IsMasterScenariosSumFeasible [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (z : Ω → ℝ) : Prop :=
  1 - P.risk - ∑ ω ∈ Ω_MSᶜ, P.prob ω ≤ ∑ ω ∈ Ω_MS, P.prob ω * z ω

lemma isMasterScenariosSumFeasible_def [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (z : Ω → ℝ) :
    P.IsMasterScenariosSumFeasible Ω_MS z =
      (1 - P.risk - ∑ ω ∈ Ω_MSᶜ, P.prob ω ≤ ∑ ω ∈ Ω_MS, P.prob ω * z ω) := rfl

@[simp, grind =] theorem isMasterScenariosSumFeasible_iff [Fintype Ω] [DecidableEq Ω]
    {P : MachineSchedulingProblem J M Ω} {Ω_MS : Finset Ω} {z : Ω → ℝ} :
    P.IsMasterScenariosSumFeasible Ω_MS z ↔
      1 - P.risk - ∑ ω ∈ Ω_MSᶜ, P.prob ω ≤ ∑ ω ∈ Ω_MS, P.prob ω * z ω := Iff.rfl

/-- Literal Master Scenarios augmentation: master pair feasibility, the scenario-subset chance
lower bound, and unconditional scheduling feasibility on every `ω ∈ Ω_MS`. -/
def IsLiteralMasterScenariosFeasible [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    Prop :=
  P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
    (∀ ω ∈ Ω_MS, ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)

lemma isLiteralMasterScenariosFeasible_def [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    P.IsLiteralMasterScenariosFeasible Ω_MS x z =
      (P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
        (∀ ω ∈ Ω_MS, ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)) := rfl

@[simp, grind =] theorem isLiteralMasterScenariosFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {P : MachineSchedulingProblem J M Ω} {Ω_MS : Finset Ω}
    {x : J → M → ℝ} {z : Ω → ℝ} :
    P.IsLiteralMasterScenariosFeasible Ω_MS x z ↔
      P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
        (∀ ω ∈ Ω_MS, ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m) := Iff.rfl

/-- Repaired Master Scenarios augmentation: scheduling feasibility for `ω ∈ Ω_MS` is
activated only when `z^ω = 1`. -/
def IsRepairedMasterScenariosFeasible [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    Prop :=
  P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
    (∀ ω ∈ Ω_MS, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)

lemma isRepairedMasterScenariosFeasible_def [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (P : MachineSchedulingProblem J M Ω) (Ω_MS : Finset Ω) (x : J → M → ℝ) (z : Ω → ℝ) :
    P.IsRepairedMasterScenariosFeasible Ω_MS x z =
      (P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
        (∀ ω ∈ Ω_MS, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m)) := rfl

@[simp, grind =] theorem isRepairedMasterScenariosFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {P : MachineSchedulingProblem J M Ω} {Ω_MS : Finset Ω}
    {x : J → M → ℝ} {z : Ω → ℝ} :
    P.IsRepairedMasterScenariosFeasible Ω_MS x z ↔
      P.IsMasterPairFeasible x z ∧ P.IsMasterScenariosSumFeasible Ω_MS z ∧
        (∀ ω ∈ Ω_MS, z ω = 1 → ∀ m : M, P.IsMachineSCFScheduleFeasible ω x m) := Iff.rfl

/-- **Validity of the Master Scenarios sum inequality**: for any scenario subset `Ω_MS`,
any master-feasible pair `(x, z)` with nonnegative scenario weights satisfies
`IsMasterScenariosSumFeasible Ω_MS z`. -/
theorem isMasterScenariosSumFeasible_of_masterPair [Fintype J] [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hpair : P.IsMasterPairFeasible x z) (hp : ∀ ω : Ω, 0 ≤ P.prob ω)
    (Ω_MS : Finset Ω) : P.IsMasterScenariosSumFeasible Ω_MS z := by
  rw [isMasterScenariosSumFeasible_iff]
  have hsplit := Finset.sum_add_sum_compl Ω_MS (fun ω ↦ P.prob ω * z ω)
  have hcomp : ∑ ω ∈ Ω_MSᶜ, P.prob ω * z ω ≤ ∑ ω ∈ Ω_MSᶜ, P.prob ω :=
    Finset.sum_le_sum fun ω _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (hpair.2.1 ω).le_one (hp ω)
  linarith [hpair.2.2]

/-- Under uniform scenario weights `1 / |Ω|` and `⌊ε * |Ω|⌋₊ < |Ω_MS|`, the Master Scenarios
sum inequality forces `z^ω = 1` for at least one scenario `ω ∈ Ω_MS`. -/
theorem exists_mem_masterScenarios_eq_one [Fintype J] [Fintype M] [Fintype Ω] [Nonempty Ω]
    {P : MachineSchedulingProblem J M Ω} {x : J → M → ℝ} {z : Ω → ℝ}
    (hprob : P.prob = ChanceConstrained.uniformScenarioWeight Ω)
    {Ω_MS : Finset Ω} (hcard : ⌊P.risk * (Fintype.card Ω : ℝ)⌋₊ < Ω_MS.card)
    (hpair : P.IsMasterPairFeasible x z) : ∃ ω ∈ Ω_MS, z ω = 1 := by
  classical
  have hp : ∀ ω : Ω, 0 ≤ P.prob ω := fun ω ↦ by
    rw [hprob, ChanceConstrained.uniformScenarioWeight_apply]; positivity
  have hms := isMasterScenariosSumFeasible_iff.mp
    (isMasterScenariosSumFeasible_of_masterPair hpair hp Ω_MS)
  by_contra hnone
  push Not at hnone
  have hzero : ∑ ω ∈ Ω_MS, P.prob ω * z ω = 0 := Finset.sum_eq_zero fun ω hω ↦ by
    rw [(hpair.2.1 ω).eq_zero_of_ne_one (hnone ω hω), mul_zero]
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcompl_sum : ∑ ω ∈ Ω_MSᶜ, P.prob ω = (Ω_MSᶜ.card : ℝ) / (Fintype.card Ω : ℝ) := by
    simp [hprob, ChanceConstrained.uniformScenarioWeight_apply, div_eq_inv_mul, mul_comm]
  have hcast : (Ω_MSᶜ.card : ℝ) + (Ω_MS.card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast (show Ω_MSᶜ.card + Ω_MS.card = Fintype.card Ω by
      rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ Ω_MS)])
  rw [hzero, hcompl_sum] at hms
  have hdiv : (Ω_MS.card : ℝ) / (Fintype.card Ω : ℝ) ≤ P.risk := by
    have hsub : 1 - (Ω_MSᶜ.card : ℝ) / (Fintype.card Ω : ℝ) =
        (Ω_MS.card : ℝ) / (Fintype.card Ω : ℝ) := by field_simp [hNpos.ne']; linarith
    linarith
  exact absurd (Nat.le_floor ((div_le_iff₀ hNpos).mp hdiv)) (not_le_of_gt hcard)

/-- Every weighted finite-scenario CC-PMSP feasible assignment extends to satisfy the repaired
Master Scenarios constraints for any subset `Ω_MS`. -/
theorem exists_isRepairedMasterScenariosFeasible_of_isWeightedCCPFeasible
    [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω)
    (Ω_MS : Finset Ω) {x : J → M → ℝ} (hx : P.IsWeightedCCPFeasible x) :
    ∃ z : Ω → ℝ, P.IsRepairedMasterScenariosFeasible Ω_MS x z := by
  obtain ⟨z, hzPair, hzFeas⟩ := (P.isWeightedCCPFeasible_iff_exists_masterPair hp).mp hx
  exact ⟨z, hzPair, P.isMasterScenariosSumFeasible_of_masterPair hzPair hp Ω_MS,
    fun ω _ hω ↦ hzFeas ω hω⟩

/-- When `Ω_MS = Finset.univ`, existence of `z` satisfying the repaired Master Scenarios
constraints is equivalent to `P.IsWeightedCCPFeasible x`. -/
theorem isWeightedCCPFeasible_iff_exists_isRepairedMasterScenariosFeasible_univ
    [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq Ω]
    {P : MachineSchedulingProblem J M Ω} (hp : ∀ ω : Ω, 0 ≤ P.prob ω)
    {x : J → M → ℝ} :
    P.IsWeightedCCPFeasible x ↔
      ∃ z : Ω → ℝ, P.IsRepairedMasterScenariosFeasible Finset.univ x z := by
  refine ⟨P.exists_isRepairedMasterScenariosFeasible_of_isWeightedCCPFeasible hp Finset.univ, ?_⟩
  rintro ⟨z, hzPair, _, hzFeas⟩
  exact (P.isWeightedCCPFeasible_iff_exists_masterPair hp).mpr
    ⟨z, hzPair, fun ω hω m ↦ hzFeas ω (Finset.mem_univ ω) hω m⟩

end MachineSchedulingProblem

/-- **Counterexample to literal Master Scenarios subproblem fixing**: with two equiprobable
scenarios (`ε = 0.5`, `Ω_MS = Finset.univ` of size `⌊0.5 * 2⌋₊ + 1 = 2`), assigning `x = 1`
is feasible and optimal (`ccObjective x = 1`) for CC-PMSP (feasible in scenario `0`, infeasible
in scenario `1`), yet literal `IsLiteralMasterScenariosFeasible` rejects `x` and restricts
all feasible objectives to at most `0`. -/
theorem literalMasterScenarios_rejects_weightedCCPFeasible :
    ∃ (P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 2))
      (Ω_MS : Finset (Fin 2)) (x : Fin 1 → Fin 1 → ℝ),
      (∀ ω, 0 ≤ P.prob ω) ∧
      0 ≤ P.avail ∧
      (∀ ω j, 0 ≤ P.execTime ω j) ∧
      (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
      (∀ ω, ∀ j k : Fin 1, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) ∧
      Ω_MS.card = ⌊P.risk * (Fintype.card (Fin 2) : ℝ)⌋₊ + 1 ∧
      P.IsWeightedCCPFeasible x ∧
      0 < P.ccObjective x ∧
      (∀ x' z', P.IsLiteralMasterScenariosFeasible Ω_MS x' z' → P.ccObjective x' ≤ 0) ∧
      ∀ z : Fin 2 → ℝ, ¬ P.IsLiteralMasterScenariosFeasible Ω_MS x z := by
  let P : MachineSchedulingProblem (Fin 1) (Fin 1) (Fin 2) :=
    { utility := fun _ ↦ 1, execTime := fun ω _ ↦ if ω = 0 then 1 else 2,
      setupTime := fun _ _ _ ↦ 0, avail := 1, capB := 1, risk := 1 / 2,
      prob := fun _ ↦ 1 / 2, bigM := 4 }
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hT : 0 ≤ P.avail := by norm_num [P]
  have ht : ∀ ω j, 0 ≤ P.execTime ω j := fun ω _ ↦ by fin_cases ω <;> norm_num [P]
  have hd : ∀ ω j k, 0 ≤ P.setupTime ω j k := fun _ _ _ ↦ by norm_num [P]
  have hpos : ∀ ω, ∀ j k : Fin 1, j ≠ k →
      0 < P.execTime ω j + P.setupTime ω j (some k) :=
    fun _ j k hne ↦ absurd (Subsingleton.elim j k) hne
  have hcard : (Finset.univ : Finset (Fin 2)).card =
      ⌊P.risk * (Fintype.card (Fin 2) : ℝ)⌋₊ + 1 := by
    have hmul : P.risk * (Fintype.card (Fin 2) : ℝ) = 1 := by norm_num [P]
    rw [hmul, Nat.floor_one]; rfl
  have hwccp : P.IsWeightedCCPFeasible x := by
    rw [P.isWeightedCCPFeasible_iff_exists_masterPair (fun _ ↦ by norm_num [P])]
    refine ⟨fun ω ↦ if ω = 0 then 1 else 0, ⟨?_, fun ω ↦ ?_, ?_⟩, fun ω hω m ↦ ?_⟩
    · simp [MachineSchedulingProblem.isMasterDetFeasible_iff, x, P]
    · fin_cases ω <;> simp [isBinary_iff]
    · simp [P]; norm_num
    · have hω0 : ω = 0 := by fin_cases ω <;> simp_all
      subst hω0; have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
      exact (isMachineSCFScheduleFeasible_iff_seq (P := P) (ω := 0) (m := 0)
        (fun _ ↦ isBinary_one) hT (ht 0) (hd 0) (hpos 0)).mpr
        ⟨[0], List.nodup_singleton 0, fun j ↦ by fin_cases j; simp [x], by simp [P]⟩
  have hobj : 0 < P.ccObjective x := by simp [MachineSchedulingProblem.ccObjective_apply, x, P]
  have hbound : ∀ x' z', P.IsLiteralMasterScenariosFeasible Finset.univ x' z' →
      P.ccObjective x' ≤ 0 := by
    intro x' z' hlit
    have hxbin : ∀ j, IsBinary (x' j 0) := fun j ↦ hlit.1.1.1 j 0
    obtain ⟨L, hLnodup, hLmem, hLseq⟩ :=
      (isMachineSCFScheduleFeasible_iff_seq hxbin hT (ht 1) (hd 1) (hpos 1)).mp
        (hlit.2.2 1 (Finset.mem_univ 1) 0)
    have hx0 : x' 0 0 = 0 := (hxbin 0).eq_zero_of_ne_one fun hx1 ↦ by
      have hmem : (0 : Fin 1) ∈ L := (hLmem 0).mpr hx1
      cases L with
      | nil => simp at hmem
      | cons a as =>
        have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
        cases as with
        | nil => simp [P] at hLseq
        | cons b bs =>
          have hb0 : b = 0 := Subsingleton.elim b 0; subst hb0
          exact (List.nodup_cons.mp hLnodup).1 List.mem_cons_self
    simp [MachineSchedulingProblem.ccObjective_apply, hx0, P]
  exact ⟨P, Finset.univ, x, fun _ ↦ by norm_num [P], hT, ht, hd, hpos,
    hcard, hwccp, hobj, hbound, fun z hlit ↦ by linarith [hbound x z hlit]⟩

end MasterScenarios

section OptimisticScenario

variable {J M Ω : Type*}

/-- The optimistic scenario `ω*` problem on `Unit` scenario space with minimum execution times
`min_{ω ∈ Ω} t_j^ω` and minimum setup times `min_{ω ∈ Ω} d_{jk}^ω`. -/
noncomputable def optimisticProblem [Fintype Ω] [Nonempty Ω]
    (P : MachineSchedulingProblem J M Ω) : MachineSchedulingProblem J M Unit where
  utility := P.utility
  execTime := fun _ j ↦ Finset.univ.inf' Finset.univ_nonempty (fun ω ↦ P.execTime ω j)
  setupTime := fun _ j k ↦ Finset.univ.inf' Finset.univ_nonempty (fun ω ↦ P.setupTime ω j k)
  avail := P.avail
  capB := P.capB
  risk := P.risk
  prob := fun _ ↦ 1
  bigM := P.bigM

@[simp] theorem optimisticProblem_avail [Fintype Ω] [Nonempty Ω]
    (P : MachineSchedulingProblem J M Ω) : (optimisticProblem P).avail = P.avail := rfl

@[simp] theorem optimisticProblem_capB [Fintype Ω] [Nonempty Ω]
    (P : MachineSchedulingProblem J M Ω) : (optimisticProblem P).capB = P.capB := rfl

theorem optimisticProblem_execTime_le [Fintype Ω] [Nonempty Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (j : J) :
    (optimisticProblem P).execTime () j ≤ P.execTime ω j :=
  Finset.inf'_le (fun ω' ↦ P.execTime ω' j) (Finset.mem_univ ω)

theorem optimisticProblem_setupTime_le [Fintype Ω] [Nonempty Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (j : J) (k : Option J) :
    (optimisticProblem P).setupTime () j k ≤ P.setupTime ω j k :=
  Finset.inf'_le (fun ω' ↦ P.setupTime ω' j k) (Finset.mem_univ ω)

theorem optimisticProblem_execTime_nonneg [Fintype Ω] [Nonempty Ω]
    {P : MachineSchedulingProblem J M Ω} (ht : ∀ ω j, 0 ≤ P.execTime ω j) (j : J) :
    0 ≤ (optimisticProblem P).execTime () j :=
  Finset.le_inf' Finset.univ_nonempty (fun ω ↦ P.execTime ω j) fun ω _ ↦ ht ω j

theorem optimisticProblem_setupTime_nonneg [Fintype Ω] [Nonempty Ω]
    {P : MachineSchedulingProblem J M Ω} (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (j : J) (k : Option J) : 0 ≤ (optimisticProblem P).setupTime () j k :=
  Finset.le_inf' Finset.univ_nonempty (fun ω ↦ P.setupTime ω j k) fun ω _ ↦ hd ω j k

theorem optimisticProblem_isMasterDetFeasible_iff [Fintype J] [Fintype M] [Fintype Ω]
    [Nonempty Ω] (P : MachineSchedulingProblem J M Ω) (x : J → M → ℝ) :
    (optimisticProblem P).IsMasterDetFeasible x ↔ P.IsMasterDetFeasible x := Iff.rfl

private lemma seqTailTime_mono {exec₁ exec₂ : J → ℝ} {setup₁ setup₂ : J → Option J → ℝ}
    (hexec : ∀ j, exec₁ j ≤ exec₂ j) (hsetup : ∀ j k, setup₁ j k ≤ setup₂ j k) :
    ∀ (prev : J) (ks : List J),
      seqTailTime exec₁ setup₁ prev ks ≤ seqTailTime exec₂ setup₂ prev ks
  | _, [] => le_rfl
  | prev, k :: ks =>
    add_le_add (add_le_add (hsetup prev (some k)) (hexec k)) (seqTailTime_mono hexec hsetup k ks)

private lemma seqTime_mono {exec₁ exec₂ : J → ℝ} {setup₁ setup₂ : J → Option J → ℝ}
    (hexec : ∀ j, exec₁ j ≤ exec₂ j) (hsetup : ∀ j k, setup₁ j k ≤ setup₂ j k) :
    ∀ L : List J, seqTime exec₁ setup₁ L ≤ seqTime exec₂ setup₂ L
  | [] => le_rfl
  | j :: js => add_le_add
    (add_le_add (hexec j) (seqTailTime_mono hexec hsetup j js)) (hsetup _ none)

private lemma sum_ite_eq_right {α : Type*} [Fintype α] [DecidableEq α]
    (p : Prop) [Decidable p] (x₀ : α) (c : ℝ) :
    (∑ x : α, if p ∧ x = x₀ then c else 0) = if p then c else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma sum_ite_eq_left {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (p : Prop) [Decidable p] (c : ℝ) :
    (∑ x : α, if x = x₀ ∧ p then c else 0) = if p then c else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma sum_ite_mul_right {α : Type*} [Fintype α] [DecidableEq α]
    (p : Prop) [Decidable p] (x₀ : α) (f : α → ℝ) :
    (∑ x : α, (if p ∧ x = x₀ then (1 : ℝ) else 0) * f x) = if p then f x₀ else 0 := by
  by_cases hp : p <;> simp [hp]

private def chainTailY [DecidableEq J] : List J → Option J → Option J → ℝ
  | [], _, _ => 0
  | [j], a, b => if a = some j ∧ b = none then 1 else 0
  | j :: k :: rest, a, b =>
    (if a = some j ∧ b = some k then 1 else 0) + chainTailY (k :: rest) a b

private def chainY [DecidableEq J] : List J → Option J → Option J → ℝ
  | [], a, b => if a = none ∧ b = none then 1 else 0
  | j :: rest, a, b =>
    (if a = none ∧ b = some j then 1 else 0) + chainTailY (j :: rest) a b

private def chainU [DecidableEq J] (exec : J → ℝ) (setup : J → Option J → ℝ) :
    List J → ℝ → Option J → Option J → ℝ
  | [], _, _, _ => 0
  | [j], acc, a, b => if a = some j ∧ b = none then acc + exec j + setup j none else 0
  | j :: k :: rest, acc, a, b =>
    (if a = some j ∧ b = some k then acc + exec j + setup j (some k) else 0) +
      chainU exec setup (k :: rest) (acc + exec j + setup j (some k)) a b

private lemma chainTailY_none_left [DecidableEq J] :
    ∀ (L : List J) (b : Option J), chainTailY L none b = 0
  | [], _ => rfl
  | [_], _ => by simp [chainTailY]
  | _ :: k :: rest, b => by simp [chainTailY, chainTailY_none_left (k :: rest) b]

private lemma chainTailY_eq_zero_of_not_mem [DecidableEq J] {j : J} :
    ∀ (L : List J), j ∉ L → ∀ a, chainTailY L (some j) a = 0 ∧ chainTailY L a (some j) = 0
  | [], _, _ => ⟨rfl, rfl⟩
  | [j0], hj, a => by
    have hne : j ≠ j0 := fun h ↦ hj (h ▸ List.mem_singleton_self _)
    simp [chainTailY, hne]
  | j0 :: k :: rest, hj, a => by
    have hne0 : j ≠ j0 := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hnot : j ∉ k :: rest := fun h ↦ hj (List.mem_cons_of_mem j0 h)
    have hnek : j ≠ k := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have ih := chainTailY_eq_zero_of_not_mem (k :: rest) hnot a
    simp [chainTailY, hne0, hnek, ih.1, ih.2]

private lemma chainTailY_self_eq_zero [DecidableEq J] :
    ∀ (L : List J), L.Nodup → ∀ j : J, chainTailY L (some j) (some j) = 0
  | [], _, _ => rfl
  | [_], _, _ => by simp [chainTailY]
  | j0 :: k :: rest, hnodup, j => by
    have hne : j0 ≠ k := fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
    have ih := chainTailY_self_eq_zero (k :: rest) (List.nodup_cons.mp hnodup).2 j
    by_cases hj : j = j0
    · subst hj; simp [chainTailY, hne, ih]
    · simp [chainTailY, hj, ih]

private lemma chainTailY_isBinary [DecidableEq J] :
    ∀ (L : List J), L.Nodup → ∀ a b, IsBinary (chainTailY L a b)
  | [], _, _, _ => isBinary_zero
  | [_], _, _, _ => Optimization.isBinary_ite _
  | j0 :: k :: rest, hnodup, a, b => by
    have ih := chainTailY_isBinary (k :: rest) (List.nodup_cons.mp hnodup).2 a b
    dsimp [chainTailY]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [(chainTailY_eq_zero_of_not_mem (k :: rest) (List.nodup_cons.mp hnodup).1 (some k)).1,
        add_zero]
      exact isBinary_one
    · rw [zero_add]; exact ih

private lemma chainY_isBinary [DecidableEq J] (L : List J) (hnodup : L.Nodup) (a b : Option J) :
    IsBinary (chainY L a b) := by
  cases L with
  | nil => exact Optimization.isBinary_ite _
  | cons j0 rest =>
    dsimp [chainY]; split_ifs with h
    · rcases h with ⟨rfl, _⟩; rw [chainTailY_none_left, add_zero]; exact isBinary_one
    · rw [zero_add]; exact chainTailY_isBinary (j0 :: rest) hnodup a b

private lemma sum_chainTailY_out [Fintype J] [DecidableEq J] :
    ∀ (L : List J), L.Nodup → ∀ j : J,
      ∑ b : Option J, chainTailY L (some j) b = if j ∈ L then 1 else 0
  | [], _, _ => by simp [chainTailY]
  | [j0], _, j => by by_cases hj : j = j0 <;> simp [chainTailY, hj]
  | j0 :: k :: rest, hnodup, j => by
    have ih := sum_chainTailY_out (k :: rest) (List.nodup_cons.mp hnodup).2 j
    have hjnot : j0 ∉ k :: rest := (List.nodup_cons.mp hnodup).1
    simp only [chainTailY, Finset.sum_add_distrib, Option.some.injEq]
    rw [sum_ite_eq_right, ih]
    by_cases hj : j = j0 <;> simp [hj, hjnot]

private lemma sum_chainTailY_in [Fintype J] [DecidableEq J] :
    ∀ (L : List J), L.Nodup → ∀ k : J,
      ∑ a : Option J, chainTailY L a (some k) = if k ∈ L.tail then 1 else 0
  | [], _, _ => by simp [chainTailY]
  | [_], _, _ => by simp [chainTailY]
  | j0 :: k0 :: rest, hnodup, k => by
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have ih := sum_chainTailY_in (k0 :: rest) hnodup' k
    have hk0not : k0 ∉ rest := (List.nodup_cons.mp hnodup').1
    simp only [chainTailY, Finset.sum_add_distrib, Option.some.injEq]
    rw [sum_ite_eq_left, ih]
    by_cases hk : k = k0
    · simp [hk, hk0not]
    · by_cases hmem : k ∈ rest <;> simp [hk, hmem]

private lemma sum_chainTailY_none_right [Fintype J] [DecidableEq J] :
    ∀ (L : List J), ∑ a : Option J, chainTailY L a none = if L = [] then 0 else 1
  | [] => by simp [chainTailY]
  | [_] => by simp [chainTailY]
  | _ :: k :: rest => by simp [chainTailY, sum_chainTailY_none_right (k :: rest)]

private lemma isSubproblemY_chainY [Fintype J] [DecidableEq J] {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) {L : List J} (hLnodup : L.Nodup)
    (hLmem : ∀ j : J, j ∈ L ↔ x j m = 1) : IsSubproblemY x (chainY L) m := by
  have hxite : ∀ j : J, (if j ∈ L then (1 : ℝ) else 0) = x j m := fun j ↦ by
    split_ifs with hj
    · exact ((hLmem j).mp hj).symm
    · exact ((hx j).eq_zero_of_ne_one fun h1 ↦ hj ((hLmem j).mpr h1)).symm
  rw [isSubproblemY_iff]
  refine ⟨chainY_isBinary L hLnodup, fun j ↦ ?_, fun k ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
  · cases L with
    | nil => simp [chainY, (hxite j).symm]
    | cons j0 rest =>
      rw [← hxite j]
      simp only [chainY, Option.some_ne_none, false_and, ↓reduceIte, zero_add]
      exact sum_chainTailY_out (j0 :: rest) hLnodup j
  · cases L with
    | nil => simp [chainY, (hxite k).symm]
    | cons j0 rest =>
      have hj0not : j0 ∉ rest := (List.nodup_cons.mp hLnodup).1
      simp only [chainY, Finset.sum_add_distrib, Option.some.injEq]
      rw [sum_ite_eq_left, sum_chainTailY_in (j0 :: rest) hLnodup k, ← hxite k]
      by_cases hk : k = j0
      · simp [hk, hj0not]
      · by_cases hmem : k ∈ rest <;> simp [hk, hmem]
  · cases L with
    | nil => simp [chainY]
    | cons j0 rest => simp [chainY, chainTailY_none_left]
  · cases L with
    | nil => simp [chainY]
    | cons j0 rest =>
      rw [show (∑ a : Option J, chainY (j0 :: rest) a none) =
        ∑ a : Option J, chainTailY (j0 :: rest) a none from
        Finset.sum_congr rfl fun _ _ ↦ by simp [chainY], sum_chainTailY_none_right]
      simp
  · cases L with
    | nil => simp [chainY]
    | cons j0 rest => simpa [chainY] using chainTailY_self_eq_zero (j0 :: rest) hLnodup j

private lemma chainU_nonneg [DecidableEq J] (exec : J → ℝ) (setup : J → Option J → ℝ)
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) :
    ∀ (L : List J) (acc : ℝ), 0 ≤ acc → ∀ a b, 0 ≤ chainU exec setup L acc a b
  | [], _, _, _, _ => le_rfl
  | [j], acc, hacc, a, b => by
    dsimp [chainU]; split_ifs
    · linarith [hexec j, hsetup j none]
    · exact le_rfl
  | j :: k :: rest, acc, hacc, a, b => by
    dsimp [chainU]
    have hacc' : 0 ≤ acc + exec j + setup j (some k) := by linarith [hexec j, hsetup j (some k)]
    have ih := chainU_nonneg exec setup hexec hsetup (k :: rest) _ hacc' a b
    split_ifs <;> linarith

private lemma chainU_eq_zero_of_not_mem [DecidableEq J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) {j : J} :
    ∀ (L : List J) (acc : ℝ), j ∉ L →
      ∀ a, chainU exec setup L acc (some j) a = 0 ∧ chainU exec setup L acc a (some j) = 0
  | [], _, _, _ => ⟨rfl, rfl⟩
  | [j0], _, hj, a => by
    have hne : j ≠ j0 := fun h ↦ hj (h ▸ List.mem_singleton_self _)
    simp [chainU, hne]
  | j0 :: k :: rest, acc, hj, a => by
    have hne0 : j ≠ j0 := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hnot : j ∉ k :: rest := fun h ↦ hj (List.mem_cons_of_mem j0 h)
    have hnek : j ≠ k := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have ih := chainU_eq_zero_of_not_mem exec setup (k :: rest)
      (acc + exec j0 + setup j0 (some k)) hnot a
    simp [chainU, hne0, hnek, ih.1, ih.2]

private lemma chainU_le_mul_chainTailY [DecidableEq J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k)
    (avail : ℝ) :
    ∀ (L : List J) (acc : ℝ), L.Nodup → 0 ≤ acc → acc + seqTime exec setup L ≤ avail →
      ∀ a b : Option J, chainU exec setup L acc a b ≤ avail * chainTailY L a b
  | [], _, _, _, _, _, _ => by simp [chainU, chainTailY]
  | [j], acc, _, hacc, hseq, a, b => by
    have hav : 0 ≤ avail := by linarith [seqTime_nonneg hexec hsetup [j]]
    dsimp [chainU, chainTailY]; split_ifs
    · rw [mul_one]; simpa [seqTime_singleton, add_assoc] using hseq
    · rw [mul_zero]
  | j :: k :: rest, acc, hnodup, hacc, hseq, a, b => by
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have hjnot : j ∉ k :: rest := (List.nodup_cons.mp hnodup).1
    have hacc' : 0 ≤ acc + exec j + setup j (some k) := by linarith [hexec j, hsetup j (some k)]
    have hseq' : acc + exec j + setup j (some k) + seqTime exec setup (k :: rest) ≤ avail := by
      rw [seqTime_cons_cons] at hseq; linarith
    have hav : 0 ≤ avail := by linarith [seqTime_nonneg hexec hsetup (k :: rest)]
    have ih := chainU_le_mul_chainTailY exec setup hexec hsetup avail (k :: rest) _
      hnodup' hacc' hseq' a b
    dsimp [chainU, chainTailY]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [(chainU_eq_zero_of_not_mem exec setup (k :: rest) _ hjnot (some k)).1,
        (chainTailY_eq_zero_of_not_mem (k :: rest) hjnot (some k)).1, add_zero, add_zero, mul_one]
      linarith [seqTime_nonneg hexec hsetup (k :: rest)]
    · rw [zero_add, zero_add]; exact ih

private lemma chainU_flow_conservation [Fintype J] [DecidableEq J] (exec : J → ℝ)
    (setup : J → Option J → ℝ) :
    ∀ (L : List J) (acc : ℝ), L.Nodup → ∀ j : J,
      (∑ b : Option J, chainU exec setup L acc (some j) b) -
        (∑ a : Option J, chainU exec setup L acc a (some j)) =
      (match L with | [] => 0 | j0 :: _ => if j = j0 then acc else 0) +
        ∑ b : Option J, chainTailY L (some j) b * (exec j + setup j b)
  | [], _, _, _ => by simp [chainU, chainTailY]
  | [j0], acc, _, j => by
    by_cases hj : j = j0
    · subst hj; simp [chainU, chainTailY]; ring
    · simp [chainU, chainTailY, hj]
  | j0 :: k :: rest, acc, hnodup, j => by
    have hnodup' := (List.nodup_cons.mp hnodup).2
    have hj0not : j0 ∉ k :: rest := (List.nodup_cons.mp hnodup).1
    have ih := chainU_flow_conservation exec setup (k :: rest)
      (acc + exec j0 + setup j0 (some k)) hnodup' j
    simp only [chainU, chainTailY, Finset.sum_add_distrib, add_mul, Option.some.injEq]
    rw [sum_ite_eq_right, sum_ite_eq_left, sum_ite_mul_right]
    by_cases hj : j = j0
    · subst hj
      have hne : j ≠ k := fun h ↦ hj0not (h ▸ List.mem_cons_self)
      simp only [hne, ↓reduceIte, zero_add] at ih
      simp only [hne, ↓reduceIte]; linarith
    · by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte] at ih
        simp only [hj, ↓reduceIte, zero_add]; linarith
      · simp only [hjk, ↓reduceIte, zero_add] at ih
        simp only [hj, hjk, ↓reduceIte, zero_add]; linarith

/-- Sequence-to-SCF lifting without requiring strict positivity of step durations (only
nonnegativity is needed to construct the SCF flow `u`). -/
private lemma isMachineSCFScheduleFeasible_of_seq [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hseq : P.IsMachineSeqFeasible ω x m) : P.IsMachineSCFScheduleFeasible ω x m := by
  classical
  obtain ⟨L, hLnodup, hLmem, hLseq⟩ := hseq
  refine ⟨chainY L, chainU (P.execTime ω) (P.setupTime ω) L 0,
    isSubproblemY_chainY hx hLnodup hLmem, fun j ↦ ?_, fun a b ↦ ?_,
    chainU_nonneg (P.execTime ω) (P.setupTime ω) ht hd L 0 le_rfl⟩
  · have hcons := chainU_flow_conservation (P.execTime ω) (P.setupTime ω) L 0 hLnodup j
    have hy : ∀ b : Option J, chainY L (some j) b = chainTailY L (some j) b := fun b ↦ by
      cases L <;> simp [chainY, chainTailY]
    have hm : (match L with | [] => (0 : ℝ) | j0 :: _ => if j = j0 then 0 else 0) = 0 := by
      cases L <;> simp
    rw [hm, zero_add] at hcons
    simpa [hy] using hcons
  · have hle := chainU_le_mul_chainTailY (P.execTime ω) (P.setupTime ω) ht hd P.avail L 0
      hLnodup le_rfl (by simpa using hLseq) a b
    have hy : chainTailY L a b ≤ chainY L a b := by
      cases L with
      | nil => simp [chainTailY, (chainY_isBinary [] hLnodup a b).nonneg]
      | cons j0 rest => dsimp [chainY]; split_ifs <;> linarith
    exact hle.trans (mul_le_mul_of_nonneg_left hy hT)

/-- **Validity of the Optimistic Scenario Inequality**: whenever `P.risk < 1` and `x` is
weighted CC-PMSP feasible under standard nonnegativity and positive step-duration assumptions,
`x` satisfies the SCF scheduling subproblem for the optimistic scenario `optimisticProblem P`
on every machine `m : M` (as well as deterministic master feasibility). -/
theorem MachineSchedulingProblem.isWeightedCCPFeasible_implies_optimistic
    [Fintype J] [Fintype M] [Fintype Ω] [Nonempty Ω]
    {P : MachineSchedulingProblem J M Ω} (hrisk : P.risk < 1) (hT : 0 ≤ P.avail)
    (ht : ∀ ω j, 0 ≤ P.execTime ω j) (hd : ∀ ω j k, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ ω, ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    {x : J → M → ℝ} (hx : P.IsWeightedCCPFeasible x) :
    (optimisticProblem P).IsMasterDetFeasible x ∧
      ∀ m : M, (optimisticProblem P).IsMachineSCFScheduleFeasible () x m := by
  have hne : (ChanceConstrained.feasibleScenarios P.scfScenarioSet x).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := hx.2
    rw [hempty, Finset.sum_empty] at hsum
    linarith
  obtain ⟨ω₀, hω₀⟩ := hne
  have hω₀_scf : ∀ m : M, P.IsMachineSCFScheduleFeasible ω₀ x m :=
    mem_scfScenarioSet_iff.mp (ChanceConstrained.mem_feasibleScenarios_iff.mp hω₀)
  refine ⟨hx.1, fun m ↦ ?_⟩
  have hxbin : ∀ j : J, IsBinary (x j m) := fun j ↦ hx.1.1 j m
  obtain ⟨L, hLnodup, hLmem, hLseq⟩ :=
    (isMachineSCFScheduleFeasible_iff_seq hxbin hT (ht ω₀) (hd ω₀) (hpos ω₀)).mp (hω₀_scf m)
  exact isMachineSCFScheduleFeasible_of_seq hxbin hT
    (optimisticProblem_execTime_nonneg ht) (optimisticProblem_setupTime_nonneg hd)
    ⟨L, hLnodup, hLmem, (seqTime_mono (optimisticProblem_execTime_le P ω₀)
      (optimisticProblem_setupTime_le P ω₀) L).trans hLseq⟩

end OptimisticScenario

end AppendixD

end Papers.arxiv_2504_20889
