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
public import Papers.arxiv_2504_20889.SubproblemDD
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Master Schedule Cuts, No-Good Cuts, and `DD-LJ` / `DD-JS` Node-Cost Bridges

Formalization of master schedule cuts, subsequence monotonicity, No-Good cuts, and the layerwise
node-cost bridges underlying decision-diagram Irreducible Infeasible Set (IIS) extraction for the
Chance-Constrained Parallel Machine Scheduling Problem (CC-PMSP):

1. **Master validity cuts, infeasible job sets, and No-Good cuts**: `IsValidScheduleCut`,
   `IsScheduleInfeasibleSet`, `IsScheduleIIS`, subsequence monotonicity of `seqPrefixTime` and
   `seqTime` under triangle-subadditivity and return-setup dominance, validity and cut-blocking
   of No-Good cuts, and a two-job sharpness counterexample without return-setup dominance.
2. **Layerwise prefix-vs-full cost and `DD-LJ` / `DD-JS` bridges**: `layerSeqTime`,
   `minLayerSeqTime`, `ddLJNodeJobSet`, `ddLJSetDist`, `ddJSNodeJobSet`, and `ddJSNodeMinCost`,
   identifying both `DD-LJ` layerwise shortest-path distances and `DD-JS` Held–Karp incoming-arc
   minima with `minLayerSeqTime`.

## Source correspondence

Corresponds to `sections-body.tex` (`arXiv:2504.20889v1`):
- Section 4: master valid cuts and No-Good cuts.
- Section 6: `DD-LJ` and `DD-JS` layerwise shortest-path / incoming-arc
  cost bridges for IIS cut extraction (see `Papers/arxiv_2504_20889/IISCuts.lean` for
  Algorithms `\label{alg:iisddlj}` and `\label{alg:iisddjs}`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff)
open Optimization.DecisionDiagram (StagedDP ArcLayeredDD TopDownNode TopDownArc pathCost
  pathCost_append pathCost_singleton)

/-! ### 1. Master Cuts, Infeasible Sets, IIS, and Subsequence Monotonicity -/

section MasterCuts

variable {J M Ω : Type*}

namespace MachineSchedulingProblem

/-- A job subset `Jbar` defines a valid schedule cut for scenario `ω` if every master-feasible pair
`(x, z)` satisfying subproblem sequence feasibility whenever `z ω = 1` obeys the cardinality
inequality `∑ j ∈ Jbar, x j m ≤ |Jbar| - z ω` on every machine `m`. -/
def IsValidScheduleCut [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (Jbar : Finset J) : Prop :=
  ∀ (x : J → M → ℝ) (z : Ω → ℝ) (m : M),
    P.IsMasterPairFeasible x z →
    (z ω = 1 → ∀ m', P.IsMachineSeqFeasible ω x m') →
    ∑ j ∈ Jbar, x j m ≤ (Jbar.card : ℝ) - z ω

lemma isValidScheduleCut_def [Fintype J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (Jbar : Finset J) :
    P.IsValidScheduleCut ω Jbar =
      (∀ (x : J → M → ℝ) (z : Ω → ℝ) (m : M),
        P.IsMasterPairFeasible x z →
        (z ω = 1 → ∀ m', P.IsMachineSeqFeasible ω x m') →
        ∑ j ∈ Jbar, x j m ≤ (Jbar.card : ℝ) - z ω) := rfl

@[simp, grind =]
theorem isValidScheduleCut_iff [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {Jbar : Finset J} :
    P.IsValidScheduleCut ω Jbar ↔
      ∀ (x : J → M → ℝ) (z : Ω → ℝ) (m : M),
        P.IsMasterPairFeasible x z →
        (z ω = 1 → ∀ m', P.IsMachineSeqFeasible ω x m') →
        ∑ j ∈ Jbar, x j m ≤ (Jbar.card : ℝ) - z ω := Iff.rfl

/-- Under nonnegativity and positive task-to-task step durations, any valid schedule cut also holds
when subproblem feasibility is expressed using the SCF formulation. -/
theorem IsValidScheduleCut.of_scf [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {Jbar : Finset J}
    (hcut : P.IsValidScheduleCut ω Jbar) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    {x : J → M → ℝ} {z : Ω → ℝ} (m : M) (hpair : P.IsMasterPairFeasible x z)
    (hscf : z ω = 1 → ∀ m', P.IsMachineSCFScheduleFeasible ω x m') :
    ∑ j ∈ Jbar, x j m ≤ (Jbar.card : ℝ) - z ω := by
  refine hcut x z m hpair fun hz m' ↦ ?_
  have hxbin : ∀ j : J, IsBinary (x j m') := fun j ↦ hpair.1.1 j m'
  exact (isMachineSCFScheduleFeasible_iff_seq hxbin hT ht hd hpos).mp (hscf hz m')

/-- Cut-blocking property: if a candidate assignment assigns every job in `Jbar` to machine `m`
and `z ω = 1`, then the master cut on `Jbar` strictly cuts off `(x, z)`. -/
theorem cut_lt_sum_of_subset_of_eq_one {Jbar : Finset J} {x : J → M → ℝ} {z : Ω → ℝ}
    {m : M} {ω : Ω} (hsub : ∀ j ∈ Jbar, x j m = 1) (hz : z ω = 1) :
    (Jbar.card : ℝ) - z ω < ∑ j ∈ Jbar, x j m := by
  have hsum : ∑ j ∈ Jbar, x j m = (Jbar.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hsub j hj, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end MachineSchedulingProblem

/-- A finite job set `S` is schedule-infeasible under execution times `exec`, setup times `setup`,
and time limit `avail` if every duplicate-free sequence covering `S` has total scheduling time
strictly exceeding `avail`. -/
def IsScheduleInfeasibleSet (exec : J → ℝ) (setup : J → Option J → ℝ)
    (avail : ℝ) (S : Finset J) : Prop :=
  ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ j ∈ S) → avail < seqTime exec setup L

lemma isScheduleInfeasibleSet_def (exec : J → ℝ) (setup : J → Option J → ℝ)
    (avail : ℝ) (S : Finset J) :
    IsScheduleInfeasibleSet exec setup avail S =
      (∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ j ∈ S) → avail < seqTime exec setup L) := rfl

@[simp, grind =]
theorem isScheduleInfeasibleSet_iff {exec : J → ℝ} {setup : J → Option J → ℝ}
    {avail : ℝ} {S : Finset J} :
    IsScheduleInfeasibleSet exec setup avail S ↔
      ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ j ∈ S) → avail < seqTime exec setup L :=
  Iff.rfl

theorem not_isScheduleInfeasibleSet_iff {exec : J → ℝ} {setup : J → Option J → ℝ}
    {avail : ℝ} {S : Finset J} :
    ¬ IsScheduleInfeasibleSet exec setup avail S ↔
      ∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ j ∈ S) ∧ seqTime exec setup L ≤ avail := by
  simp only [isScheduleInfeasibleSet_iff, not_forall, not_lt, exists_prop]

/-- A nonempty finite job set `S` is an Irreducible Infeasible Set (IIS) if `S` is
schedule-infeasible and every nonempty proper subset of `S` admits a feasible sequence. -/
def IsScheduleIIS (exec : J → ℝ) (setup : J → Option J → ℝ)
    (avail : ℝ) (S : Finset J) : Prop :=
  S.Nonempty ∧ IsScheduleInfeasibleSet exec setup avail S ∧
    ∀ S' ⊂ S, S'.Nonempty → ¬ IsScheduleInfeasibleSet exec setup avail S'

lemma isScheduleIIS_def (exec : J → ℝ) (setup : J → Option J → ℝ)
    (avail : ℝ) (S : Finset J) :
    IsScheduleIIS exec setup avail S =
      (S.Nonempty ∧ IsScheduleInfeasibleSet exec setup avail S ∧
        ∀ S' ⊂ S, S'.Nonempty → ¬ IsScheduleInfeasibleSet exec setup avail S') := rfl

@[simp, grind =]
theorem isScheduleIIS_iff {exec : J → ℝ} {setup : J → Option J → ℝ}
    {avail : ℝ} {S : Finset J} :
    IsScheduleIIS exec setup avail S ↔
      S.Nonempty ∧ IsScheduleInfeasibleSet exec setup avail S ∧
        ∀ S' ⊂ S, S'.Nonempty → ¬ IsScheduleInfeasibleSet exec setup avail S' := Iff.rfl

section SubsequenceMonotonicity

private lemma seqTailTime_nonneg {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k) :
    ∀ (prev : J) (ks : List J), 0 ≤ seqTailTime exec setup prev ks
  | _, [] => le_rfl
  | prev, k :: ks =>
    add_nonneg (add_nonneg (hsetup prev (some k)) (hexec k)) (seqTailTime_nonneg hexec hsetup k ks)

/-- Under nonnegative execution and setup times plus triangle-subadditivity of job-to-job setups,
`seqTailTime` is monotone with respect to `List.Sublist`. -/
theorem seqTailTime_le_of_sublist {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k)
    (htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b))) :
    ∀ {L' L : List J}, L'.Sublist L →
      ∀ prev : J, seqTailTime exec setup prev L' ≤ seqTailTime exec setup prev L
  | _, _, List.Sublist.slnil, _ => le_rfl
  | L', b :: bs, List.Sublist.cons _ hsub, prev => by
    have ih := seqTailTime_le_of_sublist hexec hsetup htri hsub b
    cases L' with
    | nil =>
      rw [seqTailTime_nil]
      exact seqTailTime_nonneg hexec hsetup prev (b :: bs)
    | cons c cs =>
      rw [seqTailTime_cons, seqTailTime_cons]
      have hsub_bc : setup prev (some c) ≤ setup prev (some b) + exec b + setup b (some c) :=
        htri prev b c
      rw [seqTailTime_cons] at ih
      linarith
  | _, _, List.Sublist.cons_cons b hsub, prev => by
    have ih := seqTailTime_le_of_sublist hexec hsetup htri hsub b
    rw [seqTailTime_cons, seqTailTime_cons]
    linarith

/-- Under nonnegative execution and setup times plus triangle-subadditivity of job-to-job setups,
`seqPrefixTime` is monotone with respect to `List.Sublist`. -/
theorem seqPrefixTime_le_of_sublist {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k)
    (htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b))) :
    ∀ {L' L : List J}, L'.Sublist L → seqPrefixTime exec setup L' ≤ seqPrefixTime exec setup L
  | [], L, _ => by
    rw [seqPrefixTime_nil]
    exact seqPrefixTime_nonneg hexec hsetup L
  | c :: cs, b :: bs, hsub => by
    cases hsub with
    | cons _ hsub' =>
      have htail := seqTailTime_le_of_sublist hexec hsetup htri hsub' b
      rw [seqPrefixTime_def, seqPrefixTime_def]
      rw [seqTailTime_cons] at htail
      linarith [hexec b, hsetup b (some c)]
    | cons_cons _ hsub' =>
      have htail := seqTailTime_le_of_sublist hexec hsetup htri hsub' c
      rw [seqPrefixTime_def, seqPrefixTime_def]
      dsimp only
      linarith

private def seqTimeTail (exec : J → ℝ) (setup : J → Option J → ℝ) (prev : J) : List J → ℝ
  | [] => setup prev none
  | j :: js => setup prev (some j) + exec j + seqTimeTail exec setup j js

private lemma seqTimeTail_eq_of_ne_nil {exec : J → ℝ} {setup : J → Option J → ℝ} (prev : J) :
    ∀ {L : List J} (hL : L ≠ []),
      seqTimeTail exec setup prev L = seqTailTime exec setup prev L + setup (L.getLast hL) none
  | [], hL => (hL rfl).elim
  | [j], _ => by simp [seqTimeTail, seqTailTime_def, add_assoc]
  | j :: k :: js, _ => by
    have ih := seqTimeTail_eq_of_ne_nil (exec := exec) (setup := setup) j (L := k :: js)
      (List.cons_ne_nil k js)
    have hlast : (j :: k :: js).getLast (List.cons_ne_nil j (k :: js)) =
        (k :: js).getLast (List.cons_ne_nil k js) :=
      List.getLast_cons (List.cons_ne_nil k js)
    rw [seqTimeTail, seqTailTime_cons, ih, hlast]
    ring

private lemma seqTime_eq_exec_add_seqTimeTail {exec : J → ℝ} {setup : J → Option J → ℝ}
    (j : J) (js : List J) :
    seqTime exec setup (j :: js) = exec j + seqTimeTail exec setup j js := by
  rw [seqTime_def]; dsimp only; rw [seqPrefixTime_def]
  cases js with
  | nil => simp [seqTimeTail, seqTailTime_def]
  | cons k ks =>
    rw [seqTimeTail_eq_of_ne_nil (exec := exec) (setup := setup) j (List.cons_ne_nil k ks),
      List.getLast_cons (List.cons_ne_nil k ks)]
    ring

private lemma seqTimeTail_le_of_sublist {exec : J → ℝ} {setup : J → Option J → ℝ}
    (htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b)))
    (hret : ∀ a b : J, setup a none ≤ setup a (some b) + exec b + setup b none) :
    ∀ {L' L : List J}, L'.Sublist L →
      ∀ prev : J, seqTimeTail exec setup prev L' ≤ seqTimeTail exec setup prev L
  | [], [], _, _ => le_rfl
  | L', b :: bs, List.Sublist.cons _ hsub, prev => by
    have ih := seqTimeTail_le_of_sublist htri hret hsub b
    rw [seqTimeTail]
    cases L' with
    | nil =>
      rw [seqTimeTail]
      have h1 := hret prev b
      rw [seqTimeTail] at ih
      linarith
    | cons c cs =>
      rw [seqTimeTail]
      have h1 := htri prev b c
      rw [seqTimeTail] at ih
      linarith
  | _, _, List.Sublist.cons_cons b hsub, prev => by
    have ih := seqTimeTail_le_of_sublist htri hret hsub b
    rw [seqTimeTail, seqTimeTail]
    linarith

/-- Under nonnegative execution and setup times, triangle-subadditivity of job-to-job setups, and
return-setup dominance `d_{a,0} ≤ d_{a,b} + t_b + d_{b,0}`, `seqTime` is monotone with respect to
`List.Sublist`. -/
theorem seqTime_le_of_sublist {exec : J → ℝ} {setup : J → Option J → ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k)
    (htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b)))
    (hret : ∀ a b : J, setup a none ≤ setup a (some b) + exec b + setup b none) :
    ∀ {L' L : List J}, L'.Sublist L → seqTime exec setup L' ≤ seqTime exec setup L
  | [], L, _ => by
    rw [seqTime_nil]
    exact seqTime_nonneg hexec hsetup L
  | c :: cs, b :: bs, hsub => by
    cases hsub with
    | cons _ hsub' =>
      have htail := seqTimeTail_le_of_sublist htri hret hsub' b
      rw [seqTime_eq_exec_add_seqTimeTail, seqTime_eq_exec_add_seqTimeTail]
      rw [seqTimeTail] at htail
      linarith [hexec b, hsetup b (some c)]
    | cons_cons _ hsub' =>
      have htail := seqTimeTail_le_of_sublist htri hret hsub' c
      rw [seqTime_eq_exec_add_seqTimeTail, seqTime_eq_exec_add_seqTimeTail]
      linarith

/-- Under nonnegative execution and setup times, triangle-subadditivity of job-to-job setups, and
return-setup dominance, schedule infeasibility is upward-closed under set inclusion. -/
theorem isScheduleInfeasibleSet_mono {exec : J → ℝ} {setup : J → Option J → ℝ} {avail : ℝ}
    (hexec : ∀ j, 0 ≤ exec j) (hsetup : ∀ j k, 0 ≤ setup j k)
    (htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b)))
    (hret : ∀ a b : J, setup a none ≤ setup a (some b) + exec b + setup b none)
    {S S' : Finset J} (hsub : S ⊆ S') (hinf : IsScheduleInfeasibleSet exec setup avail S) :
    IsScheduleInfeasibleSet exec setup avail S' := by
  classical
  intro L hnodup hmem
  let L' := L.filter (· ∈ S)
  have hsublist : L'.Sublist L := List.filter_sublist
  have hnodup' : L'.Nodup := hnodup.sublist hsublist
  have hmem' : ∀ j, j ∈ L' ↔ j ∈ S := fun j ↦ by
    simp only [L', List.mem_filter, decide_eq_true_eq, hmem j]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsub h, h⟩⟩
  have hlt := hinf L' hnodup' hmem'
  have hle := seqTime_le_of_sublist hexec hsetup htri hret hsublist
  linarith

end SubsequenceMonotonicity

section NoGoodValidity

variable {J M Ω : Type*}

/-- If every superset `S'` of `Jbar` is schedule-infeasible in scenario `ω`, then `Jbar` yields a
valid master schedule cut for `ω`. -/
theorem MachineSchedulingProblem.isValidScheduleCut_of_infeasible_superset
    [Fintype J] [Fintype M] [Fintype Ω] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {Jbar : Finset J}
    (hsup : ∀ S' : Finset J, Jbar ⊆ S' →
      IsScheduleInfeasibleSet (P.execTime ω) (P.setupTime ω) P.avail S') :
    P.IsValidScheduleCut ω Jbar := by
  classical
  intro x z m hpair hseq
  rcases hpair.2.1 ω with hz0 | hz1
  · rw [hz0, sub_zero]
    have hle1 : ∀ j ∈ Jbar, x j m ≤ 1 := fun j _ ↦ (hpair.1.1 j m).le_one
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum fun j hj ↦ hle1 j hj
  · rw [hz1]
    by_cases hall : ∀ j ∈ Jbar, x j m = 1
    · exfalso
      obtain ⟨L, hLnodup, hLmem, hLseq⟩ := hseq hz1 m
      let S' : Finset J := Finset.univ.filter fun j ↦ x j m = 1
      have hsub : Jbar ⊆ S' := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩
      have hmemS' : ∀ j : J, j ∈ L ↔ j ∈ S' := fun j ↦ by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, hLmem j]
      have hlt := hsup S' hsub L hLnodup hmemS'
      linarith
    · push Not at hall
      obtain ⟨j₀, hj₀mem, hj₀ne⟩ := hall
      have hj₀0 : x j₀ m = 0 := (hpair.1.1 j₀ m).eq_zero_of_ne_one hj₀ne
      have hrest : ∑ j ∈ Jbar.erase j₀, x j m ≤ ((Jbar.erase j₀).card : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using
          Finset.sum_le_sum fun j _ ↦ (hpair.1.1 j m).le_one
      have hsum : ∑ j ∈ Jbar, x j m = x j₀ m + ∑ j ∈ Jbar.erase j₀, x j m :=
        (Finset.add_sum_erase Jbar (fun j ↦ x j m) hj₀mem).symm
      have hcard : ((Jbar.erase j₀).card : ℝ) = (Jbar.card : ℝ) - 1 := by
        have hnat : (Jbar.erase j₀).card + 1 = Jbar.card :=
          Finset.card_erase_add_one hj₀mem
        have : ((Jbar.erase j₀).card : ℝ) + 1 = (Jbar.card : ℝ) := by exact_mod_cast hnat
        linarith
      linarith

/-- Under nonnegativity, triangle-subadditivity of job-to-job setups, and return-setup dominance,
any schedule-infeasible set `Jbar` yields a valid master schedule cut. -/
theorem MachineSchedulingProblem.isValidScheduleCut_of_isScheduleInfeasibleSet
    [Fintype J] [Fintype M] [Fintype Ω] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (htri : Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b)))
    (hret : ∀ a b : J, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none)
    {Jbar : Finset J}
    (hinf : IsScheduleInfeasibleSet (P.execTime ω) (P.setupTime ω) P.avail Jbar) :
    P.IsValidScheduleCut ω Jbar :=
  P.isValidScheduleCut_of_infeasible_superset fun _ hsub ↦
    isScheduleInfeasibleSet_mono ht hd htri hret hsub hinf

/-- If machine `h` is sequence-infeasible in scenario `ω` under candidate assignment `xhat`, then
its assigned job set `{j | xhat j h = 1}` is schedule-infeasible. -/
theorem isScheduleInfeasibleSet_of_not_isMachineSeqFeasible [Fintype J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} {xhat : J → M → ℝ} {h : M}
    (hinfeas : ¬ P.IsMachineSeqFeasible ω xhat h) :
    IsScheduleInfeasibleSet (P.execTime ω) (P.setupTime ω) P.avail
      (Finset.univ.filter fun j ↦ xhat j h = 1) := by
  intro L hnodup hmem
  by_contra hle
  push Not at hle
  apply hinfeas
  refine ⟨L, hnodup, fun j ↦ ?_, hle⟩
  simpa [Finset.mem_filter, Finset.mem_univ, true_and] using hmem j

/-- Validity and cut-blocking of the No-Good cut associated with an infeasible machine `h`: under
nonnegativity, triangle-subadditivity, and return-setup dominance, the assigned job set on `h`
yields a valid master cut that cuts off `(xhat, z)` whenever `z ω = 1`. -/
theorem MachineSchedulingProblem.noGoodCut_valid_and_blocks [Fintype J] [Fintype M] [Fintype Ω]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (htri : Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b)))
    (hret : ∀ a b : J, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none)
    {xhat : J → M → ℝ} {h : M} (hinfeas : ¬ P.IsMachineSeqFeasible ω xhat h) :
    let Jbar := Finset.univ.filter fun j ↦ xhat j h = 1
    P.IsValidScheduleCut ω Jbar ∧
      ∀ z : Ω → ℝ, z ω = 1 → (Jbar.card : ℝ) - z ω < ∑ j ∈ Jbar, xhat j h := by
  intro Jbar
  refine ⟨P.isValidScheduleCut_of_isScheduleInfeasibleSet ht hd htri hret
    (isScheduleInfeasibleSet_of_not_isMachineSeqFeasible hinfeas), fun z hz ↦ ?_⟩
  exact cut_lt_sum_of_subset_of_eq_one (fun j hj ↦ (Finset.mem_filter.mp hj).2) hz

/-- Sharpness counterexample showing that without return-setup dominance (`d_{a,0} ≤ d_{a,b} + t_b +
d_{b,0}`), a schedule-infeasible subset `{0}` can admit a feasible superset `{0, 1}`, invalidating
the cardinality cut `x_{0,0} ≤ 1 - z`. -/
theorem noGoodCut_not_valid_without_return_dominance :
    let exec : Fin 2 → ℝ := ![1, 1]
    let setup : Fin 2 → Option (Fin 2) → ℝ := fun j k ↦ match j, k with
      | 0, none => 10
      | 0, some 1 => 1
      | 1, none => 1
      | 1, some 0 => 10
      | _, _ => 0
    let P : MachineSchedulingProblem (Fin 2) (Fin 1) (Fin 1) :=
      { utility := fun _ ↦ 1, execTime := fun _ ↦ exec, setupTime := fun _ ↦ setup,
        avail := 4, capB := 2, risk := 0, prob := fun _ ↦ 1, bigM := 20 }
    IsScheduleInfeasibleSet exec setup 4 {0} ∧ ¬ P.IsValidScheduleCut 0 {0} := by
  intro exec setup P
  refine ⟨fun L hnd hmem ↦ ?_, fun hvalid ↦ ?_⟩
  · have h0 : (0 : Fin 2) ∈ L := (hmem 0).mpr (Finset.mem_singleton_self 0)
    rcases L with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · simp at h0
    · have ha : a = 0 := Finset.mem_singleton.mp ((hmem a).mp List.mem_cons_self)
      subst ha
      simp only [seqTime_singleton, exec, setup]
      norm_num
    · have ha : a = 0 := Finset.mem_singleton.mp ((hmem a).mp List.mem_cons_self)
      have hb : b = 0 :=
        Finset.mem_singleton.mp ((hmem b).mp (List.mem_cons_of_mem a List.mem_cons_self))
      subst ha hb
      simp at hnd
  · have hpair : P.IsMasterPairFeasible (fun _ _ ↦ 1) (fun _ ↦ 1) :=
      ⟨⟨fun _ _ ↦ isBinary_one, fun j ↦ by simp, fun m ↦ by simp [P]⟩,
        fun _ ↦ isBinary_one, by simp [P]⟩
    have hseq : (1 : ℝ) = 1 → ∀ m' : Fin 1,
        P.IsMachineSeqFeasible 0 (fun _ _ ↦ 1) m' := fun _ _ ↦ by
      refine ⟨[0, 1], by decide, fun j ↦ by fin_cases j <;> simp, ?_⟩
      simp only [P, seqTime_cons_cons, seqTime_singleton, exec, setup]
      norm_num
    have hcut := hvalid (fun _ _ ↦ 1) (fun _ ↦ 1) 0 hpair hseq
    simp at hcut
    linarith

end NoGoodValidity

end MasterCuts

/-! ### 2. Layerwise Sequence Cost and `DD-LJ` / `DD-JS` Node Cost Bridges -/

section LayerSeqCost

variable {J : Type*}

/-- Sequence cost evaluated at subset `S` relative to total assigned set `S₀`: `seqTime` when
`S = S₀` and `seqPrefixTime` when `S ≠ S₀`. -/
def layerSeqTime [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) (L : List J) : ℝ :=
  if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L

lemma layerSeqTime_def [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) :
    layerSeqTime S₀ exec setup S =
      fun L ↦ if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L := rfl

@[simp, grind =]
theorem layerSeqTime_apply [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) (L : List J) :
    layerSeqTime S₀ exec setup S L =
      if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L := rfl

private lemma mem_permutations_toFinset_iff [DecidableEq J] {S : Finset J} {L : List J} :
    L ∈ S.toList.permutations.toFinset ↔ L.Nodup ∧ ∀ j : J, j ∈ L ↔ j ∈ S := by
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hperm
    exact ⟨hperm.nodup_iff.mpr S.nodup_toList,
      fun j ↦ hperm.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hnodup, hmem⟩
    exact (List.perm_ext_iff_of_nodup hnodup S.nodup_toList).mpr
      fun j ↦ (hmem j).trans Finset.mem_toList.symm

/-- Every finite job set `S` admits at least one duplicate-free permutation (`S.toList`). -/
theorem permutations_toFinset_nonempty [DecidableEq J] (S : Finset J) :
    S.toList.permutations.toFinset.Nonempty :=
  ⟨S.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩

/-- Minimum sequence cost over all duplicate-free orderings of `S`, using `seqTime` when `S = S₀`
and `seqPrefixTime` when `S ≠ S₀`. -/
noncomputable def minLayerSeqTime [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) : ℝ :=
  S.toList.permutations.toFinset.inf' (permutations_toFinset_nonempty S)
    (layerSeqTime S₀ exec setup S)

lemma minLayerSeqTime_def [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) :
    minLayerSeqTime S₀ exec setup S =
      S.toList.permutations.toFinset.inf' (permutations_toFinset_nonempty S)
        (layerSeqTime S₀ exec setup S) := rfl

private lemma finset_inf'_le_iff_loc {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (T : ℝ) :
    s.inf' hs f ≤ T ↔ ∃ x ∈ s, f x ≤ T := by
  constructor
  · intro hinf
    obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨x, hx, heq ▸ hinf⟩
  · rintro ⟨x, hx, hle⟩
    exact (Finset.inf'_le f hx).trans hle

theorem minLayerSeqTime_le_iff [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) (T : ℝ) :
    minLayerSeqTime S₀ exec setup S ≤ T ↔
      ∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ j ∈ S) ∧
        (if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L) ≤ T := by
  rw [minLayerSeqTime_def, finset_inf'_le_iff_loc]
  constructor
  · rintro ⟨L, hLmem, hle⟩
    obtain ⟨hnodup, hcov⟩ := mem_permutations_toFinset_iff.mp hLmem
    exact ⟨L, hnodup, hcov, hle⟩
  · rintro ⟨L, hnodup, hcov, hle⟩
    exact ⟨L, mem_permutations_toFinset_iff.mpr ⟨hnodup, hcov⟩, hle⟩

theorem lt_minLayerSeqTime_iff [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) (T : ℝ) :
    T < minLayerSeqTime S₀ exec setup S ↔
      ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ j ∈ S) →
        T < if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L := by
  rw [← not_le, minLayerSeqTime_le_iff]
  push Not
  rfl

theorem minLayerSeqTime_le_seqTime [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (hsetup : ∀ j : J, 0 ≤ setup j none) {S : Finset J}
    {L : List J} (hLnodup : L.Nodup) (hLmem : ∀ j : J, j ∈ L ↔ j ∈ S) :
    minLayerSeqTime S₀ exec setup S ≤ seqTime exec setup L := by
  refine (minLayerSeqTime_le_iff S₀ exec setup S (seqTime exec setup L)).mpr
    ⟨L, hLnodup, hLmem, ?_⟩
  split_ifs with hEq
  · exact le_rfl
  · cases L with
    | nil => simp
    | cons j js =>
      rw [seqTime_eq_prefix_add_setup (List.cons_ne_nil j js)]
      linarith [hsetup ((j :: js).getLast (List.cons_ne_nil j js))]

/-- Whenever `0 ≤ setup j none`, a layerwise minimum cost strictly exceeding `T` certifies that
`S` is schedule-infeasible (`IsScheduleInfeasibleSet`). -/
theorem isScheduleInfeasibleSet_of_lt_minLayerSeqTime [DecidableEq J] {S₀ : Finset J}
    {exec : J → ℝ} {setup : J → Option J → ℝ} (hsetup : ∀ j : J, 0 ≤ setup j none)
    {S : Finset J} {T : ℝ} (hlt : T < minLayerSeqTime S₀ exec setup S) :
    IsScheduleInfeasibleSet exec setup T S := by
  intro L hnodup hmem
  exact hlt.trans_le (minLayerSeqTime_le_seqTime S₀ exec setup hsetup hnodup hmem)

/-- In the zero-return case (`∀ j, setup j none = 0`), `T < minLayerSeqTime` is equivalent to
schedule infeasibility `IsScheduleInfeasibleSet`. -/
theorem lt_minLayerSeqTime_iff_isScheduleInfeasibleSet_of_setup_none_eq_zero [DecidableEq J]
    (S₀ : Finset J) (exec : J → ℝ) {setup : J → Option J → ℝ}
    (hzero : ∀ j : J, setup j none = 0) (S : Finset J) (T : ℝ) :
    T < minLayerSeqTime S₀ exec setup S ↔ IsScheduleInfeasibleSet exec setup T S := by
  rw [lt_minLayerSeqTime_iff, isScheduleInfeasibleSet_iff]
  refine forall_congr' fun L ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  split_ifs
  · exact Iff.rfl
  · cases L with
    | nil => simp
    | cons j js =>
      rw [seqTime_eq_prefix_add_setup (List.cons_ne_nil j js), hzero, add_zero]

end LayerSeqCost

section DDLJBridge

variable {J : Type*}

/-- Job set represented by a node of `DD-LJ`. -/
def ddLJNodeJobSet [DecidableEq J] (S₀ : Finset J) : TopDownNode (ddLJStagedDP S₀) → Finset J
  | .root => ∅
  | .mid _ _ s => s.1.1
  | .terminal => S₀

lemma ddLJNodeJobSet_def [DecidableEq J] (S₀ : Finset J) (n : TopDownNode (ddLJStagedDP S₀)) :
    ddLJNodeJobSet S₀ n = match n with
      | .root => ∅
      | .mid _ _ s => s.1.1
      | .terminal => S₀ := by
  cases n <;> rfl

@[simp, grind =]
theorem ddLJNodeJobSet_root [DecidableEq J] (S₀ : Finset J) :
    ddLJNodeJobSet S₀ (TopDownNode.root : TopDownNode (ddLJStagedDP S₀)) = ∅ := rfl

@[simp, grind =]
theorem ddLJNodeJobSet_mid [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card) (hl : 0 < l.val)
    (s : (ddLJStagedDP S₀).reachableStates l.val l.isLt.le) :
    ddLJNodeJobSet S₀ (TopDownNode.mid l hl s) = s.1.1 := rfl

@[simp, grind =]
theorem ddLJNodeJobSet_terminal [DecidableEq J] (S₀ : Finset J) :
    ddLJNodeJobSet S₀ (TopDownNode.terminal : TopDownNode (ddLJStagedDP S₀)) = S₀ := rfl

theorem ddLJNodeJobSet_subset [DecidableEq J] (S₀ : Finset J)
    (n : TopDownNode (ddLJStagedDP S₀)) : ddLJNodeJobSet S₀ n ⊆ S₀ := by
  cases n with
  | root => exact Finset.empty_subset S₀
  | mid l hl s => exact ((mem_reachableStates_ddLJ_iff S₀ l.isLt.le).mp s.2).1
  | terminal => exact Finset.Subset.rfl

theorem ddLJNodeJobSet_card_eq_layer [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (n : TopDownNode (ddLJStagedDP S₀)) :
    (ddLJNodeJobSet S₀ n).card = ((ddLJ S₀ hk).layer n).val := by
  rw [ddLJ_def]
  cases n with
  | root => simp
  | mid l hl s =>
    rw [StagedDP.topDownDD_layer_mid, Fin.val_castSucc, ddLJNodeJobSet_mid]
    exact ((mem_reachableStates_ddLJ_iff S₀ l.isLt.le).mp s.2).2.1
  | terminal => simp

private lemma ddLJ_arcIn_eq_ofReachable [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (a : TopDownArc (ddLJStagedDP S₀)) {l : Fin S₀.card}
    {s : (ddLJStagedDP S₀).reachableStates l.val l.isLt.le}
    (hl : a.stage.val + 1 = l.val)
    (hs : (ddLJStagedDP S₀).tran a.stage a.srcState.1 a.control.1 = s.1) :
    (ddLJ S₀ hk).arcIn a = TopDownNode.ofReachable l s := by
  rw [ddLJ_def, StagedDP.topDownDD_arcIn]
  have hnext : a.stage.val + 1 < S₀.card := by omega
  simp only [hnext, ↓reduceDIte]
  refine (ddLJStagedDP S₀).eq_of_layer_eq_of_nodeState?_eq hk ?_ ?_
  · rw [StagedDP.topDownDD_layer_ofReachable, StagedDP.topDownDD_layer_ofReachable]
    exact congrArg Fin.castSucc (Fin.ext hl)
  · rw [TopDownNode.nodeState?_ofReachable, TopDownNode.nodeState?_ofReachable]
    exact congrArg some hs

private lemma ddLJ_isArcPath_root_ofReachable_sound [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) (exec : J → ℝ) (setup : J → Option J → ℝ) :
    ∀ (p : List (TopDownArc (ddLJStagedDP S₀))) (l : Fin S₀.card)
      (s : (ddLJStagedDP S₀).reachableStates l.val l.isLt.le),
      (ddLJ S₀ hk).IsArcPath .root (TopDownNode.ofReachable l s) p →
        let L := (ddLJ S₀ hk).pathVals p
        L.length = l.val ∧
        (ddLJStagedDP S₀).IsDPPrefix L ∧
        (ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L = s.1 ∧
        pathCost (ddLJArcCost S₀ exec setup) p = seqPrefixTime exec setup L := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro l s hp
    rw [ArcLayeredDD.isArcPath_nil_iff] at hp
    have hl0 : l.val = 0 := by
      have hlay := congrArg (ddLJ S₀ hk).layer hp
      rw [ddLJ_def, StagedDP.topDownDD_layer_root,
        StagedDP.topDownDD_layer_ofReachable] at hlay
      exact (congrArg Fin.val hlay).symm
    have hs0 : s.1 = (ddLJStagedDP S₀).init := by
      have hmem := s.2
      simpa only [hl0, StagedDP.mem_reachableStates_zero_iff] using hmem
    exact ⟨hl0.symm, (ddLJStagedDP S₀).isDPPrefix_nil, hs0.symm, rfl⟩
  | append_singleton q a ih =>
    intro l s hp
    rw [ArcLayeredDD.isArcPath_concat_iff, ddLJ_arcOut] at hp
    obtain ⟨hq, hain⟩ := hp
    obtain ⟨hL₀len, hL₀pref, hL₀st, hL₀cost⟩ := ih a.stage a.srcState hq
    have hlt : a.stage.val + 1 < S₀.card := by
      rw [ddLJ_def, StagedDP.topDownDD_arcIn] at hain
      by_contra hnot
      simp only [hnot, ↓reduceDIte] at hain
      exact TopDownNode.ofReachable_ne_terminal l s hain.symm
    have hain' := hain
    rw [ddLJ_def, StagedDP.topDownDD_arcIn] at hain'
    simp only [hlt, ↓reduceDIte] at hain'
    obtain ⟨hl_eq, hs_eq⟩ := StagedDP.ofReachable_inj hain'
    have hlval : a.stage.val + 1 = l.val := by simpa using congrArg Fin.val hl_eq
    set L₀ := (ddLJ S₀ hk).pathVals q
    set L := (ddLJ S₀ hk).pathVals (q ++ [a])
    have hLeq : L = L₀ ++ [a.control.1] := by
      simp [L, L₀, ArcLayeredDD.pathVals_append, ArcLayeredDD.pathVals_cons,
        ArcLayeredDD.pathVals_nil, ddLJ_arcVal]
    have hlen : L.length = l.val := by rw [hLeq, List.length_append, hL₀len]; simp [hlval]
    have hpref : (ddLJStagedDP S₀).IsDPPrefix L := by
      rw [hLeq, StagedDP.isDPPrefix_concat_iff]
      refine ⟨hL₀pref, hL₀len.symm ▸ a.stage.isLt, ?_⟩
      rw [ddLJStagedDP_dom, hL₀st]
      exact a.control.2
    have hst : (ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L = s.1 := by
      rw [hLeq, StagedDP.dpStateFrom_append, hL₀len, Nat.zero_add, hL₀st,
        StagedDP.dpStateFrom_singleton_of_lt _ a.stage.isLt]
      exact hs_eq
    have hcost : pathCost (ddLJArcCost S₀ exec setup) (q ++ [a]) =
        seqPrefixTime exec setup L := by
      rw [pathCost_append, pathCost_singleton, hL₀cost, hLeq, ddLJArcCost_apply,
        ddLJStageCost_apply]
      have hne_end : a.stage.val + 1 ≠ S₀.card := hlt.ne
      simp only [hne_end, ↓reduceIte, add_zero]
      by_cases h0 : a.stage.val = 0
      · have hL₀nil : L₀ = [] := List.length_eq_zero_iff.mp (hL₀len.trans h0)
        simp [h0, hL₀nil, seqPrefixTime_singleton]
      · have hL₀ne : L₀ ≠ [] := fun hemp ↦ h0 (by rw [← hL₀len, hemp, List.length_nil])
        have hstL₀ : a.srcState.1 = (L₀.toFinset, L₀.getLast?.or none) := by
          rw [← hL₀st, ddLJStagedDP_init]
          exact dpStateFrom_ddLJ_of_le S₀ (by omega)
        have hsnd : a.srcState.1.2 = some (L₀.getLast hL₀ne) := by
          rw [hstL₀]; dsimp only
          rw [List.getLast?_eq_some_getLast hL₀ne]; rfl
        simp only [h0, ↓reduceIte, hsnd]
        rw [seqPrefixTime_concat_ne_nil exec setup hL₀ne a.control.1]
        ring
    exact ⟨hlen, hpref, hst, hcost⟩

private lemma exists_ddLJ_isArcPath_root_ofReachable [DecidableEq J] (S₀ : Finset J)
    (hk : 0 < S₀.card) :
    ∀ (L : List J) (hpref : (ddLJStagedDP S₀).IsDPPrefix L) (hlt : L.length < S₀.card),
      ∃ p : List (TopDownArc (ddLJStagedDP S₀)),
        (ddLJ S₀ hk).IsArcPath .root
          (TopDownNode.ofReachable ⟨L.length, hlt⟩
            ⟨(ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L,
              (ddLJStagedDP S₀).dpStateFrom_mem_reachableStates_of_isDPPrefix hpref⟩) p ∧
          (ddLJ S₀ hk).pathVals p = L := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ hlt
    refine ⟨[], ?_, rfl⟩
    rw [ArcLayeredDD.isArcPath_nil_iff, TopDownNode.ofReachable_of_val_eq_zero rfl]
  | append_singleton L₀ j ih =>
    intro hpref hlt
    have hpref' := hpref
    rw [StagedDP.isDPPrefix_concat_iff] at hpref
    obtain ⟨hL₀pref, hL₀lt, hjdom⟩ := hpref
    obtain ⟨q, hqpath, hqvals⟩ := ih hL₀pref hL₀lt
    let l₀ : Fin S₀.card := ⟨L₀.length, hL₀lt⟩
    let s₀ : (ddLJStagedDP S₀).reachableStates l₀.val l₀.isLt.le :=
      ⟨(ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L₀,
        (ddLJStagedDP S₀).dpStateFrom_mem_reachableStates_of_isDPPrefix hL₀pref⟩
    let a : TopDownArc (ddLJStagedDP S₀) := ⟨l₀, s₀, ⟨j, hjdom⟩⟩
    have hain : (ddLJ S₀ hk).arcIn a =
        TopDownNode.ofReachable ⟨(L₀ ++ [j]).length, hlt⟩
          ⟨(ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init (L₀ ++ [j]),
            (ddLJStagedDP S₀).dpStateFrom_mem_reachableStates_of_isDPPrefix hpref'⟩ := by
      refine ddLJ_arcIn_eq_ofReachable S₀ hk a (by simp [a, l₀]) ?_
      dsimp only [a, l₀, s₀]
      rw [StagedDP.dpStateFrom_append, Nat.zero_add,
        StagedDP.dpStateFrom_singleton_of_lt _ hL₀lt]
    refine ⟨q ++ [a], (ArcLayeredDD.isArcPath_concat_iff _).mpr ⟨?_, hain⟩, ?_⟩
    · simpa [ddLJ_arcOut, a, l₀, s₀] using hqpath
    · simp [ArcLayeredDD.pathVals_append, hqvals, ddLJ_arcVal, a]

/-- Exact threshold characterization for every intermediate node of `ddLJ`: the DP shortest-path
distance to `mid l hl (S, last)` is at most `T` if and only if some permutation of `S` ending in
`last` has `seqPrefixTime` at most `T`. -/
theorem ddLJ_ddNodeDist_mid_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {l : Fin S₀.card} (hl : 0 < l.val)
    (s : (ddLJStagedDP S₀).reachableStates l.val l.isLt.le) (T : ℝ) :
    (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup) (.mid l hl s) ≤ (T : WithTop ℝ) ↔
      ∃ (L : List J) (hne : L ≠ []), L.Nodup ∧ (∀ j : J, j ∈ L ↔ j ∈ s.1.1) ∧
        some (L.getLast hne) = s.1.2 ∧ seqPrefixTime exec setup L ≤ T := by
  rw [ArcLayeredDD.ddNodeDist_le_iff]
  have hsreach := (mem_reachableStates_ddLJ_iff S₀ l.isLt.le).mp s.2
  constructor
  · rintro ⟨p, hp, hcost⟩
    rw [← TopDownNode.ofReachable_of_pos hl s] at hp
    have hsound := ddLJ_isArcPath_root_ofReachable_sound S₀ hk exec setup p l s hp
    rcases hsound with ⟨hLlen, hLpref, hLst, hLcost⟩
    set L := (ddLJ S₀ hk).pathVals p
    have hLne : L ≠ [] := fun hemp ↦ hl.ne' (by rw [← hLlen, hemp, List.length_nil])
    have hLnodup : L.Nodup := ((isDPPrefix_ddLJ_iff S₀).mp hLpref).1
    have hLdp : (ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L =
        (L.toFinset, L.getLast?.or none) := by
      rw [ddLJStagedDP_init]
      exact dpStateFrom_ddLJ_of_le S₀ (by omega)
    rw [hLst] at hLdp
    have hLmem : ∀ j : J, j ∈ L ↔ j ∈ s.1.1 := fun j ↦ by
      have h1 : s.1.1 = L.toFinset := congrArg Prod.fst hLdp
      rw [h1, List.mem_toFinset]
    have hLlast : some (L.getLast hLne) = s.1.2 := by
      have h2 : s.1.2 = L.getLast?.or none := congrArg Prod.snd hLdp
      rw [h2, List.getLast?_eq_some_getLast hLne]; rfl
    exact ⟨L, hLne, hLnodup, hLmem, hLlast, by linarith⟩
  · rintro ⟨L, hLne, hLnodup, hLmem, hLlast, hLle⟩
    have hto : L.toFinset = s.1.1 := by ext j; simp [hLmem]
    have hlen : L.length = l.val := by rw [← List.toFinset_card_of_nodup hLnodup, hto, hsreach.2.1]
    have hlt : L.length < S₀.card := by omega
    have hpref : (ddLJStagedDP S₀).IsDPPrefix L :=
      (isDPPrefix_ddLJ_iff S₀).mpr ⟨hLnodup, hlt.le, fun j hj ↦ hsreach.1 ((hLmem j).mp hj)⟩
    obtain ⟨p, hppath, hpvals⟩ := exists_ddLJ_isArcPath_root_ofReachable S₀ hk L hpref hlt
    have hst : (ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L = s.1 := by
      rw [ddLJStagedDP_init, dpStateFrom_ddLJ_of_le S₀ (by omega)]
      ext1
      · exact hto
      · rw [List.getLast?_eq_some_getLast hLne]; exact hLlast
    have hl_eq : (⟨L.length, hlt⟩ : Fin S₀.card) = l := Fin.ext hlen
    have hnode_eq : TopDownNode.ofReachable ⟨L.length, hlt⟩
        ⟨(ddLJStagedDP S₀).dpStateFrom 0 (ddLJStagedDP S₀).init L,
          (ddLJStagedDP S₀).dpStateFrom_mem_reachableStates_of_isDPPrefix hpref⟩ =
        .mid l hl s := by
      rw [← TopDownNode.ofReachable_of_pos hl s]
      refine (ddLJStagedDP S₀).eq_of_layer_eq_of_nodeState?_eq hk ?_ ?_
      · rw [StagedDP.topDownDD_layer_ofReachable, StagedDP.topDownDD_layer_ofReachable, hl_eq]
      · rw [TopDownNode.nodeState?_ofReachable, TopDownNode.nodeState?_ofReachable]
        exact congrArg some hst
    rw [hnode_eq] at hppath
    have hsound := ddLJ_isArcPath_root_ofReachable_sound S₀ hk exec setup p l s
      (by rwa [TopDownNode.ofReachable_of_pos hl s])
    refine ⟨p, hppath, ?_⟩
    rw [hsound.2.2.2, hpvals]
    exact hLle

/-- Finite set of non-root nodes in `ddLJ S₀ hk` whose job set equals `S`. -/
noncomputable def ddLJNodesOfJobSet [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (S : Finset J) : Finset (TopDownNode (ddLJStagedDP S₀)) :=
  Finset.univ.filter fun n ↦ 0 < ((ddLJ S₀ hk).layer n).val ∧ ddLJNodeJobSet S₀ n = S

lemma ddLJNodesOfJobSet_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card) (S : Finset J) :
    ddLJNodesOfJobSet S₀ hk S =
      Finset.univ.filter fun n ↦ 0 < ((ddLJ S₀ hk).layer n).val ∧ ddLJNodeJobSet S₀ n = S := rfl

@[simp, grind =]
theorem mem_ddLJNodesOfJobSet_iff [DecidableEq J] {S₀ : Finset J} {hk : 0 < S₀.card}
    {S : Finset J} {n : TopDownNode (ddLJStagedDP S₀)} :
    n ∈ ddLJNodesOfJobSet S₀ hk S ↔
      0 < ((ddLJ S₀ hk).layer n).val ∧ ddLJNodeJobSet S₀ n = S := by
  simp [ddLJNodesOfJobSet_def]

theorem ddLJNodesOfJobSet_nonempty [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    {S : Finset J} (hsub : S ⊆ S₀) (hne : S.Nonempty) :
    (ddLJNodesOfJobSet S₀ hk S).Nonempty := by
  by_cases hEq : S = S₀
  · subst hEq
    refine ⟨.terminal, mem_ddLJNodesOfJobSet_iff.mpr ⟨?_, ddLJNodeJobSet_terminal S⟩⟩
    rw [ddLJ_def, StagedDP.topDownDD_layer_terminal, Fin.val_last]
    exact hk
  · have hlt : S.card < S₀.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
    have hpos : 0 < S.card := hne.card_pos
    obtain ⟨j, hj⟩ := hne
    have hreach : (S, some j) ∈ (ddLJStagedDP S₀).reachableStates S.card hlt.le :=
      (mem_reachableStates_ddLJ_iff S₀ hlt.le).mpr ⟨hsub, rfl, by simp [hpos.ne', hj]⟩
    refine ⟨.mid ⟨S.card, hlt⟩ hpos ⟨(S, some j), hreach⟩, mem_ddLJNodesOfJobSet_iff.mpr ⟨?_, rfl⟩⟩
    rw [ddLJ_def, StagedDP.topDownDD_layer_mid, Fin.val_castSucc]
    exact hpos

/-- Minimum `DD-LJ` shortest-path distance over all non-root nodes carrying job set `S`
(storing `possible_IIS[S]` in the `DD-LJ` IIS algorithm). -/
noncomputable def ddLJSetDist [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (S : Finset J) : WithTop ℝ :=
  if hne : (ddLJNodesOfJobSet S₀ hk S).Nonempty then
    (ddLJNodesOfJobSet S₀ hk S).inf' hne ((ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup))
  else ⊤

lemma ddLJSetDist_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (S : Finset J) :
    ddLJSetDist S₀ hk exec setup S =
      if hne : (ddLJNodesOfJobSet S₀ hk S).Nonempty then
        (ddLJNodesOfJobSet S₀ hk S).inf' hne
          ((ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup))
      else ⊤ := rfl

private lemma finset_inf'_withTop_le_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → WithTop ℝ) (T : ℝ) :
    s.inf' hs f ≤ (T : WithTop ℝ) ↔ ∃ x ∈ s, f x ≤ (T : WithTop ℝ) := by
  constructor
  · intro hinf
    obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨x, hx, heq ▸ hinf⟩
  · rintro ⟨x, hx, hle⟩
    exact (Finset.inf'_le f hx).trans hle

theorem ddLJSetDist_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {S : Finset J}
    (hsub : S ⊆ S₀) (hne : S.Nonempty) (T : ℝ) :
    ddLJSetDist S₀ hk exec setup S ≤ (T : WithTop ℝ) ↔
      minLayerSeqTime S₀ exec setup S ≤ T := by
  have hnodes := ddLJNodesOfJobSet_nonempty S₀ hk hsub hne
  rw [ddLJSetDist_def]
  simp only [hnodes, ↓reduceDIte]
  rw [finset_inf'_withTop_le_iff, minLayerSeqTime_le_iff]
  by_cases hEq : S = S₀
  · subst hEq
    simp only [↓reduceIte]
    have hterm_iff :
        (ddLJ S hk).ddNodeDist (ddLJArcCost S exec setup) .terminal ≤ (T : WithTop ℝ) ↔
          ∃ L : List J, L.Nodup ∧ (∀ j : J, j ∈ L ↔ j ∈ S) ∧ seqTime exec setup L ≤ T := by
      rw [ddLJ_ddNodeDist_terminal_le_iff S hk exec setup T]
      exact ⟨fun ⟨L, hnd, hlen, hmem, hle⟩ ↦
        ⟨L, (nodup_length_mem_iff_mem_iff.mp ⟨hnd, hlen, hmem⟩).1,
          (nodup_length_mem_iff_mem_iff.mp ⟨hnd, hlen, hmem⟩).2, hle⟩,
        fun ⟨L, hnd, hmem, hle⟩ ↦
          let h := nodup_length_mem_iff_mem_iff.mpr ⟨hnd, hmem⟩
          ⟨L, h.1, h.2.1, h.2.2, hle⟩⟩
    rw [← hterm_iff]
    constructor
    · rintro ⟨n, hn, hdist⟩
      rw [mem_ddLJNodesOfJobSet_iff] at hn
      cases n with
      | root =>
        rw [ddLJ_def, StagedDP.topDownDD_layer_root, Fin.val_zero] at hn
        omega
      | mid l hl s =>
        exfalso
        have hsreach := (mem_reachableStates_ddLJ_iff S l.isLt.le).mp s.2
        have hs1 : s.1.1 = S := hn.2
        have hcard : S.card = l.val := (congrArg Finset.card hs1).symm.trans hsreach.2.1
        have := l.isLt
        omega
      | terminal => exact hdist
    · intro hterm
      refine ⟨.terminal, mem_ddLJNodesOfJobSet_iff.mpr ⟨?_, ddLJNodeJobSet_terminal S⟩, hterm⟩
      rw [ddLJ_def, StagedDP.topDownDD_layer_terminal, Fin.val_last]
      exact hk
  · simp only [hEq, ↓reduceIte]
    constructor
    · rintro ⟨n, hn, hdist⟩
      rw [mem_ddLJNodesOfJobSet_iff] at hn
      cases n with
      | root =>
        rw [ddLJ_def, StagedDP.topDownDD_layer_root, Fin.val_zero] at hn
        omega
      | mid l hl s =>
        rw [ddLJNodeJobSet_mid] at hn
        obtain ⟨L, _, hLnodup, hLmem, _, hLle⟩ :=
          (ddLJ_ddNodeDist_mid_le_iff S₀ hk exec setup hl s T).mp hdist
        exact ⟨L, hLnodup, fun j ↦ by rw [hLmem j, hn.2], hLle⟩
      | terminal => exact absurd hn.2.symm hEq
    · rintro ⟨L, hLnodup, hLmem, hLle⟩
      have hLne : L ≠ [] := by
        intro hemp
        obtain ⟨j, hj⟩ := hne
        exact absurd ((hLmem j).mpr hj) (by simp [hemp])
      let last := L.getLast hLne
      have hlast_mem : last ∈ S := (hLmem last).mp (List.getLast_mem hLne)
      have hlt : S.card < S₀.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
      have hpos : 0 < S.card := hne.card_pos
      have hreach : (S, some last) ∈ (ddLJStagedDP S₀).reachableStates S.card hlt.le :=
        (mem_reachableStates_ddLJ_iff S₀ hlt.le).mpr ⟨hsub, rfl, by simp [hpos.ne', hlast_mem]⟩
      let n : TopDownNode (ddLJStagedDP S₀) :=
        .mid ⟨S.card, hlt⟩ hpos ⟨(S, some last), hreach⟩
      refine ⟨n, mem_ddLJNodesOfJobSet_iff.mpr ⟨?_, rfl⟩, ?_⟩
      · rw [ddLJ_def, StagedDP.topDownDD_layer_mid, Fin.val_castSucc]; exact hpos
      · exact (ddLJ_ddNodeDist_mid_le_iff S₀ hk exec setup hpos ⟨(S, some last), hreach⟩ T).mpr
          ⟨L, hLne, hLnodup, hLmem, rfl, hLle⟩

/-- At every nonempty subset `S ⊆ S₀`, `ddLJSetDist` equals `(minLayerSeqTime S₀ exec setup S :
WithTop ℝ)`. -/
theorem ddLJSetDist_eq_minLayerSeqTime [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {S : Finset J}
    (hsub : S ⊆ S₀) (hne : S.Nonempty) :
    ddLJSetDist S₀ hk exec setup S = (minLayerSeqTime S₀ exec setup S : WithTop ℝ) := by
  have hle : ddLJSetDist S₀ hk exec setup S ≤ (minLayerSeqTime S₀ exec setup S : WithTop ℝ) :=
    (ddLJSetDist_le_iff S₀ hk exec setup hsub hne (minLayerSeqTime S₀ exec setup S)).mpr le_rfl
  have hntop : ddLJSetDist S₀ hk exec setup S ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hntop
  rw [← hv]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [← WithTop.coe_le_coe, hv]
    exact hle
  · exact (ddLJSetDist_le_iff S₀ hk exec setup hsub hne v).mp (by rw [← hv])

theorem lt_ddLJSetDist_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {S : Finset J}
    (hsub : S ⊆ S₀) (hne : S.Nonempty) (T : ℝ) :
    (T : WithTop ℝ) < ddLJSetDist S₀ hk exec setup S ↔
      T < minLayerSeqTime S₀ exec setup S := by
  rw [ddLJSetDist_eq_minLayerSeqTime S₀ hk exec setup hsub hne, WithTop.coe_lt_coe]

end DDLJBridge

section DDJSBridge

variable {J : Type*}

/-- Job set represented by a node of `DD-JS`. -/
def ddJSNodeJobSet [DecidableEq J] (S₀ : Finset J) : TopDownNode (ddJSStagedDP S₀) → Finset J
  | .root => ∅
  | .mid _ _ s => s.1
  | .terminal => S₀

lemma ddJSNodeJobSet_def [DecidableEq J] (S₀ : Finset J) (n : TopDownNode (ddJSStagedDP S₀)) :
    ddJSNodeJobSet S₀ n = match n with
      | .root => ∅
      | .mid _ _ s => s.1
      | .terminal => S₀ := by
  cases n <;> rfl

@[simp, grind =]
theorem ddJSNodeJobSet_root [DecidableEq J] (S₀ : Finset J) :
    ddJSNodeJobSet S₀ (TopDownNode.root : TopDownNode (ddJSStagedDP S₀)) = ∅ := rfl

@[simp, grind =]
theorem ddJSNodeJobSet_mid [DecidableEq J] (S₀ : Finset J) (l : Fin S₀.card) (hl : 0 < l.val)
    (s : (ddJSStagedDP S₀).reachableStates l.val l.isLt.le) :
    ddJSNodeJobSet S₀ (TopDownNode.mid l hl s) = s.1 := rfl

@[simp, grind =]
theorem ddJSNodeJobSet_terminal [DecidableEq J] (S₀ : Finset J) :
    ddJSNodeJobSet S₀ (TopDownNode.terminal : TopDownNode (ddJSStagedDP S₀)) = S₀ := rfl

theorem ddJSNodeJobSet_subset [DecidableEq J] (S₀ : Finset J)
    (n : TopDownNode (ddJSStagedDP S₀)) : ddJSNodeJobSet S₀ n ⊆ S₀ := by
  cases n with
  | root => exact Finset.empty_subset S₀
  | mid l hl s => exact ((mem_reachableStates_ddJS_iff S₀ l.isLt.le).mp s.2).1
  | terminal => exact Finset.Subset.rfl

theorem ddJSNodeJobSet_card_eq_layer [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (n : TopDownNode (ddJSStagedDP S₀)) :
    (ddJSNodeJobSet S₀ n).card = ((ddJS S₀ hk).layer n).val := by
  rw [ddJS_def]
  cases n with
  | root => simp
  | mid l hl s =>
    rw [StagedDP.topDownDD_layer_mid, Fin.val_castSucc, ddJSNodeJobSet_mid]
    exact ((mem_reachableStates_ddJS_iff S₀ l.isLt.le).mp s.2).2
  | terminal => simp

theorem inArcs_ddJS_nonempty_of_layer_pos [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    {n : TopDownNode (ddJSStagedDP S₀)} (hn : 0 < ((ddJS S₀ hk).layer n).val) :
    ((ddJS S₀ hk).inArcs n).Nonempty := by
  cases n with
  | root =>
    rw [ddJS_def, StagedDP.topDownDD_layer_root, Fin.val_zero] at hn
    omega
  | mid l hl s => exact inArcs_ddJS_mid_nonempty S₀ hk hl s
  | terminal => exact inArcs_ddJS_terminal_nonempty S₀ hk

/-- Minimum Held–Karp incoming-arc cost `min_{a ∈ δ^{in}(n)} c(a)` at any non-root node `n` of
`DD-JS`. -/
noncomputable def ddJSNodeMinCost [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (n : TopDownNode (ddJSStagedDP S₀))
    (hn : 0 < ((ddJS S₀ hk).layer n).val) : ℝ :=
  ((ddJS S₀ hk).inArcs n).inf' (inArcs_ddJS_nonempty_of_layer_pos S₀ hk hn)
    (ddJSArcCost S₀ hk exec setup)

lemma ddJSNodeMinCost_def [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (n : TopDownNode (ddJSStagedDP S₀))
    (hn : 0 < ((ddJS S₀ hk).layer n).val) :
    ddJSNodeMinCost S₀ hk exec setup n hn =
      ((ddJS S₀ hk).inArcs n).inf' (inArcs_ddJS_nonempty_of_layer_pos S₀ hk hn)
        (ddJSArcCost S₀ hk exec setup) := rfl

theorem ddJSNodeMinCost_le_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {n : TopDownNode (ddJSStagedDP S₀)}
    (hn : 0 < ((ddJS S₀ hk).layer n).val) (T : ℝ) :
    ddJSNodeMinCost S₀ hk exec setup n hn ≤ T ↔
      minLayerSeqTime S₀ exec setup (ddJSNodeJobSet S₀ n) ≤ T := by
  rw [ddJSNodeMinCost_def, minLayerSeqTime_le_iff]
  cases n with
  | root =>
    rw [ddJS_def, StagedDP.topDownDD_layer_root, Fin.val_zero] at hn
    omega
  | mid l hl s =>
    have hs := (mem_reachableStates_ddJS_iff S₀ l.isLt.le).mp s.2
    have hne : s.1 ≠ S₀ := fun heq ↦ by
      have := congrArg Finset.card heq
      rw [hs.2] at this
      exact l.isLt.ne this
    simpa [ddJSNodeJobSet_mid, hne] using
      inf_inArcs_mid_ddJSArcCost_le_iff S₀ hk exec setup hl s T
  | terminal =>
    simpa [ddJSNodeJobSet_terminal] using
      inf_inArcs_terminal_ddJSArcCost_le_iff S₀ hk exec setup T

/-- At every non-root node `n` of `DD-JS`, the minimum incoming-arc cost equals
`minLayerSeqTime S₀ exec setup (ddJSNodeJobSet S₀ n)`. -/
theorem ddJSNodeMinCost_eq_minLayerSeqTime [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) {n : TopDownNode (ddJSStagedDP S₀)}
    (hn : 0 < ((ddJS S₀ hk).layer n).val) :
    ddJSNodeMinCost S₀ hk exec setup n hn =
      minLayerSeqTime S₀ exec setup (ddJSNodeJobSet S₀ n) :=
  le_antisymm
    ((ddJSNodeMinCost_le_iff S₀ hk exec setup hn _).mpr le_rfl)
    ((ddJSNodeMinCost_le_iff S₀ hk exec setup hn _).mp le_rfl)

end DDJSBridge


end Papers.arxiv_2504_20889
