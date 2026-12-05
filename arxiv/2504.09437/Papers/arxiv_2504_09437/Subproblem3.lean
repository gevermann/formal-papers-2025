module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Amiriara, Mahtab Mirmohseni, Rahim
   Tafazolli, "PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
   Resource-Constrained Devices", arXiv:2504.09437, https://arxiv.org/abs/2504.09437. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import Papers.arxiv_2504_09437.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sub-problem 3: Offloading Decision NP-Hardness and Greedy Analysis (`arXiv:2504.09437`, III-C)

This module formalizes Sub-problem 3 (`(SP3)`) from Section III-C of Hamid Amiriara, Mahtab
Mirmohseni, and Rahim Tafazolli, *PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum
Security in Resource-Constrained Devices* (`arXiv:2504.09437`, `main.tex:315-323`).

## Main definitions

* `Papers.arxiv_2504_09437.offloadingGain`, `sp3Obj`, `IsSP3Feasible`: Linearized objective
  rewrite `\sum_k (T_k^{\mathrm{Loc}} + \alpha_k \Delta T_k)` (`main.tex:323`) and binary
  feasibility for `(SP3)`.
* `Papers.arxiv_2504_09437.SP3Task`, `SP3DecisionInstance`, `encSP3`, `SP3Decision`,
  `knapsackToSP3`: Discrete decision formulation of `(SP3)` and polynomial-time reduction from
  `Cslib.Complexity.Knapsack`.
* `Papers.arxiv_2504_09437.sp3Greedy`: Greedy heuristic sorting tasks in ascending order of
  `\Delta T_k` and offloading tasks with negative `\Delta T_k` subject to `f^{\mathrm{Tot}}`
  (`main.tex:323`).

## Main results

* `Papers.arxiv_2504_09437.sp3Obj_eq_local_add_gain`: Exact linearization identity
  `\sum_k T_k^{\mathrm{Tot}} = \sum_k (T_k^{\mathrm{Loc}} + \alpha_k \Delta T_k)`.
* `Papers.arxiv_2504_09437.mem_sp3Decision_iff_isSP3Feasible`: Exact equivalence between
  `SP3Decision` and the real-valued `(SP3)` feasibility/objective threshold.
* `Papers.arxiv_2504_09437.sp3Decision_npHard`: Formal Turing-machine `NP`-hardness of
  `SP3Decision` via polynomial-time reduction from `Cslib.Complexity.Knapsack_npHard`
  (`main.tex:323`).
* `Papers.arxiv_2504_09437.sp3Greedy_feasible`, `sp3Greedy_obj_le_local`,
  `sp3Greedy_optimal_of_uniform`: Feasibility, dominance over full local computing, and global
  optimality under uniform computing allocations `f_k = c > 0`.
* `Papers.arxiv_2504_09437.sp3Greedy_suboptimal`: Concrete counterexample showing that the
  greedy heuristic of `main.tex:323` is not generally optimal for heterogeneous `f_k` and can
  strictly increase the objective relative to an existing feasible `\boldsymbol{\alpha}` (relevant
  to the optimality/monotonicity claim in `main.tex:350`).
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators List
open Cslib.Complexity Turing.MultiTapeTM

variable {K : ℕ}

/-! ### Real-Valued `(SP3)` Objective Linearization (`main.tex:315-323`) -/

/-- Latency gain `\Delta T_k = T_k^{\mathrm{Tra}} + T_k^{\mathrm{Off}} - T_k^{\mathrm{Loc}}`
from offloading relative to local computing (`main.tex:323`). -/
@[expose]
def offloadingGain (tLoc tTra tOff : Fin K → ℝ) (k : Fin K) : ℝ :=
  tTra k + tOff k - tLoc k

/-- Objective function `\sum_{k \in \mathcal{K}} ((1 - \alpha_k) T_k^{\mathrm{Loc}} +
\alpha_k (T_k^{\mathrm{Tra}} + T_k^{\mathrm{Off}}))` of Sub-problem 3 (`eq:SP3_obj`,
`main.tex:319`). -/
@[expose]
def sp3Obj (tLoc tTra tOff α : Fin K → ℝ) : ℝ :=
  ∑ k, ((1 - α k) * tLoc k + α k * (tTra k + tOff k))

/-- Feasibility for Sub-problem 3 `(SP3)` (`eq:SP3_obj`, `main.tex:319-321`). -/
structure IsSP3Feasible (f : Fin K → ℝ) (fTot : ℝ) (α : Fin K → ℝ) : Prop where
  /-- PQES computing capacity constraint `\sum_k \alpha_k f_k ≤ f^{\mathrm{Tot}}`
  (`eq:P_comp_cap`). -/
  comp_cap : ∑ k, α k * f k ≤ fTot
  /-- Binary offloading mode constraint `\alpha_k \in \{0, 1\}` (`eq:P_binary`). -/
  binary : IsBinary α

/-- Linearization identity (`main.tex:323`):
`\sum_k T_k^{\mathrm{Tot}} = \sum_k (T_k^{\mathrm{Loc}} + \alpha_k \Delta T_k)`. -/
theorem sp3Obj_eq_local_add_gain (tLoc tTra tOff α : Fin K → ℝ) :
    sp3Obj tLoc tTra tOff α = ∑ k, (tLoc k + α k * offloadingGain tLoc tTra tOff k) := by
  dsimp only [sp3Obj, offloadingGain]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `systemLatencyUB` coincides with `sp3Obj` evaluated on the system's latency vectors. -/
theorem systemLatencyUB_eq_sp3Obj (sys : SystemParams K) (p f α : Fin K → ℝ) :
    systemLatencyUB sys p f α =
      sp3Obj (localLatency sys)
        (fun k ↦ transmissionLatency sys (secrecyRateLB sys p k) k)
        (offloadingLatency sys f) α :=
  rfl

/-! ### Discrete Decision Version and Formal `NP`-Hardness (`main.tex:323`) -/

/-- A single RCD task in the discrete decision version of `(SP3)` with natural-number local
latency, transmission latency, offloading computing latency, and required PQES capacity. -/
@[ext]
structure SP3Task where
  /-- Local computing latency `T_k^{\mathrm{Loc}}`. -/
  localTime : ℕ
  /-- Transmission latency `T_k^{\mathrm{Tra}}`. -/
  traTime : ℕ
  /-- Offloading computing latency `T_k^{\mathrm{Off}}`. -/
  offTime : ℕ
  /-- Required PQES computing capacity `f_k`. -/
  allocCap : ℕ
  deriving DecidableEq, Repr

/-- An instance of the discrete decision problem associated with `(SP3)`. -/
@[ext]
structure SP3DecisionInstance where
  /-- List of RCD tasks. -/
  tasks : List SP3Task
  /-- Total available PQES computing capacity `f^{\mathrm{Tot}}`. -/
  totalCap : ℕ
  /-- Target total latency bound. -/
  latencyThreshold : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of an `SP3Task` as `(((localTime, traTime), offTime), allocCap)`. -/
@[expose]
def encSP3Task : SP3Task ↪ List Bool :=
  ⟨fun t ↦ encPair (encPair (encPair encNat encNat) encNat) encNat
      (((t.localTime, t.traTime), t.offTime), t.allocCap),
    fun a b h ↦ by
      have h1 := (encPair (encPair (encPair encNat encNat) encNat) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rfl⟩

/-- Binary encoding of an `SP3DecisionInstance` as `((tasks, totalCap), latencyThreshold)`. -/
@[expose]
def encSP3 : SP3DecisionInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encPair (encList encSP3Task) encNat) encNat
      ((x.tasks, x.totalCap), x.latencyThreshold),
    fun a b h ↦ by
      have h1 := (encPair (encPair (encList encSP3Task) encNat) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl⟩

/-- The decision language `SP3Decision`: instances admitting a binary offloading selection
`\alpha \in \{0, 1\}^K` within capacity `totalCap` and total latency at most `latencyThreshold`. -/
@[expose]
def SP3Decision : Set SP3DecisionInstance :=
  {x | ∃ α : Fin x.tasks.length → Bool,
    (∑ k : Fin x.tasks.length, if α k then (x.tasks[k]).allocCap else 0) ≤ x.totalCap ∧
    (∑ k : Fin x.tasks.length,
      if α k then (x.tasks[k]).traTime + (x.tasks[k]).offTime
      else (x.tasks[k]).localTime) ≤ x.latencyThreshold}

/-- Exact equivalence between `SP3Decision` membership and real-valued `(SP3)` feasibility with
objective at most `latencyThreshold`. -/
theorem mem_sp3Decision_iff_isSP3Feasible (x : SP3DecisionInstance) :
    x ∈ SP3Decision ↔
      ∃ α : Fin x.tasks.length → ℝ,
        IsSP3Feasible (fun k ↦ ((x.tasks[k]).allocCap : ℝ)) (x.totalCap : ℝ) α ∧
        sp3Obj (fun k ↦ ((x.tasks[k]).localTime : ℝ))
          (fun k ↦ ((x.tasks[k]).traTime : ℝ))
          (fun k ↦ ((x.tasks[k]).offTime : ℝ)) α ≤ (x.latencyThreshold : ℝ) := by
  constructor
  · rintro ⟨αb, hcap, hlat⟩
    let α : Fin x.tasks.length → ℝ := fun k ↦ if αb k then 1 else 0
    refine ⟨α, ⟨?_, fun k ↦ by dsimp only [α]; split_ifs <;> simp⟩, ?_⟩
    · have hsum : ∑ k : Fin x.tasks.length, α k * ((x.tasks[k]).allocCap : ℝ) =
          ((∑ k : Fin x.tasks.length, if αb k then (x.tasks[k]).allocCap else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [α]
        cases αb k <;> simp
      rw [hsum]
      exact_mod_cast hcap
    · have hsum : sp3Obj (fun k ↦ ((x.tasks[k]).localTime : ℝ))
            (fun k ↦ ((x.tasks[k]).traTime : ℝ))
            (fun k ↦ ((x.tasks[k]).offTime : ℝ)) α =
          ((∑ k : Fin x.tasks.length,
            if αb k then (x.tasks[k]).traTime + (x.tasks[k]).offTime
            else (x.tasks[k]).localTime : ℕ) : ℝ) := by
        dsimp only [sp3Obj, α]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases αb k <;> simp
      rw [hsum]
      exact_mod_cast hlat
  · rintro ⟨α, ⟨hcap, hbin⟩, hlat⟩
    classical
    let αb : Fin x.tasks.length → Bool := fun k ↦ decide (α k = 1)
    refine ⟨αb, ?_, ?_⟩
    · have hsum : ((∑ k : Fin x.tasks.length, if αb k then (x.tasks[k]).allocCap else 0 : ℕ) : ℝ) =
          ∑ k : Fin x.tasks.length, α k * ((x.tasks[k]).allocCap : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hbin k with h0 | h1
        · simp [αb, h0]
        · simp [αb, h1]
      exact_mod_cast (hsum ▸ hcap)
    · have hsum : ((∑ k : Fin x.tasks.length,
            if αb k then (x.tasks[k]).traTime + (x.tasks[k]).offTime
            else (x.tasks[k]).localTime : ℕ) : ℝ) =
          sp3Obj (fun k ↦ ((x.tasks[k]).localTime : ℝ))
            (fun k ↦ ((x.tasks[k]).traTime : ℝ))
            (fun k ↦ ((x.tasks[k]).offTime : ℝ)) α := by
        dsimp only [sp3Obj]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hbin k with h0 | h1
        · simp [αb, h0]
        · simp [αb, h1]
      exact_mod_cast (hsum ▸ hlat)

/-- Fixed unsatisfiable `SP3DecisionInstance` used when a knapsack goal exceeds total item value. -/
@[expose]
def sp3UnsatInstance : SP3DecisionInstance :=
  ⟨[⟨2, 1, 1, 1⟩], 0, 0⟩

/-- `sp3UnsatInstance` is not in `SP3Decision`. -/
theorem sp3UnsatInstance_not_mem : sp3UnsatInstance ∉ SP3Decision := by
  rintro ⟨α, _, hlat⟩
  have h1 : (∑ k : Fin sp3UnsatInstance.tasks.length,
      if α k then (sp3UnsatInstance.tasks[k]).traTime + (sp3UnsatInstance.tasks[k]).offTime
      else (sp3UnsatInstance.tasks[k]).localTime) = 2 := by
    change (∑ k : Fin 1, if α k then 1 + 1 else 2) = 2
    rw [Fin.sum_univ_one]
    cases α ⟨0, by decide⟩ <;> simp
  have h2 : sp3UnsatInstance.latencyThreshold = 0 := rfl
  omega

/-- Polynomial-time many-one reduction from `Cslib.Complexity.Knapsack` to `SP3Decision`:
each knapsack item `(w, v)` becomes an RCD task with strictly positive latencies
`T^{\mathrm{Loc}} = v + 2`, `T^{\mathrm{Tra}} = 1`, `T^{\mathrm{Off}} = 1` (so offloading saves
`v` units of latency) and capacity demand `f = w`. -/
@[expose]
def knapsackToSP3 (x : KnapsackInstance) : SP3DecisionInstance :=
  let totalVal := (x.items.map Knapsack.Item.value).sum
  let baseOff := (x.items.map fun _ ↦ 2).sum
  if decide (x.goal ≤ totalVal) then
    ⟨x.items.map fun it ↦ ⟨it.value + 2, 1, 1, it.weight⟩,
      x.capacity, totalVal + baseOff - x.goal⟩
  else
    sp3UnsatInstance

/-- Every sublist of `l` is realized by filtering `l` with a boolean mask on `Fin l.length`. -/
private theorem exists_fin_bool_of_sublist {α : Type*} {l s : List α} (hs : s <+ l) :
    ∃ m : Fin l.length → Bool,
      ((List.finRange l.length).filterMap fun k ↦ if m k = true then some l[k] else none) = s := by
  induction l generalizing s with
  | nil =>
    cases hs
    exact ⟨Fin.elim0, by simp⟩
  | cons a t ih =>
    cases hs with
    | cons _ hs' =>
      obtain ⟨m, hm⟩ := ih hs'
      refine ⟨Fin.cases false m, ?_⟩
      change ((List.finRange (t.length + 1)).filterMap fun k : Fin (t.length + 1) ↦
          if Fin.cases (motive := fun _ ↦ Bool) false m k = true then some (a :: t)[k]
          else none) = s
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      simp only [Function.comp_def, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ↓reduceIte]
      rw [← hm]
      congr 1
    | cons_cons _ hs' =>
      rename_i s'
      obtain ⟨m, hm⟩ := ih hs'
      refine ⟨Fin.cases true m, ?_⟩
      change ((List.finRange (t.length + 1)).filterMap fun k : Fin (t.length + 1) ↦
          if Fin.cases (motive := fun _ ↦ Bool) true m k = true then some (a :: t)[k]
          else none) = a :: s'
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      simp only [Function.comp_def, Fin.cases_zero, Fin.cases_succ, ↓reduceIte, List.cons.injEq]
      refine ⟨rfl, ?_⟩
      rw [← hm]
      congr 1

/-- Helper relating `List.Sublist` to boolean masks on `Fin l.length`. -/
private theorem exists_sublist_iff_exists_fin_bool {α : Type*} (l : List α)
    (P : List α → Prop) :
    (∃ s, s <+ l ∧ P s) ↔
      ∃ m : Fin l.length → Bool, P ((List.finRange l.length).filterMap fun k ↦
        if m k then some l[k] else none) := by
  constructor
  · rintro ⟨s, hs, hP⟩
    obtain ⟨m, hm⟩ := exists_fin_bool_of_sublist hs
    exact ⟨m, by rwa [hm]⟩
  · rintro ⟨m, hm⟩
    refine ⟨(List.finRange l.length).filterMap fun k ↦ if m k then some l[k] else none, ?_, hm⟩
    have hsub : ∀ ks : List (Fin l.length),
        (ks.filterMap fun k ↦ if m k then some l[k] else none) <+
          ks.map fun k : Fin l.length ↦ l[k] := by
      intro ks
      induction ks with
      | nil => simp
      | cons k ks ih =>
        cases hmk : m k
        · simp only [List.filterMap_cons, hmk, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons _ ih
        · simp only [List.filterMap_cons, hmk, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons_cons _ ih
    have h1 := hsub (List.finRange l.length)
    have h2 : (List.finRange l.length).map (fun k : Fin l.length ↦ l[k]) = l := by simp
    rwa [h2] at h1

/-- Sum over `filterMap` with a boolean mask equals the `Finset.sum` over `Fin l.length`. -/
private theorem sum_map_filterMap_eq_fin_sum {α : Type*} (l : List α) (g : α → ℕ)
    (m : Fin l.length → Bool) :
    (((List.finRange l.length).filterMap fun k ↦ if m k then some l[k] else none).map g).sum =
      ∑ k : Fin l.length, if m k then g l[k] else 0 := by
  have h1 : ∀ (ks : List (Fin l.length)),
      ((ks.filterMap fun k ↦ if m k then some l[k] else none).map g).sum =
        (ks.map fun k ↦ if m k then g l[k] else 0).sum := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      cases hmk : m k
      · simp only [List.filterMap_cons, hmk, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, zero_add]
        exact ih
      · simp only [List.filterMap_cons, hmk, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih]
  rw [h1, ← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]

/-- Sum of `l.map g` equals `∑ k : Fin l.length, g l[k]`. -/
private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map g).sum = ∑ k : Fin l.length, g l[k] := by
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  congr 1
  conv_lhs => rw [← List.map_getElem_finRange (l := l)]
  rw [List.map_map]
  rfl

/-- Correctness of the reduction `knapsackToSP3`: `knapsackToSP3 x ∈ SP3Decision ↔ x ∈ Knapsack`. -/
theorem knapsackToSP3_mem_iff (x : KnapsackInstance) :
    knapsackToSP3 x ∈ SP3Decision ↔ x ∈ Knapsack := by
  rw [mem_Knapsack_iff_sublist]
  dsimp only [knapsackToSP3]
  set totalVal := (x.items.map Knapsack.Item.value).sum
  set baseOff := (x.items.map fun _ ↦ 2).sum
  by_cases hgoal : x.goal ≤ totalVal
  · simp only [hgoal, decide_true, ↓reduceIte]
    rw [exists_sublist_iff_exists_fin_bool x.items
      (fun s ↦ (s.map Knapsack.Item.weight).sum ≤ x.capacity ∧
        x.goal ≤ (s.map Knapsack.Item.value).sum)]
    have hlen : (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length =
        x.items.length := List.length_map _
    have hV : totalVal = ∑ k : Fin x.items.length, (x.items[k]).value :=
      list_map_sum_eq_fin_sum x.items Knapsack.Item.value
    have hB : baseOff = ∑ _k : Fin x.items.length, 2 :=
      list_map_sum_eq_fin_sum x.items (fun _ ↦ 2)
    constructor
    · rintro ⟨α, hcap, hlat⟩
      let m : Fin x.items.length → Bool := fun k ↦ α (k.cast hlen.symm)
      refine ⟨m, ?_, ?_⟩
      · rw [sum_map_filterMap_eq_fin_sum]
        have hcap' : (∑ k : Fin x.items.length, if m k then (x.items[k]).weight else 0) =
            ∑ k : Fin (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length,
              if α k then ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).allocCap else 0 := by
          refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ ?_
          simp [m]
        rw [hcap']
        exact hcap
      · rw [sum_map_filterMap_eq_fin_sum]
        have hlat' : (∑ k : Fin x.items.length,
              if m k then 2 else (x.items[k]).value + 2) =
            ∑ k : Fin (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length,
              if α k then ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).traTime +
                ((x.items.map fun it ↦
                  SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).offTime
              else ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).localTime := by
          refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ ?_
          simp [m]
        have hsum_id :
            (∑ k : Fin x.items.length, if m k then 2 else (x.items[k]).value + 2) +
              (∑ k : Fin x.items.length, if m k then (x.items[k]).value else 0) =
            totalVal + baseOff := by
          rw [← Finset.sum_add_distrib, hV, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          cases m k
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte, add_comm]
        dsimp only at hlat
        rw [← hlat'] at hlat
        omega
    · rintro ⟨m, hcap, hval⟩
      rw [sum_map_filterMap_eq_fin_sum] at hcap hval
      let α : Fin (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length → Bool :=
        fun k ↦ m (k.cast hlen)
      refine ⟨α, ?_, ?_⟩
      · have hcap' :
            (∑ k : Fin (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length,
              if α k then ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).allocCap else 0) =
            ∑ k : Fin x.items.length, if m k then (x.items[k]).weight else 0 := by
          refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
          simp [α]
        dsimp only
        rw [hcap']
        exact hcap
      · have hlat' :
            (∑ k : Fin (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight).length,
              if α k then ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).traTime +
                ((x.items.map fun it ↦
                  SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).offTime
              else ((x.items.map fun it ↦
                SP3Task.mk (it.value + 2) 1 1 it.weight)[k]).localTime) =
            ∑ k : Fin x.items.length, if m k then 2 else (x.items[k]).value + 2 := by
          refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
          simp [α]
        have hsum_id :
            (∑ k : Fin x.items.length, if m k then 2 else (x.items[k]).value + 2) +
              (∑ k : Fin x.items.length, if m k then (x.items[k]).value else 0) =
            totalVal + baseOff := by
          rw [← Finset.sum_add_distrib, hV, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          cases m k
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte, add_comm]
        dsimp only
        rw [hlat']
        omega
  · simp only [hgoal, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hmem
      exact absurd hmem sp3UnsatInstance_not_mem
    · rintro ⟨s, hs, _, hval⟩
      have hle : (s.map Knapsack.Item.value).sum ≤ totalVal :=
        (hs.map Knapsack.Item.value).sum_le_sum fun _ _ ↦ Nat.zero_le _
      omega

/-- The reduction `knapsackToSP3` is computable in polynomial time. -/
theorem computableInPolyTime_knapsackToSP3 :
    ComputableInPolyTime knapsackToSP3 encKnapsack encSP3 := by
  have hitems : ComputableInPolyTime KnapsackInstance.items encKnapsack
      (encList Knapsack.encItem) :=
    encKnapsack_items_polyTime ComputableInPolyTime.id'
  have hcap : ComputableInPolyTime KnapsackInstance.capacity encKnapsack encNat :=
    encKnapsack_capacity_polyTime ComputableInPolyTime.id'
  have hgoal : ComputableInPolyTime KnapsackInstance.goal encKnapsack encNat :=
    encKnapsack_goal_polyTime ComputableInPolyTime.id'
  have hvalItem : ComputableInPolyTime Knapsack.Item.value Knapsack.encItem encNat :=
    Knapsack.encItem_value_polyTime ComputableInPolyTime.id'
  have hwtItem : ComputableInPolyTime Knapsack.Item.weight Knapsack.encItem encNat :=
    Knapsack.encItem_weight_polyTime ComputableInPolyTime.id'
  have htotalVal : ComputableInPolyTime (fun x : KnapsackInstance ↦
      (x.items.map Knapsack.Item.value).sum) encKnapsack encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hvalItem).comp hitems)
  have hbaseOff : ComputableInPolyTime (fun x : KnapsackInstance ↦
      (x.items.map fun _ ↦ (2 : ℕ)).sum) encKnapsack encNat := by
    have hconst2 : ComputableInPolyTime (fun _ : Knapsack.Item ↦ (2 : ℕ))
        Knapsack.encItem encNat := ComputableInPolyTime.const 2
    simpa only [Function.comp_def] using
      ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hconst2).comp hitems)
  have hcond : ComputableInPolyTime (fun x : KnapsackInstance ↦
      decide (x.goal ≤ (x.items.map Knapsack.Item.value).sum)) encKnapsack encBool :=
    ComputableInPolyTime.binary_le' hgoal htotalVal
  have htaskMk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ SP3Task.mk p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encSP3Task :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hitemToTask : ComputableInPolyTime
      (fun it : Knapsack.Item ↦ SP3Task.mk (it.value + 2) 1 1 it.weight)
      Knapsack.encItem encSP3Task := by
    have hv2 : ComputableInPolyTime (fun it : Knapsack.Item ↦ it.value + 2)
        Knapsack.encItem encNat :=
      ComputableInPolyTime.binary_add' hvalItem (ComputableInPolyTime.const 2)
    have hconst1 : ComputableInPolyTime (fun _ : Knapsack.Item ↦ (1 : ℕ))
        Knapsack.encItem encNat :=
      ComputableInPolyTime.const (1 : ℕ)
    have hp1 : ComputableInPolyTime (fun it : Knapsack.Item ↦ (it.value + 2, (1 : ℕ)))
        Knapsack.encItem (encPair encNat encNat) :=
      ComputableInPolyTime.pair hv2 hconst1
    have hp2 : ComputableInPolyTime (fun it : Knapsack.Item ↦ ((it.value + 2, (1 : ℕ)), (1 : ℕ)))
        Knapsack.encItem (encPair (encPair encNat encNat) encNat) :=
      ComputableInPolyTime.pair hp1 hconst1
    have hp3 : ComputableInPolyTime
        (fun it : Knapsack.Item ↦ (((it.value + 2, (1 : ℕ)), (1 : ℕ)), it.weight))
        Knapsack.encItem (encPair (encPair (encPair encNat encNat) encNat) encNat) :=
      ComputableInPolyTime.pair hp2 hwtItem
    simpa only [Function.comp_def] using htaskMk.comp hp3
  have htasks : ComputableInPolyTime (fun x : KnapsackInstance ↦
      x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight)
      encKnapsack (encList encSP3Task) := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.map hitemToTask).comp hitems
  have hthresh : ComputableInPolyTime (fun x : KnapsackInstance ↦
      (x.items.map Knapsack.Item.value).sum + (x.items.map fun _ ↦ (2 : ℕ)).sum - x.goal)
      encKnapsack encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' htotalVal hbaseOff) hgoal
  have hinstMk : ComputableInPolyTime
      (fun p : (List SP3Task × ℕ) × ℕ ↦ SP3DecisionInstance.mk p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encSP3Task) encNat) encNat) encSP3 :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hpair1 : ComputableInPolyTime (fun x : KnapsackInstance ↦
      (x.items.map (fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight), x.capacity))
      encKnapsack (encPair (encList encSP3Task) encNat) :=
    ComputableInPolyTime.pair htasks hcap
  have hpair2 : ComputableInPolyTime (fun x : KnapsackInstance ↦
      ((x.items.map (fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight), x.capacity),
        (x.items.map Knapsack.Item.value).sum + (x.items.map fun _ ↦ (2 : ℕ)).sum - x.goal))
      encKnapsack (encPair (encPair (encList encSP3Task) encNat) encNat) :=
    ComputableInPolyTime.pair hpair1 hthresh
  have hthen : ComputableInPolyTime (fun x : KnapsackInstance ↦
      SP3DecisionInstance.mk
        (x.items.map fun it ↦ SP3Task.mk (it.value + 2) 1 1 it.weight)
        x.capacity
        ((x.items.map Knapsack.Item.value).sum + (x.items.map fun _ ↦ (2 : ℕ)).sum - x.goal))
      encKnapsack encSP3 := by
    simpa only [Function.comp_def] using hinstMk.comp hpair2
  exact ComputableInPolyTime.ite' hcond hthen (ComputableInPolyTime.const sp3UnsatInstance)

/-- `Knapsack` polynomial-time reduces to `SP3Decision`. -/
theorem polyTimeReducible_knapsack_sp3Decision :
    PolyTimeReducible encKnapsack encSP3 Knapsack SP3Decision :=
  ⟨knapsackToSP3, computableInPolyTime_knapsackToSP3, fun x ↦ (knapsackToSP3_mem_iff x).symm⟩

/-- Formal `NP`-hardness of Sub-problem 3 (`SP3Decision`, `main.tex:323`). -/
theorem sp3Decision_npHard : NPHard encSP3 SP3Decision :=
  Knapsack_npHard.trans polyTimeReducible_knapsack_sp3Decision

/-! ### Greedy Heuristic for `(SP3)` (`main.tex:323`) -/

/-- Greedy capacity scan over an ordered list of tasks: selects tasks with strictly negative
latency gain `\Delta T_k < 0` that fit within the remaining PQES computing capacity. -/
@[expose]
noncomputable def greedyScan (f gain : Fin K → ℝ) : List (Fin K) → ℝ → List (Fin K)
  | [], _ => []
  | k :: ks, rem =>
    by
      classical
      exact if gain k < 0 ∧ f k ≤ rem then k :: greedyScan f gain ks (rem - f k)
        else greedyScan f gain ks rem

/-- Task indices sorted in ascending order of latency gain `\Delta T_k` (`main.tex:323`). -/
@[expose]
noncomputable def sp3SortOrder (gain : Fin K → ℝ) : List (Fin K) :=
  by classical exact (List.finRange K).mergeSort fun i j ↦ decide (gain i ≤ gain j)

/-- Greedy offloading decision vector produced by sorting tasks in ascending order of `\Delta T_k`
and selecting negative-gain tasks until the PQES capacity `f^{\mathrm{Tot}}` is exhausted
(`main.tex:323`). -/
@[expose]
noncomputable def sp3Greedy (f gain : Fin K → ℝ) (fTot : ℝ) (k : Fin K) : ℝ :=
  if k ∈ greedyScan f gain (sp3SortOrder gain) fTot then 1 else 0

/-- Every element selected by `greedyScan` lies in the input list and has strictly negative gain. -/
private theorem greedyScan_sublist_and_neg (f gain : Fin K → ℝ) (ord : List (Fin K)) (rem : ℝ) :
    greedyScan f gain ord rem <+ ord ∧
    (∀ k ∈ greedyScan f gain ord rem, gain k < 0) := by
  induction ord generalizing rem with
  | nil => simp [greedyScan]
  | cons k ks ih =>
    classical
    dsimp only [greedyScan]
    split_ifs with h
    · obtain ⟨hsub, hneg⟩ := ih (rem - f k)
      refine ⟨List.Sublist.cons_cons k hsub, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact h.1
      · exact hneg j hj'
    · obtain ⟨hsub, hneg⟩ := ih rem
      exact ⟨List.Sublist.cons k hsub, hneg⟩

/-- The total computing capacity consumed by `greedyScan` never exceeds the remaining budget
`rem`. -/
private theorem greedyScan_sum_le (f gain : Fin K → ℝ)
    (ord : List (Fin K)) (rem : ℝ) (hrem : 0 ≤ rem) :
    ((greedyScan f gain ord rem).map f).sum ≤ rem := by
  induction ord generalizing rem with
  | nil => simpa [greedyScan] using hrem
  | cons k ks ih =>
    classical
    dsimp only [greedyScan]
    split_ifs with h
    · have hrem' : 0 ≤ rem - f k := sub_nonneg.mpr h.2
      have hih := ih (rem - f k) hrem'
      simp only [List.map_cons, List.sum_cons]
      linarith
    · exact ih rem hrem

/-- `sp3Greedy` outputs a binary offloading vector (`\alpha_k \in \{0, 1\}`). -/
theorem sp3Greedy_isBinary (f gain : Fin K → ℝ) (fTot : ℝ) :
    IsBinary (sp3Greedy f gain fTot) := by
  intro k
  dsimp only [sp3Greedy]
  split_ifs <;> simp

/-- `sp3Greedy` always produces a feasible solution to `(SP3)` whenever `f^{\mathrm{Tot}} ≥ 0`. -/
theorem sp3Greedy_feasible {f gain : Fin K → ℝ} {fTot : ℝ} (hfTot : 0 ≤ fTot) :
    IsSP3Feasible f fTot (sp3Greedy f gain fTot) := by
  refine ⟨?_, sp3Greedy_isBinary f gain fTot⟩
  have hperm : sp3SortOrder gain ~ List.finRange K := by
    classical
    exact List.mergeSort_perm (List.finRange K) _
  have hnodup_ord : (sp3SortOrder gain).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange K)
  have hsub := (greedyScan_sublist_and_neg f gain (sp3SortOrder gain) fTot).1
  have hnodup_sel : (greedyScan f gain (sp3SortOrder gain) fTot).Nodup := hsub.nodup hnodup_ord
  have hsum_eq : ∑ k, sp3Greedy f gain fTot k * f k =
      ((greedyScan f gain (sp3SortOrder gain) fTot).map f).sum := by
    rw [sum_binary_mul (sp3Greedy_isBinary f gain fTot)]
    have hset : offloadingSet (sp3Greedy f gain fTot) =
        (greedyScan f gain (sp3SortOrder gain) fTot).toFinset := by
      ext k
      rw [mem_offloadingSet, List.mem_toFinset]
      dsimp only [sp3Greedy]
      split_ifs with h <;> simp [h]
    rw [hset, List.sum_toFinset f hnodup_sel]
  rw [hsum_eq]
  exact greedyScan_sum_le f gain (sp3SortOrder gain) fTot hfTot

/-- `sp3Greedy` never increases total latency relative to full local computing (`\alpha = 0`). -/
theorem sp3Greedy_obj_le_local (tLoc tTra tOff f : Fin K → ℝ) (fTot : ℝ) :
    sp3Obj tLoc tTra tOff (sp3Greedy f (offloadingGain tLoc tTra tOff) fTot) ≤
      ∑ k, tLoc k := by
  rw [sp3Obj_eq_local_add_gain, Finset.sum_add_distrib]
  have hle : ∑ k, sp3Greedy f (offloadingGain tLoc tTra tOff) fTot k *
      offloadingGain tLoc tTra tOff k ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    dsimp only [sp3Greedy]
    split_ifs with hk
    · have hneg := (greedyScan_sublist_and_neg f (offloadingGain tLoc tTra tOff)
        (sp3SortOrder (offloadingGain tLoc tTra tOff)) fTot).2 k hk
      linarith
    · simp
  linarith

/-- Helper characterizing `greedyScan` when all tasks have equal positive capacity `c > 0` and
the input list is sorted ascending in `gain`: every unselected negative-gain task in `ord` implies
the selected list already has length `⌊rem / c⌋`, and every selected task precedes every
unselected task in `gain`. -/
private theorem greedyScan_uniform_props {c : ℝ} (hc : 0 < c) (gain : Fin K → ℝ)
    (ord : List (Fin K)) (hsorted : ord.Pairwise fun i j ↦ gain i ≤ gain j)
    (rem : ℝ) (hrem : 0 ≤ rem) :
    (∀ x ∈ greedyScan (fun _ ↦ c) gain ord rem,
      ∀ y ∈ ord, y ∉ greedyScan (fun _ ↦ c) gain ord rem → gain x ≤ gain y) ∧
    ((∃ y ∈ ord, y ∉ greedyScan (fun _ ↦ c) gain ord rem ∧ gain y < 0) →
      (greedyScan (fun _ ↦ c) gain ord rem).length = Nat.floor (rem / c)) := by
  induction ord generalizing rem with
  | nil => simp [greedyScan]
  | cons k ks ih =>
    classical
    obtain ⟨hk_le, hks_sorted⟩ := List.pairwise_cons.mp hsorted
    dsimp only [greedyScan]
    split_ifs with h
    · have hrem' : 0 ≤ rem - c := sub_nonneg.mpr h.2
      obtain ⟨hord_ih, hlen_ih⟩ := ih hks_sorted (rem - c) hrem'
      constructor
      · intro x hx y hy hynot
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd (List.mem_cons_self) hynot
        · have hynot' : y ∉ greedyScan (fun _ ↦ c) gain ks (rem - c) :=
            fun hmem ↦ hynot (List.mem_cons_of_mem k hmem)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hk_le y hy'
          · exact hord_ih x hx' y hy' hynot'
      · rintro ⟨y, hy, hynot, hyneg⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd List.mem_cons_self hynot
        · have hynot' : y ∉ greedyScan (fun _ ↦ c) gain ks (rem - c) :=
            fun hmem ↦ hynot (List.mem_cons_of_mem k hmem)
          have hlen := hlen_ih ⟨y, hy', hynot', hyneg⟩
          have hdiv : rem / c = (rem - c) / c + 1 := by
            have hc_ne : c ≠ 0 := ne_of_gt hc
            field_simp
            ring
          rw [List.length_cons, hlen, hdiv, Nat.floor_add_one (div_nonneg hrem' (le_of_lt hc))]
    · have hnodiv : ¬ gain k < 0 ∨ rem < c := by
        by_cases hg : gain k < 0
        · right
          by_contra hle
          push Not at hle
          exact h ⟨hg, hle⟩
        · left
          exact hg
      rcases hnodiv with hnonneg | hlt
      · -- Every element in `k :: ks` has `gain ≥ 0`, so nothing is ever selected.
        have hempty : greedyScan (fun _ ↦ c) gain ks rem = [] := by
          have hneg := (greedyScan_sublist_and_neg (fun _ ↦ c) gain ks rem).2
          have hsub := (greedyScan_sublist_and_neg (fun _ ↦ c) gain ks rem).1
          cases hgs : greedyScan (fun _ ↦ c) gain ks rem with
          | nil => rfl
          | cons a as =>
            have ha_mem : a ∈ greedyScan (fun _ ↦ c) gain ks rem := by simp [hgs]
            have ha_neg : gain a < 0 := hneg a ha_mem
            have ha_ks : a ∈ ks := hsub.subset ha_mem
            have hka : gain k ≤ gain a := hk_le a ha_ks
            linarith
        rw [hempty]
        refine ⟨by simp, ?_⟩
        rintro ⟨y, hy, _, hyneg⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hyneg hnonneg
        · linarith [hk_le y hy']
      · -- `rem < c`, so nothing in `ks` fits either, and `⌊rem / c⌋ = 0`.
        have hempty : greedyScan (fun _ ↦ c) gain ks rem = [] := by
          have hsum := greedyScan_sum_le (fun _ ↦ c) gain ks rem hrem
          cases hgs : greedyScan (fun _ ↦ c) gain ks rem with
          | nil => rfl
          | cons a as =>
            rw [hgs, List.map_cons, List.sum_cons] at hsum
            have hnonneg_tail : 0 ≤ (as.map fun _ ↦ c).sum := by
              clear hgs hsum
              induction as with
              | nil => simp
              | cons _ _ iha => simp only [List.map_cons, List.sum_cons]; linarith
            linarith
        rw [hempty]
        refine ⟨by simp, fun _ ↦ ?_⟩
        rw [List.length_nil]
        exact (Nat.floor_eq_zero.mpr ((div_lt_one hc).mpr hlt)).symm

/-- Global optimality of `sp3Greedy` under uniform computing capacity allocations (`f_k = c > 0`
for all `k \in \mathcal{K}`): sorting by `\Delta T_k` solves `(SP3)` exactly. -/
theorem sp3Greedy_optimal_of_uniform {c fTot : ℝ} (hc : 0 < c) (hfTot : 0 ≤ fTot)
    (tLoc tTra tOff : Fin K → ℝ) {α : Fin K → ℝ}
    (hfeas : IsSP3Feasible (fun _ ↦ c) fTot α) :
    sp3Obj tLoc tTra tOff (sp3Greedy (fun _ ↦ c) (offloadingGain tLoc tTra tOff) fTot) ≤
      sp3Obj tLoc tTra tOff α := by
  let gain := offloadingGain tLoc tTra tOff
  let ord := sp3SortOrder gain
  let sel := greedyScan (fun _ ↦ c) gain ord fTot
  have hperm : ord ~ List.finRange K := by
    classical
    exact List.mergeSort_perm (List.finRange K) _
  have hnodup_ord : ord.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange K)
  have hsub_sel : sel <+ ord := (greedyScan_sublist_and_neg (fun _ ↦ c) gain ord fTot).1
  have hnodup_sel : sel.Nodup := hsub_sel.nodup hnodup_ord
  have hsorted : ord.Pairwise fun i j ↦ gain i ≤ gain j := by
    classical
    have hpw := List.pairwise_mergeSort (l := List.finRange K)
      (le := fun i j ↦ decide (gain i ≤ gain j))
      (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total (gain a) (gain b) with h | h <;> simp [h])
    exact hpw.imp fun h ↦ of_decide_eq_true h
  obtain ⟨hord_sel, hlen_sel⟩ := greedyScan_uniform_props hc gain ord hsorted fTot hfTot
  rw [sp3Obj_eq_local_add_gain, sp3Obj_eq_local_add_gain,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  suffices hgain : ∑ k, sp3Greedy (fun _ ↦ c) gain fTot k * gain k ≤ ∑ k, α k * gain k by
    linarith
  rw [sum_binary_mul (sp3Greedy_isBinary (fun _ ↦ c) gain fTot), sum_binary_mul hfeas.binary]
  let G := offloadingSet (sp3Greedy (fun _ ↦ c) gain fTot)
  let S := offloadingSet α
  have hG_mem : ∀ k, k ∈ G ↔ k ∈ sel := by
    intro k
    rw [mem_offloadingSet]
    dsimp only [sp3Greedy, sel, ord]
    split_ifs with h <;> simp [h]
  have hG_neg : ∀ k ∈ G, gain k < 0 := fun k hk ↦
    (greedyScan_sublist_and_neg (fun _ ↦ c) gain ord fTot).2 k ((hG_mem k).mp hk)
  have hG_le_nonG : ∀ x ∈ G, ∀ y, y ∉ G → gain x ≤ gain y := by
    intro x hx y hy
    have hy_ord : y ∈ ord := hperm.mem_iff.mpr (List.mem_finRange y)
    exact hord_sel x ((hG_mem x).mp hx) y hy_ord (fun h ↦ hy ((hG_mem y).mpr h))
  -- Split both sums into `G ∩ S` and the symmetric differences `G \ S`, `S \ G`.
  have hsplitG : ∑ k ∈ G, gain k = ∑ k ∈ G ∩ S, gain k + ∑ k ∈ G \ S, gain k := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter G S), Finset.sdiff_union_inter]
  have hsplitS : ∑ k ∈ S, gain k = ∑ k ∈ G ∩ S, gain k + ∑ k ∈ S \ G, gain k := by
    rw [Finset.inter_comm, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S G),
      Finset.sdiff_union_inter]
  rw [hsplitG, hsplitS]
  suffices hdiff : ∑ k ∈ G \ S, gain k ≤ ∑ k ∈ S \ G, gain k by linarith
  by_cases hneg_out : ∃ y ∈ S \ G, gain y < 0
  · -- Some negative-gain task was unselected, so `G` reached full capacity `⌊fTot / c⌋`.
    rcases hneg_out with ⟨y₀, hy₀, hy₀_neg⟩
    have hy₀_notG : y₀ ∉ G := (Finset.mem_sdiff.mp hy₀).2
    have hG_card : G.card = Nat.floor (fTot / c) := by
      have hG_eq : G = sel.toFinset := by
        ext k
        rw [hG_mem, List.mem_toFinset]
      rw [hG_eq, List.toFinset_card_of_nodup hnodup_sel]
      exact hlen_sel ⟨y₀, hperm.mem_iff.mpr (List.mem_finRange y₀),
        fun h ↦ hy₀_notG ((hG_mem y₀).mpr h), hy₀_neg⟩
    have hS_card : S.card ≤ Nat.floor (fTot / c) := by
      have hcap := hfeas.comp_cap
      rw [sum_binary_mul hfeas.binary] at hcap
      simp only [Finset.sum_const, nsmul_eq_mul] at hcap
      exact Nat.le_floor ((le_div_iff₀ hc).mpr hcap)
    have hcard_le : (S \ G).card ≤ (G \ S).card := by
      have h1 : G.card = (G ∩ S).card + (G \ S).card := by
        rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter G S),
          Finset.sdiff_union_inter]
      have h2 : S.card = (G ∩ S).card + (S \ G).card := by
        rw [Finset.inter_comm, add_comm,
          ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S G),
          Finset.sdiff_union_inter]
      omega
    by_cases hGS_empty : G \ S = ∅
    · have hSG_empty : S \ G = ∅ :=
        Finset.card_eq_zero.mp (by rw [hGS_empty, Finset.card_empty] at hcard_le; omega)
      rw [hGS_empty, hSG_empty]
    · have hGS_ne : (G \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hGS_empty
      let M := (G \ S).sup' hGS_ne gain
      have hM_neg : M < 0 := by
        obtain ⟨x, hx, hMx⟩ := Finset.exists_mem_eq_sup' hGS_ne gain
        dsimp only [M]
        rw [hMx]
        exact hG_neg x (Finset.mem_sdiff.mp hx).1
      have hleft : ∑ x ∈ G \ S, gain x ≤ ((G \ S).card : ℝ) * M := by
        calc
          ∑ x ∈ G \ S, gain x ≤ ∑ _x ∈ G \ S, M :=
            Finset.sum_le_sum fun x hx ↦ Finset.le_sup' gain hx
          _ = ((G \ S).card : ℝ) * M := by simp
      have hmid : ((G \ S).card : ℝ) * M ≤ ((S \ G).card : ℝ) * M := by
        have hcast : ((S \ G).card : ℝ) ≤ ((G \ S).card : ℝ) := Nat.cast_le.mpr hcard_le
        nlinarith
      have hright : ((S \ G).card : ℝ) * M ≤ ∑ y ∈ S \ G, gain y := by
        calc
          ((S \ G).card : ℝ) * M = ∑ _y ∈ S \ G, M := by simp
          _ ≤ ∑ y ∈ S \ G, gain y := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            obtain ⟨x, hx, hMx⟩ := Finset.exists_mem_eq_sup' hGS_ne gain
            dsimp only [M]
            rw [hMx]
            exact hG_le_nonG x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).2
      exact le_trans hleft (le_trans hmid hright)
  · -- Every element of `S \ G` has `gain ≥ 0`, while every element of `G \ S` has `gain < 0`.
    push Not at hneg_out
    have hleft : ∑ x ∈ G \ S, gain x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ le_of_lt (hG_neg x (Finset.mem_sdiff.mp hx).1)
    have hright : 0 ≤ ∑ y ∈ S \ G, gain y :=
      Finset.sum_nonneg fun y hy ↦ hneg_out y hy
    linarith

/-! ### Formalization Note 2: Suboptimality of the Greedy Heuristic (`main.tex:323, 350`) -/

/-- Counterexample 2 (`main.tex:323, 350`): with `K = 3` heterogeneous tasks (`f = (2, 1, 1)`,
`f^{\mathrm{Tot}} = 2`, `\Delta T = (-3, -2, -2)`), sorting by ascending `\Delta T_k` selects
task `0` alone (total latency `10`), whereas offloading tasks `1` and `2` is feasible and achieves
total latency `9 < 10`. Consequently, the greedy heuristic is strictly suboptimal for `(SP3)` and,
if applied unconditionally from `\alpha^* = (0, 1, 1)` in Algorithm 1 Step 3, strictly increases
the objective. -/
theorem sp3Greedy_suboptimal :
    let tLoc : Fin 3 → ℝ := ![5, 4, 4]
    let tTra : Fin 3 → ℝ := ![1, 1, 1]
    let tOff : Fin 3 → ℝ := ![1, 1, 1]
    let f : Fin 3 → ℝ := ![2, 1, 1]
    let αOpt : Fin 3 → ℝ := ![0, 1, 1]
    let fTot : ℝ := 2
    IsSP3Feasible f fTot αOpt ∧
    IsSP3Feasible f fTot (sp3Greedy f (offloadingGain tLoc tTra tOff) fTot) ∧
    sp3Obj tLoc tTra tOff αOpt <
      sp3Obj tLoc tTra tOff (sp3Greedy f (offloadingGain tLoc tTra tOff) fTot) := by
  intro tLoc tTra tOff f αOpt fTot
  have hfeas_opt : IsSP3Feasible f fTot αOpt := by
    refine ⟨?_, fun k ↦ by fin_cases k <;> simp [αOpt]⟩
    rw [Fin.sum_univ_three]
    norm_num [αOpt, f, fTot]
  have hfeas_gr : IsSP3Feasible f fTot (sp3Greedy f (offloadingGain tLoc tTra tOff) fTot) :=
    sp3Greedy_feasible (by norm_num [fTot])
  have hgain_val : offloadingGain tLoc tTra tOff = ![-3, -2, -2] := by
    ext k
    fin_cases k <;> norm_num [offloadingGain, tLoc, tTra, tOff]
  have hscan : greedyScan f (offloadingGain tLoc tTra tOff)
      (sp3SortOrder (offloadingGain tLoc tTra tOff)) fTot = [0] := by
    classical
    let gain := offloadingGain tLoc tTra tOff
    let ord := sp3SortOrder gain
    have hperm : ord ~ List.finRange 3 := List.mergeSort_perm (List.finRange 3) _
    have hsorted : ord.Pairwise fun i j ↦ gain i ≤ gain j := by
      have hpw := List.pairwise_mergeSort (l := List.finRange 3)
        (le := fun i j ↦ decide (gain i ≤ gain j))
        (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b ↦ by
          rcases le_total (gain a) (gain b) with h | h <;> simp [h])
      exact hpw.imp fun h ↦ of_decide_eq_true h
    have hlen : ord.length = 3 := by
      rw [hperm.length_eq, List.length_finRange]
    rcases List.length_eq_three.mp hlen with ⟨a, b, c, hord_eq⟩
    have hmem0 : (0 : Fin 3) ∈ ord := hperm.mem_iff.mpr (List.mem_finRange 0)
    have ha0 : a = 0 := by
      rw [hord_eq] at hsorted hmem0
      have hpw_a := (List.pairwise_cons.mp hsorted).1
      rcases List.mem_cons.mp hmem0 with rfl | hbc
      · rfl
      · have hle : gain a ≤ gain 0 := hpw_a 0 hbc
        dsimp only [gain] at hle
        rw [hgain_val] at hle
        fin_cases a
        · rfl
        · norm_num at hle
        · norm_num at hle
    subst ha0
    have hb_pos : 0 < f b := by fin_cases b <;> norm_num [f]
    have hc_pos : 0 < f c := by fin_cases c <;> norm_num [f]
    have h0_cond : gain 0 < 0 ∧ f 0 ≤ fTot := by
      dsimp only [gain]
      rw [hgain_val]
      norm_num [f, fTot]
    have hrem0 : fTot - f 0 = 0 := by norm_num [f, fTot]
    have hstep : ∀ (x : Fin 3) (xs : List (Fin 3)) (rem : ℝ),
        gain x < 0 ∧ f x ≤ rem →
        greedyScan f gain (x :: xs) rem = x :: greedyScan f gain xs (rem - f x) := by
      intro x xs rem hx
      dsimp only [greedyScan]
      simp only [hx, and_self, ↓reduceIte]
    have htail : ∀ l : List (Fin 3), (∀ x ∈ l, 0 < f x) → greedyScan f gain l 0 = [] := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        dsimp only [greedyScan]
        have hx : ¬ (gain x < 0 ∧ f x ≤ 0) := fun h ↦ by linarith [hl x List.mem_cons_self]
        simp only [hx, ↓reduceIte]
        exact ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    change greedyScan f gain ord fTot = [0]
    rw [hord_eq, hstep 0 [b, c] fTot h0_cond, hrem0]
    congr 1
    exact htail [b, c] fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb_pos
      · rcases List.mem_cons.mp hx' with rfl | hnil
        · exact hc_pos
        · cases hnil
  have hgr_eq : sp3Greedy f (offloadingGain tLoc tTra tOff) fTot = ![1, 0, 0] := by
    ext k
    dsimp only [sp3Greedy]
    rw [hscan]
    fin_cases k <;> simp
  refine ⟨hfeas_opt, hfeas_gr, ?_⟩
  rw [hgr_eq]
  dsimp only [sp3Obj]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [tLoc, tTra, tOff, αOpt]

end Papers.arxiv_2504_09437
