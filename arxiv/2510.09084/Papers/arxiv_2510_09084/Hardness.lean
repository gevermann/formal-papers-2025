module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising",
   arXiv:2510.09084v1, https://arxiv.org/abs/2510.09084v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Papers.arxiv_2510_09084.InfluenceModel

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness and Inapproximability of Regret Minimization (`arXiv:2510.09084`, Theorem `Th:RMP`)

This module formalizes Theorem `Th:RMP` (`main.tex:388-390`):
the Regret Minimization Problem (Definition `Def:Problem_Definition`) is NP-hard and hard to
approximate within any constant (indeed any non-negative) factor unless `P = NP`.

We construct a polynomial-time reduction from `Cslib.Complexity.SubsetSum` (proved NP-complete in
`CslibFrontier.Computability.Complexity.Problems.SubsetSum`) into genuine rational-parameter
instances of the paper's `CombinedInfluenceModel` + `RegretParams` + `totalRegret` problem, using
the panel-size probability model `Pr(u_j, b_j) = w_j / (S + 1)` (`main.tex:202`) with `γ = 1`,
`δ = 0`, `ρ = 0`, and two advertisers of demands `target / (S + 1)` and `(S - target) / (S + 1)`.
Optimal total regret is `0` on `YES`-instances and strictly positive on `NO`-instances, yielding
both `NPHard` for the decision problem and `P = NP` from any polynomial-time `ρ`-approximation
algorithm on `Cslib.Complexity.MinOptProblem`.

## Main definitions

* `RMInstance`, `RMAllocation`, `encRMInstance`, `encRMAllocation`:
  computational encoding of rational-parameter Regret Minimization instances and allocations.
* `RMInstance.toCombined`, `RMInstance.toRegretParams`, `RMInstance.toAdvertisers`,
  `RMInstance.toAllocation`, `RMInstance.evalCost`:
  direct semantic interpretation into `CombinedInfluenceModel` and `totalRegret`.
* `RegretMinDecision`, `minRegretMinimization`:
  decision language and `Cslib.Complexity.MinOptProblem` instance.
* `subsetSumToRM`: polynomial-time reduction from `SubsetSumInstance` to `RMInstance`.

## Main results

* `polyTimeReducible_SubsetSum_RegretMinDecision`:
  polynomial-time Karp reduction from `SubsetSum` to `RegretMinDecision`.
* `theorem_regretMinimization_npHard` (Theorem `Th:RMP`, Part 1):
  `Cslib.Complexity.NPHard encRMDecision RegretMinDecision`.
* `theorem_regretMinimization_inapprox`, `theorem_regretMinimization_const_inapprox`
  (Theorem `Th:RMP`, Part 2):
  for any ratio function `ρ` (in particular any constant factor `c`), any polynomial-time
  `ρ`-approximation algorithm for `minRegretMinimization` implies `P = NP`.
* `rmInstance_nonvacuous`: unconditional non-degenerate valid instance witness.
-/

public section

namespace Papers.arxiv_2510_09084

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ## Computational Instances, Encodings, and Canonical Semantics -/

/-- A rational-parameter computational instance of the Regret Minimization Problem
(Definition `Def:Problem_Definition`, `main.tex:370-385`), with common positive denominator
`scale + 1`. -/
@[ext]
structure RMInstance where
  /-- Number of users/trajectories `|U|`. -/
  numUsers : ℕ
  /-- Number of billboard slots `|BS|`. -/
  numSlots : ℕ
  /-- Number of social-network vertices `|V|`. -/
  numSeeds : ℕ
  /-- Denominator offset; common denominator is `scale + 1 ≥ 1`. -/
  scale : ℕ
  /-- Sparse billboard entries `(u, (b, num))` representing `Pr(u, b) = num / (scale + 1)`. -/
  billboardEntries : List (ℕ × (ℕ × ℕ))
  /-- Undirected social-network edges `(u, (v, w))` with weight `w / (scale + 1)`. -/
  socialEdges : List (ℕ × (ℕ × ℕ))
  /-- Sparse interaction activation entries `(u, (v, num))` for `Pr'(u, v) = num / (scale + 1)`. -/
  interEntries : List (ℕ × (ℕ × ℕ))
  /-- Numerator of interaction strength `ρ = rhoNum / (scale + 1)`. -/
  rhoNum : ℕ
  /-- Numerator of unsatisfied penalty `γ = gammaNum / (scale + 1)`. -/
  gammaNum : ℕ
  /-- Numerator of cardinality penalty `δ = deltaNum / (scale + 1)`. -/
  deltaNum : ℕ
  /-- Advertiser proposals `(demandNum, payNum)` with `σ_i = demandNum / (scale + 1)` and
  `K_i = payNum / (scale + 1)`. -/
  advertisers : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Computational representation of a multi-advertiser allocation: for each advertiser `i`,
a list of billboard slot indices and a list of social-network seed indices. -/
abbrev RMAllocation : Type := List (List ℕ × List ℕ)

/-- Flattened tuple type used for binary/unary multi-tape Turing encoding of `RMInstance`. -/
abbrev RMInstanceTuple : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) ×
    ((List (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))) × List (ℕ × (ℕ × ℕ)))) ×
    (((ℕ × ℕ) × ℕ) × List (ℕ × ℕ))

/-- Convert `RMInstance` to its tuple representation. -/
@[expose] def RMInstance.toTuple (x : RMInstance) : RMInstanceTuple :=
  ((((x.numUsers, x.numSlots), (x.numSeeds, x.scale)),
    ((x.billboardEntries, x.socialEdges), x.interEntries)),
   (((x.rhoNum, x.gammaNum), x.deltaNum), x.advertisers))

/-- `RMInstance.toTuple` is injective. -/
theorem RMInstance.toTuple_injective : Function.Injective RMInstance.toTuple := by
  intro a b h
  cases a; cases b
  simp only [RMInstance.toTuple, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
  rfl

/-- Multi-tape encoding of sparse `(idx₁, (idx₂, num))` triples: unary indices, binary numerator. -/
abbrev encSparseEntry : (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary encNat)

/-- Multi-tape encoding of `RMInstanceTuple`. -/
abbrev encRMInstanceTuple : RMInstanceTuple ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary encUnary) (encPair encUnary encNat))
      (encPair (encPair (encList encSparseEntry) (encList encSparseEntry))
        (encList encSparseEntry)))
    (encPair
      (encPair (encPair encNat encNat) encNat)
      (encList (encPair encNat encNat)))

/-- Multi-tape encoding of `RMInstance`. -/
abbrev encRMInstance : RMInstance ↪ List Bool :=
  (Function.Embedding.mk RMInstance.toTuple RMInstance.toTuple_injective).trans encRMInstanceTuple

/-- Multi-tape encoding of `RMAllocation`. -/
abbrev encRMAllocation : RMAllocation ↪ List Bool :=
  encList (encPair (encList encUnary) (encList encUnary))

/-- Multi-tape encoding of thresholded decision instances `(inst, thresholdNum)`. -/
abbrev encRMDecision : (RMInstance × ℕ) ↪ List Bool :=
  encPair encRMInstance encNat

/-- Well-formedness predicate for `RMInstance`: all probability numerators lie in `[0, scale + 1]`
and every advertiser has strictly positive influence demand. -/
@[expose] def RMInstance.IsValid (inst : RMInstance) : Prop :=
  inst.rhoNum ≤ inst.scale + 1 ∧
  inst.gammaNum ≤ inst.scale + 1 ∧
  inst.deltaNum ≤ inst.scale + 1 ∧
  (∀ e ∈ inst.billboardEntries, e.2.2 ≤ inst.scale + 1) ∧
  (∀ e ∈ inst.socialEdges, e.2.2 ≤ inst.scale + 1) ∧
  (∀ e ∈ inst.interEntries, e.2.2 ≤ inst.scale + 1) ∧
  (∀ a ∈ inst.advertisers, 0 < a.1)

/-- Lookup the first matching `(a, (b, w))` entry in a sparse table. -/
def lookupSparse (entries : List (ℕ × (ℕ × ℕ))) (a b : ℕ) : ℕ :=
  match entries.find? (fun e ↦ decide (e.1 = a ∧ e.2.1 = b)) with
  | some e => e.2.2
  | none => 0

private theorem lookupSparse_le (entries : List (ℕ × (ℕ × ℕ))) (D : ℕ)
    (h : ∀ e ∈ entries, e.2.2 ≤ D) (a b : ℕ) : lookupSparse entries a b ≤ D := by
  unfold lookupSparse
  cases hfind : entries.find? (fun e ↦ decide (e.1 = a ∧ e.2.1 = b)) with
  | none => exact Nat.zero_le D
  | some e => exact h e (List.mem_of_find?_eq_some hfind)

/-- Symmetric loopless edge-weight lookup for undirected social edges. -/
def lookupUndirectedEdge (edges : List (ℕ × (ℕ × ℕ))) (u v : ℕ) : ℕ :=
  if u = v then 0
  else
    match edges.find? (fun e ↦
      decide (((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) ∧ 0 < e.2.2)) with
    | some e => e.2.2
    | none => 0

private theorem lookupUndirectedEdge_symm (edges : List (ℕ × (ℕ × ℕ))) (u v : ℕ) :
    lookupUndirectedEdge edges u v = lookupUndirectedEdge edges v u := by
  unfold lookupUndirectedEdge
  by_cases huv : u = v
  · simp [huv]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    have hpred : (fun e : ℕ × (ℕ × ℕ) ↦
        decide (((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)) ∧ 0 < e.2.2)) =
      (fun e : ℕ × (ℕ × ℕ) ↦
        decide (((e.1 = v ∧ e.2.1 = u) ∨ (e.1 = u ∧ e.2.1 = v)) ∧ 0 < e.2.2)) := by
      funext e
      simp [or_comm]
    rw [hpred]

private theorem lookupUndirectedEdge_le (edges : List (ℕ × (ℕ × ℕ))) (D : ℕ)
    (h : ∀ e ∈ edges, e.2.2 ≤ D) (u v : ℕ) : lookupUndirectedEdge edges u v ≤ D := by
  unfold lookupUndirectedEdge
  split_ifs
  · exact Nat.zero_le D
  · cases hfind : edges.find? _ with
    | none => exact Nat.zero_le D
    | some e => exact h e (List.mem_of_find?_eq_some hfind)

/-- Common positive denominator `scale + 1` as a real number. -/
def RMInstance.denom (inst : RMInstance) : ℝ :=
  (inst.scale : ℝ) + 1

private theorem RMInstance.denom_pos (inst : RMInstance) : 0 < inst.denom := by
  unfold RMInstance.denom
  positivity

private theorem nat_le_denom {inst : RMInstance} {n : ℕ} (h : n ≤ inst.scale + 1) :
    (n : ℝ) ≤ inst.denom := by
  unfold RMInstance.denom
  exact_mod_cast h

/-- Canonical `BillboardModel` interpreted from a valid `RMInstance`. -/
noncomputable def RMInstance.toBillboard (inst : RMInstance) (h : inst.IsValid) :
    BillboardModel (Fin inst.numUsers) (Fin inst.numSlots) where
  prob u b := (lookupSparse inst.billboardEntries u.val b.val : ℝ) / inst.denom
  prob_nonneg u b := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le
  prob_le_one u b := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom
      (lookupSparse_le inst.billboardEntries (inst.scale + 1) h.2.2.2.1 u.val b.val)

/-- Canonical `UndirectedICModel` interpreted from a valid `RMInstance`. -/
noncomputable def RMInstance.toSocial (inst : RMInstance) (h : inst.IsValid) :
    UndirectedICModel (Fin inst.numSeeds) where
  graph := {
    Adj := fun u v ↦ 0 < lookupUndirectedEdge inst.socialEdges u.val v.val
    symm := ⟨fun u v huv ↦ by rwa [lookupUndirectedEdge_symm]⟩
    loopless := ⟨fun u hu ↦ by simp [lookupUndirectedEdge] at hu⟩
  }
  decAdj _ _ := inferInstance
  weight u v := (lookupUndirectedEdge inst.socialEdges u.val v.val : ℝ) / inst.denom
  weight_symm u v := by simp [lookupUndirectedEdge_symm]
  weight_pos_of_adj u v huv := div_pos (Nat.cast_pos.mpr huv) inst.denom_pos
  weight_le_one u v := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom
      (lookupUndirectedEdge_le inst.socialEdges (inst.scale + 1) h.2.2.2.2.1 u.val v.val)
  weight_eq_zero_of_not_adj u v hnot := by
    have h0 : lookupUndirectedEdge inst.socialEdges u.val v.val = 0 := by
      have : ¬ 0 < lookupUndirectedEdge inst.socialEdges u.val v.val := hnot
      omega
    simp [h0]

/-- Canonical `CombinedInfluenceModel` interpreted from a valid `RMInstance`. -/
noncomputable def RMInstance.toCombined (inst : RMInstance) (h : inst.IsValid) :
    CombinedInfluenceModel (Fin inst.numUsers) (Fin inst.numSlots) (Fin inst.numSeeds) where
  billboard := inst.toBillboard h
  social := inst.toSocial h
  rho := (inst.rhoNum : ℝ) / inst.denom
  rho_nonneg := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le
  rho_le_one := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom h.1
  actProb u v := (lookupSparse inst.interEntries u.val v.val : ℝ) / inst.denom
  actProb_nonneg u v := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le
  actProb_le_one u v := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom
      (lookupSparse_le inst.interEntries (inst.scale + 1) h.2.2.2.2.2.1 u.val v.val)

/-- Canonical `RegretParams` interpreted from a valid `RMInstance`. -/
noncomputable def RMInstance.toRegretParams (inst : RMInstance) (h : inst.IsValid) :
    RegretParams where
  gamma := (inst.gammaNum : ℝ) / inst.denom
  gamma_nonneg := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le
  gamma_le_one := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom h.2.1
  delta := (inst.deltaNum : ℝ) / inst.denom
  delta_nonneg := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le
  delta_le_one := by
    rw [div_le_one inst.denom_pos]
    exact nat_le_denom h.2.2.1

/-- Canonical advertisers interpreted from a valid `RMInstance`. -/
noncomputable def RMInstance.toAdvertisers (inst : RMInstance) (h : inst.IsValid) :
    Fin inst.advertisers.length → Advertiser := fun i ↦
  let entry := inst.advertisers[i]
  { demand := (entry.1 : ℝ) / inst.denom
    demand_pos := div_pos (Nat.cast_pos.mpr (h.2.2.2.2.2.2 entry (List.getElem_mem i.isLt)))
      inst.denom_pos
    payment := (entry.2 : ℝ) / inst.denom
    payment_nonneg := div_nonneg (Nat.cast_nonneg _) inst.denom_pos.le }

/-- Convert a list of natural indices into a `Finset (Fin n)` by retaining in-range entries. -/
def listToFinsetFin (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val ∈ l

/-- Convert an `RMAllocation` into an `Allocation` for `inst`. -/
def RMInstance.toAllocation (inst : RMInstance) (sol : RMAllocation) :
    Allocation (Fin inst.advertisers.length) (Fin inst.numSlots) (Fin inst.numSeeds) where
  slots i := listToFinsetFin inst.numSlots (sol.getD i.val ([], [])).1
  seeds i := listToFinsetFin inst.numSeeds (sol.getD i.val ([], [])).2

/-- Feasibility of a computational allocation `sol` for `inst` (Definition `Def:FA`). -/
@[expose] def RMInstance.IsFeasibleSol (inst : RMInstance) (sol : RMAllocation) : Prop :=
  (inst.toAllocation sol).IsFeasible

/-- Every `Allocation` arises from a computational `RMAllocation`. -/
theorem RMInstance.exists_sol_of_allocation (inst : RMInstance)
    (L : Allocation (Fin inst.advertisers.length) (Fin inst.numSlots) (Fin inst.numSeeds)) :
    ∃ sol : RMAllocation, inst.toAllocation sol = L := by
  classical
  let sol : RMAllocation :=
    List.ofFn fun i : Fin inst.advertisers.length ↦
      ((L.slots i).toList.map Fin.val, (L.seeds i).toList.map Fin.val)
  have hget : ∀ i : Fin inst.advertisers.length,
      sol.getD i.val ([], []) =
        ((L.slots i).toList.map Fin.val, (L.seeds i).toList.map Fin.val) := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [sol, i.isLt]),
      Option.getD_some]
    simp [sol]
  refine ⟨sol, ?_⟩
  ext i j
  · simp only [RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter, Finset.mem_univ,
      true_and, hget i, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨k, hk, hEq⟩ ↦ Fin.ext hEq ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
  · simp only [RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter, Finset.mem_univ,
      true_and, hget i, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨k, hk, hEq⟩ ↦ Fin.ext hEq ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- Objective value `totalRegret` of a computational allocation `sol` on `inst` (returning `0` on
invalid instances). -/
noncomputable def RMInstance.evalCost (inst : RMInstance) (sol : RMAllocation) : ℝ := by
  classical
  exact if h : inst.IsValid then
    totalRegret (inst.toCombined h).influence (inst.toRegretParams h)
      (inst.toAdvertisers h) (inst.toAllocation sol)
  else 0

theorem RMInstance.evalCost_of_valid (inst : RMInstance) (h : inst.IsValid) (sol : RMAllocation) :
    inst.evalCost sol =
      totalRegret (inst.toCombined h).influence (inst.toRegretParams h)
        (inst.toAdvertisers h) (inst.toAllocation sol) := by
  classical
  simp [RMInstance.evalCost, h]

/-- Non-negativity of `RMInstance.evalCost` on valid instances. -/
theorem RMInstance.evalCost_nonneg (inst : RMInstance) (h : inst.IsValid) (sol : RMAllocation) :
    0 ≤ inst.evalCost sol := by
  rw [inst.evalCost_of_valid h, totalRegret_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦
    advertiserRegret_nonneg (inst.toCombined h).influence
      (inst.toRegretParams h) (inst.toAdvertisers h i) _ _

/-- Existence of an optimal feasible allocation for every valid `RMInstance` (by finiteness of
`Allocation` over finite `Fin` ground sets). -/
theorem RMInstance.exists_opt_sol (inst : RMInstance) (h : inst.IsValid) :
    ∃ sol : RMAllocation, inst.IsFeasibleSol sol ∧
      ∀ sol', inst.IsFeasibleSol sol' → inst.evalCost sol ≤ inst.evalCost sol' := by
  classical
  let AllAlloc :=
    (Fin inst.advertisers.length → Finset (Fin inst.numSlots)) ×
      (Fin inst.advertisers.length → Finset (Fin inst.numSeeds))
  let toA : AllAlloc →
      Allocation (Fin inst.advertisers.length) (Fin inst.numSlots) (Fin inst.numSeeds) :=
    fun p ↦ ⟨p.1, p.2⟩
  let feasSet : Finset AllAlloc := Finset.univ.filter fun p ↦ (toA p).IsFeasible
  have hne : feasSet.Nonempty := by
    refine ⟨(fun _ ↦ ∅, fun _ ↦ ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun _ _ _ ↦ Finset.disjoint_empty_left _, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩
  let obj : AllAlloc → ℝ := fun p ↦
    totalRegret (inst.toCombined h).influence (inst.toRegretParams h)
      (inst.toAdvertisers h) (toA p)
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image feasSet obj hne
  have hp₀_feas : (toA p₀).IsFeasible := (Finset.mem_filter.mp hp₀_mem).2
  obtain ⟨sol₀, hsol₀⟩ := inst.exists_sol_of_allocation (toA p₀)
  refine ⟨sol₀, by simpa [RMInstance.IsFeasibleSol, hsol₀] using hp₀_feas, fun sol' hfeas' ↦ ?_⟩
  rw [inst.evalCost_of_valid h, inst.evalCost_of_valid h, hsol₀]
  let p' : AllAlloc := ((inst.toAllocation sol').slots, (inst.toAllocation sol').seeds)
  have hp'_mem : p' ∈ feasSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas'⟩
  exact hp₀_min p' hp'_mem

/-- Optimal total regret of an `RMInstance`. -/
noncomputable def RMInstance.optCost (inst : RMInstance) : ℝ := by
  classical
  exact if h : inst.IsValid then inst.evalCost (inst.exists_opt_sol h).choose else 0

/-- The Regret Minimization Problem as a `Cslib.Complexity.MinOptProblem`
(Definition `Def:Problem_Definition`, `main.tex:370-375`). -/
noncomputable def minRegretMinimization : MinOptProblem RMInstance RMAllocation where
  IsValid := RMInstance.IsValid
  Feasible := RMInstance.IsFeasibleSol
  cost := RMInstance.evalCost
  opt := RMInstance.optCost
  opt_le inst sol h hfeas := by
    classical
    simp only [RMInstance.optCost, h, ↓reduceDIte]
    exact (inst.exists_opt_sol h).choose_spec.2 sol hfeas
  exists_opt inst h := by
    classical
    simp only [RMInstance.optCost, h, ↓reduceDIte]
    exact ⟨(inst.exists_opt_sol h).choose, (inst.exists_opt_sol h).choose_spec.1, rfl⟩

/-- Decision version of the Regret Minimization Problem: `(inst, τ)` is a YES-instance iff
`inst` is valid and admits a feasible allocation with total regret at most `τ / (scale + 1)`. -/
@[expose] def RegretMinDecision : Set (RMInstance × ℕ) :=
  {p | p.1.IsValid ∧ ∃ sol : RMAllocation, p.1.IsFeasibleSol sol ∧
    p.1.evalCost sol ≤ (p.2 : ℝ) / p.1.denom}

/-! ## Polynomial-Time Reduction from `SubsetSum` -/

/-- Trivial YES-instance of `RMInstance` achieving optimal total regret `0`. -/
abbrev rmTrivialYes : RMInstance :=
  { numUsers := 1
    numSlots := 1
    numSeeds := 0
    scale := 0
    billboardEntries := [(0, (0, 1))]
    socialEdges := []
    interEntries := []
    rhoNum := 0
    gammaNum := 1
    deltaNum := 0
    advertisers := [(1, 1)] }

/-- Trivial NO-instance of `RMInstance` whose every allocation has total regret `1 > 0`. -/
abbrev rmTrivialNo : RMInstance :=
  { numUsers := 0
    numSlots := 0
    numSeeds := 0
    scale := 0
    billboardEntries := []
    socialEdges := []
    interEntries := []
    rhoNum := 0
    gammaNum := 1
    deltaNum := 0
    advertisers := [(1, 1)] }

/-- Reduction mapping a `SubsetSumInstance` `x = ⟨numbers, target⟩` to a rational `RMInstance`
(`main.tex:388-390`). In the nontrivial regime `0 < target < numbers.sum`, each item `w_j`
becomes a billboard slot `b_j` exposing user `u_j` with probability `w_j / (S + 1)`, and two
advertisers have demands `target / (S + 1)` and `(S - target) / (S + 1)` with `γ = 1, δ = 0`. -/
def subsetSumToRM (x : SubsetSumInstance) : RMInstance :=
  let s := x.numbers.sum
  if decide (x.target = 0) || decide (x.target = s) then
    rmTrivialYes
  else if decide (s < x.target) then
    rmTrivialNo
  else
    { numUsers := x.numbers.length
      numSlots := x.numbers.length
      numSeeds := 0
      scale := s
      billboardEntries := x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1))
      socialEdges := []
      interEntries := []
      rhoNum := 0
      gammaNum := s + 1
      deltaNum := 0
      advertisers := [(x.target, s + 1), (s - x.target, s + 1)] }

private theorem rmTrivialYes_valid : rmTrivialYes.IsValid := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem rmTrivialNo_valid : rmTrivialNo.IsValid := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem rmTrivialYes_exists_zero :
    ∃ sol : RMAllocation, rmTrivialYes.IsFeasibleSol sol ∧ rmTrivialYes.evalCost sol = 0 := by
  refine ⟨[([0], [])], ?_, ?_⟩
  · constructor <;> intro i j hij <;>
      exact absurd (Fin.ext (by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        omega)) hij
  · rw [rmTrivialYes.evalCost_of_valid rmTrivialYes_valid, totalRegret_eq_sum]
    change ∑ i : Fin 1, advertiserRegret (rmTrivialYes.toCombined rmTrivialYes_valid).influence
      (rmTrivialYes.toRegretParams rmTrivialYes_valid)
      (rmTrivialYes.toAdvertisers rmTrivialYes_valid i)
      ((rmTrivialYes.toAllocation [([0], [])]).slots i)
      ((rmTrivialYes.toAllocation [([0], [])]).seeds i) = 0
    rw [Fin.sum_univ_one, advertiserRegret_eq]
    have hslots : (rmTrivialYes.toAllocation [([0], [])]).slots 0 = {0} := by
      ext j
      fin_cases j
      simp [RMInstance.toAllocation, listToFinsetFin]
    have hseeds : (rmTrivialYes.toAllocation [([0], [])]).seeds 0 = ∅ := by
      ext j; exact Fin.elim0 j
    have hinf : (rmTrivialYes.toCombined rmTrivialYes_valid).influence {0} ∅ = 1 := by
      rw [CombinedInfluenceModel.influence_eq, BillboardModel.influence_eq_sum,
        UndirectedICModel.influence_empty, CombinedInfluenceModel.interaction_empty_right]
      simp only [RMInstance.toCombined, RMInstance.toBillboard, RMInstance.denom,
        BillboardModel.userInfluence_eq, Finset.prod_singleton, Fin.sum_univ_one, lookupSparse]
      norm_num
    rw [hslots, hseeds, hinf]
    simp only [RMInstance.toRegretParams, RMInstance.toAdvertisers, RMInstance.denom]
    norm_num

private theorem rmTrivialNo_cost_eq_one (sol : RMAllocation) :
    rmTrivialNo.evalCost sol = 1 := by
  rw [rmTrivialNo.evalCost_of_valid rmTrivialNo_valid, totalRegret_eq_sum]
  change ∑ i : Fin 1, advertiserRegret (rmTrivialNo.toCombined rmTrivialNo_valid).influence
    (rmTrivialNo.toRegretParams rmTrivialNo_valid)
    (rmTrivialNo.toAdvertisers rmTrivialNo_valid i)
    ((rmTrivialNo.toAllocation sol).slots i)
    ((rmTrivialNo.toAllocation sol).seeds i) = 1
  rw [Fin.sum_univ_one, advertiserRegret_eq]
  have hslots : (rmTrivialNo.toAllocation sol).slots 0 = ∅ := by
    ext j; exact Fin.elim0 j
  have hseeds : (rmTrivialNo.toAllocation sol).seeds 0 = ∅ := by
    ext j; exact Fin.elim0 j
  rw [hslots, hseeds, CombinedInfluenceModel.influence_empty]
  simp only [RMInstance.toRegretParams, RMInstance.toAdvertisers, RMInstance.denom]
  norm_num

private theorem mem_of_mem_zipIdx {l : List ℕ} {w idx : ℕ} (h : (w, idx) ∈ l.zipIdx) :
    w ∈ l := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx, Prod.mk.injEq] at hget
  rw [← hget.1]
  exact List.getElem_mem hi

private theorem subsetSumToRM_valid (x : SubsetSumInstance) : (subsetSumToRM x).IsValid := by
  unfold subsetSumToRM
  dsimp only
  split_ifs with h1 h2
  · exact rmTrivialYes_valid
  · exact rmTrivialNo_valid
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1 h2
    refine ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨⟨w, idx⟩, hmem, rfl⟩
      exact (List.le_sum_of_mem (mem_of_mem_zipIdx hmem)).trans (Nat.le_succ _)
    · simp
    · simp
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega

private theorem find_zipIdx_map (l : List ℕ) (u b : ℕ) (hu : u < l.length) :
    lookupSparse (l.zipIdx.map fun p ↦ (p.2, (p.2, p.1))) u b =
      if u = b then l[u] else 0 := by
  unfold lookupSparse
  have haux : ∀ (xs : List (ℕ × ℕ)) (k : ℕ),
      (∀ p ∈ xs, p.2 ≥ k) →
      (∀ i (hi : i < xs.length), xs[i].2 = k + i) →
      ((xs.map fun p ↦ (p.2, (p.2, p.1))).find? (fun e ↦ decide (e.1 = u ∧ e.2.1 = b))) =
        if h : u = b ∧ k ≤ u ∧ u - k < xs.length then
          some (u, (u, xs[u - k].1))
        else none := by
    intro xs
    induction xs with
    | nil =>
      intro k _ _
      simp
    | cons p rest ih =>
      intro k hge hidx
      have hp2 : p.2 = k := by
        have := hidx 0 (by simp)
        simpa using this
      rw [List.map_cons, List.find?_cons]
      by_cases heq : p.2 = u ∧ p.2 = b
      · have hcond : decide (p.2 = u ∧ p.2 = b) = true := decide_eq_true heq
        rw [hcond]
        split_ifs with hd
        · have hsub : u - k = 0 := by omega
          simp [hsub, heq.1]
        · exfalso
          apply hd
          simp only [List.length_cons]
          omega
      · have hcond : decide (p.2 = u ∧ p.2 = b) = false := decide_eq_false heq
        rw [hcond]
        have hrest_ge : ∀ q ∈ rest, q.2 ≥ k + 1 := by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
          have := hidx (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simp only [List.getElem_cons_succ] at this
          omega
        have hrest_idx : ∀ i (hi : i < rest.length), rest[i].2 = (k + 1) + i := by
          intro i hi
          have := hidx (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simp only [List.getElem_cons_succ] at this
          omega
        rw [ih (k + 1) hrest_ge hrest_idx]
        split_ifs with hcond2 hcond1 hcond1'
        · have hidx_eq : u - k = (u - (k + 1)) + 1 := by omega
          simp [hidx_eq]
        · exfalso
          apply hcond1
          simp only [List.length_cons]
          omega
        · exfalso
          apply hcond2
          have hne : u ≠ k := fun huk ↦ heq ⟨by omega, by omega⟩
          simp only [List.length_cons] at hcond1'
          omega
        · rfl
  have hres := haux l.zipIdx 0 (fun _ _ ↦ Nat.zero_le _) (fun i hi ↦ by
    simp only [List.length_zipIdx] at hi
    simp [List.getElem_zipIdx])
  rw [hres]
  split_ifs with hd hub hub'
  · simp [List.getElem_zipIdx]
  · exact absurd hd.1 hub
  · exfalso
    apply hd
    exact ⟨hub', Nat.zero_le _, by simpa using hu⟩
  · rfl

private theorem billboard_influence_nontrivial (x : SubsetSumInstance)
    (h1 : ¬ (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = true)
    (h2 : ¬ decide (x.numbers.sum < x.target) = true)
    (S : Finset (Fin (subsetSumToRM x).numSlots)) :
    let inst := subsetSumToRM x
    have hv := subsetSumToRM_valid x
    (inst.toCombined hv).influence S ∅ =
      (∑ j ∈ S, (x.numbers[j.val]'(by
        have hS : (subsetSumToRM x).numSlots = x.numbers.length := by
          simp [subsetSumToRM, h1, h2]
        exact hS ▸ j.isLt) : ℝ)) / ((x.numbers.sum : ℝ) + 1) := by
  intro inst hv
  have hnumU : inst.numUsers = x.numbers.length := by simp [inst, subsetSumToRM, h1, h2]
  have hnumS : inst.numSlots = x.numbers.length := by simp [inst, subsetSumToRM, h1, h2]
  have hscale : inst.scale = x.numbers.sum := by simp [inst, subsetSumToRM, h1, h2]
  have hbb : inst.billboardEntries = x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1)) := by
    simp [inst, subsetSumToRM, h1, h2]
  have hcomb : (inst.toCombined hv).influence S ∅ = (inst.toBillboard hv).influence S := by
    rw [CombinedInfluenceModel.influence_eq, UndirectedICModel.influence_empty,
      CombinedInfluenceModel.interaction_empty_right, add_zero, add_zero]
    rfl
  rw [hcomb, BillboardModel.influence_eq_sum]
  have hterm : ∀ u : Fin inst.numUsers,
      (inst.toBillboard hv).userInfluence u S =
        if (⟨u.val, hnumS.symm ▸ hnumU ▸ u.isLt⟩ : Fin inst.numSlots) ∈ S then
          (x.numbers[u.val]'(hnumU ▸ u.isLt) : ℝ) / ((x.numbers.sum : ℝ) + 1)
        else 0 := by
    intro u
    rw [BillboardModel.userInfluence_eq]
    let uS : Fin inst.numSlots := ⟨u.val, hnumS.symm ▸ hnumU ▸ u.isLt⟩
    have hprob : ∀ b : Fin inst.numSlots,
        (inst.toBillboard hv).prob u b =
          if b = uS then (x.numbers[u.val]'(hnumU ▸ u.isLt) : ℝ) / ((x.numbers.sum : ℝ) + 1)
          else 0 := by
      intro b
      change (lookupSparse inst.billboardEntries u.val b.val : ℝ) / inst.denom = _
      rw [hbb, find_zipIdx_map x.numbers u.val b.val (hnumU ▸ u.isLt)]
      have hden : inst.denom = (x.numbers.sum : ℝ) + 1 := by
        simp [RMInstance.denom, hscale]
      rw [hden]
      by_cases hbu : b = uS
      · have heq : u.val = b.val := by simp [hbu, uS]
        simp only [heq, hbu, ↓reduceIte]
      · have hne : u.val ≠ b.val := fun hEq ↦ hbu (Fin.ext hEq.symm)
        simp only [hne, hbu, ↓reduceIte, Nat.cast_zero, zero_div]
    have hprod : ∏ b ∈ S, (1 - (inst.toBillboard hv).prob u b) =
        if uS ∈ S then
          1 - (x.numbers[u.val]'(hnumU ▸ u.isLt) : ℝ) / ((x.numbers.sum : ℝ) + 1)
        else 1 := by
      by_cases huS : uS ∈ S
      · simp only [huS, ↓reduceIte]
        rw [← Finset.mul_prod_erase S _ huS, hprob uS]
        simp only [↓reduceIte]
        have herase : ∏ b ∈ S.erase uS, (1 - (inst.toBillboard hv).prob u b) = 1 := by
          refine Finset.prod_eq_one fun b hb ↦ ?_
          rw [hprob b]
          have hne := Finset.ne_of_mem_erase hb
          simp only [hne, ↓reduceIte, sub_zero]
        rw [herase, mul_one]
      · simp only [huS, ↓reduceIte]
        refine Finset.prod_eq_one fun b hb ↦ ?_
        have hne : b ≠ uS := fun heq ↦ huS (heq ▸ hb)
        rw [hprob b]
        simp only [hne, ↓reduceIte, sub_zero]
    rw [hprod]
    by_cases huS : uS ∈ S
    · have huS' : (⟨u.val, hnumS.symm ▸ hnumU ▸ u.isLt⟩ : Fin inst.numSlots) ∈ S := huS
      simp only [huS, huS', ↓reduceIte]
      ring
    · have huS' : (⟨u.val, hnumS.symm ▸ hnumU ▸ u.isLt⟩ : Fin inst.numSlots) ∉ S := huS
      simp only [huS, huS', ↓reduceIte]
      ring
  simp_rw [hterm]
  have hUS : inst.numUsers = inst.numSlots := hnumU.trans hnumS.symm
  have heq_sum :
      (∑ u : Fin inst.numUsers,
        if (⟨u.val, hnumS.symm ▸ hnumU ▸ u.isLt⟩ : Fin inst.numSlots) ∈ S then
          (x.numbers[u.val]'(hnumU ▸ u.isLt) : ℝ) / ((x.numbers.sum : ℝ) + 1)
        else 0) =
      ∑ j : Fin inst.numSlots,
        if j ∈ S then (x.numbers[j.val]'(hnumS ▸ j.isLt) : ℝ) / ((x.numbers.sum : ℝ) + 1)
        else 0 := by
    refine Fintype.sum_equiv (finCongr hUS) _ _ fun u ↦ rfl
  rw [heq_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_div]

private theorem list_map_finRange_getElem (l : List ℕ) :
    (List.finRange l.length).map (fun j ↦ l[j.val]) = l := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem subsetSum_iff_exists_finset (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ ∃ S : Finset (Fin x.numbers.length), ∑ j ∈ S, x.numbers[j.val] = x.target := by
  have hmap : x = ⟨(List.finRange x.numbers.length).map (fun j ↦ x.numbers[j.val]), x.target⟩ :=
    SubsetSumInstance.ext (list_map_finRange_getElem x.numbers).symm rfl
  conv_lhs => rw [hmap]
  rw [map_mem_SubsetSum_iff (List.nodup_finRange x.numbers.length)]
  simp [List.toFinset_finRange]

private theorem finset_sum_fin_le_list_sum (l : List ℕ) (S : Finset (Fin l.length)) :
    ∑ j ∈ S, l[j.val] ≤ l.sum := by
  have hfull : ∑ j : Fin l.length, l[j.val] = l.sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem (xs := l)
  rw [← hfull]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Key soundness lemma for the reduction in the nontrivial case `0 < target < sum`:
an allocation achieves zero total regret if and only if advertiser `0`'s slots sum to `target`
and advertiser `1`'s slots sum to `sum - target`. -/
theorem subsetSumToRM_cost_eq_zero_iff (x : SubsetSumInstance)
    (h1 : ¬ (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = true)
    (h2 : ¬ decide (x.numbers.sum < x.target) = true)
    (sol : RMAllocation) (hfeas : (subsetSumToRM x).IsFeasibleSol sol) :
    (subsetSumToRM x).evalCost sol = 0 ↔
      ∑ j ∈ listToFinsetFin x.numbers.length (sol.getD 0 ([], [])).1, x.numbers[j.val] =
        x.target ∧
      ∑ j ∈ listToFinsetFin x.numbers.length (sol.getD 1 ([], [])).1, x.numbers[j.val] =
        x.numbers.sum - x.target := by
  let inst := subsetSumToRM x
  have hv := subsetSumToRM_valid x
  have h1_copy := h1
  have h2_copy := h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1 h2
  have ht_pos : 0 < x.target := Nat.pos_of_ne_zero h1.1
  have ht_lt : x.target < x.numbers.sum := lt_of_le_of_ne h2 h1.2
  have hrem_pos : 0 < x.numbers.sum - x.target := Nat.sub_pos_of_lt ht_lt
  have hnumA : inst.advertisers.length = 2 := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
  have hnumS : inst.numSlots = x.numbers.length := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
  have hnumV : inst.numSeeds = 0 := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
  have hscale : inst.scale = x.numbers.sum := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
  have hden : inst.denom = (x.numbers.sum : ℝ) + 1 := by simp [RMInstance.denom, hscale]
  have hden_pos : (0 : ℝ) < (x.numbers.sum : ℝ) + 1 := by positivity
  let S0 : Finset (Fin inst.numSlots) :=
    (inst.toAllocation sol).slots (finCongr hnumA.symm 0)
  let S1 : Finset (Fin inst.numSlots) :=
    (inst.toAllocation sol).slots (finCongr hnumA.symm 1)
  let T0 : Finset (Fin x.numbers.length) :=
    listToFinsetFin x.numbers.length (sol.getD 0 ([], [])).1
  let T1 : Finset (Fin x.numbers.length) :=
    listToFinsetFin x.numbers.length (sol.getD 1 ([], [])).1
  have hS0_sum : ∑ j ∈ S0, x.numbers[j.val]'(hnumS ▸ j.isLt) = ∑ j ∈ T0, x.numbers[j.val] := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, hnumS ▸ j.isLt⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S0, T0, RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter,
        Finset.mem_univ, true_and, finCongr] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val (n := x.numbers.length)) hab)
    · intro j hj
      refine ⟨⟨j.val, hnumS.symm ▸ j.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [S0, T0, RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter,
        Finset.mem_univ, true_and, finCongr] at hj ⊢
      exact hj
    · intro _ _; rfl
  have hS1_sum : ∑ j ∈ S1, x.numbers[j.val]'(hnumS ▸ j.isLt) = ∑ j ∈ T1, x.numbers[j.val] := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, hnumS ▸ j.isLt⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S1, T1, RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter,
        Finset.mem_univ, true_and, finCongr] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val (n := x.numbers.length)) hab)
    · intro j hj
      refine ⟨⟨j.val, hnumS.symm ▸ j.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [S1, T1, RMInstance.toAllocation, listToFinsetFin, Finset.mem_filter,
        Finset.mem_univ, true_and, finCongr] at hj ⊢
      exact hj
    · intro _ _; rfl
  have hdisj : Disjoint T0 T1 := by
    have hd := hfeas.1 (finCongr hnumA.symm 0) (finCongr hnumA.symm 1)
      (by intro h; have := (finCongr hnumA.symm).injective h; exact absurd this (by decide))
    rw [Finset.disjoint_left] at hd ⊢
    intro j hj0 hj1
    have hj0' : (⟨j.val, hnumS.symm ▸ j.isLt⟩ : Fin inst.numSlots) ∈ S0 := by
      simpa [S0, T0, RMInstance.toAllocation, listToFinsetFin, finCongr] using hj0
    have hj1' : (⟨j.val, hnumS.symm ▸ j.isLt⟩ : Fin inst.numSlots) ∈ S1 := by
      simpa [S1, T1, RMInstance.toAllocation, listToFinsetFin, finCongr] using hj1
    exact hd hj0' hj1'
  have hgamma : (inst.toRegretParams hv).gamma = 1 := by
    change (inst.gammaNum : ℝ) / inst.denom = 1
    have hg : inst.gammaNum = x.numbers.sum + 1 := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
    rw [hg, hden, Nat.cast_add, Nat.cast_one, div_self hden_pos.ne']
  have hdelta : (inst.toRegretParams hv).delta = 0 := by
    change (inst.deltaNum : ℝ) / inst.denom = 0
    have hd : inst.deltaNum = 0 := by simp [inst, subsetSumToRM, h1_copy, h2_copy]
    simp [hd]
  have hseeds_empty : ∀ k : Fin 2,
      (inst.toAllocation sol).seeds (finCongr hnumA.symm k) = ∅ := by
    intro k; ext v; exact Fin.elim0 (hnumV ▸ v)
  have hreg0 :
      advertiserRegret (inst.toCombined hv).influence (inst.toRegretParams hv)
        (inst.toAdvertisers hv (finCongr hnumA.symm 0)) S0
        ((inst.toAllocation sol).seeds (finCongr hnumA.symm 0)) =
      1 - min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) := by
    rw [advertiserRegret_eq, hseeds_empty 0, hgamma, hdelta, zero_mul, add_zero, one_mul]
    have hpay : (inst.toAdvertisers hv (finCongr hnumA.symm 0)).payment = 1 := by
      change ((inst.advertisers[0]'(by omega)).2 : ℝ) / inst.denom = 1
      have ha : (inst.advertisers[0]'(by omega)).2 = x.numbers.sum + 1 := by
        simp [inst, subsetSumToRM, h1_copy, h2_copy]
      rw [ha, hden, Nat.cast_add, Nat.cast_one, div_self hden_pos.ne']
    have hdem : (inst.toAdvertisers hv (finCongr hnumA.symm 0)).demand =
        (x.target : ℝ) / ((x.numbers.sum : ℝ) + 1) := by
      change ((inst.advertisers[0]'(by omega)).1 : ℝ) / inst.denom = _
      have ha : (inst.advertisers[0]'(by omega)).1 = x.target := by
        simp [inst, subsetSumToRM, h1_copy, h2_copy]
      rw [ha, hden]
    have hS0_cast : (∑ j ∈ S0, (x.numbers[j.val]'(hnumS ▸ j.isLt) : ℝ)) =
        ∑ j ∈ T0, (x.numbers[j.val] : ℝ) := by exact_mod_cast hS0_sum
    rw [hpay, hdem, one_mul, billboard_influence_nontrivial x h1_copy h2_copy S0, hS0_cast]
  have hreg1 :
      advertiserRegret (inst.toCombined hv).influence (inst.toRegretParams hv)
        (inst.toAdvertisers hv (finCongr hnumA.symm 1)) S1
        ((inst.toAllocation sol).seeds (finCongr hnumA.symm 1)) =
      1 - min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) := by
    rw [advertiserRegret_eq, hseeds_empty 1, hgamma, hdelta, zero_mul, add_zero, one_mul]
    have hpay : (inst.toAdvertisers hv (finCongr hnumA.symm 1)).payment = 1 := by
      change ((inst.advertisers[1]'(by omega)).2 : ℝ) / inst.denom = 1
      have ha : (inst.advertisers[1]'(by omega)).2 = x.numbers.sum + 1 := by
        simp [inst, subsetSumToRM, h1_copy, h2_copy]
      rw [ha, hden, Nat.cast_add, Nat.cast_one, div_self hden_pos.ne']
    have hdem : (inst.toAdvertisers hv (finCongr hnumA.symm 1)).demand =
        ((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1) := by
      change ((inst.advertisers[1]'(by omega)).1 : ℝ) / inst.denom = _
      have ha : (inst.advertisers[1]'(by omega)).1 = x.numbers.sum - x.target := by
        simp [inst, subsetSumToRM, h1_copy, h2_copy]
      rw [ha, hden]
    have hS1_cast : (∑ j ∈ S1, (x.numbers[j.val]'(hnumS ▸ j.isLt) : ℝ)) =
        ∑ j ∈ T1, (x.numbers[j.val] : ℝ) := by exact_mod_cast hS1_sum
    rw [hpay, hdem, one_mul, billboard_influence_nontrivial x h1_copy h2_copy S1, hS1_cast]
  have hcost : inst.evalCost sol =
      (1 - min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
            ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
          ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1))) +
      (1 - min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
            (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
          (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1))) := by
    rw [inst.evalCost_of_valid hv, totalRegret_eq_sum]
    have hreidx := Fintype.sum_equiv (finCongr hnumA.symm)
      (fun k : Fin 2 ↦ advertiserRegret (inst.toCombined hv).influence (inst.toRegretParams hv)
        (inst.toAdvertisers hv (finCongr hnumA.symm k))
        ((inst.toAllocation sol).slots (finCongr hnumA.symm k))
        ((inst.toAllocation sol).seeds (finCongr hnumA.symm k)))
      (fun i : Fin inst.advertisers.length ↦
        advertiserRegret (inst.toCombined hv).influence (inst.toRegretParams hv)
          (inst.toAdvertisers hv i) ((inst.toAllocation sol).slots i)
          ((inst.toAllocation sol).seeds i))
      (fun _ ↦ rfl)
    rw [← hreidx, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) hreg0 hreg1
  have htR_pos : (0 : ℝ) < (x.target : ℝ) / ((x.numbers.sum : ℝ) + 1) :=
    div_pos (Nat.cast_pos.mpr ht_pos) hden_pos
  have hremR_pos : (0 : ℝ) < ((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1) :=
    div_pos (Nat.cast_pos.mpr hrem_pos) hden_pos
  have h0_nn : 0 ≤ 1 - min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
      ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
      ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) := by
    have hle : min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
        ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) ≤ 1 :=
      (div_le_one htR_pos).mpr (min_le_right _ _)
    linarith
  have h1_nn : 0 ≤ 1 - min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
      (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
      (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) := by
    have hle : min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
        (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) ≤ 1 :=
      (div_le_one hremR_pos).mpr (min_le_right _ _)
    linarith
  change inst.evalCost sol = 0 ↔
    ∑ j ∈ T0, x.numbers[j.val] = x.target ∧
    ∑ j ∈ T1, x.numbers[j.val] = x.numbers.sum - x.target
  rw [hcost]
  constructor
  · intro hzero
    have hz0 : 1 - min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
        ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) = 0 := by linarith
    have hz1 : 1 - min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
        (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
        (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) = 0 := by linarith
    have hge0R : (x.target : ℝ) / ((x.numbers.sum : ℝ) + 1) ≤
        (∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1) := by
      have hdiv : min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
          ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) = 1 := by linarith
      have hmin : min ((∑ j ∈ T0, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          ((x.target : ℝ) / ((x.numbers.sum : ℝ) + 1)) =
          (x.target : ℝ) / ((x.numbers.sum : ℝ) + 1) := by
        rwa [div_eq_one_iff_eq htR_pos.ne'] at hdiv
      exact min_eq_right_iff.mp hmin
    have hge1R : ((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1) ≤
        (∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1) := by
      have hdiv : min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) /
          (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) = 1 := by linarith
      have hmin : min ((∑ j ∈ T1, (x.numbers[j.val] : ℝ)) / ((x.numbers.sum : ℝ) + 1))
          (((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1)) =
          ((x.numbers.sum - x.target : ℕ) : ℝ) / ((x.numbers.sum : ℝ) + 1) := by
        rwa [div_eq_one_iff_eq hremR_pos.ne'] at hdiv
      exact min_eq_right_iff.mp hmin
    have hge0 : x.target ≤ ∑ j ∈ T0, x.numbers[j.val] := by
      have := (div_le_div_iff_of_pos_right hden_pos).mp hge0R
      exact_mod_cast this
    have hge1 : x.numbers.sum - x.target ≤ ∑ j ∈ T1, x.numbers[j.val] := by
      have := (div_le_div_iff_of_pos_right hden_pos).mp hge1R
      exact_mod_cast this
    have htot : ∑ j ∈ T0, x.numbers[j.val] + ∑ j ∈ T1, x.numbers[j.val] ≤ x.numbers.sum := by
      rw [← Finset.sum_union hdisj]
      exact finset_sum_fin_le_list_sum x.numbers (T0 ∪ T1)
    omega
  · rintro ⟨heq0, heq1⟩
    have h0R : (∑ j ∈ T0, (x.numbers[j.val] : ℝ)) = (x.target : ℝ) := by exact_mod_cast heq0
    have h1R : (∑ j ∈ T1, (x.numbers[j.val] : ℝ)) = ((x.numbers.sum - x.target : ℕ) : ℝ) := by
      exact_mod_cast heq1
    rw [h0R, h1R, min_self, min_self, div_self htR_pos.ne', div_self hremR_pos.ne']
    ring

/-- Correctness of the reduction to `RegretMinDecision`: `(subsetSumToRM x, 0)` has optimal
total regret `0` if and only if `x ∈ SubsetSum`. -/
theorem subsetSumToRM_mem_iff (x : SubsetSumInstance) :
    (subsetSumToRM x, 0) ∈ RegretMinDecision ↔ x ∈ SubsetSum := by
  have hv := subsetSumToRM_valid x
  by_cases h1 : (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = true
  · have hmem : x ∈ SubsetSum := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rw [mem_SubsetSum_iff_sublist]
      rcases h1 with h0 | hs
      · exact ⟨[], List.nil_sublist _, by simp [h0]⟩
      · exact ⟨x.numbers, List.Sublist.refl _, hs.symm⟩
    have hrm : (subsetSumToRM x, 0) ∈ RegretMinDecision := by
      have hEq : subsetSumToRM x = rmTrivialYes := by simp [subsetSumToRM, h1]
      rw [hEq]
      obtain ⟨sol, hfeas, hcost⟩ := rmTrivialYes_exists_zero
      exact ⟨rmTrivialYes_valid, sol, hfeas, by simp [hcost]⟩
    exact iff_of_true hrm hmem
  · by_cases h2 : decide (x.numbers.sum < x.target) = true
    · have hlt : x.numbers.sum < x.target := of_decide_eq_true h2
      have hnotmem : x ∉ SubsetSum := by
        rw [mem_SubsetSum_iff_sublist]
        rintro ⟨s, hs, hsum⟩
        have hle : s.sum ≤ x.numbers.sum := hs.sum_le_sum fun _ _ ↦ Nat.zero_le _
        omega
      have hnotrm : (subsetSumToRM x, 0) ∉ RegretMinDecision := by
        have hEq : subsetSumToRM x = rmTrivialNo := by simp [subsetSumToRM, h1, h2]
        rw [hEq]
        rintro ⟨_, sol, _, hle⟩
        rw [rmTrivialNo_cost_eq_one] at hle
        simp only [Nat.cast_zero, zero_div] at hle
        linarith
      exact iff_of_false hnotrm hnotmem
    · constructor
      · rintro ⟨_, sol, hfeas, hle⟩
        have hnn := (subsetSumToRM x).evalCost_nonneg hv sol
        have hzero : (subsetSumToRM x).evalCost sol = 0 := by
          simp only [Nat.cast_zero, zero_div] at hle
          linarith
        have hsum := ((subsetSumToRM_cost_eq_zero_iff x h1 h2 sol hfeas).mp hzero).1
        exact (subsetSum_iff_exists_finset x).mpr ⟨_, hsum⟩
      · intro hx
        obtain ⟨F, hF⟩ := (subsetSum_iff_exists_finset x).mp hx
        have hF_comp : ∑ j ∈ Fᶜ, x.numbers[j.val] = x.numbers.sum - x.target := by
          have hfull : ∑ j : Fin x.numbers.length, x.numbers[j.val] = x.numbers.sum := by
            rw [← List.sum_ofFn]
            congr 1
            exact List.ofFn_getElem (xs := x.numbers)
          have hadd := Finset.sum_add_sum_compl F (fun j : Fin x.numbers.length ↦ x.numbers[j.val])
          omega
        let sol : RMAllocation := [(F.toList.map Fin.val, []), (Fᶜ.toList.map Fin.val, [])]
        have hS0 : listToFinsetFin x.numbers.length (sol.getD 0 ([], [])).1 = F := by
          ext j
          simp only [listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and, sol,
            List.getD_cons_zero, List.mem_map, Finset.mem_toList]
          exact ⟨fun ⟨k, hk, heq⟩ ↦ Fin.ext heq ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
        have hS1 : listToFinsetFin x.numbers.length (sol.getD 1 ([], [])).1 = Fᶜ := by
          ext j
          simp only [listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and, sol,
            List.getD_cons_succ, List.getD_cons_zero, List.mem_map, Finset.mem_toList]
          exact ⟨fun ⟨k, hk, heq⟩ ↦ Fin.ext heq ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
        have hnumA : (subsetSumToRM x).advertisers.length = 2 := by
          simp [subsetSumToRM, h1, h2]
        have hnumS : (subsetSumToRM x).numSlots = x.numbers.length := by
          simp [subsetSumToRM, h1, h2]
        have hnumV : (subsetSumToRM x).numSeeds = 0 := by
          simp [subsetSumToRM, h1, h2]
        have hfeas : (subsetSumToRM x).IsFeasibleSol sol := by
          constructor
          · intro i j hij
            rw [Finset.disjoint_left]
            intro b hbi hbj
            have hi2 : i.val < 2 := hnumA ▸ i.isLt
            have hj2 : j.val < 2 := hnumA ▸ j.isLt
            let b' : Fin x.numbers.length := ⟨b.val, hnumS ▸ b.isLt⟩
            have hmem_of : ∀ (k : Fin (subsetSumToRM x).advertisers.length),
                b ∈ ((subsetSumToRM x).toAllocation sol).slots k →
                b' ∈ listToFinsetFin x.numbers.length (sol.getD k.val ([], [])).1 := by
              intro k hk
              simpa [RMInstance.toAllocation, listToFinsetFin, b'] using hk
            have hi' := hmem_of i hbi
            have hj' := hmem_of j hbj
            have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1 <;>
            rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
            · omega
            · rw [hi0, hS0] at hi'; rw [hj1, hS1] at hj'
              exact (Finset.mem_compl.mp hj') hi'
            · rw [hi1, hS1] at hi'; rw [hj0, hS0] at hj'
              exact (Finset.mem_compl.mp hi') hj'
            · omega
          · intro i j _
            rw [Finset.disjoint_left]
            intro v
            exact Fin.elim0 (hnumV ▸ v)
        have hzero : (subsetSumToRM x).evalCost sol = 0 :=
          (subsetSumToRM_cost_eq_zero_iff x h1 h2 sol hfeas).mpr ⟨by rw [hS0]; exact hF,
            by rw [hS1]; exact hF_comp⟩
        refine ⟨hv, sol, hfeas, ?_⟩
        simp [hzero]

/-- `subsetSumToRM` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_subsetSumToRM :
    ComputableInPolyTime subsetSumToRM encSubsetSum encRMInstance := by
  have htuple : ComputableInPolyTime (fun x ↦ (subsetSumToRM x).toTuple)
      encSubsetSum encRMInstanceTuple := by
    have hcond1 : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ decide (x.target = 0) || decide (x.target = x.numbers.sum))
        encSubsetSum encBool := by fun_prop
    have hcond2 : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ decide (x.numbers.sum < x.target))
        encSubsetSum encBool := by fun_prop
    have hentries : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1)))
        encSubsetSum (encList encSparseEntry) := by
      have hzip : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.numbers.zipIdx)
          encSubsetSum (encList (encPair encNat encUnary)) :=
        (zipIdx encNat).comp (by fun_prop)
      have hmap : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.2, (p.2, p.1)))
          (encPair encNat encUnary) encSparseEntry := by
        exact (snd encNat encUnary).prod ((snd encNat encUnary).prod (fst encNat encUnary))
      exact (map hmap).comp hzip
    have hmain : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦
          ((((x.numbers.length, x.numbers.length), (0, x.numbers.sum)),
            ((x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1)), []), [])),
           (((0, x.numbers.sum + 1), 0),
            [(x.target, x.numbers.sum + 1), (x.numbers.sum - x.target, x.numbers.sum + 1)])))
        encSubsetSum encRMInstanceTuple := by
      have hleft1 : ComputableInPolyTime
          (fun x : SubsetSumInstance ↦
            ((x.numbers.length, x.numbers.length), (0, x.numbers.sum)))
          encSubsetSum (encPair (encPair encUnary encUnary) (encPair encUnary encNat)) := by
        fun_prop
      have hleft2 : ComputableInPolyTime
          (fun x : SubsetSumInstance ↦
            ((x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1)),
              ([] : List (ℕ × (ℕ × ℕ)))), ([] : List (ℕ × (ℕ × ℕ)))))
          encSubsetSum (encPair (encPair (encList encSparseEntry) (encList encSparseEntry))
            (encList encSparseEntry)) :=
        (hentries.prod (const [])).prod (const [])
      have hright1 : ComputableInPolyTime
          (fun x : SubsetSumInstance ↦ ((0, x.numbers.sum + 1), 0))
          encSubsetSum (encPair (encPair encNat encNat) encNat) := by fun_prop
      have hadv : ComputableInPolyTime
          (fun x : SubsetSumInstance ↦
            [(x.target, x.numbers.sum + 1), (x.numbers.sum - x.target, x.numbers.sum + 1)])
          encSubsetSum (encList (encPair encNat encNat)) := by fun_prop
      exact (hleft1.prod hleft2).prod (hright1.prod hadv)
    have hite := hcond1.ite (const rmTrivialYes.toTuple)
      (hcond2.ite (const rmTrivialNo.toTuple) hmain)
    have heq : (fun x ↦ (subsetSumToRM x).toTuple) =
        (fun x ↦
          if (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = true then
            rmTrivialYes.toTuple
          else if decide (x.numbers.sum < x.target) = true then
            rmTrivialNo.toTuple
          else
            ((((x.numbers.length, x.numbers.length), (0, x.numbers.sum)),
              ((x.numbers.zipIdx.map fun p ↦ (p.2, (p.2, p.1)), []), [])),
             (((0, x.numbers.sum + 1), 0),
              [(x.target, x.numbers.sum + 1),
               (x.numbers.sum - x.target, x.numbers.sum + 1)]))) := by
      funext x
      unfold subsetSumToRM
      dsimp only
      split_ifs <;> rfl
    rw [heq]
    exact hite
  exact htuple.of_enc_eq fun _ ↦ rfl

/-! ## Theorem `Th:RMP`: NP-Hardness and Constant-Factor Inapproximability -/

/-- `SubsetSum` reduces in polynomial time to `RegretMinDecision`. -/
theorem polyTimeReducible_SubsetSum_RegretMinDecision :
    PolyTimeReducible encSubsetSum encRMDecision SubsetSum RegretMinDecision :=
  ⟨fun x ↦ (subsetSumToRM x, 0), computableInPolyTime_subsetSumToRM.prod (const 0),
    fun x ↦ (subsetSumToRM_mem_iff x).symm⟩

/-- **Theorem `Th:RMP` (Part 1 — NP-Hardness)** (`main.tex:388-390`):
the Regret Minimization Problem is NP-hard under polynomial-time Karp reductions. -/
theorem theorem_regretMinimization_npHard :
    NPHard encRMDecision RegretMinDecision :=
  SubsetSum_npHard.trans polyTimeReducible_SubsetSum_RegretMinDecision

private theorem sum_zipIdx_filter_eq_finset_sum (l : List ℕ) (s0 : List ℕ) :
    ((l.zipIdx.filter fun p ↦ s0.any fun k ↦ decide (k = p.2)).map Prod.fst).sum =
      ∑ j ∈ listToFinsetFin l.length s0, l[j.val] := by
  have hnodup : (List.finRange l.length).Nodup := List.nodup_finRange l.length
  have h1 : (l.zipIdx.filter fun p ↦ s0.any fun k ↦ decide (k = p.2)).map Prod.fst =
      ((List.finRange l.length).filter fun j ↦ decide (j.val ∈ s0)).map fun j ↦ l[j.val] := by
    have hzip : l.zipIdx = (List.finRange l.length).map fun j ↦ (l[j.val], j.val) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [List.getElem_zipIdx]
    rw [hzip, List.filter_map, List.map_map]
    congr 1
    refine List.filter_congr fun j _ ↦ ?_
    have hany : (s0.any fun k ↦ decide (k = j.val)) = decide (j.val ∈ s0) := by
      by_cases hmem : j.val ∈ s0
      · simp only [hmem, decide_true]
        exact List.any_eq_true.mpr ⟨j.val, hmem, decide_eq_true rfl⟩
      · simp only [hmem, decide_false]
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨k, hk, hEq⟩ := List.any_eq_true.mp htrue
        exact hmem (of_decide_eq_true hEq ▸ hk)
    exact hany
  rw [h1]
  have hsub := hnodup.filter (fun j : Fin l.length ↦ decide (j.val ∈ s0))
  rw [← List.sum_toFinset _ hsub]
  congr 1
  ext j
  simp [listToFinsetFin]

/-- **Theorem `Th:RMP` (Part 2 — Hardness of Approximation to Any Constant Factor)**
(`main.tex:388-390`): for any ratio function `ρ : RMInstance → ℝ` (in particular any constant
factor `c`), if there exists a polynomial-time `ρ`-approximation algorithm `A` for
`minRegretMinimization`, then `P = NP`. -/
theorem theorem_regretMinimization_inapprox {ρ : RMInstance → ℝ}
    {A : RMInstance → RMAllocation}
    (hA : ComputableInPolyTime A encRMInstance encRMAllocation)
    (happrox : minRegretMinimization.IsApprox ρ A) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  let decider : SubsetSumInstance → Bool := fun x ↦
    let s := x.numbers.sum
    if decide (x.target = 0) || decide (x.target = s) then true
    else if decide (s < x.target) then false
    else
      let s0 := ((A (subsetSumToRM x)).headD ([], [])).1
      let picked :=
        (x.numbers.zipIdx.filter fun p ↦ s0.any fun k ↦ decide (k = p.2)).map Prod.fst
      decide (picked.sum = x.target)
  have hdec_poly : ComputableInPolyTime decider encSubsetSum encBool := by
    have hA_comp : ComputableInPolyTime (fun x ↦ A (subsetSumToRM x))
        encSubsetSum encRMAllocation := hA.comp computableInPolyTime_subsetSumToRM
    have hhead : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ ((A (subsetSumToRM x)).headD ([], [])).1)
        encSubsetSum (encList encUnary) := by
      have hh : ComputableInPolyTime
          (fun x : SubsetSumInstance ↦ (A (subsetSumToRM x)).headD ([], []))
          encSubsetSum (encPair (encList encUnary) (encList encUnary)) :=
        (headD (encA := encPair (encList encUnary) (encList encUnary)) ([], [])).comp hA_comp
      exact (fst (encList encUnary) (encList encUnary)).comp hh
    have hzip : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.numbers.zipIdx)
        encSubsetSum (encList (encPair encNat encUnary)) :=
      (zipIdx encNat).comp (by fun_prop)
    have htest : ComputableInPolyTime
        (fun q : SubsetSumInstance × (ℕ × ℕ) ↦
          (((A (subsetSumToRM q.1)).headD ([], [])).1).any fun k ↦ decide (k = q.2.2))
        (encPair encSubsetSum (encPair encNat encUnary)) encBool := by
      refine anyWithInput (hhead.comp (fst encSubsetSum (encPair encNat encUnary))) ?_
      have h1 : ComputableInPolyTime
          (fun r : (SubsetSumInstance × (ℕ × ℕ)) × ℕ ↦ r.2)
          (encPair (encPair encSubsetSum (encPair encNat encUnary)) encUnary) encUnary :=
        snd _ _
      have h2 : ComputableInPolyTime
          (fun r : (SubsetSumInstance × (ℕ × ℕ)) × ℕ ↦ r.1.2.2)
          (encPair (encPair encSubsetSum (encPair encNat encUnary)) encUnary) encUnary :=
        (snd encNat encUnary).comp
          ((snd encSubsetSum (encPair encNat encUnary)).comp (fst _ _))
      exact decide_eq' h1 h2
    have hfilt : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦
          x.numbers.zipIdx.filter fun p ↦
            (((A (subsetSumToRM x)).headD ([], [])).1).any fun k ↦ decide (k = p.2))
        encSubsetSum (encList (encPair encNat encUnary)) :=
      filterWithInput hzip htest
    have hpicked : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦
          (x.numbers.zipIdx.filter fun p ↦
            (((A (subsetSumToRM x)).headD ([], [])).1).any fun k ↦ decide (k = p.2)).map Prod.fst)
        encSubsetSum (encList encNat) :=
      (map (fst encNat encUnary)).comp hfilt
    have hsum_picked : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦
          ((x.numbers.zipIdx.filter fun p ↦
            (((A (subsetSumToRM x)).headD ([], [])).1).any fun k ↦ decide (k = p.2)).map
              Prod.fst).sum)
        encSubsetSum encNat :=
      (by fun_prop : ComputableInPolyTime List.sum (encList encNat) encNat).comp hpicked
    have hbranch : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦
          decide (((x.numbers.zipIdx.filter fun p ↦
            (((A (subsetSumToRM x)).headD ([], [])).1).any fun k ↦ decide (k = p.2)).map
              Prod.fst).sum = x.target))
        encSubsetSum encBool :=
      decide_eq' hsum_picked (by fun_prop)
    have hcond1 : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ decide (x.target = 0) || decide (x.target = x.numbers.sum))
        encSubsetSum encBool := by fun_prop
    have hcond2 : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ decide (x.numbers.sum < x.target))
        encSubsetSum encBool := by fun_prop
    exact hcond1.ite (const true) (hcond2.ite (const false) hbranch)
  have hdec_spec : ∀ x : SubsetSumInstance, x ∈ SubsetSum ↔ decider x = true := by
    intro x
    dsimp only [decider]
    by_cases h1 : (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      refine iff_of_true ?_ trivial
      rw [mem_SubsetSum_iff_sublist]
      rcases h1 with h0 | hs
      · exact ⟨[], List.nil_sublist _, by simp [h0]⟩
      · exact ⟨x.numbers, List.Sublist.refl _, hs.symm⟩
    · have h1f : (decide (x.target = 0) || decide (x.target = x.numbers.sum)) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : decide (x.numbers.sum < x.target) = true
      · simp only [h2, ↓reduceIte]
        have hlt : x.numbers.sum < x.target := of_decide_eq_true h2
        refine iff_of_false ?_ Bool.false_ne_true
        rw [mem_SubsetSum_iff_sublist]
        rintro ⟨s, hs, hsum⟩
        have hle : s.sum ≤ x.numbers.sum := hs.sum_le_sum fun _ _ ↦ Nat.zero_le _
        omega
      · have h2f : decide (x.numbers.sum < x.target) = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        rw [sum_zipIdx_filter_eq_finset_sum]
        have hhead_eq : ((A (subsetSumToRM x)).headD ([], [])).1 =
            ((A (subsetSumToRM x)).getD 0 ([], [])).1 := by
          cases A (subsetSumToRM x) <;> rfl
        rw [hhead_eq]
        constructor
        · intro hx
          have hv := subsetSumToRM_valid x
          have hmem_rm : (subsetSumToRM x, 0) ∈ RegretMinDecision :=
            (subsetSumToRM_mem_iff x).mpr hx
          obtain ⟨_, solOpt, hfeasOpt, hleOpt⟩ := hmem_rm
          have hopt0 : minRegretMinimization.opt (subsetSumToRM x) = 0 := by
            have hle1 : minRegretMinimization.opt (subsetSumToRM x) ≤
                (subsetSumToRM x).evalCost solOpt :=
              minRegretMinimization.opt_le (subsetSumToRM x) solOpt hv hfeasOpt
            obtain ⟨solMin, _, hcostMin⟩ := minRegretMinimization.exists_opt (subsetSumToRM x) hv
            have hnn := (subsetSumToRM x).evalCost_nonneg hv solMin
            simp only [Nat.cast_zero, zero_div] at hleOpt
            change (subsetSumToRM x).evalCost solMin = minRegretMinimization.opt (subsetSumToRM x)
              at hcostMin
            linarith
          obtain ⟨hA_feas, hA_cost⟩ := happrox (subsetSumToRM x) hv
          rw [hopt0, mul_zero] at hA_cost
          have hA_nn := (subsetSumToRM x).evalCost_nonneg hv (A (subsetSumToRM x))
          have hA_zero : (subsetSumToRM x).evalCost (A (subsetSumToRM x)) = 0 := by
            change (subsetSumToRM x).evalCost (A (subsetSumToRM x)) ≤ 0 at hA_cost
            exact le_antisymm hA_cost hA_nn
          exact ((subsetSumToRM_cost_eq_zero_iff x h1 h2 (A (subsetSumToRM x)) hA_feas).mp
            hA_zero).1
        · intro hsum
          exact (subsetSum_iff_exists_finset x).mpr ⟨_, hsum⟩
  have hP : SubsetSum ∈ P encSubsetSum := mem_P.mpr ⟨decider, hdec_poly, hdec_spec⟩
  intro α enc
  exact SubsetSum_npComplete.P_eq_NP_of_mem_P hP enc

/-- Constant-factor specialization of `theorem_regretMinimization_inapprox`
(`main.tex:388-390`): for any constant `c : ℝ`, a polynomial-time `c`-approximation algorithm
for `minRegretMinimization` implies `P = NP`. -/
theorem theorem_regretMinimization_const_inapprox (c : ℝ)
    {A : RMInstance → RMAllocation}
    (hA : ComputableInPolyTime A encRMInstance encRMAllocation)
    (happrox : minRegretMinimization.IsApprox (fun _ ↦ c) A) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  theorem_regretMinimization_inapprox hA happrox

/-- Unconditional non-degenerate witness showing `minRegretMinimization` has valid nontrivial
instances with multiple users, slots, social-network edges, interaction, and advertisers. -/
theorem rmInstance_nonvacuous :
    ∃ (inst : RMInstance) (sol : RMAllocation),
      inst.IsValid ∧ inst.IsFeasibleSol sol ∧
      2 ≤ inst.numUsers ∧ 2 ≤ inst.numSlots ∧ 2 ≤ inst.numSeeds ∧
      2 ≤ inst.advertisers.length ∧ 0 < inst.rhoNum := by
  let inst : RMInstance := {
    numUsers := 2
    numSlots := 2
    numSeeds := 2
    scale := 3
    billboardEntries := [(0, (0, 2)), (1, (1, 3))]
    socialEdges := [(0, (1, 2))]
    interEntries := [(0, (0, 2)), (1, (1, 1))]
    rhoNum := 2
    gammaNum := 2
    deltaNum := 1
    advertisers := [(2, 4), (3, 4)]
  }
  let sol : RMAllocation := [([0], [0]), ([1], [1])]
  refine ⟨inst, sol, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> simp [inst]
  · constructor
    · intro i j hij
      rw [Finset.disjoint_left]
      intro b hbi hbj
      fin_cases i <;> fin_cases j <;>
        simp_all [inst, sol, RMInstance.toAllocation, listToFinsetFin]
    · intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      fin_cases i <;> fin_cases j <;>
        simp_all [inst, sol, RMInstance.toAllocation, listToFinsetFin]

end Papers.arxiv_2510_09084
