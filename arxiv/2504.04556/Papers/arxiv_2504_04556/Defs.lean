module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaiya Malik, Reyan Ahmed, Md. Manzurul
   Hasan, "Online Facility Assignments on Polygons", arXiv:2504.04556,
   https://arxiv.org/abs/2504.04556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Facility Assignment: Core Definitions and General Bounds

This module defines the metric-space model of the Online Facility Assignment (OFA) problem
studied in *Online Facility Assignments on Polygons* (`arXiv:2504.04556`), together with
the greedy online algorithm, optimal offline cost, competitive ratio, the universal
Kalyanasundaram–Pruhs $2^m - 1$ upper bound for unit-capacity facilities, and intrinsic
arc-length distance helpers on `AddCircle`.

## Main definitions

- `Papers.arxiv_2504_04556.FacilityInstance`: a metric-space facility configuration with
  positions, capacities, and allowed customer domain.
- `Papers.arxiv_2504_04556.IsValidInput`: customer arrival sequence lying in the domain with
  length bounded by total facility capacity.
- `Papers.arxiv_2504_04556.IsFeasibleAssignment`: offline capacity-respecting assignment.
- `Papers.arxiv_2504_04556.IsGreedyAssignment`: online nearest-available assignment (allowing
  arbitrary tie-breaking).
- `Papers.arxiv_2504_04556.IsStrictGreedyAssignment`: online assignment where the chosen
  facility is uniquely closest among available facilities at every step.
- `Papers.arxiv_2504_04556.assignmentCost` and `Papers.arxiv_2504_04556.optCost`: total
  distance cost of an assignment and the minimum offline cost.
- `Papers.arxiv_2504_04556.IsCompetitive`: competitive ratio bound for the greedy algorithm.

## Main results

- `Papers.arxiv_2504_04556.exists_optAssignment` and
  `Papers.arxiv_2504_04556.exists_greedyAssignment`: existence of optimal offline and greedy
  online assignments whenever `m ≤ inst.totalCap`.
- `Papers.arxiv_2504_04556.IsStrictGreedyAssignment.unique`: uniqueness of strict greedy
  assignments across all tie-breaking rules.
- `Papers.arxiv_2504_04556.greedy_le_two_pow_sub_one_mul_opt`: universal $2^m - 1$ upper bound
  for unit-capacity greedy facility assignment in any metric space.
- `Papers.arxiv_2504_04556.addCircle_norm_coe_eq_min`: exact arc-length norm formula on
  `AddCircle L`.
-/

public section

namespace Papers.arxiv_2504_04556

/-- An instance of the Online Facility Assignment (OFA) problem with `k` facilities in a
pseudometric space `M`, given by facility locations `pos`, capacities `cap`, and the allowed
arrival `domain` for customers. -/
@[ext]
structure FacilityInstance (M : Type*) [PseudoMetricSpace M] (k : ℕ) where
  /-- Location of each facility in `M`. -/
  pos : Fin k → M
  /-- Maximum number of customers each facility can serve. -/
  cap : Fin k → ℕ
  /-- Subset of `M` where arriving customers are permitted to appear. -/
  domain : Set M

section Core

variable {M : Type*} [PseudoMetricSpace M] {k m : ℕ}

/-- Total capacity across all facilities in an instance. -/
def FacilityInstance.totalCap (inst : FacilityInstance M k) : ℕ :=
  ∑ f : Fin k, inst.cap f

/-- Total capacity of a uniform-capacity instance. -/
@[simp]
theorem FacilityInstance.totalCap_const (pos : Fin k → M) (c : ℕ) (dom : Set M) :
    (FacilityInstance.mk pos (fun _ ↦ c) dom).totalCap = k * c := by
  simp [FacilityInstance.totalCap]

/-- An input sequence `cust : Fin m → M` is valid for `inst` if every customer lies in
`inst.domain` and the number of customers does not exceed total facility capacity. -/
def IsValidInput (inst : FacilityInstance M k) (cust : Fin m → M) : Prop :=
  (∀ i : Fin m, cust i ∈ inst.domain) ∧ m ≤ inst.totalCap

/-- Number of customers assigned to facility `f` by `assign`. -/
def facilityLoad (assign : Fin m → Fin k) (f : Fin k) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ assign i = f)).card

/-- Number of customers strictly preceding customer `i` assigned to facility `f` by `assign`. -/
def loadBefore (assign : Fin m → Fin k) (i : Fin m) (f : Fin k) : ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ j < i ∧ assign j = f)).card

/-- An assignment `assign` is feasible if no facility exceeds its capacity. -/
def IsFeasibleAssignment (inst : FacilityInstance M k) (assign : Fin m → Fin k) : Prop :=
  ∀ f : Fin k, facilityLoad assign f ≤ inst.cap f

/-- Facility `f` is available immediately before customer `i` arrives under `assign`. -/
def IsAvailableBefore (inst : FacilityInstance M k) (assign : Fin m → Fin k)
    (i : Fin m) (f : Fin k) : Prop :=
  loadBefore assign i f < inst.cap f

/-- An assignment `assign` is a greedy online assignment for `cust` if it is feasible and each
customer `i` is assigned to a facility minimizing `dist (cust i) (inst.pos f)` among all
facilities still available before step `i`. -/
def IsGreedyAssignment (inst : FacilityInstance M k) (cust : Fin m → M)
    (assign : Fin m → Fin k) : Prop :=
  IsFeasibleAssignment inst assign ∧
    ∀ (i : Fin m) (f : Fin k), IsAvailableBefore inst assign i f →
      dist (cust i) (inst.pos (assign i)) ≤ dist (cust i) (inst.pos f)

/-- An assignment `assign` is a strict greedy online assignment if at every step `i`, the assigned
facility `assign i` is strictly closer to `cust i` than every other available facility. -/
def IsStrictGreedyAssignment (inst : FacilityInstance M k) (cust : Fin m → M)
    (assign : Fin m → Fin k) : Prop :=
  IsFeasibleAssignment inst assign ∧
    ∀ (i : Fin m) (f : Fin k), IsAvailableBefore inst assign i f → f ≠ assign i →
      dist (cust i) (inst.pos (assign i)) < dist (cust i) (inst.pos f)

/-- Total assignment cost of `assign` on customer sequence `cust`. -/
def assignmentCost (inst : FacilityInstance M k) (cust : Fin m → M)
    (assign : Fin m → Fin k) : ℝ :=
  ∑ i : Fin m, dist (cust i) (inst.pos (assign i))

/-- Optimal offline assignment cost for customer sequence `cust`. -/
noncomputable def optCost (inst : FacilityInstance M k) (cust : Fin m → M) : ℝ :=
  sInf { c : ℝ | ∃ o : Fin m → Fin k, IsFeasibleAssignment inst o ∧
    c = assignmentCost inst cust o }

/-- The greedy algorithm on `inst` is `ρ`-competitive if every valid input sequence and every
valid greedy execution satisfies `assignmentCost ≤ ρ * optCost`. -/
def IsCompetitive (inst : FacilityInstance M k) (ρ : ℝ) : Prop :=
  ∀ (m : ℕ) (cust : Fin m → M) (g : Fin m → Fin k),
    IsValidInput inst cust → IsGreedyAssignment inst cust g →
      assignmentCost inst cust g ≤ ρ * optCost inst cust

/-- Explicit sum characterization of `FacilityInstance.totalCap`. -/
theorem FacilityInstance.totalCap_eq_sum (inst : FacilityInstance M k) :
    inst.totalCap = ∑ f : Fin k, inst.cap f := by
  rfl

/-- Constructor for `IsValidInput`. -/
theorem IsValidInput.mk {inst : FacilityInstance M k} {cust : Fin m → M}
    (hdom : ∀ i : Fin m, cust i ∈ inst.domain) (hm : m ≤ inst.totalCap) :
    IsValidInput inst cust :=
  ⟨hdom, hm⟩

/-- Every customer in a valid input lies in `inst.domain`. -/
theorem IsValidInput.mem_domain {inst : FacilityInstance M k} {cust : Fin m → M}
    (h : IsValidInput inst cust) (i : Fin m) : cust i ∈ inst.domain :=
  h.1 i

/-- A valid input has length at most `inst.totalCap`. -/
theorem IsValidInput.le_totalCap {inst : FacilityInstance M k} {cust : Fin m → M}
    (h : IsValidInput inst cust) : m ≤ inst.totalCap :=
  h.2

/-- Characterization of `IsValidInput`. -/
theorem isValidInput_iff (inst : FacilityInstance M k) (cust : Fin m → M) :
    IsValidInput inst cust ↔ (∀ i : Fin m, cust i ∈ inst.domain) ∧ m ≤ inst.totalCap :=
  Iff.rfl

/-- Cardinality formula for `facilityLoad`. -/
theorem facilityLoad_eq_card (assign : Fin m → Fin k) (f : Fin k) :
    facilityLoad assign f = (Finset.univ.filter (fun i : Fin m ↦ assign i = f)).card := by
  rfl

/-- Cardinality formula for `loadBefore`. -/
theorem loadBefore_eq_card (assign : Fin m → Fin k) (i : Fin m) (f : Fin k) :
    loadBefore assign i f = (Finset.univ.filter (fun j : Fin m ↦ j < i ∧ assign j = f)).card := by
  rfl

/-- Monotonicity of `loadBefore` in the arrival step `i`. -/
theorem loadBefore_mono (assign : Fin m → Fin k) (f : Fin k) {i j : Fin m} (hij : i ≤ j) :
    loadBefore assign i f ≤ loadBefore assign j f := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 hij, hx.2⟩

/-- `loadBefore` never exceeds total `facilityLoad`. -/
theorem loadBefore_le_facilityLoad (assign : Fin m → Fin k) (i : Fin m) (f : Fin k) :
    loadBefore assign i f ≤ facilityLoad assign f := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.2

/-- Constructor for `IsFeasibleAssignment`. -/
theorem IsFeasibleAssignment.mk {inst : FacilityInstance M k} {assign : Fin m → Fin k}
    (h : ∀ f : Fin k, facilityLoad assign f ≤ inst.cap f) :
    IsFeasibleAssignment inst assign :=
  h

/-- Capacity bound extracted from `IsFeasibleAssignment`. -/
theorem IsFeasibleAssignment.load_le {inst : FacilityInstance M k} {assign : Fin m → Fin k}
    (h : IsFeasibleAssignment inst assign) (f : Fin k) :
    facilityLoad assign f ≤ inst.cap f :=
  h f

/-- Characterization of `IsFeasibleAssignment`. -/
theorem isFeasibleAssignment_iff (inst : FacilityInstance M k) (assign : Fin m → Fin k) :
    IsFeasibleAssignment inst assign ↔ ∀ f : Fin k, facilityLoad assign f ≤ inst.cap f :=
  Iff.rfl

/-- Characterization of `IsAvailableBefore`. -/
theorem isAvailableBefore_iff (inst : FacilityInstance M k) (assign : Fin m → Fin k)
    (i : Fin m) (f : Fin k) :
    IsAvailableBefore inst assign i f ↔ loadBefore assign i f < inst.cap f :=
  Iff.rfl

/-- Constructor for `IsGreedyAssignment`. -/
theorem IsGreedyAssignment.mk {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k}
    (hfeas : IsFeasibleAssignment inst assign)
    (hmin : ∀ (i : Fin m) (f : Fin k), IsAvailableBefore inst assign i f →
      dist (cust i) (inst.pos (assign i)) ≤ dist (cust i) (inst.pos f)) :
    IsGreedyAssignment inst cust assign :=
  ⟨hfeas, hmin⟩

/-- Every greedy assignment is feasible. -/
theorem IsGreedyAssignment.feasible {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k} (h : IsGreedyAssignment inst cust assign) :
    IsFeasibleAssignment inst assign :=
  h.1

/-- Optimality of each greedy step among available facilities. -/
theorem IsGreedyAssignment.dist_le {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k} (h : IsGreedyAssignment inst cust assign)
    (i : Fin m) (f : Fin k) (hf : IsAvailableBefore inst assign i f) :
    dist (cust i) (inst.pos (assign i)) ≤ dist (cust i) (inst.pos f) :=
  h.2 i f hf

/-- Constructor for `IsStrictGreedyAssignment`. -/
theorem IsStrictGreedyAssignment.mk {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k}
    (hfeas : IsFeasibleAssignment inst assign)
    (hmin : ∀ (i : Fin m) (f : Fin k), IsAvailableBefore inst assign i f → f ≠ assign i →
      dist (cust i) (inst.pos (assign i)) < dist (cust i) (inst.pos f)) :
    IsStrictGreedyAssignment inst cust assign :=
  ⟨hfeas, hmin⟩

/-- Every strict greedy assignment is feasible. -/
theorem IsStrictGreedyAssignment.feasible {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k} (h : IsStrictGreedyAssignment inst cust assign) :
    IsFeasibleAssignment inst assign :=
  h.1

/-- Strict optimality of each strict greedy step among available facilities. -/
theorem IsStrictGreedyAssignment.dist_lt {inst : FacilityInstance M k} {cust : Fin m → M}
    {assign : Fin m → Fin k} (h : IsStrictGreedyAssignment inst cust assign)
    (i : Fin m) (f : Fin k) (hf : IsAvailableBefore inst assign i f) (hne : f ≠ assign i) :
    dist (cust i) (inst.pos (assign i)) < dist (cust i) (inst.pos f) :=
  h.2 i f hf hne

/-- Sum formula for `assignmentCost`. -/
theorem assignmentCost_eq_sum (inst : FacilityInstance M k) (cust : Fin m → M)
    (assign : Fin m → Fin k) :
    assignmentCost inst cust assign = ∑ i : Fin m, dist (cust i) (inst.pos (assign i)) := by
  rfl

/-- Constructor for `IsCompetitive`. -/
theorem IsCompetitive.mk {inst : FacilityInstance M k} {ρ : ℝ}
    (h : ∀ (m : ℕ) (cust : Fin m → M) (g : Fin m → Fin k),
      IsValidInput inst cust → IsGreedyAssignment inst cust g →
        assignmentCost inst cust g ≤ ρ * optCost inst cust) :
    IsCompetitive inst ρ :=
  h

/-- Competitive ratio cost bound extracted from `IsCompetitive`. -/
theorem IsCompetitive.cost_le {inst : FacilityInstance M k} {ρ : ℝ}
    (h : IsCompetitive inst ρ) {m : ℕ} {cust : Fin m → M} {g : Fin m → Fin k}
    (hval : IsValidInput inst cust) (hg : IsGreedyAssignment inst cust g) :
    assignmentCost inst cust g ≤ ρ * optCost inst cust :=
  h m cust g hval hg

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff (inst : FacilityInstance M k) (ρ : ℝ) :
    IsCompetitive inst ρ ↔
      ∀ (m : ℕ) (cust : Fin m → M) (g : Fin m → Fin k),
        IsValidInput inst cust → IsGreedyAssignment inst cust g →
          assignmentCost inst cust g ≤ ρ * optCost inst cust :=
  Iff.rfl

/-- Total load across all facilities equals the number of customers `m`. -/
theorem sum_facilityLoad (assign : Fin m → Fin k) :
    ∑ f : Fin k, facilityLoad assign f = m := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin k))) (f := assign) (fun _ _ ↦ Finset.mem_univ _)
  simpa [facilityLoad] using h.symm

/-- For every step `i`, the load on `assign i` strictly before `i` is strictly less than its
total load. -/
theorem loadBefore_lt_facilityLoad (assign : Fin m → Fin k) (i : Fin m) :
    loadBefore assign i (assign i) < facilityLoad assign (assign i) := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · intro hEq
    have hi : i ∈ Finset.univ.filter (fun j : Fin m ↦ assign j = assign i) := by
      simp
    rw [← hEq] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact lt_irrefl i hi.1

/-- Under a feasible assignment, the facility assigned at step `i` was available before step `i`. -/
theorem isAvailableBefore_self {inst : FacilityInstance M k} {assign : Fin m → Fin k}
    (hfeas : IsFeasibleAssignment inst assign) (i : Fin m) :
    IsAvailableBefore inst assign i (assign i) :=
  lt_of_lt_of_le (loadBefore_lt_facilityLoad assign i) (hfeas (assign i))

/-- Characterization of feasibility when all capacities are at most `1`. -/
theorem isFeasibleAssignment_of_cap_le_one_iff {inst : FacilityInstance M k}
    (hcap : ∀ f, inst.cap f ≤ 1) (assign : Fin m → Fin k) :
    IsFeasibleAssignment inst assign ↔
      Function.Injective assign ∧ ∀ i : Fin m, inst.cap (assign i) = 1 := by
  constructor
  · intro hfeas
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hsub : ({i, j} : Finset (Fin m)) ⊆
          Finset.univ.filter (fun t : Fin m ↦ assign t = assign i) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl
        · rfl
        · exact hij.symm
      have hcard : 2 ≤ facilityLoad assign (assign i) := by
        calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hne).symm
          _ ≤ facilityLoad assign (assign i) := Finset.card_le_card hsub
      have hle := le_trans hcard (le_trans (hfeas (assign i)) (hcap (assign i)))
      omega
    · intro i
      have hpos : 0 < inst.cap (assign i) :=
        lt_of_le_of_lt (Nat.zero_le _) (isAvailableBefore_self hfeas i)
      have hle := hcap (assign i)
      omega
  · rintro ⟨hinj, h1⟩ f
    by_cases hmem : ∃ i : Fin m, assign i = f
    · rcases hmem with ⟨i, rfl⟩
      have hfilt : Finset.univ.filter (fun t : Fin m ↦ assign t = assign i) = {i} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩
      simp [facilityLoad, hfilt, h1 i]
    · push Not at hmem
      have hfilt : Finset.univ.filter (fun t : Fin m ↦ assign t = f) = ∅ := by
        ext t
        simp [hmem t]
      simp [facilityLoad, hfilt]

/-- Characterization of feasibility for unit-capacity instances. -/
theorem isFeasibleAssignment_iff_injective_of_cap_one {inst : FacilityInstance M k}
    (hcap : ∀ f, inst.cap f = 1) (assign : Fin m → Fin k) :
    IsFeasibleAssignment inst assign ↔ Function.Injective assign := by
  rw [isFeasibleAssignment_of_cap_le_one_iff (fun f ↦ (hcap f).le)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ hcap (assign i)⟩⟩

/-- Characterization of availability for unit-capacity instances. -/
theorem isAvailableBefore_iff_of_cap_one {inst : FacilityInstance M k}
    (hcap : ∀ f, inst.cap f = 1) (assign : Fin m → Fin k) (i : Fin m) (f : Fin k) :
    IsAvailableBefore inst assign i f ↔ ∀ j : Fin m, j < i → assign j ≠ f := by
  simp only [IsAvailableBefore, loadBefore, hcap f, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]

/-- Every strict greedy assignment is a greedy assignment. -/
theorem IsStrictGreedyAssignment.isGreedyAssignment {inst : FacilityInstance M k}
    {cust : Fin m → M} {assign : Fin m → Fin k}
    (h : IsStrictGreedyAssignment inst cust assign) :
    IsGreedyAssignment inst cust assign := by
  refine ⟨h.1, fun i f hf ↦ ?_⟩
  by_cases hEq : f = assign i
  · rw [hEq]
  · exact (h.2 i f hf hEq).le

/-- A strict greedy assignment is the unique greedy assignment for its customer sequence. -/
theorem IsStrictGreedyAssignment.unique {inst : FacilityInstance M k}
    {cust : Fin m → M} {g g' : Fin m → Fin k}
    (hg : IsStrictGreedyAssignment inst cust g) (hg' : IsGreedyAssignment inst cust g') :
    g' = g := by
  funext i
  suffices ∀ (n : ℕ) (hn : n < m), g' ⟨n, hn⟩ = g ⟨n, hn⟩ from this i.1 i.2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let i : Fin m := ⟨n, hn⟩
    have hload : ∀ f : Fin k, loadBefore g' i f = loadBefore g i f := by
      intro f
      simp only [loadBefore]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hji, hjf⟩
        exact ⟨hji, by rwa [← ih j.1 hji j.2]⟩
      · rintro ⟨hji, hjf⟩
        exact ⟨hji, by rwa [ih j.1 hji j.2]⟩
    have havail_g' : IsAvailableBefore inst g i (g' i) := by
      have h := isAvailableBefore_self hg'.1 i
      simpa [IsAvailableBefore, hload (g' i)] using h
    have havail_g : IsAvailableBefore inst g' i (g i) := by
      have h := isAvailableBefore_self hg.1 i
      simpa [IsAvailableBefore, ← hload (g i)] using h
    by_contra hne
    have hlt := hg.2 i (g' i) havail_g' hne
    have hle := hg'.2 i (g i) havail_g
    linarith

/-- Assignment cost is always nonnegative. -/
theorem assignmentCost_nonneg (inst : FacilityInstance M k) (cust : Fin m → M)
    (assign : Fin m → Fin k) : 0 ≤ assignmentCost inst cust assign :=
  Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)

private lemma loadBefore_snoc_castSucc {n : ℕ} (g : Fin n → Fin k) (fMin : Fin k)
    (i : Fin n) (f : Fin k) :
    loadBefore (Fin.snoc (α := fun _ ↦ Fin k) g fMin) i.castSucc f = loadBefore g i f := by
  have hnot : ¬ Fin.last n < i.castSucc := not_lt.mpr (Fin.castSucc_lt_last i).le
  rw [loadBefore, loadBefore, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff, hnot, false_and, ↓reduceIte,
    add_zero]

private lemma loadBefore_snoc_last {n : ℕ} (g : Fin n → Fin k) (fMin : Fin k) (f : Fin k) :
    loadBefore (Fin.snoc (α := fun _ ↦ Fin k) g fMin) (Fin.last n) f = facilityLoad g f := by
  rw [loadBefore, facilityLoad, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and,
    ↓reduceIte, add_zero]

private lemma facilityLoad_snoc {n : ℕ} (g : Fin n → Fin k) (fMin : Fin k) (f : Fin k) :
    facilityLoad (Fin.snoc (α := fun _ ↦ Fin k) g fMin) f =
      facilityLoad g f + if fMin = f then 1 else 0 := by
  rw [facilityLoad, facilityLoad, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Whenever the number of customers does not exceed total capacity, there exists a greedy
online assignment (which is in particular feasible). -/
theorem exists_greedyAssignment (inst : FacilityInstance M k) (cust : Fin m → M)
    (hm : m ≤ inst.totalCap) : ∃ g : Fin m → Fin k, IsGreedyAssignment inst cust g := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i ↦ Fin.elim0 i⟩
    intro f
    simp [facilityLoad]
  | succ n ih =>
    have hn : n ≤ inst.totalCap := le_trans (Nat.le_succ n) hm
    obtain ⟨g₀, hg₀_feas, hg₀_min⟩ := ih (cust ∘ Fin.castSucc) hn
    have hex_avail : ∃ f : Fin k, facilityLoad g₀ f < inst.cap f := by
      by_contra hall
      push Not at hall
      have hsum : inst.totalCap ≤ ∑ f : Fin k, facilityLoad g₀ f :=
        Finset.sum_le_sum (fun f _ ↦ hall f)
      rw [sum_facilityLoad] at hsum
      omega
    let S : Finset (Fin k) := Finset.univ.filter (fun f ↦ facilityLoad g₀ f < inst.cap f)
    have hS : S.Nonempty := by
      rcases hex_avail with ⟨f, hf⟩
      exact ⟨f, by simp [S, hf]⟩
    obtain ⟨fMin, hfMinS, hfMin⟩ :=
      S.exists_min_image (fun f ↦ dist (cust (Fin.last n)) (inst.pos f)) hS
    have hfMin_avail : facilityLoad g₀ fMin < inst.cap fMin := by
      simpa [S] using hfMinS
    refine ⟨Fin.snoc (α := fun _ ↦ Fin k) g₀ fMin, ?_, ?_⟩
    · intro f
      rw [facilityLoad_snoc]
      split_ifs with h
      · subst h
        exact hfMin_avail
      · simpa using hg₀_feas f
    · intro i f
      refine Fin.lastCases ?_ ?_ i
      · intro hf
        simp only [Fin.snoc_last]
        have hfS : f ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [IsAvailableBefore, loadBefore_snoc_last] using hf
        exact hfMin f hfS
      · intro j hf
        simp only [Fin.snoc_castSucc]
        have hfj : IsAvailableBefore inst g₀ j f := by
          simpa [IsAvailableBefore, loadBefore_snoc_castSucc] using hf
        exact hg₀_min j f hfj

/-- Whenever `m ≤ inst.totalCap`, there exists a feasible offline assignment. -/
theorem exists_feasibleAssignment (inst : FacilityInstance M k) (hm : m ≤ inst.totalCap)
    (cust : Fin m → M) : ∃ o : Fin m → Fin k, IsFeasibleAssignment inst o :=
  let ⟨g, hg⟩ := exists_greedyAssignment inst cust hm
  ⟨g, hg.1⟩

/-- Whenever `m ≤ inst.totalCap`, `optCost` is attained by a feasible offline assignment. -/
theorem exists_optAssignment (inst : FacilityInstance M k) (cust : Fin m → M)
    (hm : m ≤ inst.totalCap) :
    ∃ o : Fin m → Fin k, IsFeasibleAssignment inst o ∧
      assignmentCost inst cust o = optCost inst cust := by
  classical
  let F : Finset (Fin m → Fin k) :=
    Finset.univ.filter (fun o : Fin m → Fin k ↦ IsFeasibleAssignment inst o)
  have hF : F.Nonempty := by
    obtain ⟨o, ho⟩ := exists_feasibleAssignment inst hm cust
    exact ⟨o, by simp [F, ho]⟩
  obtain ⟨oMin, hoMinF, hoMin⟩ := F.exists_min_image (assignmentCost inst cust) hF
  have hoMin_feas : IsFeasibleAssignment inst oMin := by
    simpa [F] using hoMinF
  refine ⟨oMin, hoMin_feas, ?_⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨assignmentCost inst cust oMin, oMin, hoMin_feas, rfl⟩
    · rintro c ⟨o, ho, rfl⟩
      exact hoMin o (by simp [F, ho])
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro c ⟨o, _, rfl⟩
      exact assignmentCost_nonneg inst cust o
    · exact ⟨oMin, hoMin_feas, rfl⟩

/-- Every feasible offline assignment has cost at least `optCost`. -/
theorem optCost_le {inst : FacilityInstance M k} {cust : Fin m → M} {o : Fin m → Fin k}
    (ho : IsFeasibleAssignment inst o) :
    optCost inst cust ≤ assignmentCost inst cust o := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨o', _, rfl⟩
    exact assignmentCost_nonneg inst cust o'
  · exact ⟨o, ho, rfl⟩

/-- Lower bound on `optCost` from a uniform lower bound over all feasible assignments. -/
theorem le_optCost {inst : FacilityInstance M k} {cust : Fin m → M} {c : ℝ}
    (hm : m ≤ inst.totalCap)
    (h : ∀ o : Fin m → Fin k, IsFeasibleAssignment inst o → c ≤ assignmentCost inst cust o) :
    c ≤ optCost inst cust := by
  obtain ⟨oMin, hoMin, hEq⟩ := exists_optAssignment inst cust hm
  rw [← hEq]
  exact h oMin hoMin

/-- Optimal offline cost is always nonnegative whenever `m ≤ inst.totalCap`. -/
theorem optCost_nonneg {inst : FacilityInstance M k} {cust : Fin m → M}
    (hm : m ≤ inst.totalCap) : 0 ≤ optCost inst cust :=
  le_optCost hm (fun o _ ↦ assignmentCost_nonneg inst cust o)

/-- A single exact greedy witness implies a lower bound on the competitive ratio. -/
theorem IsCompetitive.le_of_witness {inst : FacilityInstance M k} {ρ ρ₀ : ℝ}
    (hcomp : IsCompetitive inst ρ) {cust : Fin m → M} {g : Fin m → Fin k}
    (hval : IsValidInput inst cust) (hg : IsGreedyAssignment inst cust g)
    (hopt : 0 < optCost inst cust)
    (hratio : ρ₀ * optCost inst cust ≤ assignmentCost inst cust g) :
    ρ₀ ≤ ρ := by
  have hle := hcomp m cust g hval hg
  have hmul : ρ₀ * optCost inst cust ≤ ρ * optCost inst cust := le_trans hratio hle
  exact le_of_mul_le_mul_right hmul hopt

/-- A family of tie-breaking-free strict greedy witnesses approaching ratio `ρ₀` implies every
competitive ratio `ρ` satisfies `ρ₀ ≤ ρ`. -/
theorem IsCompetitive.le_of_strict_witness_family {inst : FacilityInstance M k} {ρ ρ₀ : ℝ}
    (hcomp : IsCompetitive inst ρ)
    (hwit : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (cust : Fin m → M) (g : Fin m → Fin k),
      IsValidInput inst cust ∧ IsStrictGreedyAssignment inst cust g ∧
        0 < optCost inst cust ∧ (ρ₀ - ε) * optCost inst cust < assignmentCost inst cust g) :
    ρ₀ ≤ ρ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, cust, g, hval, hsg, hopt, hratio⟩ := hwit (ρ₀ - ρ) (sub_pos.mpr hlt)
  have hle := hcomp m cust g hval hsg.isGreedyAssignment
  have hsub : ρ₀ - (ρ₀ - ρ) = ρ := by ring
  rw [hsub] at hratio
  linarith

/-! ### Universal $2^m - 1$ Upper Bound for Unit-Capacity Greedy Assignment -/

/-- Universal Kalyanasundaram–Pruhs bound: in any pseudometric space with capacities `≤ 1`, any
greedy assignment on `m` customers has cost at most `(2 ^ m - 1)` times the cost of any feasible
offline assignment. -/
theorem greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one :
    ∀ {m : ℕ} {inst : FacilityInstance M k} {cust : Fin m → M} {g o : Fin m → Fin k},
      (∀ f, inst.cap f ≤ 1) →
      IsGreedyAssignment inst cust g →
      IsFeasibleAssignment inst o →
      assignmentCost inst cust g ≤ ((2 : ℝ) ^ m - 1) * assignmentCost inst cust o
  | 0, inst, cust, g, o, _, _, _ => by
    simp [assignmentCost]
  | n + 1, inst, cust, g, o, hcap, hg, ho => by
    have hg_inj : Function.Injective g :=
      ((isFeasibleAssignment_of_cap_le_one_iff hcap g).mp hg.1).1
    have ho_spec := (isFeasibleAssignment_of_cap_le_one_iff hcap o).mp ho
    have ho_inj : Function.Injective o := ho_spec.1
    have ho0_avail : IsAvailableBefore inst g 0 (o 0) := by
      have hload0 : loadBefore g 0 (o 0) = 0 := by
        simp [loadBefore]
      rw [IsAvailableBefore, hload0, ho_spec.2 0]
      exact Nat.zero_lt_one
    have hstep0 : dist (cust 0) (inst.pos (g 0)) ≤ dist (cust 0) (inst.pos (o 0)) :=
      hg.2 0 (o 0) ho0_avail
    let inst' : FacilityInstance M k :=
      ⟨inst.pos, Function.update inst.cap (g 0) 0, inst.domain⟩
    have hcap' : ∀ f, inst'.cap f ≤ 1 := by
      intro f
      by_cases hf : f = g 0
      · simp [inst', hf]
      · simp [inst', hf, hcap f]
    let g' : Fin n → Fin k := fun i ↦ g i.succ
    let cust' : Fin n → M := fun i ↦ cust i.succ
    have hg'_feas : IsFeasibleAssignment inst' g' := by
      rw [isFeasibleAssignment_of_cap_le_one_iff hcap' g']
      refine ⟨fun i j hij ↦ Fin.succ_injective _ (hg_inj hij), fun i ↦ ?_⟩
      have hne : g i.succ ≠ g 0 := fun h ↦ Fin.succ_ne_zero i (hg_inj h)
      have h1 := ((isFeasibleAssignment_of_cap_le_one_iff hcap g).mp hg.1).2 i.succ
      simpa [inst', g', hne] using h1
    have hg'_greedy : IsGreedyAssignment inst' cust' g' := by
      refine ⟨hg'_feas, fun i f hf ↦ ?_⟩
      have hne0 : f ≠ g 0 := by
        intro hEq
        subst hEq
        simp [IsAvailableBefore, inst'] at hf
      have hf_cap : inst.cap f = 1 := by
        have hpos : 0 < inst.cap f := by
          have : loadBefore g' i f < inst.cap f := by
            simpa [IsAvailableBefore, inst', hne0] using hf
          omega
        have := hcap f
        omega
      have hload_zero : loadBefore g' i f = 0 := by
        have : loadBefore g' i f < inst.cap f := by
          simpa [IsAvailableBefore, inst', hne0] using hf
        omega
      have hno_prev : ∀ j : Fin n, j < i → g j.succ ≠ f := by
        intro j hj hEq
        have hmem : j ∈ Finset.univ.filter (fun t : Fin n ↦ t < i ∧ g' t = f) := by
          simp [g', hj, hEq]
        have hpos : 0 < loadBefore g' i f := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      have havail_orig : IsAvailableBefore inst g i.succ f := by
        rw [IsAvailableBefore, hf_cap]
        have hempty : Finset.univ.filter (fun t : Fin (n + 1) ↦ t < i.succ ∧ g t = f) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro hlt hEq
          refine Fin.cases ?_ ?_ t hlt hEq
          · intro _ h0
            exact hne0 h0.symm
          · intro j hj hjeq
            exact hno_prev j (Fin.succ_lt_succ_iff.mp hj) hjeq
        simp [loadBefore, hempty]
      exact hg.2 i.succ f havail_orig
    have hcost_g : assignmentCost inst cust g =
        dist (cust 0) (inst.pos (g 0)) + assignmentCost inst' cust' g' := by
      simpa [assignmentCost, inst', cust', g'] using
        Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ dist (cust i) (inst.pos (g i)))
    have hcost_o : assignmentCost inst cust o =
        dist (cust 0) (inst.pos (o 0)) + ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) :=
      Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ dist (cust i) (inst.pos (o i)))
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
      exact_mod_cast this
    have htail_nonneg : 0 ≤ ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) :=
      Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
    by_cases hhit : ∃ j : Fin n, o j.succ = g 0
    · rcases hhit with ⟨j, hj⟩
      let o' : Fin n → Fin k := Function.update (fun i : Fin n ↦ o i.succ) j (o 0)
      have ho0_ne : o 0 ≠ g 0 := by
        intro hEq
        have := ho_inj (hEq.trans hj.symm)
        exact Fin.succ_ne_zero j this.symm
      have ho'_feas : IsFeasibleAssignment inst' o' := by
        rw [isFeasibleAssignment_of_cap_le_one_iff hcap' o']
        refine ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a = j <;> by_cases hb : b = j
          · rw [ha, hb]
          · simp only [o', ha, Function.update_self, Function.update_of_ne hb] at hab
            exact absurd (ho_inj hab) (Fin.succ_ne_zero b).symm
          · simp only [o', hb, Function.update_self, Function.update_of_ne ha] at hab
            exact absurd (ho_inj hab) (Fin.succ_ne_zero a)
          · simp only [o', Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact Fin.succ_injective _ (ho_inj hab)
        · intro i
          by_cases hi : i = j
          · simp only [o', hi, Function.update_self, inst', Function.update_of_ne ho0_ne]
            exact ho_spec.2 0
          · have hne : o i.succ ≠ g 0 := by
              intro hEq
              have := ho_inj (hEq.trans hj.symm)
              exact hi (Fin.succ_injective _ this)
            simp only [o', Function.update_of_ne hi, inst', Function.update_of_ne hne]
            exact ho_spec.2 i.succ
      have hih := greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one hcap' hg'_greedy ho'_feas
      have htri : dist (cust j.succ) (inst.pos (o 0)) ≤
          dist (cust j.succ) (inst.pos (o j.succ)) + 2 * dist (cust 0) (inst.pos (o 0)) := by
        have h1 := dist_triangle (cust j.succ) (inst.pos (o j.succ)) (inst.pos (o 0))
        have h2 := dist_triangle_left (inst.pos (o j.succ)) (inst.pos (o 0)) (cust 0)
        rw [hj] at h1 h2
        rw [hj]
        linarith
      have hcost_o' : assignmentCost inst' cust' o' ≤
          (∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ))) +
            2 * dist (cust 0) (inst.pos (o 0)) := by
        have hsum_diff :
            assignmentCost inst' cust' o' -
              ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) =
            dist (cust j.succ) (inst.pos (o 0)) - dist (cust j.succ) (inst.pos (o j.succ)) := by
          rw [assignmentCost, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single j]
          · simp [inst', cust', o']
          · intro i _ hij
            simp [inst', cust', o', hij]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        linarith
      have hpow_succ : (2 : ℝ) ^ (n + 1) - 1 = 1 + 2 * ((2 : ℝ) ^ n - 1) := by ring
      have hpow_le : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ (n + 1) - 1 := by
        rw [pow_succ]; linarith
      have h0_nonneg : 0 ≤ (2 : ℝ) ^ n - 1 := by linarith
      rw [hcost_g, hcost_o]
      calc dist (cust 0) (inst.pos (g 0)) + assignmentCost inst' cust' g'
          ≤ dist (cust 0) (inst.pos (o 0)) + ((2 : ℝ) ^ n - 1) * assignmentCost inst' cust' o' :=
            add_le_add hstep0 hih
        _ ≤ dist (cust 0) (inst.pos (o 0)) +
              ((2 : ℝ) ^ n - 1) *
                ((∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ))) +
                  2 * dist (cust 0) (inst.pos (o 0))) := by
            gcongr
        _ = ((2 : ℝ) ^ (n + 1) - 1) * dist (cust 0) (inst.pos (o 0)) +
              ((2 : ℝ) ^ n - 1) * ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) := by
            rw [hpow_succ]; ring
        _ ≤ ((2 : ℝ) ^ (n + 1) - 1) * dist (cust 0) (inst.pos (o 0)) +
              ((2 : ℝ) ^ (n + 1) - 1) * ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) := by
            gcongr
        _ = ((2 : ℝ) ^ (n + 1) - 1) *
              (dist (cust 0) (inst.pos (o 0)) +
                ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ))) := by ring
    · push Not at hhit
      let o' : Fin n → Fin k := fun i ↦ o i.succ
      have ho'_feas : IsFeasibleAssignment inst' o' := by
        rw [isFeasibleAssignment_of_cap_le_one_iff hcap' o']
        refine ⟨fun i j hij ↦ Fin.succ_injective _ (ho_inj hij), fun i ↦ ?_⟩
        simp only [o', inst', Function.update_of_ne (hhit i)]
        exact ho_spec.2 i.succ
      have hih := greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one hcap' hg'_greedy ho'_feas
      have hcost_o' : assignmentCost inst' cust' o' =
          ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) := rfl
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) - 1 := by
        rw [pow_succ]; linarith
      have hpow_le : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ (n + 1) - 1 := by
        rw [pow_succ]; linarith
      have h0_nonneg : 0 ≤ dist (cust 0) (inst.pos (o 0)) := dist_nonneg
      rw [hcost_g, hcost_o]
      rw [hcost_o'] at hih
      calc dist (cust 0) (inst.pos (g 0)) + assignmentCost inst' cust' g'
          ≤ 1 * dist (cust 0) (inst.pos (o 0)) +
              ((2 : ℝ) ^ n - 1) * ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) := by
            linarith
        _ ≤ ((2 : ℝ) ^ (n + 1) - 1) * dist (cust 0) (inst.pos (o 0)) +
              ((2 : ℝ) ^ (n + 1) - 1) * ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ)) := by
            gcongr
        _ = ((2 : ℝ) ^ (n + 1) - 1) *
              (dist (cust 0) (inst.pos (o 0)) +
                ∑ i : Fin n, dist (cust i.succ) (inst.pos (o i.succ))) := by ring

/-- Specialization of `greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one` to unit-capacity
instances. -/
theorem greedy_le_two_pow_sub_one_mul_opt {inst : FacilityInstance M k} {cust : Fin m → M}
    {g o : Fin m → Fin k} (hcap : ∀ f, inst.cap f = 1)
    (hg : IsGreedyAssignment inst cust g) (ho : IsFeasibleAssignment inst o) :
    assignmentCost inst cust g ≤ ((2 : ℝ) ^ m - 1) * assignmentCost inst cust o :=
  greedy_le_two_pow_sub_one_mul_opt_of_cap_le_one (fun f ↦ (hcap f).le) hg ho

/-- Any unit-capacity facility instance with `k` facilities is `(2 ^ k - 1)`-competitive. -/
theorem isCompetitive_two_pow_sub_one {inst : FacilityInstance M k}
    (hcap : ∀ f, inst.cap f = 1) :
    IsCompetitive inst ((2 : ℝ) ^ k - 1) := by
  intro m cust g hval hg
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment inst cust hval.2
  rw [← hopt]
  have hmk : m ≤ k := by
    have htot : inst.totalCap = k := by
      simp [FacilityInstance.totalCap, hcap]
    exact htot ▸ hval.2
  have hpow : (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ k - 1 := by
    have hnat : (2 : ℕ) ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
    have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
    linarith
  have hbound := greedy_le_two_pow_sub_one_mul_opt hcap hg ho
  exact le_trans hbound (mul_le_mul_of_nonneg_right hpow (assignmentCost_nonneg inst cust o))

end Core

/-! ### Intrinsic Arc-Length Distance Helpers on `AddCircle` -/

/-- Exact arc-length norm of `(a : AddCircle L)` for `0 ≤ a ≤ L` and `0 < L`. -/
theorem addCircle_norm_coe_eq_min {L a : ℝ} (hL : 0 < L) (ha0 : 0 ≤ a) (haL : a ≤ L) :
    ‖(a : AddCircle L)‖ = min a (L - a) := by
  have hLne : L ≠ 0 := hL.ne'
  by_cases hhalf : a ≤ L / 2
  · have habs : |a| ≤ |L| / 2 := by
      rw [abs_of_nonneg ha0, abs_of_pos hL]
      exact hhalf
    rw [(AddCircle.norm_coe_eq_abs_iff L hLne).mpr habs, abs_of_nonneg ha0, min_eq_left]
    linarith
  · push Not at hhalf
    have hcoe : (a : AddCircle L) = ((a - L : ℝ) : AddCircle L) := by
      rw [QuotientAddGroup.eq]
      refine ⟨-1, ?_⟩
      simp
      ring
    rw [hcoe]
    have habs : |a - L| ≤ |L| / 2 := by
      rw [abs_of_nonpos (by linarith), abs_of_pos hL]
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff L hLne).mpr habs, abs_of_nonpos (by linarith), min_eq_right]
    · ring
    · linarith

/-- Exact arc-length distance between `(x : AddCircle L)` and `(y : AddCircle L)` when
`0 ≤ x - y ≤ L` and `0 < L`. -/
theorem addCircle_dist_coe_eq_min {L x y : ℝ} (hL : 0 < L)
    (h0 : 0 ≤ x - y) (hL' : x - y ≤ L) :
    dist (x : AddCircle L) (y : AddCircle L) = min (x - y) (L - (x - y)) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact addCircle_norm_coe_eq_min hL h0 hL'

/-- Exact arc-length distance between `(x : AddCircle L)` and `(y : AddCircle L)` when
`|x - y| ≤ L / 2` and `0 < L`. -/
theorem addCircle_dist_coe_eq_abs {L x y : ℝ} (hL : 0 < L) (habs : |x - y| ≤ L / 2) :
    dist (x : AddCircle L) (y : AddCircle L) = |x - y| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  refine (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr ?_
  rwa [abs_of_pos hL]

end Papers.arxiv_2504_04556
