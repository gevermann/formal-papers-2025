module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Capacitated Partition Vertex Cover and Partition Edge Cover

This module defines the combinatorial optimization problems and linear programming relaxations
studied in R. Dabas, S. Khuller, and E. Rivkin, *Capacitated Partition Vertex Cover and
Partition Edge Cover* (`arXiv:2512.17844`):

## Main definitions

- `CPVCInstance`, `CPVCSolution`: Capacitated Partition Vertex Cover (C-PVC) on a Mathlib
  `Hypergraph V` (`def:cpvc`, `main.tex:163-176`), with soft-capacitated and hard-capacitated
  feasibility structures (`IsSoftFeasibleSol`, `IsHardFeasibleSol`), objective costs, and
  optimal values (`softOpt`, `hardOpt`).
- `IsFracFeasible`, `IsLPMFeasible`, `IsHardLPFeasible`: the fractional LP relaxations
  corresponding to `IP-SC` (`main.tex:232-240`), `LP-M` (`main.tex:244-253`), and the
  hard-capacitated LP (`main.tex:392-401`).
- `WPECInstance`, `WBMInstance`, `WeightedGraph`, `BMatchingInstance`: Weighted Partition
  Edge Cover (`main.tex:206-208`), Weighted Budgeted Matching (`main.tex:602-604`),
  maximum-weight matching, and degree-constrained `b`-matching (`f`-factor) on Mathlib
  `SimpleGraph V`.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset

/-! ### Capacitated Partition Vertex Cover (C-PVC) -/

/-- An instance of the **Capacitated Partition Vertex Cover (C-PVC)** problem on a hypergraph
`H = (V, E)` (`def:cpvc`, `main.tex:163-176`), with nonnegative vertex weights `w : V → ℝ`,
positive integer capacities `k : V → ℕ`, a partition of `E(H)` into `ω` groups, and group
coverage requirements `ρ : Fin ω → ℕ`. -/
structure CPVCInstance (V : Type*) (ω : ℕ) where
  /-- Underlying hypergraph `H = (V, E)`. -/
  H : Hypergraph V
  /-- Every element of `V` is a vertex of `H`. -/
  vertexSet_eq : H.vertexSet = Set.univ
  /-- Every hyperedge of `H` is nonempty. -/
  nonempty_edges : H.HasNonemptyEdges
  /-- Vertex weight function `w : V → ℝ`. -/
  weight : V → ℝ
  /-- Vertex weights are nonnegative. -/
  weight_nonneg : ∀ v, 0 ≤ weight v
  /-- Vertex capacity function `k : V → ℕ`. -/
  cap : V → ℕ
  /-- Vertex capacities are strictly positive (`k_v ∈ ℤ^+`). -/
  cap_pos : ∀ v, 0 < cap v
  /-- Partition assignment mapping each hyperedge to its group in `Fin ω`. -/
  group : Set V → Fin ω
  /-- Required number of covered hyperedges `ρ_g` in each group `g`. -/
  req : Fin ω → ℕ

/-- A combinatorial solution to C-PVC (`def:cpvc`, `main.tex:167-175`): integer copy counts
`x : V → ℕ`, a covered edge set `covered ⊆ E(H)`, and a partial assignment
`assign : Set V → Option V` sending each covered edge `e ∈ covered` to `some v` with `v ∈ e`. -/
@[ext]
structure CPVCSolution (V : Type*) where
  /-- Integer copy multiplicity `x_v ∈ ℕ` for each vertex `v`. -/
  x : V → ℕ
  /-- Subset `E' ⊆ E(H)` of covered hyperedges. -/
  covered : Set (Set V)
  /-- Partial assignment `φ : E' → V` represented as `Set V → Option V`. -/
  assign : Set V → Option V

namespace CPVCInstance

variable {V : Type*} {ω : ℕ}

/-- The rank `f = max_{e ∈ E} |e|` of the underlying hypergraph `H`. -/
noncomputable def rank (I : CPVCInstance V ω) : ℕ :=
  I.H.maxRank

/-- The finite set of hyperedges of `I` when `V` is finite. -/
noncomputable def edgeFinset [Fintype V] (I : CPVCInstance V ω) : Finset (Set V) :=
  (Hypergraph.finite_edgeSet_of_finite_vertexSet (H := I.H) (Set.toFinite _)).toFinset

/-- Hyperedges of `I` belonging to group `g : Fin ω`. -/
noncomputable def groupEdges [Fintype V] (I : CPVCInstance V ω) (g : Fin ω) : Finset (Set V) :=
  I.edgeFinset.filter fun e ↦ I.group e = g

/-- Hyperedges of `I` incident to vertex `v : V`. -/
noncomputable def incEdges [Fintype V] (I : CPVCInstance V ω) (v : V) : Finset (Set V) := by
  classical exact I.edgeFinset.filter fun e ↦ v ∈ e

@[simp]
theorem mem_edgeFinset [Fintype V] (I : CPVCInstance V ω) {e : Set V} :
    e ∈ I.edgeFinset ↔ e ∈ I.H.edgeSet :=
  Set.Finite.mem_toFinset _

@[simp]
theorem mem_groupEdges [Fintype V] (I : CPVCInstance V ω) {g : Fin ω} {e : Set V} :
    e ∈ I.groupEdges g ↔ e ∈ I.H.edgeSet ∧ I.group e = g := by
  simp [groupEdges]

@[simp]
theorem mem_incEdges [Fintype V] (I : CPVCInstance V ω) {v : V} {e : Set V} :
    e ∈ I.incEdges v ↔ e ∈ I.H.edgeSet ∧ v ∈ e := by
  classical
  simp [incEdges]

theorem card_le_rank [Finite V] (I : CPVCInstance V ω) {e : Set V} (he : e ∈ I.H.edgeSet) :
    e.ncard ≤ I.rank :=
  Hypergraph.le_maxRank_of_mem
    (Hypergraph.finite_edgeSet_of_finite_vertexSet (H := I.H) (Set.toFinite _)) he

theorem rank_le_of_forall_card_le (I : CPVCInstance V ω) {r : ℕ}
    (hne : I.H.edgeSet.Nonempty) (h : ∀ e ∈ I.H.edgeSet, e.ncard ≤ r) : I.rank ≤ r := by
  obtain ⟨e0, he0⟩ := hne
  exact csSup_le ⟨e0.ncard, e0, he0, rfl⟩ fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ h e he

theorem one_le_rank_of_nonempty [Finite V] (I : CPVCInstance V ω)
    (hne : I.H.edgeSet.Nonempty) : 1 ≤ I.rank := by
  obtain ⟨e, he⟩ := hne
  have hpos : 0 < e.ncard := (Set.ncard_pos (Set.toFinite e)).2 (I.nonempty_edges e he)
  exact hpos.trans_le (I.card_le_rank he)

/-- Whether `sol` is a feasible **soft-capacitated** C-PVC solution (`def:cpvc`). -/
structure IsSoftFeasibleSol (I : CPVCInstance V ω) (sol : CPVCSolution V) : Prop where
  /-- Every covered edge belongs to `E(H)`. -/
  covered_subset : sol.covered ⊆ I.H.edgeSet
  /-- Valid assignment: every covered edge is assigned to one of its vertices. -/
  valid_assign : ∀ e ∈ sol.covered, ∃ v ∈ e, sol.assign e = some v
  /-- Capacity constraint: at most `x_v · k_v` edges assigned to each vertex `v`. -/
  cap_bound : ∀ v : V, {e ∈ sol.covered | sol.assign e = some v}.ncard ≤ sol.x v * I.cap v
  /-- Partition constraint: at least `ρ_g` edges covered from each group `E_g`. -/
  partition_bound : ∀ g : Fin ω, I.req g ≤ {e ∈ sol.covered | I.group e = g}.ncard

/-- Whether `sol` is a feasible **hard-capacitated** C-PVC solution (`x_v ∈ {0, 1}`). -/
structure IsHardFeasibleSol (I : CPVCInstance V ω) (sol : CPVCSolution V) : Prop where
  /-- Underlying soft-capacitated feasibility. -/
  soft : I.IsSoftFeasibleSol sol
  /-- Hard capacity bound `x_v ∈ {0, 1}`. -/
  le_one : ∀ v : V, sol.x v ≤ 1

/-- Whether `I` admits at least one feasible soft-capacitated solution. -/
@[expose] def IsSoftFeasible (I : CPVCInstance V ω) : Prop :=
  ∃ sol, I.IsSoftFeasibleSol sol

/-- Whether `I` admits at least one feasible hard-capacitated solution. -/
@[expose] def IsHardFeasible (I : CPVCInstance V ω) : Prop :=
  ∃ sol, I.IsHardFeasibleSol sol

/-- Whether `I` is unweighted (`w_v = 1` for every vertex `v`). -/
@[expose] def IsUnweighted (I : CPVCInstance V ω) : Prop :=
  ∀ v : V, I.weight v = 1

/-- Objective cost `∑_{v ∈ V} w_v x_v` of an integer copy vector `x : V → ℕ`. -/
@[expose] def cost [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) : ℝ :=
  ∑ v : V, I.weight v * (x v : ℝ)

/-- Objective cost `∑_{v ∈ V} w_v x_v` of a fractional copy vector `x : V → ℝ`. -/
@[expose] def fracCost [Fintype V] (I : CPVCInstance V ω) (x : V → ℝ) : ℝ :=
  ∑ v : V, I.weight v * x v

theorem cost_eq_sum [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    I.cost x = ∑ v : V, I.weight v * (x v : ℝ) :=
  rfl

theorem fracCost_eq_sum [Fintype V] (I : CPVCInstance V ω) (x : V → ℝ) :
    I.fracCost x = ∑ v : V, I.weight v * x v :=
  rfl

theorem fracCost_const_mul [Fintype V] (I : CPVCInstance V ω) (c : ℝ) (x : V → ℝ) :
    I.fracCost (fun v ↦ c * x v) = c * I.fracCost x := by
  simp only [fracCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem cost_nonneg [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) : 0 ≤ I.cost x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (I.weight_nonneg v) (Nat.cast_nonneg _)

theorem fracCost_nonneg [Fintype V] (I : CPVCInstance V ω) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ I.fracCost x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (I.weight_nonneg v) (hx v)

theorem cost_eq_fracCost [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    I.cost x = I.fracCost (fun v ↦ (x v : ℝ)) := by rfl

theorem cost_eq_sum_of_unweighted [Fintype V] (I : CPVCInstance V ω)
    (hu : I.IsUnweighted) (x : V → ℕ) :
    I.cost x = (∑ v : V, x v : ℕ) := by
  have hw : ∀ v, I.weight v = 1 := hu
  simp only [cost, hw, one_mul, Nat.cast_sum]

/-- Optimal cost of soft-capacitated C-PVC (`sInf` of feasible costs; attained whenever
`I.IsSoftFeasible` on finite `V`). -/
noncomputable def softOpt [Fintype V] (I : CPVCInstance V ω) : ℝ :=
  sInf {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧ I.cost sol.x = c}

/-- Optimal cost of hard-capacitated C-PVC (`sInf` of feasible costs; attained whenever
`I.IsHardFeasible` on finite `V`). -/
noncomputable def hardOpt [Fintype V] (I : CPVCInstance V ω) : ℝ :=
  sInf {c : ℝ | ∃ sol, I.IsHardFeasibleSol sol ∧ I.cost sol.x = c}

/-- Capping every vertex multiplicity `x_v` at `|E(H)|` preserves soft feasibility and never
increases cost. -/
theorem exists_softFeasibleSol_le_card_edges [Fintype V] (I : CPVCInstance V ω)
    {sol : CPVCSolution V} (hsol : I.IsSoftFeasibleSol sol) :
    ∃ sol', I.IsSoftFeasibleSol sol' ∧
      (∀ v, sol'.x v ≤ I.edgeFinset.card) ∧ I.cost sol'.x ≤ I.cost sol.x := by
  refine ⟨⟨fun v ↦ min (sol.x v) I.edgeFinset.card, sol.covered, sol.assign⟩, ?_,
    fun v ↦ min_le_right _ _, ?_⟩
  · refine ⟨hsol.covered_subset, hsol.valid_assign, fun v ↦ ?_, hsol.partition_bound⟩
    dsimp only
    rcases le_total (sol.x v) I.edgeFinset.card with hle | hle
    · simpa [min_eq_left hle] using hsol.cap_bound v
    · rw [min_eq_right hle]
      have hsub : {e ∈ sol.covered | sol.assign e = some v} ⊆ (I.edgeFinset : Set (Set V)) := by
        intro e he
        exact (I.mem_edgeFinset).2 (hsol.covered_subset he.1)
      have hcard : {e ∈ sol.covered | sol.assign e = some v}.ncard ≤ I.edgeFinset.card := by
        calc {e ∈ sol.covered | sol.assign e = some v}.ncard
            ≤ (I.edgeFinset : Set (Set V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = I.edgeFinset.card := Set.ncard_coe_finset _
      exact hcard.trans (Nat.le_mul_of_pos_right _ (I.cap_pos v))
  · exact Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left (sol.x v) I.edgeFinset.card)
        (I.weight_nonneg v)

/-- Every feasible soft-capacitated C-PVC instance on a finite vertex set attains its optimum. -/
theorem exists_softOpt_attained [Fintype V] (I : CPVCInstance V ω) (hfeas : I.IsSoftFeasible) :
    ∃ sol, I.IsSoftFeasibleSol sol ∧ I.cost sol.x = I.softOpt := by
  classical
  let m := I.edgeFinset.card
  let box : Finset (V → Fin (m + 1)) := Finset.univ
  let S : Finset (V → Fin (m + 1)) :=
    box.filter fun f ↦ ∃ sol, I.IsSoftFeasibleSol sol ∧ sol.x = fun v ↦ (f v).val
  obtain ⟨sol₀, hsol₀⟩ := hfeas
  obtain ⟨sol₁, hsol₁, hle₁, _⟩ := I.exists_softFeasibleSol_le_card_edges hsol₀
  have hSne : S.Nonempty := by
    refine ⟨fun v ↦ ⟨sol₁.x v, Nat.lt_succ_of_le (hle₁ v)⟩, ?_⟩
    simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sol₁, hsol₁, rfl⟩
  obtain ⟨fstar, hfstar_mem, hfstar_min⟩ :=
    Finset.exists_min_image S (fun f ↦ I.cost (fun v ↦ (f v).val)) hSne
  simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and] at hfstar_mem
  obtain ⟨solstar, hsolstar, hxstar⟩ := hfstar_mem
  refine ⟨solstar, hsolstar, ?_⟩
  have hle_all : ∀ c ∈ {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧ I.cost sol.x = c},
      I.cost solstar.x ≤ c := by
    rintro c ⟨sol, hsol, rfl⟩
    obtain ⟨sol', hsol', hle', hcost'⟩ := I.exists_softFeasibleSol_le_card_edges hsol
    let f' : V → Fin (m + 1) := fun v ↦ ⟨sol'.x v, Nat.lt_succ_of_le (hle' v)⟩
    have hf' : f' ∈ S := by
      simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨sol', hsol', rfl⟩
    have hmin := hfstar_min f' hf'
    rw [← hxstar] at hmin
    exact hmin.trans hcost'
  exact le_antisymm
    (le_csInf ⟨I.cost solstar.x, solstar, hsolstar, rfl⟩ hle_all)
    (csInf_le ⟨I.cost solstar.x, hle_all⟩ ⟨solstar, hsolstar, rfl⟩)

/-- Every feasible soft-capacitated solution has cost at least `I.softOpt`. -/
theorem softOpt_le_cost [Fintype V] (I : CPVCInstance V ω) {sol : CPVCSolution V}
    (hsol : I.IsSoftFeasibleSol sol) : I.softOpt ≤ I.cost sol.x := by
  refine csInf_le ?_ ⟨sol, hsol, rfl⟩
  exact ⟨0, fun _ ⟨s, _, hc⟩ ↦ hc ▸ I.cost_nonneg s.x⟩

/-- Every feasible hard-capacitated C-PVC instance on a finite vertex set attains its optimum. -/
theorem exists_hardOpt_attained [Fintype V] (I : CPVCInstance V ω) (hfeas : I.IsHardFeasible) :
    ∃ sol, I.IsHardFeasibleSol sol ∧ I.cost sol.x = I.hardOpt := by
  classical
  let box : Finset (V → Fin 2) := Finset.univ
  let S : Finset (V → Fin 2) :=
    box.filter fun f ↦ ∃ sol, I.IsHardFeasibleSol sol ∧ sol.x = fun v ↦ (f v).val
  obtain ⟨sol₀, hsol₀⟩ := hfeas
  have hSne : S.Nonempty := by
    refine ⟨fun v ↦ ⟨sol₀.x v, Nat.lt_succ_of_le (hsol₀.le_one v)⟩, ?_⟩
    simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sol₀, hsol₀, rfl⟩
  obtain ⟨fstar, hfstar_mem, hfstar_min⟩ :=
    Finset.exists_min_image S (fun f ↦ I.cost (fun v ↦ (f v).val)) hSne
  simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and] at hfstar_mem
  obtain ⟨solstar, hsolstar, hxstar⟩ := hfstar_mem
  refine ⟨solstar, hsolstar, ?_⟩
  have hle_all : ∀ c ∈ {c : ℝ | ∃ sol, I.IsHardFeasibleSol sol ∧ I.cost sol.x = c},
      I.cost solstar.x ≤ c := by
    rintro c ⟨sol, hsol, rfl⟩
    let f' : V → Fin 2 := fun v ↦ ⟨sol.x v, Nat.lt_succ_of_le (hsol.le_one v)⟩
    have hf' : f' ∈ S := by
      simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨sol, hsol, rfl⟩
    have hmin := hfstar_min f' hf'
    rw [← hxstar] at hmin
    exact hmin
  exact le_antisymm
    (le_csInf ⟨I.cost solstar.x, solstar, hsolstar, rfl⟩ hle_all)
    (csInf_le ⟨I.cost solstar.x, hle_all⟩ ⟨solstar, hsolstar, rfl⟩)

/-- Every feasible hard-capacitated solution has cost at least `I.hardOpt`. -/
theorem hardOpt_le_cost [Fintype V] (I : CPVCInstance V ω) {sol : CPVCSolution V}
    (hsol : I.IsHardFeasibleSol sol) : I.hardOpt ≤ I.cost sol.x := by
  refine csInf_le ?_ ⟨sol, hsol, rfl⟩
  exact ⟨0, fun _ ⟨s, _, hc⟩ ↦ hc ▸ I.cost_nonneg s.x⟩

/-! ### Linear Programming Relaxations (`IP-SC`, `LP-M`, Hard-Capacitated LP) -/

/-- The base fractional LP relaxation of C-PVC (`IP-SC` relaxation, `main.tex:232-240`).
For convenience of summation, `y e v` is normalized to `0` whenever `e ∉ E(H)` or `v ∉ e`. -/
structure IsFracFeasible [Fintype V] (I : CPVCInstance V ω)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop where
  /-- Nonnegativity of vertex variables `x_v ≥ 0`. -/
  x_nonneg : ∀ v, 0 ≤ x v
  /-- Nonnegativity of assignment variables `y_{e, v} ≥ 0`. -/
  y_nonneg : ∀ e v, 0 ≤ y e v
  /-- Normalization: `y_{e, v} = 0` outside incident pairs `v ∈ e ∈ E(H)`. -/
  y_zero : ∀ e v, (e ∉ I.H.edgeSet ∨ v ∉ e) → y e v = 0
  /-- Edge coverage bound `∑_{v ∈ e} y_{e, v} ≤ 1`. -/
  edge_sum_le : ∀ e ∈ I.H.edgeSet, ∑ v : V, y e v ≤ 1
  /-- Partition coverage requirement `∑_{e ∈ E_g} ∑_{v ∈ e} y_{e, v} ≥ ρ_g`. -/
  group_cov : ∀ g : Fin ω, (I.req g : ℝ) ≤ ∑ e ∈ I.groupEdges g, ∑ v : V, y e v
  /-- Vertex capacity constraint `∑_{e ∈ δ(v)} y_{e, v} ≤ k_v x_v`. -/
  cap_le : ∀ v : V, ∑ e ∈ I.edgeFinset, y e v ≤ (I.cap v : ℝ) * x v
  /-- Coupling constraint `y_{e, v} ≤ x_v`. -/
  y_le_x : ∀ e ∈ I.H.edgeSet, ∀ v ∈ e, y e v ≤ x v

/-- The set `V_∞` of vertices disallowed by a guess `V_ω`: vertices outside `V_ω` whose weight
strictly exceeds the weight of some vertex in `V_ω` (`main.tex:242`). -/
@[expose] def forbidden (I : CPVCInstance V ω) (Vω : Finset V) : Set V :=
  {v : V | v ∉ Vω ∧ ∃ u ∈ Vω, I.weight u < I.weight v}

theorem mem_forbidden (I : CPVCInstance V ω) {Vω : Finset V} {v : V} :
    v ∈ I.forbidden Vω ↔ v ∉ Vω ∧ ∃ u ∈ Vω, I.weight u < I.weight v :=
  Iff.rfl

/-- Feasibility for the modified linear program `LP-M` (`main.tex:244-253`) associated with a
guessed vertex subset `V_ω`. -/
structure IsLPMFeasible [Fintype V] (I : CPVCInstance V ω) (Vω : Finset V)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop where
  /-- Base fractional C-PVC feasibility. -/
  frac : I.IsFracFeasible x y
  /-- Guessed vertices satisfy `x_{v'} ≥ 1`. -/
  one_le_guessed : ∀ v ∈ Vω, 1 ≤ x v
  /-- Forbidden vertices satisfy `x_v = 0`. -/
  zero_forbidden : ∀ v ∈ I.forbidden Vω, x v = 0

/-- Feasibility for the hard-capacitated initial LP relaxation (`main.tex:392-401`). -/
structure IsHardLPFeasible [Fintype V] (I : CPVCInstance V ω)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop where
  /-- Base fractional C-PVC feasibility. -/
  frac : I.IsFracFeasible x y
  /-- Hard capacity upper bound `x_v ≤ 1`. -/
  x_le_one : ∀ v : V, x v ≤ 1

/-- Binary edge-to-vertex assignment indicator: `1` if `e ∈ sol.covered` and
`sol.assign e = some v`, else `0`. -/
noncomputable def assignIndicator (sol : CPVCSolution V) (e : Set V) (v : V) : ℝ := by
  classical exact if e ∈ sol.covered ∧ sol.assign e = some v then 1 else 0

theorem assignIndicator_zero_or_one (sol : CPVCSolution V) (e : Set V) (v : V) :
    assignIndicator sol e v = 0 ∨ assignIndicator sol e v = 1 := by
  classical
  dsimp only [assignIndicator]
  split_ifs <;> simp

/-- Every combinatorial soft-capacitated C-PVC solution embeds into a feasible fractional LP
solution of identical cost. -/
theorem isFracFeasible_of_softSol [Fintype V] (I : CPVCInstance V ω)
    {sol : CPVCSolution V} (hsol : I.IsSoftFeasibleSol sol) :
    let x : V → ℝ := fun v ↦ (sol.x v : ℝ)
    I.IsFracFeasible x (assignIndicator sol) ∧ I.fracCost x = I.cost sol.x := by
  classical
  have hy_eq (e : Set V) (v : V) :
      assignIndicator sol e v = if e ∈ sol.covered ∧ sol.assign e = some v then 1 else 0 := by
    simp [assignIndicator]
  refine ⟨⟨fun v ↦ Nat.cast_nonneg _, fun e v ↦ by rw [hy_eq]; split_ifs <;> norm_num,
    ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro e v h
    rw [hy_eq]
    split_ifs with hc
    · rcases h with he | hv
      · exact absurd (hsol.covered_subset hc.1) he
      · obtain ⟨u, hue, hu⟩ := hsol.valid_assign e hc.1
        rw [hc.2] at hu
        injection hu with hvu
        exact absurd (hvu ▸ hue) hv
    · rfl
  · intro e _
    simp_rw [hy_eq]
    by_cases he : e ∈ sol.covered
    · obtain ⟨u, _, hu⟩ := hsol.valid_assign e he
      rw [Finset.sum_eq_single u]
      · simp [he, hu]
      · intro v _ hv; simp [he, hu, Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [he]
  · intro g
    simp_rw [hy_eq]
    have hsum : ∑ e ∈ I.groupEdges g,
        ∑ v : V, (if e ∈ sol.covered ∧ sol.assign e = some v then (1 : ℝ) else 0) =
        ((I.groupEdges g).filter fun e ↦ e ∈ sol.covered).card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ sol.covered
      · obtain ⟨u, _, hu⟩ := hsol.valid_assign e he
        rw [ite_eq_left he, Finset.sum_eq_single u]
        · simp [he, hu]
        · intro v _ hv; simp [he, hu, Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [he]
    rw [hsum]
    have hset : ({e ∈ sol.covered | I.group e = g} : Set (Set V)) =
        (((I.groupEdges g).filter fun e ↦ e ∈ sol.covered) : Set (Set V)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_groupEdges]
      exact ⟨fun ⟨hc, hg⟩ ↦ ⟨⟨hsol.covered_subset hc, hg⟩, hc⟩, fun ⟨⟨_, hg⟩, hc⟩ ↦ ⟨hc, hg⟩⟩
    have hncard := hsol.partition_bound g
    rw [hset, Set.ncard_coe_finset] at hncard
    exact_mod_cast hncard
  · intro v
    simp_rw [hy_eq]
    have hsum : ∑ e ∈ I.edgeFinset,
        (if e ∈ sol.covered ∧ sol.assign e = some v then (1 : ℝ) else 0) =
        (I.edgeFinset.filter fun e ↦ e ∈ sol.covered ∧ sol.assign e = some v).card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hsum]
    have hset : ({e ∈ sol.covered | sol.assign e = some v} : Set (Set V)) =
        ((I.edgeFinset.filter fun e ↦ e ∈ sol.covered ∧ sol.assign e = some v) : Set (Set V)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
      exact ⟨fun ⟨hc, ha⟩ ↦ ⟨hsol.covered_subset hc, hc, ha⟩, fun ⟨_, hc, ha⟩ ↦ ⟨hc, ha⟩⟩
    have hncard := hsol.cap_bound v
    rw [hset, Set.ncard_coe_finset] at hncard
    have hcast : ((I.edgeFinset.filter fun e ↦ e ∈ sol.covered ∧ sol.assign e = some v).card : ℝ) ≤
        ((sol.x v * I.cap v : ℕ) : ℝ) := by exact_mod_cast hncard
    rw [Nat.cast_mul, mul_comm] at hcast
    exact hcast
  · intro e _ v _
    rw [hy_eq]
    split_ifs with hc
    · have hpos : 0 < sol.x v * I.cap v := by
        have hmem : e ∈ {e' ∈ sol.covered | sol.assign e' = some v} := hc
        have hcard : 0 < {e' ∈ sol.covered | sol.assign e' = some v}.ncard :=
          (Set.ncard_pos (Set.toFinite _)).2 ⟨e, hmem⟩
        exact hcard.trans_le (hsol.cap_bound v)
      have hxv : 1 ≤ sol.x v := Nat.pos_of_mul_pos_right hpos
      exact_mod_cast hxv
    · exact Nat.cast_nonneg _

/-- Every combinatorial hard-capacitated C-PVC solution embeds into a feasible hard-LP solution
of identical cost. -/
theorem isHardLPFeasible_of_hardSol [Fintype V] (I : CPVCInstance V ω)
    {sol : CPVCSolution V} (hsol : I.IsHardFeasibleSol sol) :
    let x : V → ℝ := fun v ↦ (sol.x v : ℝ)
    I.IsHardLPFeasible x (assignIndicator sol) ∧ I.fracCost x = I.cost sol.x := by
  have h := I.isFracFeasible_of_softSol hsol.soft
  exact ⟨⟨h.1, fun v ↦ by exact_mod_cast hsol.le_one v⟩, h.2⟩

end CPVCInstance

/-! ### Weighted Partition Edge Cover, Weighted Budgeted Matching, and `b`-Matching -/

/-- A simple graph equipped with nonnegative edge weights `p : Sym2 V → ℝ`. -/
structure WeightedGraph (V : Type*) where
  /-- Underlying simple graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- Edge weight function `p : Sym2 V → ℝ`. -/
  weight : Sym2 V → ℝ
  /-- Edge weights are nonnegative on edges of `G`. -/
  weight_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ weight e

/-- An instance of **Weighted Partition Edge Cover (W-PEC)** (`main.tex:206-208`) or
**Weighted Budgeted Matching (WBM)** (`main.tex:602-604`): a weighted graph `G = (V, E)`,
a vertex partition into `ω` groups, and group coverage/matching thresholds `ρ_g`. -/
structure PartitionGraphInstance (V : Type*) (ω : ℕ) extends WeightedGraph V where
  /-- Group assignment partitioning the vertex set `V` into `ω` groups. -/
  group : V → Fin ω
  /-- Required number of covered/matched vertices `ρ_g` from each group `V_g`. -/
  req : Fin ω → ℕ

/-- An instance of Weighted Partition Edge Cover (`main.tex:206-208`). -/
abbrev WPECInstance (V : Type*) (ω : ℕ) := PartitionGraphInstance V ω

/-- An instance of Weighted Budgeted Matching (`main.tex:602-604`). -/
abbrev WBMInstance (V : Type*) (ω : ℕ) := PartitionGraphInstance V ω

/-- A degree-bounded subgraph (`b`-matching / upper `f`-factor) instance (`main.tex:778-779`):
a weighted simple graph `H` together with a degree upper bound `cap u` on every vertex `u`. -/
structure BMatchingInstance (V : Type*) where
  /-- Underlying simple graph `H`. -/
  G : SimpleGraph V
  /-- Edge weights `p^H : Sym2 V → ℝ` (arbitrary reals, including `2M - p_e` and `M`). -/
  weight : Sym2 V → ℝ
  /-- Degree upper bound `b(u)` on each vertex `u`. -/
  cap : V → ℕ

section GraphMatchingDefs

variable {V : Type*}

/-- The set of vertices incident to at least one edge in an edge finset `F`. -/
@[expose] def coveredVertices [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

@[simp]
theorem mem_coveredVertices [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    v ∈ coveredVertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [coveredVertices]

/-- The degree of vertex `v` in an edge finset `F`: the number of edges in `F` incident to `v`. -/
@[expose] def edgeDeg [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (F.filter fun e ↦ v ∈ e).card

theorem edgeDeg_eq_card_filter [DecidableEq V] (F : Finset (Sym2 V)) (v : V) :
    edgeDeg F v = (F.filter fun e ↦ v ∈ e).card :=
  rfl

@[simp]
theorem edgeDeg_empty [DecidableEq V] (v : V) : edgeDeg (∅ : Finset (Sym2 V)) v = 0 := by
  simp [edgeDeg]

theorem edgeDeg_pos_iff [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    0 < edgeDeg F v ↔ v ∈ coveredVertices F := by
  simp only [edgeDeg, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, mem_coveredVertices]

theorem edgeDeg_eq_zero_iff [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    edgeDeg F v = 0 ↔ v ∉ coveredVertices F := by
  rw [← edgeDeg_pos_iff]
  omega

theorem edgeDeg_erase_of_mem [DecidableEq V] {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F)
    (v : V) : edgeDeg (F.erase e) v = if v ∈ e then edgeDeg F v - 1 else edgeDeg F v := by
  simp only [edgeDeg]
  by_cases hv : v ∈ e
  · rw [ite_eq_left hv]
    have hfilt : (F.erase e).filter (fun e' ↦ v ∈ e') = (F.filter fun e' ↦ v ∈ e').erase e := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨he, hv⟩)]
  · rw [ite_eq_right hv]
    congr 1
    ext e'
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h ↦ hv (h ▸ h2), h1⟩, h2⟩

theorem edgeDeg_le_of_subset [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)} (hsub : F₁ ⊆ F₂) (v : V) :
    edgeDeg F₁ v ≤ edgeDeg F₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- The finite edge set of a simple graph `G` on a finite vertex type. -/
noncomputable def edgeFinsetOf [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset

theorem mem_edgeFinsetOf [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFinsetOf G ↔ e ∈ G.edgeSet := by
  classical simp [edgeFinsetOf]

theorem edgeFinsetOf_eq_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeFinsetOf G = G.edgeFinset := by
  ext e; simp [mem_edgeFinsetOf]

/-- An edge finset `M` is a **matching** in `G` if `M ⊆ E(G)` and every vertex has degree at
most `1` in `M`. -/
structure IsEdgeMatching [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop where
  /-- Every edge in `M` is an edge of `G`. -/
  subset_edges : ∀ e ∈ M, e ∈ G.edgeSet
  /-- Every vertex is incident to at most one edge in `M`. -/
  deg_le_one : ∀ v : V, edgeDeg M v ≤ 1

/-- The subgraph of `G` spanned by an edge finset `M ⊆ E(G)` (vertex set = endpoints of `M`). -/
def subgraphOfEdges {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet) : G.Subgraph where
  verts := {v : V | ∃ e ∈ M, v ∈ e}
  Adj u v := s(u, v) ∈ M
  adj_sub {u v} h := by simpa [SimpleGraph.mem_edgeSet] using hM s(u, v) h
  edge_vert {u v} h := ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- Equivalence between `IsEdgeMatching G M` and Mathlib's canonical
`SimpleGraph.Subgraph.IsMatching` on `subgraphOfEdges`. -/
theorem isEdgeMatching_iff_subgraph_isMatching [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hsub : ∀ e ∈ M, e ∈ G.edgeSet) :
    IsEdgeMatching G M ↔ (subgraphOfEdges hsub).IsMatching := by
  constructor
  · rintro ⟨_, hdeg⟩ v hv
    dsimp [subgraphOfEdges] at hv
    rcases hv with ⟨e, he, hve⟩
    rcases Sym2.mem_iff_exists.1 hve with ⟨w, rfl⟩
    refine ⟨w, he, fun w' hw' ↦ ?_⟩
    have hcard := hdeg v
    have hsub2 : ({s(v, w), s(v, w')} : Finset (Sym2 V)) ⊆ M.filter fun e' ↦ v ∈ e' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.2 ⟨he, Sym2.mem_mk_left v w⟩
      · exact Finset.mem_filter.2 ⟨hw', Sym2.mem_mk_left v w'⟩
    have hle : ({s(v, w), s(v, w')} : Finset (Sym2 V)).card ≤ 1 :=
      (Finset.card_le_card hsub2).trans hcard
    by_contra hne
    have hpair_ne : s(v, w) ≠ s(v, w') := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact (G.loopless.irrefl w) (by simpa [SimpleGraph.mem_edgeSet] using hsub s(w, w) he)
    rw [Finset.card_pair hpair_ne] at hle
    omega
  · intro hm
    refine ⟨hsub, fun v ↦ ?_⟩
    rw [edgeDeg, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    rcases Sym2.mem_iff_exists.1 he₁.2 with ⟨w₁, rfl⟩
    rcases Sym2.mem_iff_exists.1 he₂.2 with ⟨w₂, rfl⟩
    have hv : v ∈ (subgraphOfEdges hsub).verts := ⟨s(v, w₁), he₁.1, Sym2.mem_mk_left v w₁⟩
    obtain ⟨w, _, huniq⟩ := hm hv
    have h1 : w₁ = w := huniq w₁ he₁.1
    have h2 : w₂ = w := huniq w₂ he₂.1
    rw [h1, h2]

/-- Total weight of an edge finset `F`. -/
@[expose] def edgeWeight (p : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ F, p e

theorem edgeWeight_eq_sum (p : Sym2 V → ℝ) (F : Finset (Sym2 V)) :
    edgeWeight p F = ∑ e ∈ F, p e :=
  rfl

theorem edgeWeight_union [DecidableEq V] (p : Sym2 V → ℝ) {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint F₁ F₂) :
    edgeWeight p (F₁ ∪ F₂) = edgeWeight p F₁ + edgeWeight p F₂ :=
  Finset.sum_union h

/-- An edge finset `F` is a feasible **Weighted Partition Edge Cover** solution for `I`. -/
structure WPECInstance.IsFeasibleCover [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WPECInstance V ω) (F : Finset (Sym2 V)) : Prop where
  /-- Every selected edge lies in `E(G)`. -/
  subset_edges : ∀ e ∈ F, e ∈ I.G.edgeSet
  /-- At least `ρ_g` vertices of each group `V_g` are covered. -/
  group_cov : ∀ g : Fin ω, I.req g ≤ ((coveredVertices F).filter fun v ↦ I.group v = g).card

/-- Whether `I` admits a feasible Partition Edge Cover. -/
@[expose] def WPECInstance.IsFeasible [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WPECInstance V ω) : Prop :=
  ∃ F, I.IsFeasibleCover F

/-- Whether `F` is a minimum-weight feasible Partition Edge Cover for `I`. -/
structure WPECInstance.IsOptimal [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WPECInstance V ω) (F : Finset (Sym2 V)) : Prop where
  /-- `F` is a feasible cover. -/
  feasible : I.IsFeasibleCover F
  /-- `F` achieves minimum weight among all feasible covers. -/
  min_weight : ∀ F', I.IsFeasibleCover F' → edgeWeight I.weight F ≤ edgeWeight I.weight F'

/-- An edge finset `M` is a feasible **Weighted Budgeted Matching** solution for `I`. -/
structure WBMInstance.IsFeasibleMatching [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WBMInstance V ω) (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a matching in `G`. -/
  matching : IsEdgeMatching I.G M
  /-- At least `ρ_g` vertices of each group `V_g` are matched. -/
  group_cov : ∀ g : Fin ω, I.req g ≤ ((coveredVertices M).filter fun v ↦ I.group v = g).card

/-- Whether `I` admits a feasible Weighted Budgeted Matching. -/
@[expose] def WBMInstance.IsFeasible [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WBMInstance V ω) : Prop :=
  ∃ M, I.IsFeasibleMatching M

/-- Whether `M` is a minimum-weight feasible Weighted Budgeted Matching for `I`. -/
structure WBMInstance.IsOptimal [Fintype V] [DecidableEq V] {ω : ℕ}
    (I : WBMInstance V ω) (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a feasible budgeted matching. -/
  feasible : I.IsFeasibleMatching M
  /-- `M` achieves minimum weight among all feasible budgeted matchings. -/
  min_weight : ∀ M', I.IsFeasibleMatching M' → edgeWeight I.weight M ≤ edgeWeight I.weight M'

/-- Whether `M` is a maximum-weight matching in a simple graph `G` with edge weight `p`. -/
structure IsMaxWeightMatching [DecidableEq V] (G : SimpleGraph V) (p : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) : Prop where
  /-- `M` is a matching in `G`. -/
  matching : IsEdgeMatching G M
  /-- `M` achieves maximum weight among all matchings in `G`. -/
  max_weight : ∀ M', IsEdgeMatching G M' → edgeWeight p M' ≤ edgeWeight p M

/-- Whether an edge finset `F` is a feasible `b`-matching (degree-bounded subgraph) of `B`. -/
structure BMatchingInstance.IsFeasible [DecidableEq V] (B : BMatchingInstance V)
    (F : Finset (Sym2 V)) : Prop where
  /-- Every edge in `F` lies in `E(H)`. -/
  subset_edges : ∀ e ∈ F, e ∈ B.G.edgeSet
  /-- Degree at every vertex `v` is at most `B.cap v`. -/
  deg_le : ∀ v : V, edgeDeg F v ≤ B.cap v

/-- Whether `F` is a maximum-weight `b`-matching of `B`. -/
structure BMatchingInstance.IsOptimal [DecidableEq V] (B : BMatchingInstance V)
    (F : Finset (Sym2 V)) : Prop where
  /-- `F` is a feasible `b`-matching. -/
  feasible : B.IsFeasible F
  /-- `F` achieves maximum weight among all feasible `b`-matchings. -/
  max_weight : ∀ F', B.IsFeasible F' → edgeWeight B.weight F' ≤ edgeWeight B.weight F

end GraphMatchingDefs

end Papers.arxiv_2512_17844
