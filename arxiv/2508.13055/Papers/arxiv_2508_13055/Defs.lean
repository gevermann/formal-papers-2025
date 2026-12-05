module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Weighted Partition Vertex and Edge Cover", arXiv:2508.13055,
   https://arxiv.org/abs/2508.13055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Problem Definitions for Weighted Partition Vertex and Edge Cover

This module defines the four combinatorial optimization and decision problems studied in
Rajni Dabas, Samir Khuller, and Emilie Rivkin, *Weighted Partition Vertex and Edge Cover*
(`arXiv:2508.13055`), together with the natural LP relaxation for WP-PVC and foundational
feasibility, optimality, and LP attainment lemmas.

## Main definitions

* `Papers.arxiv_2508_13055.WPPVCInstance`: Weighted Prize-Collecting Partition Vertex Cover
  (WP-PVC, `main.tex:136-143`), its feasible/optimal covers (`IsFeasibleCover`, `IsOptimalCover`),
  and its natural LP relaxation (`IsLPFeasible`, `lpCost`, `optLP`, `main.tex:202-208`).
* `Papers.arxiv_2508_13055.WPECInstance`: Weighted Partition Edge Cover (W-PEC,
  `main.tex:171-173`) and its feasible/optimal edge covers.
* `Papers.arxiv_2508_13055.WBMInstance`: Weighted Budgeted Matching (`main.tex:402-404`) and
  edge-set matchings (`IsMatchingEdgeSet`), bridged to Mathlib's `SimpleGraph.Subgraph.IsMatching`.
* `Papers.arxiv_2508_13055.WPPECInstance`: Weighted Prize-Collecting Partition Edge Cover
  (WP-PEC, `main.tex:592-597`) over `SimpleGraph` with nonnegative real profits and edge weights.

## Main results

* `Papers.arxiv_2508_13055.WPPVCInstance.exists_optimal_lp`: whenever the WP-PVC LP relaxation
  is feasible, its minimum cost `optLP` is attained by a feasible LP solution (proved via
  `Matrix.exists_isGreatest_of_bddAbove` from `CslibFrontier`).
* `Papers.arxiv_2508_13055.WPPVCInstance.optLP_le_vertexWeight`: the LP optimum lower-bounds
  every feasible integral cover weight.
* `Papers.arxiv_2508_13055.isMatchingEdgeSet_iff_exists_subgraph`: equivalence between finite
  edge-set matchings and Mathlib's `SimpleGraph.Subgraph.IsMatching`.
-/

public section

namespace Papers.arxiv_2508_13055

/-! ### 1. Weighted Prize-Collecting Partition Vertex Cover (WP-PVC) -/

/-- An instance of **Weighted Prize-Collecting Partition Vertex Cover** (WP-PVC,
`main.tex:136-143`): a finite simple graph `G` on vertex type `V`, nonnegative vertex weights `w`,
nonnegative edge profits `p`, a partition of edges into `ω` groups via `group`, and per-group
minimum profit thresholds `ρ`. -/
@[ext]
structure WPPVCInstance (V : Type*) (ω : ℕ) where
  /-- The underlying undirected simple graph. -/
  G : SimpleGraph V
  /-- Nonnegative vertex weight function `w : V → ℝ`. -/
  w : V → ℝ
  /-- Proof that vertex weights are nonnegative. -/
  w_nonneg : ∀ v, 0 ≤ w v
  /-- Nonnegative edge profit function `p : Sym2 V → ℝ`. -/
  p : Sym2 V → ℝ
  /-- Proof that edge profits are nonnegative. -/
  p_nonneg : ∀ e, 0 ≤ p e
  /-- Group assignment partitioning edges into `ω` disjoint color classes `C_1, …, C_ω`. -/
  group : Sym2 V → Fin ω
  /-- Required minimum profit threshold `ρ_g` for each group `g`. -/
  ρ : Fin ω → ℝ
  /-- Proof that profit thresholds are nonnegative. -/
  ρ_nonneg : ∀ g, 0 ≤ ρ g

namespace WPPVCInstance

section Basic

variable {V : Type*} {ω : ℕ}

/-- Whether an edge `e` is covered by a vertex subset `S` (at least one endpoint lies in `S`). -/
def edgeCoveredBy (S : Finset V) (e : Sym2 V) : Prop :=
  ∃ v ∈ S, v ∈ e

/-- Characterization of `edgeCoveredBy`. -/
theorem edgeCoveredBy_iff (S : Finset V) (e : Sym2 V) :
    edgeCoveredBy S e ↔ ∃ v ∈ S, v ∈ e := by rfl

theorem edgeCoveredBy_sym2_iff (S : Finset V) (u v : V) :
    edgeCoveredBy S s(u, v) ↔ u ∈ S ∨ v ∈ S := by
  simp only [edgeCoveredBy, Sym2.mem_iff]
  constructor
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hu | hv)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩

/-- The total vertex weight `∑ v ∈ S, w(v)` of a vertex subset `S`. -/
def vertexWeight (inst : WPPVCInstance V ω) (S : Finset V) : ℝ :=
  ∑ v ∈ S, inst.w v

/-- Sum representation of `vertexWeight`. -/
theorem vertexWeight_eq_sum (inst : WPPVCInstance V ω) (S : Finset V) :
    inst.vertexWeight S = ∑ v ∈ S, inst.w v := by rfl

theorem vertexWeight_nonneg (inst : WPPVCInstance V ω) (S : Finset V) :
    0 ≤ inst.vertexWeight S :=
  Finset.sum_nonneg fun v _ ↦ inst.w_nonneg v

@[simp]
theorem vertexWeight_empty (inst : WPPVCInstance V ω) : inst.vertexWeight ∅ = 0 := by
  simp [vertexWeight]

@[gcongr]
theorem vertexWeight_mono (inst : WPPVCInstance V ω) {S T : Finset V} (hST : S ⊆ T) :
    inst.vertexWeight S ≤ inst.vertexWeight T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ inst.w_nonneg v

theorem vertexWeight_union_le [DecidableEq V] (inst : WPPVCInstance V ω) (S T : Finset V) :
    inst.vertexWeight (S ∪ T) ≤ inst.vertexWeight S + inst.vertexWeight T := by
  have h1 : inst.vertexWeight (S ∪ T) =
      inst.vertexWeight S + ∑ v ∈ T \ S, inst.w v := by
    unfold vertexWeight
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [h1]
  have h2 : ∑ v ∈ T \ S, inst.w v ≤ inst.vertexWeight T :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦ inst.w_nonneg v
  linarith

end Basic

section FiniteGraph

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The set of edges of `inst.G` assigned to group `g`, corresponding to `C_g`. -/
noncomputable def groupEdges (inst : WPPVCInstance V ω) (g : Fin ω) : Finset (Sym2 V) := by
  classical
  exact inst.G.edgeFinset.filter (fun e ↦ inst.group e = g)

theorem mem_groupEdges (inst : WPPVCInstance V ω) {g : Fin ω} {e : Sym2 V} :
    e ∈ inst.groupEdges g ↔ e ∈ inst.G.edgeSet ∧ inst.group e = g := by
  classical
  simp [groupEdges, SimpleGraph.mem_edgeFinset]

/-- Total profit of edges in group `g` covered by `S`. -/
noncomputable def coveredProfit (inst : WPPVCInstance V ω) (S : Finset V) (g : Fin ω) : ℝ := by
  classical
  exact ∑ e ∈ (inst.groupEdges g).filter (edgeCoveredBy S), inst.p e

/-- Sum representation of `coveredProfit`. -/
theorem coveredProfit_eq_sum (inst : WPPVCInstance V ω) (S : Finset V) (g : Fin ω)
    [DecidablePred (edgeCoveredBy S)] :
    inst.coveredProfit S g = ∑ e ∈ (inst.groupEdges g).filter (edgeCoveredBy S), inst.p e := by
  classical
  unfold coveredProfit
  congr 1
  ext e
  simp

/-- Total profit of all edges in group `g`. -/
noncomputable def totalGroupProfit (inst : WPPVCInstance V ω) (g : Fin ω) : ℝ :=
  ∑ e ∈ inst.groupEdges g, inst.p e

/-- Sum representation of `totalGroupProfit`. -/
theorem totalGroupProfit_eq_sum (inst : WPPVCInstance V ω) (g : Fin ω) :
    inst.totalGroupProfit g = ∑ e ∈ inst.groupEdges g, inst.p e := by rfl

theorem coveredProfit_eq_zero_of_forall_not_covered (inst : WPPVCInstance V ω)
    {S : Finset V} {g : Fin ω}
    (h : ∀ e ∈ inst.groupEdges g, ¬ edgeCoveredBy S e) :
    inst.coveredProfit S g = 0 := by
  classical
  rw [coveredProfit_eq_sum]
  have hempty : (inst.groupEdges g).filter (edgeCoveredBy S) = ∅ :=
    Finset.filter_eq_empty_iff.2 h
  rw [hempty, Finset.sum_empty]

theorem coveredProfit_eq_totalGroupProfit_of_forall_covered (inst : WPPVCInstance V ω)
    {S : Finset V} {g : Fin ω}
    (h : ∀ e ∈ inst.groupEdges g, edgeCoveredBy S e) :
    inst.coveredProfit S g = inst.totalGroupProfit g := by
  classical
  rw [coveredProfit_eq_sum, totalGroupProfit_eq_sum, Finset.filter_eq_self.2 h]

theorem coveredProfit_nonneg (inst : WPPVCInstance V ω) (S : Finset V) (g : Fin ω) :
    0 ≤ inst.coveredProfit S g := by
  classical
  exact Finset.sum_nonneg fun e _ ↦ inst.p_nonneg e

@[simp]
theorem coveredProfit_empty (inst : WPPVCInstance V ω) (g : Fin ω) :
    inst.coveredProfit ∅ g = 0 := by
  classical
  unfold coveredProfit
  have h : (inst.groupEdges g).filter (edgeCoveredBy ∅) = ∅ := by
    ext e
    simp [edgeCoveredBy]
  rw [h, Finset.sum_empty]

theorem coveredProfit_le_totalGroupProfit (inst : WPPVCInstance V ω) (S : Finset V) (g : Fin ω) :
    inst.coveredProfit S g ≤ inst.totalGroupProfit g := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ inst.p_nonneg e

@[gcongr]
theorem coveredProfit_mono (inst : WPPVCInstance V ω) {S T : Finset V} (hST : S ⊆ T) (g : Fin ω) :
    inst.coveredProfit S g ≤ inst.coveredProfit T g := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    obtain ⟨heg, v, hvS, hve⟩ := he
    exact ⟨heg, v, hST hvS, hve⟩
  · intro e _ _
    exact inst.p_nonneg e

/-- A vertex subset `S` is a feasible WP-PVC cover iff it achieves profit at least `ρ_g` in every
group `g` (`main.tex:141`). -/
def IsFeasibleCover (inst : WPPVCInstance V ω) (S : Finset V) : Prop :=
  ∀ g : Fin ω, inst.ρ g ≤ inst.coveredProfit S g

/-- Characterization of `IsFeasibleCover`. -/
theorem isFeasibleCover_iff (inst : WPPVCInstance V ω) (S : Finset V) :
    inst.IsFeasibleCover S ↔ ∀ g : Fin ω, inst.ρ g ≤ inst.coveredProfit S g := by rfl

/-- A vertex subset `S` is an optimal WP-PVC cover iff it is feasible and minimizes total vertex
weight among all feasible covers. -/
def IsOptimalCover (inst : WPPVCInstance V ω) (S : Finset V) : Prop :=
  inst.IsFeasibleCover S ∧ ∀ T : Finset V, inst.IsFeasibleCover T →
    inst.vertexWeight S ≤ inst.vertexWeight T

/-- Characterization of `IsOptimalCover`. -/
theorem isOptimalCover_iff (inst : WPPVCInstance V ω) (S : Finset V) :
    inst.IsOptimalCover S ↔
      inst.IsFeasibleCover S ∧ ∀ T : Finset V, inst.IsFeasibleCover T →
        inst.vertexWeight S ≤ inst.vertexWeight T := by rfl

/-- Every feasible WP-PVC instance admits an optimal integral cover (since `Finset V` is finite). -/
theorem exists_optimal_cover (inst : WPPVCInstance V ω)
    (hfeas : ∃ S : Finset V, inst.IsFeasibleCover S) :
    ∃ S : Finset V, inst.IsOptimalCover S := by
  classical
  let feas : Finset (Finset V) := Finset.univ.filter (fun S ↦ inst.IsFeasibleCover S)
  have hne : feas.Nonempty := by
    obtain ⟨S, hS⟩ := hfeas
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := feas.exists_min_image inst.vertexWeight hne
  exact ⟨S, (Finset.mem_filter.1 hSmem).2,
    fun T hT ↦ hSmin T (Finset.mem_filter.2 ⟨Finset.mem_univ T, hT⟩)⟩

/-! #### Natural LP Relaxation for WP-PVC (`main.tex:202-208`) -/

/-- Feasibility of a fractional solution `(x, y)` to the natural WP-PVC LP relaxation
(`main.tex:202-208`). -/
structure IsLPFeasible (inst : WPPVCInstance V ω) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  /-- Group profit constraint `∑_{e ∈ C_g} p(e) x_e ≥ ρ_g` for every group `g`. -/
  group_cov : ∀ g : Fin ω, inst.ρ g ≤ ∑ e ∈ inst.groupEdges g, inst.p e * x e
  /-- Edge coverage constraint `x_{u,v} ≤ y_u + y_v` for every edge `{u, v} ∈ E`. -/
  edge_le : ∀ u v : V, inst.G.Adj u v → x s(u, v) ≤ y u + y v
  /-- Nonnegativity `0 ≤ x_e` on edges of `G`. -/
  x_nonneg : ∀ e ∈ inst.G.edgeSet, 0 ≤ x e
  /-- Upper bound `x_e ≤ 1` on edges of `G`. -/
  x_le_one : ∀ e ∈ inst.G.edgeSet, x e ≤ 1
  /-- Nonnegativity `0 ≤ y_v` on vertices. -/
  y_nonneg : ∀ v : V, 0 ≤ y v
  /-- Upper bound `y_v ≤ 1` on vertices. -/
  y_le_one : ∀ v : V, y v ≤ 1

/-- Objective value `∑ v, w(v) * y_v` of a fractional solution in the WP-PVC LP relaxation. -/
def lpCost (inst : WPPVCInstance V ω) (y : V → ℝ) : ℝ :=
  ∑ v : V, inst.w v * y v

/-- Sum representation of `lpCost`. -/
theorem lpCost_eq_sum (inst : WPPVCInstance V ω) (y : V → ℝ) :
    inst.lpCost y = ∑ v : V, inst.w v * y v := by rfl

theorem lpCost_nonneg (inst : WPPVCInstance V ω) {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) :
    0 ≤ inst.lpCost y :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (inst.w_nonneg v) (hy v)

/-- The optimal value `OPT_LP` of the natural WP-PVC LP relaxation. -/
noncomputable def optLP (inst : WPPVCInstance V ω) : ℝ :=
  sInf {c : ℝ | ∃ x y, inst.IsLPFeasible x y ∧ inst.lpCost y = c}

theorem le_optLP (inst : WPPVCInstance V ω) {c : ℝ}
    (hfeas : ∃ x y, inst.IsLPFeasible x y)
    (h : ∀ x y, inst.IsLPFeasible x y → c ≤ inst.lpCost y) :
    c ≤ inst.optLP := by
  apply le_csInf
  · obtain ⟨x, y, hxy⟩ := hfeas
    exact ⟨inst.lpCost y, x, y, hxy, rfl⟩
  · rintro _ ⟨x, y, hxy, rfl⟩
    exact h x y hxy

/-- Indicator edge assignment for a vertex subset `S`. -/
noncomputable def coverEdgeInd (S : Finset V) (e : Sym2 V) : ℝ := by
  classical
  exact if edgeCoveredBy S e then 1 else 0

/-- Indicator vertex assignment for a vertex subset `S`. -/
noncomputable def coverVertexInd (S : Finset V) (v : V) : ℝ := by
  classical
  exact if v ∈ S then 1 else 0

omit [Fintype V] in
/-- Evaluation of `coverVertexInd`. -/
theorem coverVertexInd_eq_ite (S : Finset V) [DecidablePred (· ∈ S)] (v : V) :
    coverVertexInd S v = if v ∈ S then 1 else 0 := by
  classical
  unfold coverVertexInd
  split_ifs <;> rfl

/-- Every feasible integral cover `S` defines a feasible solution to the WP-PVC LP relaxation
with identical cost. -/
theorem isLPFeasible_indicator (inst : WPPVCInstance V ω) {S : Finset V}
    (hS : inst.IsFeasibleCover S) :
    inst.IsLPFeasible (coverEdgeInd S) (coverVertexInd S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have hsum : ∑ e ∈ inst.groupEdges g, inst.p e * coverEdgeInd S e = inst.coveredProfit S g := by
      unfold coveredProfit coverEdgeInd
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [hsum]
    exact hS g
  · intro u v _
    unfold coverEdgeInd coverVertexInd
    rw [edgeCoveredBy_sym2_iff]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  · intro e _
    unfold coverEdgeInd
    split_ifs <;> norm_num
  · intro e _
    unfold coverEdgeInd
    split_ifs <;> norm_num
  · intro v
    unfold coverVertexInd
    split_ifs <;> norm_num
  · intro v
    unfold coverVertexInd
    split_ifs <;> norm_num

theorem lpCost_coverVertexInd (inst : WPPVCInstance V ω) (S : Finset V) :
    inst.lpCost (coverVertexInd S) = inst.vertexWeight S := by
  classical
  unfold lpCost coverVertexInd vertexWeight
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

theorem optLP_le_lpCost (inst : WPPVCInstance V ω) {x : Sym2 V → ℝ} {y : V → ℝ}
    (hxy : inst.IsLPFeasible x y) :
    inst.optLP ≤ inst.lpCost y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨x', y', hxy', rfl⟩
    exact inst.lpCost_nonneg hxy'.y_nonneg
  · exact ⟨x, y, hxy, rfl⟩

/-- `OPT_LP` is a lower bound on the weight of every feasible integral cover (`main.tex:229`). -/
theorem optLP_le_vertexWeight (inst : WPPVCInstance V ω) {S : Finset V}
    (hS : inst.IsFeasibleCover S) :
    inst.optLP ≤ inst.vertexWeight S := by
  rw [← inst.lpCost_coverVertexInd S]
  exact inst.optLP_le_lpCost (inst.isLPFeasible_indicator hS)

/-- Every feasible WP-PVC LP relaxation attains its infimum `optLP` at an optimal LP solution,
proved by encoding the constraints in matrix form and invoking
`Matrix.exists_isGreatest_of_bddAbove` from `CslibFrontier`. -/
theorem exists_optimal_lp (inst : WPPVCInstance V ω)
    (hfeas : ∃ x y, inst.IsLPFeasible x y) :
    ∃ x y, inst.IsLPFeasible x y ∧ inst.lpCost y = inst.optLP := by
  classical
  let E := {e : Sym2 V // e ∈ inst.G.edgeFinset}
  let ι := (Fin ω ⊕ (V × V)) ⊕ ((V ⊕ V) ⊕ (E ⊕ E))
  let A : Matrix ι (V ⊕ E) ℝ := Matrix.of fun row col ↦
    match row with
    | Sum.inl (Sum.inl g) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e => if inst.group e.1 = g then -inst.p e.1 else 0
    | Sum.inl (Sum.inr (u, v)) =>
      if inst.G.Adj u v then
        match col with
        | Sum.inl z => (if z = u then -1 else 0) + (if z = v then -1 else 0)
        | Sum.inr e => if e.1 = s(u, v) then 1 else 0
      else 0
    | Sum.inr (Sum.inl (Sum.inl v)) =>
      match col with
      | Sum.inl z => if z = v then -1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl (Sum.inr v)) =>
      match col with
      | Sum.inl z => if z = v then 1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inl e)) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e' => if e' = e then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr e)) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e' => if e' = e then 1 else 0
  let b : ι → ℝ := fun row ↦
    match row with
    | Sum.inl (Sum.inl g) => -inst.ρ g
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (Sum.inl (Sum.inl _)) => 0
    | Sum.inr (Sum.inl (Sum.inr _)) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr _)) => 1
  let c : V ⊕ E → ℝ := fun col ↦
    match col with
    | Sum.inl v => -inst.w v
    | Sum.inr _ => 0
  have hencode : ∀ (x : Sym2 V → ℝ) (y : V → ℝ), inst.IsLPFeasible x y →
      Matrix.mulVec A (Sum.elim y (fun e : E ↦ x e.1)) ≤ b := by
    intro x y hxy row
    rcases row with (g | ⟨u, v⟩) | ((v | v) | (e | e))
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
      have hsum : ∑ e : E, (if inst.group e.1 = g then -inst.p e.1 else 0) * x e.1 =
          -(∑ e ∈ inst.groupEdges g, inst.p e * x e) := by
        unfold groupEdges
        rw [← Finset.sum_neg_distrib, Finset.sum_filter, ← Finset.sum_coe_sort inst.G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
      rw [hsum]
      linarith [hxy.group_cov g]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]
      by_cases hadj : inst.G.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hV : ∑ z : V, ((if z = u then (-1 : ℝ) else 0) + (if z = v then -1 else 0)) * y z =
            -y u - y v := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          ring
        have hmem : s(u, v) ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        have hE : ∑ e : E, (if e.1 = s(u, v) then (1 : ℝ) else 0) * x e.1 = x s(u, v) := by
          have heq : ∀ e : E, (e.1 = s(u, v)) ↔ e = ⟨s(u, v), hmem⟩ :=
            fun e ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
          simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hV, hE]
        linarith [hxy.edge_le u v hadj]
      · simp [hadj]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hxy.y_nonneg v]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hxy.y_le_one v
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hxy.x_nonneg e.1 (SimpleGraph.mem_edgeFinset.1 e.2)]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hxy.x_le_one e.1 (SimpleGraph.mem_edgeFinset.1 e.2)
  have hdecode : ∀ z : V ⊕ E → ℝ, Matrix.mulVec A z ≤ b →
      inst.IsLPFeasible
        (fun e ↦ if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0)
        (fun v ↦ z (Sum.inl v)) := by
    intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      have hrow := hz (Sum.inl (Sum.inl g))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add] at hrow
      have hsum : ∑ e : E, (if inst.group e.1 = g then -inst.p e.1 else 0) * z (Sum.inr e) =
          -(∑ e ∈ inst.groupEdges g,
            inst.p e * if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0) := by
        unfold groupEdges
        rw [← Finset.sum_neg_distrib, Finset.sum_filter, ← Finset.sum_coe_sort inst.G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [e.2, ↓reduceDIte]
        split_ifs <;> ring
      rw [hsum] at hrow
      linarith
    · intro u v hadj
      have hrow := hz (Sum.inl (Sum.inr (u, v)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        hadj, ↓reduceIte] at hrow
      have hV : ∑ w : V, ((if w = u then (-1 : ℝ) else 0) + (if w = v then -1 else 0)) *
          z (Sum.inl w) = -z (Sum.inl u) - z (Sum.inl v) := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hmem : s(u, v) ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
      have hE : ∑ e : E, (if e.1 = s(u, v) then (1 : ℝ) else 0) * z (Sum.inr e) =
          z (Sum.inr ⟨s(u, v), hmem⟩) := by
        have heq : ∀ e : E, (e.1 = s(u, v)) ↔ e = ⟨s(u, v), hmem⟩ :=
          fun e ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hV, hE] at hrow
      simp only [hmem, ↓reduceDIte]
      linarith
    · intro e he
      have heF : e ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 he
      have hrow := hz (Sum.inr (Sum.inr (Sum.inl ⟨e, heF⟩)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      simp only [heF, ↓reduceDIte]
      linarith
    · intro e he
      have heF : e ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 he
      have hrow := hz (Sum.inr (Sum.inr (Sum.inr ⟨e, heF⟩)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      simp only [heF, ↓reduceDIte]
      exact hrow
    · intro v
      have hrow := hz (Sum.inr (Sum.inl (Sum.inl v)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      linarith
    · intro v
      have hrow := hz (Sum.inr (Sum.inl (Sum.inr v)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      exact hrow
  have hobj : ∀ z : V ⊕ E → ℝ, dotProduct c z = -inst.lpCost (fun v ↦ z (Sum.inl v)) := by
    intro z
    simp only [c, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero,
      lpCost, neg_mul, Finset.sum_neg_distrib]
  have hP : ∃ z : V ⊕ E → ℝ, Matrix.mulVec A z ≤ b := by
    obtain ⟨x, y, hxy⟩ := hfeas
    exact ⟨Sum.elim y (fun e : E ↦ x e.1), hencode x y hxy⟩
  have hbdd : BddAbove ((dotProduct c ·) '' {z | Matrix.mulVec A z ≤ b}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hobj z]
    have hdec := hdecode z hz
    linarith [inst.lpCost_nonneg hdec.y_nonneg]
  obtain ⟨z, hz, hgreatest⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  let xOpt : Sym2 V → ℝ := fun e ↦ if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0
  let yOpt : V → ℝ := fun v ↦ z (Sum.inl v)
  have hOpt : inst.IsLPFeasible xOpt yOpt := hdecode z hz
  refine ⟨xOpt, yOpt, hOpt, ?_⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨inst.lpCost yOpt, xOpt, yOpt, hOpt, rfl⟩
    · rintro val ⟨x', y', hxy', rfl⟩
      have hmem : dotProduct c (Sum.elim y' (fun e : E ↦ x' e.1)) ∈
          (dotProduct c ·) '' {w | Matrix.mulVec A w ≤ b} :=
        ⟨Sum.elim y' (fun e : E ↦ x' e.1), hencode x' y' hxy', rfl⟩
      have hle := hgreatest.2 hmem
      rw [hobj, hobj] at hle
      simpa only [Sum.elim_inl, neg_le_neg_iff] using hle
  · exact inst.optLP_le_lpCost hOpt

end FiniteGraph

end WPPVCInstance

/-! ### 2. Shared Edge-Set Coverage & Matching Primitives -/

section EdgePrimitives

variable {V : Type*} [Fintype V]

/-- The set of vertices incident to at least one edge in `F : Finset (Sym2 V)`. -/
noncomputable def coveredVertices (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ ∃ e ∈ F, v ∈ e)

@[simp]
theorem mem_coveredVertices {F : Finset (Sym2 V)} {v : V} :
    v ∈ coveredVertices F ↔ ∃ e ∈ F, v ∈ e := by
  classical
  simp [coveredVertices]

@[simp]
theorem coveredVertices_empty : coveredVertices (∅ : Finset (Sym2 V)) = ∅ := by
  ext v; simp

@[gcongr]
theorem coveredVertices_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    coveredVertices F₁ ⊆ coveredVertices F₂ := by
  intro v hv
  rw [mem_coveredVertices] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact ⟨e, h he, hve⟩

theorem coveredVertices_union [DecidableEq V] (F₁ F₂ : Finset (Sym2 V)) :
    coveredVertices (F₁ ∪ F₂) = coveredVertices F₁ ∪ coveredVertices F₂ := by
  ext v
  simp only [mem_coveredVertices, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · exact ⟨e, Or.inr he, hve⟩

end EdgePrimitives

section MatchingPrimitives

variable {V : Type*}

/-- A finite set of edges `M` is a matching in `G` iff every edge lies in `G.edgeSet` and distinct
edges in `M` share no common endpoint. -/
def IsMatchingEdgeSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (M : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ ∀ v : V, v ∈ e₁ → v ∉ e₂)

/-- Characterization of `IsMatchingEdgeSet`. -/
theorem isMatchingEdgeSet_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingEdgeSet G M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (M : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ ∀ v : V, v ∈ e₁ → v ∉ e₂) := by rfl

theorem isMatchingEdgeSet_empty (G : SimpleGraph V) : IsMatchingEdgeSet G ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

theorem IsMatchingEdgeSet.subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₂ : IsMatchingEdgeSet G M₂) (h : M₁ ⊆ M₂) :
    IsMatchingEdgeSet G M₁ :=
  ⟨fun e he ↦ hM₂.1 e (h he), hM₂.2.mono h⟩

/-- Bridge between finite edge-set matchings `IsMatchingEdgeSet` and Mathlib's canonical
`SimpleGraph.Subgraph.IsMatching`. -/
theorem isMatchingEdgeSet_iff_exists_subgraph (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingEdgeSet G M ↔
      ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet = (M : Set (Sym2 V)) := by
  constructor
  · rintro ⟨hsub, hpair⟩
    let H : G.Subgraph :=
      { verts := {v | ∃ e ∈ M, v ∈ e}
        Adj := fun u v ↦ s(u, v) ∈ M
        adj_sub := fun h ↦ G.mem_edgeSet.1 (hsub _ h)
        edge_vert := fun h ↦ ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
        symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
    have hedge : H.edgeSet = (M : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.inductionOn with
      | hf u v => rfl
    refine ⟨H, ?_, hedge⟩
    rintro v ⟨e, heM, hve⟩
    have heG : e ∈ G.edgeSet := hsub e heM
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.1 heG)
      rcases Sym2.mem_iff.1 hve with hva | hvb
      · subst hva
        refine ⟨b, heM, fun u hu ↦ ?_⟩
        by_cases heq : s(v, u) = s(v, b)
        · rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hab rfl).elim
        · exact (hpair hu heM heq v (Sym2.mem_mk_left v u) (Sym2.mem_mk_left v b)).elim
      · subst hvb
        have hba : s(v, a) ∈ M := by rwa [Sym2.eq_swap]
        refine ⟨a, hba, fun u hu ↦ ?_⟩
        by_cases heq : s(v, u) = s(v, a)
        · rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hab rfl).elim
        · exact (hpair hu hba heq v (Sym2.mem_mk_left v u) (Sym2.mem_mk_left v a)).elim
  · rintro ⟨H, hH, hedge⟩
    refine ⟨?_, ?_⟩
    · intro e he
      have : e ∈ H.edgeSet := by rw [hedge]; exact he
      exact H.edgeSet_subset this
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      have he₁H : e₁ ∈ H.edgeSet := by rw [hedge]; exact he₁
      have he₂H : e₂ ∈ H.edgeSet := by rw [hedge]; exact he₂
      induction e₁ using Sym2.inductionOn with
      | hf a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf a₂ b₂ =>
          have h1 : H.Adj a₁ b₁ := SimpleGraph.Subgraph.mem_edgeSet.1 he₁H
          have h2 : H.Adj a₂ b₂ := SimpleGraph.Subgraph.mem_edgeSet.1 he₂H
          have hpair_adj : ∀ {x y : V}, H.Adj x y → v ∈ s(x, y) → ∃ w, s(x, y) = s(v, w) ∧
              H.Adj v w := by
            intro x y hxy hvxy
            rcases Sym2.mem_iff.1 hvxy with rfl | rfl
            · exact ⟨y, rfl, hxy⟩
            · exact ⟨x, Sym2.eq_swap, hxy.symm⟩
          obtain ⟨w₁, hw₁, hadj₁⟩ := hpair_adj h1 hv₁
          obtain ⟨w₂, hw₂, hadj₂⟩ := hpair_adj h2 hv₂
          obtain ⟨w, _, huniq⟩ := hH (H.edge_vert hadj₁)
          have eq1 : w₁ = w := huniq w₁ hadj₁
          have eq2 : w₂ = w := huniq w₂ hadj₂
          exact hne (by rw [hw₁, hw₂, eq1, eq2])

/-- The cardinality of the vertices covered by a matching equals twice the number of matching
edges. -/
theorem card_coveredVertices_of_isMatchingEdgeSet [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingEdgeSet G M) :
    (coveredVertices M).card = 2 * M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert e M heM ih =>
    have hM' : IsMatchingEdgeSet G M := hM.subset (Finset.subset_insert e M)
    have heG : e ∈ G.edgeSet := hM.1 e (Finset.mem_insert_self e M)
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.1 heG)
      have hcov : coveredVertices (insert s(u, v) M) = {u, v} ∪ coveredVertices M := by
        ext x
        simp only [mem_coveredVertices, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨e', rfl | he'M, hxe'⟩
          · exact Or.inl (Sym2.mem_iff.1 hxe')
          · exact Or.inr ⟨e', he'M, hxe'⟩
        · rintro ((hx | hx) | ⟨e', he'M, hxe'⟩)
          · subst hx; exact ⟨s(x, v), Or.inl rfl, Sym2.mem_mk_left x v⟩
          · subst hx; exact ⟨s(u, x), Or.inl rfl, Sym2.mem_mk_right u x⟩
          · exact ⟨e', Or.inr he'M, hxe'⟩
      have hdisj : Disjoint ({u, v} : Finset V) (coveredVertices M) := by
        rw [Finset.disjoint_left]
        intro x hx hxcov
        rw [mem_coveredVertices] at hxcov
        obtain ⟨e', he'M, hxe'⟩ := hxcov
        have hne : s(u, v) ≠ e' := fun h ↦ heM (h ▸ he'M)
        have hxuv : x ∈ s(u, v) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact Sym2.mem_iff.2 hx
        exact hM.2 (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he'M) hne x hxuv hxe'
      rw [hcov, Finset.card_union_of_disjoint hdisj, Finset.card_pair huv, ih hM',
        Finset.card_insert_of_notMem heM]
      ring

end MatchingPrimitives

/-! ### 3. Weighted Partition Edge Cover (W-PEC) -/

/-- An instance of **Weighted Partition Edge Cover** (W-PEC, `main.tex:171-173`): a finite simple
graph `G`, nonnegative edge weights `c`, a vertex partition into `ω` groups, and per-group minimum
coverage counts `r_g`. -/
@[ext]
structure WPECInstance (V : Type*) (ω : ℕ) where
  /-- The underlying undirected simple graph. -/
  G : SimpleGraph V
  /-- Nonnegative edge weight function `c : Sym2 V → ℝ`. -/
  c : Sym2 V → ℝ
  /-- Proof that edge weights are nonnegative. -/
  c_nonneg : ∀ e, 0 ≤ c e
  /-- Vertex partition `V = V_1 ⊔ … ⊔ V_ω`. -/
  group : V → Fin ω
  /-- Required minimum number of covered vertices `r_g` in each group `V_g`. -/
  r : Fin ω → ℕ

namespace WPECInstance

section Basic

variable {V : Type*} {ω : ℕ}

/-- Total weight `∑ e ∈ F, c(e)` of a subset of edges `F`. -/
def edgeWeight (inst : WPECInstance V ω) (F : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ F, inst.c e

/-- Sum representation of `WPECInstance.edgeWeight`. -/
theorem edgeWeight_eq_sum (inst : WPECInstance V ω) (F : Finset (Sym2 V)) :
    inst.edgeWeight F = ∑ e ∈ F, inst.c e := by rfl

theorem edgeWeight_nonneg (inst : WPECInstance V ω) (F : Finset (Sym2 V)) :
    0 ≤ inst.edgeWeight F :=
  Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e

@[gcongr]
theorem edgeWeight_mono (inst : WPECInstance V ω) {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    inst.edgeWeight F₁ ≤ inst.edgeWeight F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun e _ _ ↦ inst.c_nonneg e

end Basic

section FiniteGraph

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The vertices belonging to group `g`, corresponding to `V_g`. -/
def groupVertices (inst : WPECInstance V ω) (g : Fin ω) : Finset V :=
  Finset.univ.filter (fun v ↦ inst.group v = g)

@[simp]
theorem mem_groupVertices (inst : WPECInstance V ω) {g : Fin ω} {v : V} :
    v ∈ inst.groupVertices g ↔ inst.group v = g := by
  simp [groupVertices]

/-- Feasibility of an edge subset `F` for W-PEC (`main.tex:172`). -/
def IsFeasibleEdgeCover (inst : WPECInstance V ω) (F : Finset (Sym2 V)) : Prop := by
  classical
  exact (∀ e ∈ F, e ∈ inst.G.edgeSet) ∧
    ∀ g : Fin ω, inst.r g ≤ (inst.groupVertices g ∩ coveredVertices F).card

/-- Characterization of `IsFeasibleEdgeCover`. -/
theorem isFeasibleEdgeCover_iff [DecidableEq V] (inst : WPECInstance V ω) (F : Finset (Sym2 V)) :
    inst.IsFeasibleEdgeCover F ↔
      (∀ e ∈ F, e ∈ inst.G.edgeSet) ∧
        ∀ g : Fin ω, inst.r g ≤ (inst.groupVertices g ∩ coveredVertices F).card := by
  classical
  unfold IsFeasibleEdgeCover
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun g ↦ ?_⟩ <;>
    · convert h2 g using 2
      ext v
      simp

/-- Optimality of an edge cover `F` for W-PEC. -/
def IsOptimalEdgeCover (inst : WPECInstance V ω) (F : Finset (Sym2 V)) : Prop :=
  inst.IsFeasibleEdgeCover F ∧
    ∀ F' : Finset (Sym2 V), inst.IsFeasibleEdgeCover F' → inst.edgeWeight F ≤ inst.edgeWeight F'

/-- Characterization of `IsOptimalEdgeCover`. -/
theorem isOptimalEdgeCover_iff (inst : WPECInstance V ω) (F : Finset (Sym2 V)) :
    inst.IsOptimalEdgeCover F ↔
      inst.IsFeasibleEdgeCover F ∧
        ∀ F' : Finset (Sym2 V), inst.IsFeasibleEdgeCover F' →
          inst.edgeWeight F ≤ inst.edgeWeight F' := by rfl

theorem exists_optimal_edgeCover (inst : WPECInstance V ω)
    (hfeas : ∃ F, inst.IsFeasibleEdgeCover F) :
    ∃ F, inst.IsOptimalEdgeCover F := by
  classical
  let feas : Finset (Finset (Sym2 V)) :=
    inst.G.edgeFinset.powerset.filter (fun F ↦ inst.IsFeasibleEdgeCover F)
  have hne : feas.Nonempty := by
    obtain ⟨F, hF⟩ := hfeas
    have hsub : F ⊆ inst.G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hF.1 e he)
    exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hF⟩⟩
  obtain ⟨F, hFmem, hFmin⟩ := feas.exists_min_image inst.edgeWeight hne
  refine ⟨F, (Finset.mem_filter.1 hFmem).2, fun F' hF' ↦ ?_⟩
  have hsub' : F' ⊆ inst.G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hF'.1 e he)
  exact hFmin F' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub', hF'⟩)

end FiniteGraph

end WPECInstance

/-! ### 4. Weighted Budgeted Matching (WBM) -/

/-- An instance of **Weighted Budgeted Matching** (WBM, `main.tex:402-404`): a finite simple graph
`G`, nonnegative edge weights `c`, a vertex partition `V = S_1 ⊔ … ⊔ S_ω`, and per-group minimum
matched-vertex counts `r_g`. -/
@[ext]
structure WBMInstance (V : Type*) (ω : ℕ) where
  /-- The underlying undirected simple graph. -/
  G : SimpleGraph V
  /-- Nonnegative edge weight function `c : Sym2 V → ℝ`. -/
  c : Sym2 V → ℝ
  /-- Proof that edge weights are nonnegative. -/
  c_nonneg : ∀ e, 0 ≤ c e
  /-- Vertex partition `V = S_1 ⊔ … ⊔ S_ω`. -/
  group : V → Fin ω
  /-- Required minimum number of matched vertices `r_g` in each group `S_g`. -/
  r : Fin ω → ℕ

namespace WBMInstance

section Basic

variable {V : Type*} {ω : ℕ}

/-- Total weight `∑ e ∈ M, c(e)` of a matching edge set `M`. -/
def edgeWeight (inst : WBMInstance V ω) (M : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ M, inst.c e

/-- Sum representation of `WBMInstance.edgeWeight`. -/
theorem edgeWeight_eq_sum (inst : WBMInstance V ω) (M : Finset (Sym2 V)) :
    inst.edgeWeight M = ∑ e ∈ M, inst.c e := by rfl

theorem edgeWeight_nonneg (inst : WBMInstance V ω) (M : Finset (Sym2 V)) :
    0 ≤ inst.edgeWeight M :=
  Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e

end Basic

section FiniteGraph

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The vertices belonging to group `g`, corresponding to `S_g`. -/
def groupVertices (inst : WBMInstance V ω) (g : Fin ω) : Finset V :=
  Finset.univ.filter (fun v ↦ inst.group v = g)

@[simp]
theorem mem_groupVertices (inst : WBMInstance V ω) {g : Fin ω} {v : V} :
    v ∈ inst.groupVertices g ↔ inst.group v = g := by
  simp [groupVertices]

/-- Feasibility of a matching `M` for Weighted Budgeted Matching (`main.tex:403`). -/
def IsFeasibleWBM (inst : WBMInstance V ω) (M : Finset (Sym2 V)) : Prop := by
  classical
  exact IsMatchingEdgeSet inst.G M ∧
    ∀ g : Fin ω, inst.r g ≤ (inst.groupVertices g ∩ coveredVertices M).card

/-- Characterization of `IsFeasibleWBM`. -/
theorem isFeasibleWBM_iff [DecidableEq V] (inst : WBMInstance V ω) (M : Finset (Sym2 V)) :
    inst.IsFeasibleWBM M ↔
      IsMatchingEdgeSet inst.G M ∧
        ∀ g : Fin ω, inst.r g ≤ (inst.groupVertices g ∩ coveredVertices M).card := by
  classical
  unfold IsFeasibleWBM
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun g ↦ ?_⟩ <;>
    · convert h2 g using 2
      ext v
      simp

/-- Optimality of a matching `M` for Weighted Budgeted Matching. -/
def IsOptimalWBM (inst : WBMInstance V ω) (M : Finset (Sym2 V)) : Prop :=
  inst.IsFeasibleWBM M ∧
    ∀ M' : Finset (Sym2 V), inst.IsFeasibleWBM M' → inst.edgeWeight M ≤ inst.edgeWeight M'

/-- Characterization of `IsOptimalWBM`. -/
theorem isOptimalWBM_iff (inst : WBMInstance V ω) (M : Finset (Sym2 V)) :
    inst.IsOptimalWBM M ↔
      inst.IsFeasibleWBM M ∧
        ∀ M' : Finset (Sym2 V), inst.IsFeasibleWBM M' →
          inst.edgeWeight M ≤ inst.edgeWeight M' := by rfl

theorem exists_optimal_wbm (inst : WBMInstance V ω) (hfeas : ∃ M, inst.IsFeasibleWBM M) :
    ∃ M, inst.IsOptimalWBM M := by
  classical
  let feas : Finset (Finset (Sym2 V)) :=
    inst.G.edgeFinset.powerset.filter (fun M ↦ inst.IsFeasibleWBM M)
  have hne : feas.Nonempty := by
    obtain ⟨M, hM⟩ := hfeas
    have hsub : M ⊆ inst.G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hM.1.1 e he)
    exact ⟨M, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hM⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := feas.exists_min_image inst.edgeWeight hne
  refine ⟨M, (Finset.mem_filter.1 hMmem).2, fun M' hM' ↦ ?_⟩
  have hsub' : M' ⊆ inst.G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hM'.1.1 e he)
  exact hMmin M' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub', hM'⟩)

theorem r_le_card_groupVertices_of_feasible (inst : WBMInstance V ω) {M : Finset (Sym2 V)}
    (hM : inst.IsFeasibleWBM M) (g : Fin ω) :
    inst.r g ≤ (inst.groupVertices g).card := by
  classical
  exact (hM.2 g).trans (Finset.card_le_card Finset.inter_subset_left)

end FiniteGraph

end WBMInstance

/-! ### 5. Weighted Prize-Collecting Partition Edge Cover (WP-PEC) -/

/-- An instance of the decision version of **Weighted Prize-Collecting Partition Edge Cover**
(WP-PEC, `main.tex:592-597`): a graph `G`, vertex profits `p`, edge weights `c`, a vertex
partition into `ω` groups, per-group profit requirements `ρ_g`, and a total edge weight budget
`budget`. -/
@[ext]
structure WPPECInstance (V : Type*) (ω : ℕ) where
  /-- The underlying undirected simple graph. -/
  G : SimpleGraph V
  /-- Nonnegative vertex profit function `p : V → ℝ`. -/
  p : V → ℝ
  /-- Proof that vertex profits are nonnegative. -/
  p_nonneg : ∀ v, 0 ≤ p v
  /-- Nonnegative edge weight function `c : Sym2 V → ℝ`. -/
  c : Sym2 V → ℝ
  /-- Proof that edge weights are nonnegative. -/
  c_nonneg : ∀ e, 0 ≤ c e
  /-- Vertex partition `V = V_1 ⊔ … ⊔ V_ω`. -/
  group : V → Fin ω
  /-- Required minimum covered vertex profit `ρ_g` for each group `g`. -/
  ρ : Fin ω → ℝ
  /-- Proof that profit thresholds are nonnegative. -/
  ρ_nonneg : ∀ g, 0 ≤ ρ g
  /-- Total edge weight budget `C`. -/
  budget : ℝ
  /-- Proof that the budget is nonnegative. -/
  budget_nonneg : 0 ≤ budget

namespace WPPECInstance

section Basic

variable {V : Type*} {ω : ℕ}

/-- Total edge weight `∑ e ∈ E', c(e)` of a selected edge subset `E'`. -/
def edgeWeight (inst : WPPECInstance V ω) (E' : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E', inst.c e

/-- Sum representation of `WPPECInstance.edgeWeight`. -/
theorem edgeWeight_eq_sum (inst : WPPECInstance V ω) (E' : Finset (Sym2 V)) :
    inst.edgeWeight E' = ∑ e ∈ E', inst.c e := by rfl

end Basic

section FiniteGraph

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The vertices in group `g`, corresponding to `V_g`. -/
def groupVertices (inst : WPPECInstance V ω) (g : Fin ω) : Finset V :=
  Finset.univ.filter (fun v ↦ inst.group v = g)

@[simp]
theorem mem_groupVertices (inst : WPPECInstance V ω) {g : Fin ω} {v : V} :
    v ∈ inst.groupVertices g ↔ inst.group v = g := by
  simp [groupVertices]

/-- Total profit of covered vertices in group `g`: `∑_{v ∈ V_g ∩ V(E')} p(v)`. -/
noncomputable def groupCoveredProfit (inst : WPPECInstance V ω) (E' : Finset (Sym2 V))
    (g : Fin ω) : ℝ := by
  classical
  exact ∑ v ∈ inst.groupVertices g ∩ coveredVertices E', inst.p v

/-- Sum representation of `WPPECInstance.groupCoveredProfit`. -/
theorem groupCoveredProfit_eq_sum [DecidableEq V] (inst : WPPECInstance V ω)
    (E' : Finset (Sym2 V)) (g : Fin ω) :
    inst.groupCoveredProfit E' g = ∑ v ∈ inst.groupVertices g ∩ coveredVertices E', inst.p v := by
  classical
  unfold groupCoveredProfit
  congr 1
  ext v
  simp

/-- Feasibility of an edge subset `E' ⊆ E` for a WP-PEC decision instance (`main.tex:593-596`). -/
def IsFeasibleWPPEC (inst : WPPECInstance V ω) (E' : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E', e ∈ inst.G.edgeSet) ∧
    inst.edgeWeight E' ≤ inst.budget ∧
    ∀ g : Fin ω, inst.ρ g ≤ inst.groupCoveredProfit E' g

/-- Characterization of `IsFeasibleWPPEC`. -/
theorem isFeasibleWPPEC_iff (inst : WPPECInstance V ω) (E' : Finset (Sym2 V)) :
    inst.IsFeasibleWPPEC E' ↔
      (∀ e ∈ E', e ∈ inst.G.edgeSet) ∧
        inst.edgeWeight E' ≤ inst.budget ∧
        ∀ g : Fin ω, inst.ρ g ≤ inst.groupCoveredProfit E' g := by rfl

end FiniteGraph

end WPPECInstance

end Papers.arxiv_2508_13055
