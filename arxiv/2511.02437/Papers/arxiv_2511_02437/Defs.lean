/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Interaction-Driven Dispersion Model, Graph Representations, and Matrix Notation

This module formalizes the core definitions of Section 2, Lemma 1 (and its Appendix A proof), and
the matrix notation of Appendix D.1 from K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.IsSubgraph`, `Papers.arxiv_2511_02437.IsSelfLoop`,
  `Papers.arxiv_2511_02437.not_isSelfLoop_of_isAcyclic`,
  `Papers.arxiv_2511_02437.exists_isSink_and_isSource`,
  `Papers.arxiv_2511_02437.exists_cycle_of_forall_not_isSink`,
  `Papers.arxiv_2511_02437.exists_cycle_of_forall_not_isSource`,
  `Papers.arxiv_2511_02437.exists_cycle_in_set_of_forall_exists_adj`
- `Papers.arxiv_2511_02437.DispersionModel`,
  `Papers.arxiv_2511_02437.DispersionModel.ofOffDiag`,
  `Papers.arxiv_2511_02437.DispersionModel.unitOutflowRate`,
  `Papers.arxiv_2511_02437.DispersionModel.outflow`,
  `Papers.arxiv_2511_02437.DispersionModel.inflow`,
  `Papers.arxiv_2511_02437.DispersionModel.netFlow`,
  `Papers.arxiv_2511_02437.DispersionModel.pairwiseInflow`
- `Papers.arxiv_2511_02437.DispersionModel.transitionGraph`,
  `Papers.arxiv_2511_02437.DispersionModel.transitionPredecessors`,
  `Papers.arxiv_2511_02437.DispersionModel.dependencyGraph`,
  `Papers.arxiv_2511_02437.DispersionModel.isSink_dependencyGraph_iff_isSink_transitionGraph`
- `Papers.arxiv_2511_02437.stackedStateVec`, `Papers.arxiv_2511_02437.stateBlockMatrix`,
  `Papers.arxiv_2511_02437.DispersionModel.rateMatrix`,
  `Papers.arxiv_2511_02437.DispersionModel.blockRateMatrix`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution`

## Source correspondence

- `main.tex`:
  - Section 2.1, Definitions 1–5: `Digraph`, `IsSubgraph`, `Digraph.IsSink`, `Digraph.IsSource`,
    `IsSelfLoop`, `Digraph.IsAcyclic`.
  - Section 3.1, Lemma 1 & Appendix A proof (lines 1760–1769):
    `exists_isSink_and_isSource`, `exists_cycle_of_forall_not_isSink`,
    `exists_cycle_of_forall_not_isSource`, `exists_cycle_in_set_of_forall_exists_adj`.
  - Section 2.2.1–2.2.3 & Section 3.2.3:
    `DispersionModel`, `DispersionModel.unitOutflowRate`, `DispersionModel.outflow`,
    `DispersionModel.inflow`, `DispersionModel.netFlow`, `DispersionModel.IsSolution`.
  - Section 2.2.4, Definitions 6–7:
    `DispersionModel.transitionGraph`, `DispersionModel.transitionPredecessors`,
    `DispersionModel.dependencyGraph`.
  - Appendix D.1: `DispersionModel.rateMatrix`,
    `DispersionModel.blockRateMatrix`, `stateBlockMatrix`, `stackedStateVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Finset Function Matrix Relation

/-! ### Graph-theoretic preliminaries and Lemma 1 -/

section GraphPreliminaries
variable {V : Type*}

/-- A pair `(U, K)` consisting of a vertex subset `U : Set V` and a digraph structure `K` on `U` is
a subgraph of `D : Digraph V` if every directed edge of `K` is a directed edge of `D`. -/
def IsSubgraph (D : Digraph V) (U : Set V) (K : Digraph U) : Prop :=
  ∀ u v : U, K.Adj u v → D.Adj u.1 v.1

lemma isSubgraph_def (D : Digraph V) (U : Set V) (K : Digraph U) :
    IsSubgraph D U K = ∀ u v : U, K.Adj u v → D.Adj u.1 v.1 := by rfl

@[simp, grind =] theorem isSubgraph_iff {D : Digraph V} {U : Set V} {K : Digraph U} :
    IsSubgraph D U K ↔ ∀ u v : U, K.Adj u v → D.Adj u.1 v.1 := by rfl

/-- Every induced subdigraph `D.induce U` is a subgraph of `D` on vertex subset `U`. -/
theorem isSubgraph_induce (D : Digraph V) (U : Set V) : IsSubgraph D U (D.induce U) :=
  fun _ _ hadj ↦ Digraph.induce_adj.mp hadj

/-- A vertex `u` in a digraph `D` has a self-loop if `D.Adj u u`. -/
def IsSelfLoop (D : Digraph V) (u : V) : Prop := D.Adj u u

lemma isSelfLoop_def (D : Digraph V) (u : V) : IsSelfLoop D u = D.Adj u u := by rfl

@[simp, grind =] theorem isSelfLoop_iff {D : Digraph V} {u : V} :
    IsSelfLoop D u ↔ D.Adj u u := by rfl

/-- A loopless digraph has no self-loop at any vertex `u`. -/
theorem not_isSelfLoop_of_isLoopless {D : Digraph V} (h : D.IsLoopless) (u : V) :
    ¬ IsSelfLoop D u := by
  rw [isSelfLoop_iff]
  exact h u

/-- A digraph is loopless if and only if no vertex has a self-loop. -/
theorem isLoopless_iff_forall_not_isSelfLoop {D : Digraph V} :
    D.IsLoopless ↔ ∀ u : V, ¬ IsSelfLoop D u := by
  simp only [isSelfLoop_iff]
  exact Digraph.isLoopless_iff

/-- Every directed acyclic graph has no self-loops. -/
theorem not_isSelfLoop_of_isAcyclic {D : Digraph V} (h : D.IsAcyclic) (u : V) :
    ¬ IsSelfLoop D u :=
  not_isSelfLoop_of_isLoopless h.isLoopless u

/-- A vertex `v` is not a sink of `D` if and only if it has at least one outgoing edge. -/
theorem not_isSink_iff {D : Digraph V} {v : V} :
    ¬ D.IsSink v ↔ ∃ w : V, D.Adj v w := by
  rw [Digraph.isSink_iff, not_forall]
  simp only [not_not]

/-- A vertex `v` is not a source of `D` if and only if it has at least one incoming edge. -/
theorem not_isSource_iff {D : Digraph V} {v : V} :
    ¬ D.IsSource v ↔ ∃ u : V, D.Adj u v := by
  rw [Digraph.isSource_iff, not_forall]
  simp only [not_not]

/-- Every directed acyclic graph on a finite nonempty vertex type has at least one sink and at
least one source. -/
theorem exists_isSink_and_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsAcyclic) : (∃ v : V, D.IsSink v) ∧ (∃ v : V, D.IsSource v) :=
  ⟨h.exists_isSink, h.exists_isSource⟩

/-- On a finite nonempty vertex type, if no vertex of `D` is a sink, then `D` is not acyclic. -/
theorem not_isAcyclic_of_forall_not_isSink [Finite V] [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, ¬ D.IsSink v) : ¬ D.IsAcyclic :=
  fun hacyc ↦ by
    obtain ⟨v, hv⟩ := hacyc.exists_isSink
    exact h v hv

/-- On a finite nonempty vertex type, if no vertex of `D` is a source, then `D` is not acyclic. -/
theorem not_isAcyclic_of_forall_not_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, ¬ D.IsSource v) : ¬ D.IsAcyclic :=
  fun hacyc ↦ by
    obtain ⟨v, hv⟩ := hacyc.exists_isSource
    exact h v hv

/-- On a finite nonempty vertex type, if every vertex has an outgoing edge, then `D` contains a
directed cycle. -/
theorem exists_cycle_of_forall_not_isSink [Finite V] [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, ∃ w : V, D.Adj v w) : ∃ v : V, TransGen D.Adj v v := by
  have hnot : ¬ D.IsAcyclic :=
    not_isAcyclic_of_forall_not_isSink fun v ↦ not_isSink_iff.mpr (h v)
  rw [Digraph.isAcyclic_iff] at hnot
  push Not at hnot
  exact hnot

/-- On a finite nonempty vertex type, if every vertex has an incoming edge, then `D` contains a
directed cycle. -/
theorem exists_cycle_of_forall_not_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, ∃ u : V, D.Adj u v) : ∃ v : V, TransGen D.Adj v v := by
  have hnot : ¬ D.IsAcyclic :=
    not_isAcyclic_of_forall_not_isSource fun v ↦ not_isSource_iff.mpr (h v)
  rw [Digraph.isAcyclic_iff] at hnot
  push Not at hnot
  exact hnot

/-- If a nonempty subset `A` of a finite vertex type `V` satisfies that every vertex in `A` has an
outgoing arc in `D` to some vertex in `A`, then `D.induce A` contains a directed cycle. -/
theorem exists_cycle_in_set_of_forall_exists_adj [Finite V] {D : Digraph V} {A : Set V}
    (hA : A.Nonempty) (hstep : ∀ u ∈ A, ∃ v ∈ A, D.Adj u v) :
    ∃ v : A, TransGen (D.induce A).Adj v v := by
  have : Nonempty A := hA.to_subtype
  exact exists_cycle_of_forall_not_isSink (D := D.induce A) fun ⟨u, hu⟩ ↦ by
    obtain ⟨v, hv, huv⟩ := hstep u hu
    exact ⟨⟨v, hv⟩, Digraph.induce_adj.mpr huv⟩

end GraphPreliminaries

/-! ### Stacked state vectors and block state matrices -/

section StackedState

/-- The stacked state vector in `V × V → ℝ` repeating `y` on every block row. -/
def stackedStateVec {V : Type*} (y : V → ℝ) : V × V → ℝ :=
  fun (_, k) ↦ y k

lemma stackedStateVec_def {V : Type*} (y : V → ℝ) :
    stackedStateVec y = fun (_, k) ↦ y k := by rfl

@[simp, grind =] theorem stackedStateVec_apply {V : Type*} (y : V → ℝ) (p : V × V) :
    stackedStateVec y p = y p.2 := by rfl

/-- The `V × (V × V)` block-diagonal state matrix `diag(yᵀ, ..., yᵀ)`. -/
def stateBlockMatrix {V : Type*} [DecidableEq V] (y : V → ℝ) : Matrix V (V × V) ℝ :=
  Matrix.of fun i (j, n) ↦ if i = j then y n else 0

lemma stateBlockMatrix_def {V : Type*} [DecidableEq V] (y : V → ℝ) :
    stateBlockMatrix y = Matrix.of fun i (j, n) ↦ if i = j then y n else 0 := by rfl

@[simp, grind =] theorem stateBlockMatrix_apply {V : Type*} [DecidableEq V] (y : V → ℝ)
    (i : V) (p : V × V) :
    stateBlockMatrix y i p = if i = p.1 then y p.2 else 0 := by rfl

/-- Action of `stateBlockMatrix y` on a block vector `v : V × V → ℝ`. -/
@[simp] theorem stateBlockMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → ℝ) (v : V × V → ℝ) (i : V) :
    (stateBlockMatrix y *ᵥ v) i = ∑ n : V, y n * v (i, n) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [stateBlockMatrix_apply, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  simp

end StackedState

/-! ### Interaction-driven dispersion model, graphs, matrices, and trajectories -/

/-- An interaction-driven dispersion model on a finite state type `V`.

For states `k i m : V`:
- When `k ≠ i`, `rate k i m` ($\beta^k_{im} \ge 0$) is the rate at which an agent in state `i`
  transitions to state `k` upon interacting with an agent in state `m`.
- When `k = i`, `rate i i m` ($\beta^i_{im} = \sum_{k \ne i} \beta^k_{im} \ge 0$) is the total
  pairwise outflow coefficient of state `i` upon interacting with state `m`. -/
@[ext]
structure DispersionModel (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The interaction transition rate tensor $\beta^k_{im}$ (`rate k i m`). -/
  rate : V → V → V → ℝ
  /-- All interaction rate coefficients are non-negative. -/
  rate_nonneg : ∀ k i m : V, 0 ≤ rate k i m
  /-- Population conservation of transition rates: $\sum_{k \ne i} \beta^k_{im} = \beta^i_{im}$. -/
  sum_rate_eq : ∀ i m : V, ∑ k ∈ Finset.univ.erase i, rate k i m = rate i i m

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a `DispersionModel V` from off-diagonal transition rates `rateOff k i m` ($k \ne i$)
by setting the diagonal outflow rates to $\beta^i_{im} := \sum_{l \ne i} \beta^l_{im}$. -/
def ofOffDiag (rateOff : V → V → V → ℝ)
    (hnonneg : ∀ k i m : V, k ≠ i → 0 ≤ rateOff k i m) : DispersionModel V where
  rate k i m := if k = i then ∑ l ∈ Finset.univ.erase i, rateOff l i m else rateOff k i m
  rate_nonneg k i m := by
    split_ifs with hki
    · exact sum_nonneg fun l hl ↦ hnonneg l i m (mem_erase.mp hl).1
    · exact hnonneg k i m hki
  sum_rate_eq i m := by
    simp only [↓reduceIte]
    refine sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (mem_erase.mp hk).1
    simp [hki]

lemma ofOffDiag_rate (rateOff : V → V → V → ℝ)
    (hnonneg : ∀ k i m : V, k ≠ i → 0 ≤ rateOff k i m) (k i m : V) :
    (ofOffDiag rateOff hnonneg).rate k i m =
      if k = i then ∑ l ∈ Finset.univ.erase i, rateOff l i m else rateOff k i m := by rfl

@[simp, grind =] theorem ofOffDiag_rate_of_ne (rateOff : V → V → V → ℝ)
    (hnonneg : ∀ k i m : V, k ≠ i → 0 ≤ rateOff k i m) {k i : V} (m : V) (hki : k ≠ i) :
    (ofOffDiag rateOff hnonneg).rate k i m = rateOff k i m := by
  simp [ofOffDiag_rate, hki]

@[simp, grind =] theorem ofOffDiag_rate_self (rateOff : V → V → V → ℝ)
    (hnonneg : ∀ k i m : V, k ≠ i → 0 ≤ rateOff k i m) (i m : V) :
    (ofOffDiag rateOff hnonneg).rate i i m = ∑ l ∈ Finset.univ.erase i, rateOff l i m := by
  simp [ofOffDiag_rate]

/-- Each off-diagonal transition rate $\beta^k_{im}$ ($k \ne i$) is bounded above by the diagonal
outflow rate $\beta^i_{im}$. -/
theorem rate_le_diag (M : DispersionModel V) {k i m : V} (hki : k ≠ i) :
    M.rate k i m ≤ M.rate i i m := by
  rw [← M.sum_rate_eq i m]
  exact single_le_sum (fun l _ ↦ M.rate_nonneg l i m) (mem_erase.mpr ⟨hki, mem_univ k⟩)

/-- The diagonal outflow coefficient $\beta^i_{im}$ is strictly positive if and only if some
off-diagonal transition rate $\beta^k_{im}$ ($k \ne i$) is strictly positive. -/
theorem diag_rate_pos_iff (M : DispersionModel V) {i m : V} :
    0 < M.rate i i m ↔ ∃ k ≠ i, 0 < M.rate k i m := by
  rw [← M.sum_rate_eq i m, sum_pos_iff_of_nonneg (fun k _ ↦ M.rate_nonneg k i m)]
  simp only [mem_erase, mem_univ, and_true]

/-- The diagonal outflow coefficient $\beta^i_{im}$ vanishes if and only if all off-diagonal
transition rates $\beta^k_{im}$ ($k \ne i$) vanish. -/
theorem diag_rate_eq_zero_iff (M : DispersionModel V) {i m : V} :
    M.rate i i m = 0 ↔ ∀ k ≠ i, M.rate k i m = 0 := by
  rw [← M.sum_rate_eq i m, sum_eq_zero_iff_of_nonneg (fun k _ ↦ M.rate_nonneg k i m)]
  simp only [mem_erase, mem_univ, and_true]

/-- The total outflow rate per unit of $y_i$, defined as $S_i(y) := \sum_m \beta^i_{im} y_m$. -/
def unitOutflowRate (M : DispersionModel V) (y : V → ℝ) (i : V) : ℝ :=
  ∑ m : V, M.rate i i m * y m

lemma unitOutflowRate_def (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.unitOutflowRate y i = ∑ m : V, M.rate i i m * y m := by rfl

@[simp, grind =] theorem unitOutflowRate_apply (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.unitOutflowRate y i = ∑ m : V, M.rate i i m * y m := by rfl

/-- The outflow from state `i`, defined as $O_i(y) := y_i \sum_m \beta^i_{im} y_m$. -/
def outflow (M : DispersionModel V) (y : V → ℝ) (i : V) : ℝ :=
  y i * M.unitOutflowRate y i

lemma outflow_def (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.outflow y i = y i * M.unitOutflowRate y i := by rfl

@[simp, grind =] theorem outflow_apply (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.outflow y i = y i * ∑ m : V, M.rate i i m * y m := by rfl

/-- Expanded sum representation of `DispersionModel.outflow`. -/
theorem outflow_eq_sum (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.outflow y i = ∑ m : V, M.rate i i m * y i * y m := by
  rw [outflow_apply, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

/-- The inflow into state `i`, defined as $I_i(y) := \sum_{n \ne i} \sum_k \beta^i_{nk} y_n y_k$. -/
def inflow (M : DispersionModel V) (y : V → ℝ) (i : V) : ℝ :=
  ∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * y n * y k

lemma inflow_def (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.inflow y i = ∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * y n * y k := by rfl

@[simp, grind =] theorem inflow_apply (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.inflow y i = ∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * y n * y k := by rfl

/-- The net flow $I_i(y) - O_i(y)$ of state `i` in the dispersion model ODE system. -/
def netFlow (M : DispersionModel V) (y : V → ℝ) (i : V) : ℝ :=
  M.inflow y i - M.outflow y i

lemma netFlow_def (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.netFlow y i = M.inflow y i - M.outflow y i := by rfl

@[simp, grind =] theorem netFlow_apply (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.netFlow y i = M.inflow y i - M.outflow y i := by rfl

/-- The pairwise inflow $I_{i \leftarrow k}(y) := y_k \sum_j \beta^i_{kj} y_j$ into state `i`
originating from state `k`. -/
def pairwiseInflow (M : DispersionModel V) (y : V → ℝ) (i k : V) : ℝ :=
  y k * ∑ j : V, M.rate i k j * y j

lemma pairwiseInflow_def (M : DispersionModel V) (y : V → ℝ) (i k : V) :
    M.pairwiseInflow y i k = y k * ∑ j : V, M.rate i k j * y j := by rfl

@[simp, grind =] theorem pairwiseInflow_apply (M : DispersionModel V) (y : V → ℝ) (i k : V) :
    M.pairwiseInflow y i k = y k * ∑ j : V, M.rate i k j * y j := by rfl

/-- The transition graph of `M`, having a directed edge `u → v` whenever `u ≠ v` and there exists
some interaction partner `k` with `0 < M.rate v u k`. -/
def transitionGraph (M : DispersionModel V) : Digraph V where
  Adj u v := u ≠ v ∧ ∃ k : V, 0 < M.rate v u k

lemma transitionGraph_def (M : DispersionModel V) :
    M.transitionGraph = ⟨fun u v ↦ u ≠ v ∧ ∃ k : V, 0 < M.rate v u k⟩ := by rfl

@[simp, grind =] theorem transitionGraph_adj (M : DispersionModel V) (u v : V) :
    M.transitionGraph.Adj u v ↔ u ≠ v ∧ ∃ k : V, 0 < M.rate v u k := by rfl

/-- By definition, the transition graph of a dispersion model excludes self-loops. -/
theorem isLoopless_transitionGraph (M : DispersionModel V) : M.transitionGraph.IsLoopless := by
  intro u h
  exact (M.transitionGraph_adj u u).mp h |>.1 rfl

/-- Absence of a transition graph arc `u → v` for `u ≠ v` is equivalent to `M.rate v u k = 0` for
all interaction partners `k`. -/
theorem not_transitionGraph_adj_iff (M : DispersionModel V) {u v : V} (huv : u ≠ v) :
    ¬ M.transitionGraph.Adj u v ↔ ∀ k : V, M.rate v u k = 0 := by
  rw [transitionGraph_adj]
  refine ⟨fun h k ↦ le_antisymm (not_lt.mp fun hpos ↦ h ⟨huv, k, hpos⟩) (M.rate_nonneg v u k),
    fun h ⟨_, k, hpos⟩ ↦ by simp [h k] at hpos⟩

/-- The finite set of transition predecessors of state `i` in `M.transitionGraph`. -/
noncomputable def transitionPredecessors (M : DispersionModel V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun k ↦ k ≠ i ∧ ∃ m : V, 0 < M.rate i k m

lemma transitionPredecessors_def (M : DispersionModel V) (i : V) :
    M.transitionPredecessors i =
      @Finset.filter V (fun k ↦ k ≠ i ∧ ∃ m : V, 0 < M.rate i k m)
        (Classical.decPred _) Finset.univ := by
  rw [transitionPredecessors]
  congr

@[simp, grind =] theorem mem_transitionPredecessors {M : DispersionModel V} {i k : V} :
    k ∈ M.transitionPredecessors i ↔ k ≠ i ∧ ∃ m : V, 0 < M.rate i k m := by
  classical simp [transitionPredecessors_def]

/-- A state `k` belongs to `M.transitionPredecessors i` if and only if `k → i` is an arc of
`M.transitionGraph`. -/
theorem mem_transitionPredecessors_iff_transitionGraph_adj {M : DispersionModel V} {i k : V} :
    k ∈ M.transitionPredecessors i ↔ M.transitionGraph.Adj k i := by
  rw [mem_transitionPredecessors, transitionGraph_adj]

/-- `M.transitionPredecessors i` is always a subset of `Finset.univ.erase i`. -/
theorem transitionPredecessors_subset_erase (M : DispersionModel V) (i : V) :
    M.transitionPredecessors i ⊆ Finset.univ.erase i :=
  fun _ hk ↦ mem_erase.mpr ⟨(mem_transitionPredecessors.mp hk).1, mem_univ _⟩

/-- The outflow dependency graph of `M`, having a directed edge `u → v` (including self-loops when
`u = v`) whenever `0 < M.rate u u v`. -/
def dependencyGraph (M : DispersionModel V) : Digraph V where
  Adj u v := 0 < M.rate u u v

lemma dependencyGraph_def (M : DispersionModel V) :
    M.dependencyGraph = ⟨fun u v ↦ 0 < M.rate u u v⟩ := by rfl

@[simp, grind =] theorem dependencyGraph_adj (M : DispersionModel V) (u v : V) :
    M.dependencyGraph.Adj u v ↔ 0 < M.rate u u v := by rfl

/-- Absence of a dependency graph arc `u → v` is equivalent to `M.rate u u v = 0`. -/
theorem not_dependencyGraph_adj_iff (M : DispersionModel V) {u v : V} :
    ¬ M.dependencyGraph.Adj u v ↔ M.rate u u v = 0 := by
  rw [dependencyGraph_adj]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (M.rate_nonneg u u v), fun h ↦ by simp [h]⟩

/-- A state `u` has an outgoing edge in `M.transitionGraph` if and only if it has an outgoing edge
in `M.dependencyGraph`. -/
theorem exists_transitionGraph_adj_iff_exists_dependencyGraph_adj
    (M : DispersionModel V) (u : V) :
    (∃ w : V, M.transitionGraph.Adj u w) ↔ (∃ v : V, M.dependencyGraph.Adj u v) := by
  simp only [transitionGraph_adj, dependencyGraph_adj, M.diag_rate_pos_iff]
  exact ⟨fun ⟨w, huw, v, hpos⟩ ↦ ⟨v, w, huw.symm, hpos⟩,
    fun ⟨v, w, hwu, hpos⟩ ↦ ⟨w, hwu.symm, v, hpos⟩⟩

/-- A state `u` is a sink in `M.dependencyGraph` if and only if it is a sink in
`M.transitionGraph`. -/
theorem isSink_dependencyGraph_iff_isSink_transitionGraph (M : DispersionModel V) (u : V) :
    M.dependencyGraph.IsSink u ↔ M.transitionGraph.IsSink u := by
  rw [← not_iff_not, not_isSink_iff, not_isSink_iff,
    M.exists_transitionGraph_adj_iff_exists_dependencyGraph_adj u]

/-- The state rate matrix $B_i \in \mathbb{R}^{V \times V}$, whose row $n \ne i$ has entries
$\beta^i_{nk}$ and whose row $n = i$ has entries $-\beta^i_{ik}$. -/
def rateMatrix (M : DispersionModel V) (i : V) : Matrix V V ℝ :=
  Matrix.of fun n k ↦ if n = i then -M.rate i i k else M.rate i n k

lemma rateMatrix_def (M : DispersionModel V) (i : V) :
    M.rateMatrix i = Matrix.of fun n k ↦ if n = i then -M.rate i i k else M.rate i n k := by rfl

@[simp, grind =] theorem rateMatrix_apply (M : DispersionModel V) (i n k : V) :
    M.rateMatrix i n k = if n = i then -M.rate i i k else M.rate i n k := by rfl

/-- Diagonal-row evaluation of `DispersionModel.rateMatrix`. -/
theorem rateMatrix_apply_self (M : DispersionModel V) (i k : V) :
    M.rateMatrix i i k = -M.rate i i k := by simp [rateMatrix_apply]

/-- Off-diagonal-row evaluation of `DispersionModel.rateMatrix`. -/
theorem rateMatrix_apply_of_ne (M : DispersionModel V) {i n : V} (k : V) (hni : n ≠ i) :
    M.rateMatrix i n k = M.rate i n k := by simp [rateMatrix_apply, hni]

/-- The `(V × V) × (V × V)` block-diagonal rate matrix `diag(B₁, ..., B_N)`. -/
def blockRateMatrix (M : DispersionModel V) : Matrix (V × V) (V × V) ℝ :=
  Matrix.of fun (i, n) (j, k) ↦ if i = j then M.rateMatrix i n k else 0

lemma blockRateMatrix_def (M : DispersionModel V) :
    M.blockRateMatrix =
      Matrix.of fun (i, n) (j, k) ↦ if i = j then M.rateMatrix i n k else 0 := by rfl

@[simp, grind =] theorem blockRateMatrix_apply (M : DispersionModel V) (p q : V × V) :
    M.blockRateMatrix p q = if p.1 = q.1 then M.rateMatrix p.1 p.2 q.2 else 0 := by rfl

/-- A trajectory `y : ℝ → V → ℝ` is a solution to the interaction-driven dispersion model `M` if
its initial state satisfies $0 < y_i(0) < 1$ for all $i \in V$ with $\sum_i y_i(0) = 1$, and for
all $t \ge 0$ and $i \in V$, $s \mapsto y_i(s)$ has derivative $I_i(y(t)) - O_i(y(t))$ at $t$. -/
structure IsSolution (M : DispersionModel V) (y : ℝ → V → ℝ) : Prop where
  /-- Every state starts with a strictly positive initial fraction: $0 < y_i(0)$. -/
  init_pos : ∀ i : V, 0 < y 0 i
  /-- Every state starts with an initial fraction strictly less than $1$: $y_i(0) < 1$. -/
  init_lt_one : ∀ i : V, y 0 i < 1
  /-- Initial population conservation: $\sum_{i \in V} y_i(0) = 1$. -/
  sum_init : ∑ i : V, y 0 i = 1
  /-- Coupled differential equations $\frac{d}{dt} y_i(t) = I_i(y(t)) - O_i(y(t))$ on $[0, \infty)$.
  -/
  hasDerivAt_apply : ∀ t ≥ 0, ∀ i : V, HasDerivAt (fun s ↦ y s i) (M.netFlow (y t) i) t

end DispersionModel
end Papers.arxiv_2511_02437
