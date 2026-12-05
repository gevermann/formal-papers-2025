module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2507_12199.Defs
public import Papers.arxiv_2507_12199.ImplicationGammaTwo
public import Papers.arxiv_2507_12199.PartitionPolytope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear Network Flow Model and McCormick / RLT Linearizations

This module formalizes the bilinear network flow formulation and its edgewise McCormick /
strengthened RLT linearizations for the Token Meeting Problem (TMP) from Sections 4.1–4.2 of
`arXiv:2507.12199v1` under standard Lean axioms (the aggregated `ZEQ`/`ZIEQ` models, symmetry
breaking, and the `ZOPT` cost-of-optimality model live in `RoutingModelsZ`, `RoutingSymmetry`,
and `CostOfOptimality`).

Given a finite hardware graph `H : SimpleGraph V` and algorithm graph `A : SimpleGraph Q` over a
time horizon `T : ℕ` (`1 ≤ T`, representing `T - 1` swap steps), we establish:
- closed neighborhoods `closedNeighbors`, the time-expanded hardware digraph predicate
  `IsTimeExpandedArc`, the bilinear network flow model `IsFeasibleNetworkFlow`, and its swap
  objective `networkFlowSwapCount`, together with exact soundness, completeness, evenness of the
  directed-arc flow sum, and optimal value `minSwapsAt H A (T - 1)`,
- the McCormick connection model `IsFeasibleYEQ` and strengthened RLT connection model
  `IsFeasibleYIEQ`, their projection equivalences with `IsFeasibleNetworkFlow`, optimal values
  `minSwapsAt H A (T - 1)`, and the polyhedral bridge placing each `(p, q)` connection slice of
  `IsFeasibleYIEQ` inside `subPolytopeYLe H T` via `subPolytopeYLe_eq_linear`.

## Main declarations

- `Papers.arxiv_2507_12199.closedNeighbors`, `IsTimeExpandedArc`, `IsFeasibleFlowBackbone`,
  `IsFeasibleNetworkFlow`, `networkFlowSwapCount`,
  `sum_directedEdges_eq_two_mul_networkFlowSwapCount`,
  `Solution.exists_isFeasibleNetworkFlow`, `IsFeasibleNetworkFlow.exists_solution`,
  `exists_isFeasibleNetworkFlow_iff`, `iInf_networkFlowSwapCount_eq_minSwapsAt`.
- `Papers.arxiv_2507_12199.IsFeasibleYEQ`, `IsFeasibleYIEQ`, `IsFeasibleYEQ.toYIEQ`,
  `IsFeasibleYIEQ.toNetworkFlow`, `exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow`,
  `exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow`, `iInf_isFeasibleYEQ_eq_minSwapsAt`,
  `iInf_isFeasibleYIEQ_eq_minSwapsAt`, `connectionSliceY`, `connectionSliceY_mem_subPolytopeYLe`.

## Source correspondence

- `model:1model` and `fig:example_time_exanded_graph` (`content.tex` lines 640–692):
  `closedNeighbors`, `IsTimeExpandedArc`, `IsFeasibleFlowBackbone`, `IsFeasibleNetworkFlow`,
  `networkFlowSwapCount`, `Solution.exists_isFeasibleNetworkFlow`,
  `IsFeasibleNetworkFlow.exists_solution`, `iInf_networkFlowSwapCount_eq_minSwapsAt`.
- Models `YEQ` and `YIEQ` (`content.tex` lines 694–730): `IsFeasibleYEQ`, `IsFeasibleYIEQ`,
  `IsFeasibleYEQ.toYIEQ`, `IsFeasibleYIEQ.toNetworkFlow`,
  `exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow`,
  `exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow`, `iInf_isFeasibleYEQ_eq_minSwapsAt`,
  `iInf_isFeasibleYIEQ_eq_minSwapsAt`, `connectionSliceY_mem_subPolytopeYLe`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Closed Neighborhoods, Time-Expanded Graph, and Bilinear Network Flow Model -/

section NetworkFlowModel

/-- Closed neighborhood $\bar{N}(i) = N(i) \cup \{i\}$ of a node `i` in a finite simple graph
`H`. -/
def closedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) : Finset V :=
  insert i (H.neighborFinset i)

theorem closedNeighbors_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    closedNeighbors H i = insert i (H.neighborFinset i) := by rfl

@[simp, grind =]
theorem mem_closedNeighbors_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {i j : V} :
    j ∈ closedNeighbors H i ↔ j = i ∨ H.Adj i j := by
  rw [closedNeighbors_def, Finset.mem_insert, H.mem_neighborFinset]

theorem self_mem_closedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    i ∈ closedNeighbors H i :=
  mem_closedNeighbors_iff.mpr (Or.inl rfl)

theorem mem_closedNeighbors_comm {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {i j : V} :
    j ∈ closedNeighbors H i ↔ i ∈ closedNeighbors H j := by
  simp only [mem_closedNeighbors_iff, eq_comm, H.adj_comm]

/-- Directed arc relation of the time-expanded hardware graph $H^{\mathrm{ext}}$ on `Fin T × V`,
connecting `(t, i)` to `(t + 1, j)` whenever `j = i` or `H.Adj i j`. -/
def IsTimeExpandedArc {V : Type*} (H : SimpleGraph V) (T : ℕ)
    (u v : Fin T × V) : Prop :=
  u.1.1 + 1 = v.1.1 ∧ (u.2 = v.2 ∨ H.Adj u.2 v.2)

theorem isTimeExpandedArc_def {V : Type*} (H : SimpleGraph V) (T : ℕ) :
    IsTimeExpandedArc H T =
      fun u v : Fin T × V ↦ u.1.1 + 1 = v.1.1 ∧ (u.2 = v.2 ∨ H.Adj u.2 v.2) := by rfl

@[simp, grind =]
theorem isTimeExpandedArc_iff {V : Type*} {H : SimpleGraph V} {T : ℕ}
    {u v : Fin T × V} :
    IsTimeExpandedArc H T u v ↔ u.1.1 + 1 = v.1.1 ∧ (u.2 = v.2 ∨ H.Adj u.2 v.2) := by rfl

/-- Common location-and-routing flow backbone shared by the TMP integer programming models over
horizon `T`: per-step bijective assignment equations, flow conservation between `w` and `x`,
two-cycle swap symmetry on edges of `H`, binary domains, and zero routing outside
`closedNeighbors H i`. -/
def IsFeasibleFlowBackbone {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) : Prop :=
  (∀ (t : Fin T) (i : V), ∑ p : Q, w t p i = 1) ∧
  (∀ (t : Fin T) (p : Q), ∑ i : V, w t p i = 1) ∧
  (∀ (t : Fin (T - 1)) (p : Q) (i : V),
    ∑ j ∈ closedNeighbors H i, x t p i j = w ⟨t.1, by omega⟩ p i) ∧
  (∀ (t : Fin (T - 1)) (p : Q) (i : V),
    ∑ j ∈ closedNeighbors H i, x t p j i = w ⟨t.1 + 1, by omega⟩ p i) ∧
  (∀ (t : Fin (T - 1)) (i j : V), H.Adj i j →
    ∑ p : Q, x t p i j = ∑ p : Q, x t p j i) ∧
  (∀ (t : Fin T) (p : Q) (i : V), w t p i = 0 ∨ w t p i = 1) ∧
  (∀ (t : Fin (T - 1)) (p : Q) (i : V),
    ∀ j ∈ closedNeighbors H i, x t p i j = 0 ∨ x t p i j = 1) ∧
  (∀ (t : Fin (T - 1)) (p : Q) (i j : V), j ≠ i ∧ ¬ H.Adj i j → x t p i j = 0)

theorem isFeasibleFlowBackbone_def {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    IsFeasibleFlowBackbone H T w x =
      ((∀ (t : Fin T) (i : V), ∑ p : Q, w t p i = 1) ∧
       (∀ (t : Fin T) (p : Q), ∑ i : V, w t p i = 1) ∧
       (∀ (t : Fin (T - 1)) (p : Q) (i : V),
         ∑ j ∈ closedNeighbors H i, x t p i j = w ⟨t.1, by omega⟩ p i) ∧
       (∀ (t : Fin (T - 1)) (p : Q) (i : V),
         ∑ j ∈ closedNeighbors H i, x t p j i = w ⟨t.1 + 1, by omega⟩ p i) ∧
       (∀ (t : Fin (T - 1)) (i j : V), H.Adj i j →
         ∑ p : Q, x t p i j = ∑ p : Q, x t p j i) ∧
       (∀ (t : Fin T) (p : Q) (i : V), w t p i = 0 ∨ w t p i = 1) ∧
       (∀ (t : Fin (T - 1)) (p : Q) (i : V),
         ∀ j ∈ closedNeighbors H i, x t p i j = 0 ∨ x t p i j = 1) ∧
       (∀ (t : Fin (T - 1)) (p : Q) (i j : V), j ≠ i ∧ ¬ H.Adj i j → x t p i j = 0)) := by rfl

@[simp, grind =]
theorem isFeasibleFlowBackbone_iff {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} :
    IsFeasibleFlowBackbone H T w x ↔
      (∀ (t : Fin T) (i : V), ∑ p : Q, w t p i = 1) ∧
      (∀ (t : Fin T) (p : Q), ∑ i : V, w t p i = 1) ∧
      (∀ (t : Fin (T - 1)) (p : Q) (i : V),
        ∑ j ∈ closedNeighbors H i, x t p i j = w ⟨t.1, by omega⟩ p i) ∧
      (∀ (t : Fin (T - 1)) (p : Q) (i : V),
        ∑ j ∈ closedNeighbors H i, x t p j i = w ⟨t.1 + 1, by omega⟩ p i) ∧
      (∀ (t : Fin (T - 1)) (i j : V), H.Adj i j →
        ∑ p : Q, x t p i j = ∑ p : Q, x t p j i) ∧
      (∀ (t : Fin T) (p : Q) (i : V), w t p i = 0 ∨ w t p i = 1) ∧
      (∀ (t : Fin (T - 1)) (p : Q) (i : V),
        ∀ j ∈ closedNeighbors H i, x t p i j = 0 ∨ x t p i j = 1) ∧
      (∀ (t : Fin (T - 1)) (p : Q) (i j : V), j ≠ i ∧ ¬ H.Adj i j → x t p i j = 0) := by rfl

/-- Feasibility predicate for the bilinear network flow model of the Token Meeting Problem over
horizon `T` (`T - 1` swap steps). -/
def IsFeasibleNetworkFlow {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) : Prop :=
  IsFeasibleFlowBackbone H T w x ∧
    ∀ p q : Q, A.Adj p q →
      1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2

theorem isFeasibleNetworkFlow_def {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    IsFeasibleNetworkFlow H A T w x =
      (IsFeasibleFlowBackbone H T w x ∧
        ∀ p q : Q, A.Adj p q →
          1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2) := by rfl

@[simp, grind =]
theorem isFeasibleNetworkFlow_iff {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ} :
    IsFeasibleNetworkFlow H A T w x ↔
      IsFeasibleFlowBackbone H T w x ∧
        ∀ p q : Q, A.Adj p q →
          1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 := by rfl

/-- Swap-count objective $\frac{1}{2} \sum_{t=1}^{T-1} \sum_{p \in Q} \sum_{(i,j) \in \bar{E}}
x^t_{pij}$ of the network flow routing model. -/
noncomputable def networkFlowSwapCount {V Q : Type*} [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (T : ℕ) (x : Fin (T - 1) → Q → V → V → ℤ) : ℕ :=
  (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, (x t p ij.1 ij.2).toNat) / 2

theorem networkFlowSwapCount_def {V Q : Type*} [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (T : ℕ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    networkFlowSwapCount H T x =
      (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, (x t p ij.1 ij.2).toNat) / 2 := by
  rfl

private theorem existsUnique_of_binary_sum_one {ι : Type*} [Fintype ι] {v : ι → ℤ}
    (hbin : ∀ i, v i = 0 ∨ v i = 1) (hsum : ∑ i, v i = 1) :
    ∃! i : ι, v i = 1 := by
  classical
  have hnn : ∀ i, 0 ≤ v i := fun i ↦ by rcases hbin i with h | h <;> omega
  have hex : ∃ i : ι, v i = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i, v i = 0 := fun i ↦ (hbin i).resolve_right (hall i)
    simp [h0] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hge : 1 + 1 ≤ ∑ k : ι, v k := by
    calc (1 : ℤ) + 1 = v i + v i₀ := by omega
      _ = ∑ k ∈ ({i, i₀} : Finset ι), v k := by rw [Finset.sum_pair hne]
      _ ≤ ∑ k : ι, v k := Finset.sum_le_univ_sum_of_nonneg hnn
  omega

/-- Every feasible `(w, x)` of `IsFeasibleFlowBackbone H T w x` induces a sequence of token-to-node
bijections `f : Fin T → (Q ≃ V)` characterizing `w` and `x` via exact indicator formulas. -/
private theorem backbone_decomposition {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) :
    ∃ f : Fin T → (Q ≃ V),
      (∀ (t : Fin T) (p : Q) (i : V), w t p i = if f t p = i then 1 else 0) ∧
      (∀ (t : Fin (T - 1)) (p : Q) (i j : V),
        x t p i j = if i = f ⟨t.1, by omega⟩ p ∧ j = f ⟨t.1 + 1, by omega⟩ p then 1 else 0) ∧
      (∀ (t : Fin (T - 1)) (p : Q),
        f ⟨t.1 + 1, by omega⟩ p ∈ closedNeighbors H (f ⟨t.1, by omega⟩ p)) := by
  classical
  rcases hb with ⟨hw_col, hw_row, hx_out, hx_in, _, hw_bin, hx_bin, hx_zero⟩
  have huniq_node : ∀ (t : Fin T) (p : Q), ∃! i : V, w t p i = 1 :=
    fun t p ↦ existsUnique_of_binary_sum_one (hw_bin t p) (hw_row t p)
  have huniq_tok : ∀ (t : Fin T) (i : V), ∃! p : Q, w t p i = 1 :=
    fun t i ↦ existsUnique_of_binary_sum_one (fun p ↦ hw_bin t p i) (hw_col t i)
  let f : Fin T → (Q ≃ V) := fun t ↦
    { toFun := fun p ↦ (huniq_node t p).choose
      invFun := fun i ↦ (huniq_tok t i).choose
      left_inv := fun p ↦
        (huniq_tok t ((huniq_node t p).choose)).unique
          (huniq_tok t ((huniq_node t p).choose)).choose_spec.1
          (huniq_node t p).choose_spec.1
      right_inv := fun i ↦
        (huniq_node t ((huniq_tok t i).choose)).unique
          (huniq_node t ((huniq_tok t i).choose)).choose_spec.1
          (huniq_tok t i).choose_spec.1 }
  have hw_eq : ∀ (t : Fin T) (p : Q) (i : V), w t p i = if f t p = i then 1 else 0 := by
    intro t p i
    by_cases hfi : f t p = i
    · rw [ite_eq_left hfi, ← hfi]
      exact (huniq_node t p).choose_spec.1
    · rw [ite_eq_right hfi]
      exact (hw_bin t p i).resolve_right fun h1 ↦
        hfi ((huniq_node t p).unique (huniq_node t p).choose_spec.1 h1)
  have hx_all_bin : ∀ (t : Fin (T - 1)) (p : Q) (i j : V), x t p i j = 0 ∨ x t p i j = 1 := by
    intro t p i j
    by_cases hj : j ∈ closedNeighbors H i
    · exact hx_bin t p i j hj
    · rw [mem_closedNeighbors_iff, not_or] at hj
      exact Or.inl (hx_zero t p i j hj)
  have hx_nn : ∀ (t : Fin (T - 1)) (p : Q) (i j : V), 0 ≤ x t p i j := fun t p i j ↦ by
    rcases hx_all_bin t p i j with h | h <;> omega
  have hx_sum_out : ∀ (t : Fin (T - 1)) (p : Q) (i : V),
      ∑ j : V, x t p i j = w ⟨t.1, by omega⟩ p i := by
    intro t p i
    rw [← hx_out t p i]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_closedNeighbors_iff, not_or] at hj
    exact hx_zero t p i j hj
  have hx_sum_in : ∀ (t : Fin (T - 1)) (p : Q) (i : V),
      ∑ j : V, x t p j i = w ⟨t.1 + 1, by omega⟩ p i := by
    intro t p i
    rw [← hx_in t p i]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_closedNeighbors_comm, mem_closedNeighbors_iff, not_or] at hj
    exact hx_zero t p j i hj
  have hx_eq : ∀ (t : Fin (T - 1)) (p : Q) (i j : V),
      x t p i j = if i = f ⟨t.1, by omega⟩ p ∧ j = f ⟨t.1 + 1, by omega⟩ p then 1 else 0 := by
    intro t p i j
    set t₀ : Fin T := ⟨t.1, by omega⟩
    set t₁ : Fin T := ⟨t.1 + 1, by omega⟩
    have hout_zero : ∀ i' ≠ f t₀ p, ∀ j', x t p i' j' = 0 := by
      intro i' hi' j'
      have hs : ∑ k : V, x t p i' k = 0 := by
        rw [hx_sum_out, hw_eq, ite_eq_right (Ne.symm hi')]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx_nn t p i' k).mp hs j'
        (Finset.mem_univ j')
    have hin_zero : ∀ j' ≠ f t₁ p, ∀ i', x t p i' j' = 0 := by
      intro j' hj' i'
      have hs : ∑ k : V, x t p k j' = 0 := by
        rw [hx_sum_in, hw_eq, ite_eq_right (Ne.symm hj')]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx_nn t p k j').mp hs i'
        (Finset.mem_univ i')
    by_cases hij : i = f t₀ p ∧ j = f t₁ p
    · rw [ite_eq_left hij]
      rcases hij with ⟨rfl, rfl⟩
      have hs := hx_sum_out t p (f t₀ p)
      rw [hw_eq, ite_eq_left rfl,
        Finset.sum_eq_single (f t₁ p) (fun k _ hk ↦ hin_zero k hk (f t₀ p))
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hs
      exact hs
    · rw [ite_eq_right hij]
      by_cases hi : i = f t₀ p
      · exact hin_zero j (fun hj ↦ hij ⟨hi, hj⟩) i
      · exact hout_zero i hi j
  refine ⟨f, hw_eq, hx_eq, fun t p ↦ ?_⟩
  by_contra hnot
  have h1 : x t p (f ⟨t.1, by omega⟩ p) (f ⟨t.1 + 1, by omega⟩ p) = 1 := by
    rw [hx_eq, ite_eq_left ⟨rfl, rfl⟩]
  rw [mem_closedNeighbors_iff, not_or] at hnot
  have h0 := hx_zero t p (f ⟨t.1, by omega⟩ p) (f ⟨t.1 + 1, by omega⟩ p) hnot
  omega

/-- Every feasible solution `(w, x)` of `IsFeasibleFlowBackbone H T w x` traces out `|Q|`
vertex-disjoint paths in the time-expanded hardware digraph `IsTimeExpandedArc H T`. -/
theorem exists_timeExpandedPaths_of_isFeasibleFlowBackbone {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) :
    ∃ path : Q → Fin T → Fin T × V,
      (∀ (p : Q) (t : Fin T), (path p t).1 = t ∧ w t p (path p t).2 = 1) ∧
      (∀ (p : Q) (t : Fin (T - 1)),
        IsTimeExpandedArc H T (path p ⟨t.1, by omega⟩) (path p ⟨t.1 + 1, by omega⟩)) ∧
      (∀ ⦃p q : Q⦄, p ≠ q → ∀ t₁ t₂ : Fin T, path p t₁ ≠ path q t₂) := by
  obtain ⟨f, hw, _, hstep⟩ := backbone_decomposition hb
  refine ⟨fun p t ↦ (t, f t p), fun p t ↦ ⟨rfl, by rw [hw, ite_eq_left rfl]⟩, fun p t ↦ ?_,
    fun p q hpq t₁ t₂ heq ↦ ?_⟩
  · rw [isTimeExpandedArc_iff]
    refine ⟨rfl, ?_⟩
    rcases mem_closedNeighbors_iff.mp (hstep t p) with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj
  · rcases Prod.mk.inj heq with ⟨rfl, hf⟩
    exact hpq ((f t₁).injective hf)

private theorem card_directedEdges_filter_perm_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    ((directedEdges H).filter fun ij : V × V ↦ matchingPerm M ij.1 = ij.2).card =
      2 * M.card := by
  let S := (directedEdges H).filter fun ij : V × V ↦ matchingPerm M ij.1 = ij.2
  have himg : S.image (fun ij : V × V ↦ s(ij.1, ij.2)) = M := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [S, Finset.mem_image, Finset.mem_filter, mem_directedEdges_iff, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨hadj, hperm⟩, heq⟩
        have hmem_M : ∃ w, s(a, w) ∈ M := by
          by_contra hno
          push Not at hno
          rw [matchingPerm_apply_of_not_mem hM hno] at hperm
          exact hadj.ne hperm
        obtain ⟨w, haw⟩ := hmem_M
        have hbw : b = w := by rw [← hperm, matchingPerm_apply_of_mem hM haw]
        rw [← heq, hbw]
        exact haw
      · intro huv
        exact ⟨u, v, ⟨hM.adj_of_mem huv, matchingPerm_apply_of_mem hM huv⟩, rfl⟩
  have hfib : ∀ e ∈ S.image (fun ij : V × V ↦ s(ij.1, ij.2)),
      (S.filter fun ij : V × V ↦ s(ij.1, ij.2) = e).card = 2 := by
    intro e he
    rw [himg] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := hM.adj_of_mem he
      have hne : (u, v) ≠ (v, u) := fun h ↦ hadj.ne (Prod.mk.inj h).1
      have hset : S.filter (fun ij : V × V ↦ s(ij.1, ij.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, mem_directedEdges_iff, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hadj, matchingPerm_apply_of_mem hM he⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hadj.symm, matchingPerm_apply_of_mem_right hM he⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_image (fun ij : V × V ↦ s(ij.1, ij.2)) S
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, himg, mul_comm]

/-- Completeness of the flow backbone: every `(w, x)` satisfying `IsFeasibleFlowBackbone H T w x`
(for `1 ≤ T`) induces an initial bijection `init : Q ≃ V` and `T - 1` swap matchings whose evolved
allocations match `w` and whose total swap count equals `networkFlowSwapCount H T x`, while the
directed-arc sum of `x` is non-negative and even. -/
private theorem backbone_extract_matchings {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) :
    ∃ (init : Q ≃ V) (matchings : List (Finset (Sym2 V))),
      matchings.length = T - 1 ∧
      (∀ M ∈ matchings, IsMatchingSet H M) ∧
      (∀ (t : Fin T) (p : Q) (i : V),
        w t p i = if stepBijection init matchings t.1 p = i then 1 else 0) ∧
      (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, (x t p ij.1 ij.2).toNat) =
        2 * (matchings.map Finset.card).sum ∧
      (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2) =
        2 * ((matchings.map Finset.card).sum : ℤ) := by
  classical
  obtain ⟨f, hw_eq, hx_eq, hstep⟩ := backbone_decomposition hb
  have hx_cyc := hb.2.2.2.2.1
  let π : Fin (T - 1) → Equiv.Perm V :=
    fun t ↦ (f ⟨t.1, by omega⟩).symm.trans (f ⟨t.1 + 1, by omega⟩)
  have hsum_p : ∀ (t : Fin (T - 1)) (i j : V),
      ∑ p : Q, x t p i j = if π t i = j then 1 else 0 := by
    intro t i j
    have heq_p : ∀ p : Q,
        (i = f ⟨t.1, by omega⟩ p ∧ j = f ⟨t.1 + 1, by omega⟩ p) ↔
          (p = (f ⟨t.1, by omega⟩).symm i ∧ π t i = j) := by
      intro p
      constructor
      · rintro ⟨rfl, rfl⟩
        simp [π]
      · rintro ⟨rfl, rfl⟩
        simp [π]
    simp_rw [hx_eq, heq_p]
    by_cases hπ : π t i = j
    · simp [hπ]
    · simp [hπ]
  have hπ_adj_or_eq : ∀ (t : Fin (T - 1)) (i : V), π t i = i ∨ H.Adj i (π t i) := by
    intro t i
    have hmem := hstep t ((f ⟨t.1, by omega⟩).symm i)
    simp only [Equiv.apply_symm_apply] at hmem
    exact mem_closedNeighbors_iff.mp hmem
  have hπ_inv : ∀ (t : Fin (T - 1)) (i : V), π t (π t i) = i := by
    intro t i
    rcases hπ_adj_or_eq t i with hfix | hadj
    · rw [hfix, hfix]
    · have hcyc := hx_cyc t i (π t i) hadj
      rw [hsum_p, hsum_p, ite_eq_left rfl] at hcyc
      by_cases hback : π t (π t i) = i
      · exact hback
      · rw [ite_eq_right hback] at hcyc
        omega
  let Mfn : Fin (T - 1) → Finset (Sym2 V) := fun t ↦
    ((directedEdges H).filter fun ij : V × V ↦ π t ij.1 = ij.2).image
      (fun ij : V × V ↦ s(ij.1, ij.2))
  have hmem_Mfn : ∀ (t : Fin (T - 1)) {u v : V},
      s(u, v) ∈ Mfn t ↔ H.Adj u v ∧ π t u = v := by
    intro t u v
    simp only [Mfn, Finset.mem_image, Finset.mem_filter, mem_directedEdges_iff, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hadj, hab⟩, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, hab⟩
      · exact ⟨hadj.symm, by rw [← hab, hπ_inv]⟩
    · rintro ⟨hadj, huv⟩
      exact ⟨u, v, ⟨hadj, huv⟩, rfl⟩
  have hM_match : ∀ t : Fin (T - 1), IsMatchingSet H (Mfn t) := by
    intro t
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact H.mem_edgeSet.mpr ((hmem_Mfn t).mp he).1
    · obtain ⟨w₁, rfl⟩ : ∃ w₁, e₁ = s(v, w₁) := by
        induction e₁ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨w₂, rfl⟩ : ∃ w₂, e₂ = s(v, w₂) := by
        induction e₂ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have h1 := (hmem_Mfn t).mp he₁
      have h2 := (hmem_Mfn t).mp he₂
      exact hne (by rw [← h1.2, ← h2.2])
  have hM_perm : ∀ t : Fin (T - 1), matchingPerm (Mfn t) = π t := by
    intro t
    ext i
    rcases hπ_adj_or_eq t i with hfix | hadj
    · rw [hfix]
      refine matchingPerm_apply_of_not_mem (hM_match t) fun w hmem ↦ ?_
      rcases (hmem_Mfn t).mp hmem with ⟨hiw, hπiw⟩
      exact hiw.ne (hfix.symm.trans hπiw)
    · exact matchingPerm_apply_of_mem (hM_match t) ((hmem_Mfn t).mpr ⟨hadj, rfl⟩)
  let matchings := List.ofFn Mfn
  have hbij : ∀ (u : ℕ) (hu : u < T),
      stepBijection (f ⟨0, hT⟩) matchings u = f ⟨u, hu⟩ := by
    intro u
    induction u with
    | zero => intro _; simp [matchings]
    | succ u' ih =>
      intro hu
      have hlt : u' < matchings.length := by simp [matchings]; omega
      rw [stepBijection_succ_of_lt _ _ hlt, ih (by omega)]
      have hget : matchings[u'] = Mfn ⟨u', by omega⟩ := by simp [matchings]
      rw [hget, hM_perm]
      ext p
      simp [π]
  have hstep_nat : ∀ t : Fin (T - 1),
      ∑ p : Q, ∑ ij ∈ directedEdges H, (x t p ij.1 ij.2).toNat = 2 * (Mfn t).card := by
    intro t
    rw [Finset.sum_comm]
    have dinner : ∀ ij ∈ directedEdges H,
        ∑ p : Q, (x t p ij.1 ij.2).toNat = if matchingPerm (Mfn t) ij.1 = ij.2 then 1 else 0 := by
      intro ij _
      have hcast : ((∑ p : Q, (x t p ij.1 ij.2).toNat : ℕ) : ℤ) = ∑ p : Q, x t p ij.1 ij.2 := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hx_eq]
        split_ifs <;> simp
      rw [hsum_p, ← hM_perm t] at hcast
      split_ifs at hcast ⊢ <;> omega
    rw [Finset.sum_congr rfl dinner, Finset.sum_boole, Nat.cast_id]
    exact card_directedEdges_filter_perm_eq_two_mul (hM_match t)
  have hstep_int : ∀ t : Fin (T - 1),
      ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 = 2 * ((Mfn t).card : ℤ) := by
    intro t
    have hcast : ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 =
        ((∑ p : Q, ∑ ij ∈ directedEdges H, (x t p ij.1 ij.2).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [hx_eq]
      split_ifs <;> simp
    rw [hcast, hstep_nat t, Nat.cast_mul, Nat.cast_ofNat]
  have hsum_cards : (matchings.map Finset.card).sum = ∑ t : Fin (T - 1), (Mfn t).card := by
    simp [matchings, List.map_ofFn, List.sum_ofFn]
  refine ⟨f ⟨0, hT⟩, matchings, by simp [matchings], ?_, ?_, ?_, ?_⟩
  · intro M hM
    rcases List.mem_ofFn.mp hM with ⟨t, rfl⟩
    exact hM_match t
  · intro t p i
    rw [hw_eq, hbij t.1 t.isLt]
  · simp_rw [hstep_nat, ← Finset.mul_sum, hsum_cards]
  · simp_rw [hstep_int, ← Finset.mul_sum, hsum_cards, Nat.cast_sum]

/-- On any feasible `(w, x)` of `IsFeasibleFlowBackbone H T w x` (with `1 ≤ T`), the total directed
arc flow sum is non-negative and even, equaling `2 * networkFlowSwapCount H T x`. -/
theorem sum_directedEdges_eq_two_mul_networkFlowSwapCount {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : ℕ} (hT : 1 ≤ T)
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hb : IsFeasibleFlowBackbone H T w x) :
    (0 ≤ ∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2) ∧
    Even (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2) ∧
    (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2) =
      2 * (networkFlowSwapCount H T x : ℤ) := by
  obtain ⟨_, matchings, _, _, _, hnat, hint⟩ := backbone_extract_matchings hT hb
  have hswap : networkFlowSwapCount H T x = (matchings.map Finset.card).sum := by
    rw [networkFlowSwapCount_def, hnat, Nat.mul_div_right _ (by decide)]
  rw [hint, hswap]
  exact ⟨by positivity, ⟨(matchings.map Finset.card).sum, by ring⟩, rfl⟩

/-- Canonical location variables `w^t_{pi}` induced by a TMP solution `S`. -/
private noncomputable def solutionW {V Q : Type*} [DecidableEq V]
    {H : SimpleGraph V} {A : SimpleGraph Q} (S : Solution H A) (T : ℕ) :
    Fin T → Q → V → ℤ :=
  fun t p i ↦ if stepBijection S.init S.matchings t.1 p = i then 1 else 0

/-- Canonical routing variables `x^t_{pij}` induced by a TMP solution `S`. -/
private noncomputable def solutionX {V Q : Type*} [DecidableEq V]
    {H : SimpleGraph V} {A : SimpleGraph Q} (S : Solution H A) (T : ℕ) :
    Fin (T - 1) → Q → V → V → ℤ :=
  fun t p i j ↦
    if stepBijection S.init S.matchings t.1 p = i ∧
       stepBijection S.init S.matchings (t.1 + 1) p = j then 1 else 0

private theorem solutionWX_backbone_and_swaps {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hsteps : S.numSteps = T - 1) :
    IsFeasibleFlowBackbone H T (solutionW S T) (solutionX S T) ∧
      (∑ t : Fin (T - 1), ∑ p : Q, ∑ ij ∈ directedEdges H, (solutionX S T t p ij.1 ij.2).toNat) =
        2 * S.numSwaps := by
  have hlen : S.matchings.length = T - 1 := S.numSteps_def.symm.trans hsteps
  have hclosed : ∀ (t : Fin (T - 1)) (p : Q),
      stepBijection S.init S.matchings (t.1 + 1) p ∈
        closedNeighbors H (stepBijection S.init S.matchings t.1 p) := by
    intro t p
    have hlt : t.1 < S.matchings.length := by omega
    have hM : IsMatchingSet H S.matchings[t.1] := S.isMatching _ (List.getElem_mem _)
    rw [stepBijection_succ_of_lt _ _ hlt]
    simp only [Equiv.trans_apply, mem_closedNeighbors_iff]
    set u := stepBijection S.init S.matchings t.1 p
    by_cases hex : ∃ v, s(u, v) ∈ S.matchings[t.1]
    · obtain ⟨v, huv⟩ := hex
      rw [matchingPerm_apply_of_mem hM huv]
      exact Or.inr (hM.adj_of_mem huv)
    · push Not at hex
      rw [matchingPerm_apply_of_not_mem hM hex]
      exact Or.inl rfl
  have hsum_p : ∀ (t : Fin (T - 1)) (i j : V),
      ∑ p : Q, solutionX S T t p i j =
        if matchingPerm (S.matchings[t.1]'(by omega)) i = j then 1 else 0 := by
    intro t i j
    have hlt : t.1 < S.matchings.length := by omega
    let q₀ := (stepBijection S.init S.matchings t.1).symm i
    simp only [solutionX]
    by_cases hm : matchingPerm (S.matchings[t.1]'hlt) i = j
    · rw [ite_eq_left hm, Finset.sum_eq_single q₀]
      · simp [q₀, stepBijection_succ_of_lt _ _ hlt, hm]
      · intro p _ hp
        have hne : stepBijection S.init S.matchings t.1 p ≠ i := fun h ↦
          hp (by dsimp only [q₀]; rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    · rw [ite_eq_right hm, Finset.sum_eq_zero]
      intro p _
      by_cases hp : stepBijection S.init S.matchings t.1 p = i
      · have hne : stepBijection S.init S.matchings (t.1 + 1) p ≠ j := by
          rw [stepBijection_succ_of_lt _ _ hlt, Equiv.trans_apply, hp]
          exact hm
        simp [hne]
      · simp [hp]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t i
    let q₀ := (stepBijection S.init S.matchings t.1).symm i
    simp only [solutionW]
    rw [Finset.sum_eq_single q₀]
    · simp [q₀]
    · intro p _ hp
      have hne : stepBijection S.init S.matchings t.1 p ≠ i := fun h ↦
        hp (by dsimp only [q₀]; rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  · intro t p
    simp [solutionW]
  · intro t p i
    by_cases hfi : stepBijection S.init S.matchings t.1 p = i
    · subst hfi
      have hmem := hclosed t p
      simp [solutionX, solutionW, hmem]
    · simp [solutionX, solutionW, hfi]
  · intro t p i
    by_cases hfi : stepBijection S.init S.matchings (t.1 + 1) p = i
    · subst hfi
      have hmem : stepBijection S.init S.matchings t.1 p ∈
          closedNeighbors H (stepBijection S.init S.matchings (t.1 + 1) p) :=
        mem_closedNeighbors_comm.mp (hclosed t p)
      simp [solutionX, solutionW, hmem]
    · simp [solutionX, solutionW, hfi]
  · intro t i j _
    have hlt : t.1 < S.matchings.length := by omega
    have hM : IsMatchingSet H (S.matchings[t.1]'hlt) := S.isMatching _ (List.getElem_mem _)
    rw [hsum_p, hsum_p]
    have hiff : matchingPerm (S.matchings[t.1]'hlt) i = j ↔
        matchingPerm (S.matchings[t.1]'hlt) j = i :=
      ⟨fun h ↦ by rw [← h, matchingPerm_self_comp hM],
       fun h ↦ by rw [← h, matchingPerm_self_comp hM]⟩
    simp [hiff]
  · intro t p i
    simp only [solutionW]
    split_ifs <;> simp
  · intro t p i j _
    simp only [solutionX]
    split_ifs <;> simp
  · intro t p i j hj
    simp only [solutionX, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd (mem_closedNeighbors_iff.mp (hclosed t p)) (not_or.mpr hj)
  · have hstep_nat : ∀ t : Fin (T - 1),
        ∑ p : Q, ∑ ij ∈ directedEdges H, (solutionX S T t p ij.1 ij.2).toNat =
          2 * (S.matchings[t.1]'(by omega)).card := by
      intro t
      have hlt : t.1 < S.matchings.length := by omega
      have hM : IsMatchingSet H (S.matchings[t.1]'hlt) := S.isMatching _ (List.getElem_mem _)
      rw [Finset.sum_comm]
      have dinner : ∀ ij ∈ directedEdges H,
          ∑ p : Q, (solutionX S T t p ij.1 ij.2).toNat =
            if matchingPerm (S.matchings[t.1]'hlt) ij.1 = ij.2 then 1 else 0 := by
        intro ij _
        have hcast : ((∑ p : Q, (solutionX S T t p ij.1 ij.2).toNat : ℕ) : ℤ) =
            ∑ p : Q, solutionX S T t p ij.1 ij.2 := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [solutionX]
          split_ifs <;> simp
        rw [hsum_p] at hcast
        split_ifs at hcast ⊢ <;> omega
      rw [Finset.sum_congr rfl dinner, Finset.sum_boole, Nat.cast_id]
      exact card_directedEdges_filter_perm_eq_two_mul hM
    simp_rw [hstep_nat, ← Finset.mul_sum]
    congr 1
    rw [S.numSwaps_def]
    conv_rhs => rw [← List.ofFn_getElem (xs := S.matchings)]
    rw [List.map_ofFn, List.sum_ofFn]
    exact Fintype.sum_equiv (finCongr hlen.symm)
      (fun t ↦ (S.matchings[t.1]'(by omega)).card) (fun t ↦ S.matchings[t.1].card) fun _ ↦ rfl

private theorem solutionX_step_sum_int {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hsteps : S.numSteps = T - 1) (t : Fin (T - 1)) :
    have hlt : t.1 < S.matchings.length := by
      have := S.numSteps_def.symm.trans hsteps; omega
    ∑ p : Q, ∑ ij ∈ directedEdges H, solutionX S T t p ij.1 ij.2 =
      2 * ((S.matchings[t.1]'hlt).card : ℤ) := by
  have hlen : S.matchings.length = T - 1 := S.numSteps_def.symm.trans hsteps
  have hlt : t.1 < S.matchings.length := by omega
  have hM : IsMatchingSet H (S.matchings[t.1]'hlt) := S.isMatching _ (List.getElem_mem _)
  rw [Finset.sum_comm]
  have dinner : ∀ ij ∈ directedEdges H,
      ∑ p : Q, solutionX S T t p ij.1 ij.2 =
        if matchingPerm (S.matchings[t.1]'hlt) ij.1 = ij.2 then 1 else 0 := by
    intro ij _
    let q₀ := (stepBijection S.init S.matchings t.1).symm ij.1
    simp only [solutionX]
    by_cases hm : matchingPerm (S.matchings[t.1]'hlt) ij.1 = ij.2
    · rw [ite_eq_left hm, Finset.sum_eq_single q₀]
      · simp [q₀, stepBijection_succ_of_lt _ _ hlt, hm]
      · intro p _ hp
        have hne : stepBijection S.init S.matchings t.1 p ≠ ij.1 := fun h ↦
          hp (by dsimp only [q₀]; rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    · rw [ite_eq_right hm, Finset.sum_eq_zero]
      intro p _
      by_cases hp : stepBijection S.init S.matchings t.1 p = ij.1
      · have hne : stepBijection S.init S.matchings (t.1 + 1) p ≠ ij.2 := by
          rw [stepBijection_succ_of_lt _ _ hlt, Equiv.trans_apply, hp]
          exact hm
        simp [hne]
      · simp [hp]
  rw [Finset.sum_congr rfl dinner, Finset.sum_boole]
  exact_mod_cast card_directedEdges_filter_perm_eq_two_mul hM

/-- **Soundness of the Network Flow Model**: every `S : Solution H A` with `S.numSteps = T - 1`
(for `1 ≤ T`) induces feasible variables `(w, x)` satisfying `IsFeasibleNetworkFlow H A T w x`
with `networkFlowSwapCount H T x = S.numSwaps`. -/
theorem Solution.exists_isFeasibleNetworkFlow {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ),
      IsFeasibleNetworkFlow H A T w x ∧ networkFlowSwapCount H T x = S.numSwaps := by
  obtain ⟨hb, hswaps⟩ := solutionWX_backbone_and_swaps S hsteps
  refine ⟨solutionW S T, solutionX S T, ⟨hb, fun p q hpq ↦ ?_⟩, ?_⟩
  · obtain ⟨u, hu, hadj⟩ := S.adj_cond hpq
    have huT : u < T := by
      have : S.matchings.length = T - 1 := S.numSteps_def.symm.trans hsteps
      omega
    let t₀ : Fin T := ⟨u, huT⟩
    let ij₀ : V × V :=
      (stepBijection S.init S.matchings u p, stepBijection S.init S.matchings u q)
    have hij₀ : ij₀ ∈ directedEdges H := mem_directedEdges_iff.mpr hadj
    have hnn_term : ∀ (t : Fin T), ∀ ij ∈ directedEdges H,
        0 ≤ solutionW S T t p ij.1 * solutionW S T t q ij.2 := by
      intro t ij _
      simp only [solutionW]
      split_ifs <;> norm_num
    calc (1 : ℤ)
        = solutionW S T t₀ p ij₀.1 * solutionW S T t₀ q ij₀.2 := by
            simp [solutionW, t₀, ij₀]
      _ ≤ ∑ ij ∈ directedEdges H, solutionW S T t₀ p ij.1 * solutionW S T t₀ q ij.2 :=
            Finset.single_le_sum (hnn_term t₀) hij₀
      _ ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H,
            solutionW S T t p ij.1 * solutionW S T t q ij.2 :=
            Finset.single_le_sum
              (fun t _ ↦ Finset.sum_nonneg (hnn_term t)) (Finset.mem_univ t₀)
  · rw [networkFlowSwapCount_def, hswaps, Nat.mul_div_right _ (by decide)]

/-- Refined soundness of `IsFeasibleFlowBackbone` and `IsFeasibleNetworkFlow` exposing the step
bijection indicator formula for `w` and the per-step arc-flow swap count for `x`. -/
theorem Solution.exists_isFeasibleNetworkFlow_spec {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    (S : Solution H A) {T : ℕ} (hT : 1 ≤ T) (hsteps : S.numSteps = T - 1) :
    ∃ (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ),
      IsFeasibleNetworkFlow H A T w x ∧
      networkFlowSwapCount H T x = S.numSwaps ∧
      (∀ (t : Fin T) (p : Q) (i : V),
        w t p i = if stepBijection S.init S.matchings t.1 p = i then 1 else 0) ∧
      (∀ (t : Fin (T - 1)) (hlt : t.1 < S.matchings.length),
        ∑ p : Q, ∑ ij ∈ directedEdges H, x t p ij.1 ij.2 =
          2 * ((S.matchings[t.1]'hlt).card : ℤ)) := by
  obtain ⟨hb, hswaps⟩ := solutionWX_backbone_and_swaps S hsteps
  refine ⟨solutionW S T, solutionX S T, ⟨hb, fun p q hpq ↦ ?_⟩, ?_,
    fun _ _ _ ↦ rfl, fun t _ ↦ solutionX_step_sum_int S hsteps t⟩
  · obtain ⟨u, hu, hadj⟩ := S.adj_cond hpq
    have huT : u < T := by
      have : S.matchings.length = T - 1 := S.numSteps_def.symm.trans hsteps
      omega
    let t₀ : Fin T := ⟨u, huT⟩
    let ij₀ : V × V :=
      (stepBijection S.init S.matchings u p, stepBijection S.init S.matchings u q)
    have hij₀ : ij₀ ∈ directedEdges H := mem_directedEdges_iff.mpr hadj
    have hnn_term : ∀ (t : Fin T), ∀ ij ∈ directedEdges H,
        0 ≤ solutionW S T t p ij.1 * solutionW S T t q ij.2 := by
      intro t ij _
      simp only [solutionW]
      split_ifs <;> norm_num
    calc (1 : ℤ)
        = solutionW S T t₀ p ij₀.1 * solutionW S T t₀ q ij₀.2 := by
            simp [solutionW, t₀, ij₀]
      _ ≤ ∑ ij ∈ directedEdges H, solutionW S T t₀ p ij.1 * solutionW S T t₀ q ij.2 :=
            Finset.single_le_sum (hnn_term t₀) hij₀
      _ ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H,
            solutionW S T t p ij.1 * solutionW S T t q ij.2 :=
            Finset.single_le_sum
              (fun t _ ↦ Finset.sum_nonneg (hnn_term t)) (Finset.mem_univ t₀)
  · rw [networkFlowSwapCount_def, hswaps, Nat.mul_div_right _ (by decide)]

/-- **Completeness of the Network Flow Model**: every feasible `(w, x)` of
`IsFeasibleNetworkFlow H A T w x` (for `1 ≤ T`) induces a TMP solution `S : Solution H A` with
`S.numSteps = T - 1` and `S.numSwaps = networkFlowSwapCount H T x`. -/
theorem IsFeasibleNetworkFlow.exists_solution {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q}
    {T : ℕ} (hT : 1 ≤ T) {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    (hfeas : IsFeasibleNetworkFlow H A T w x) :
    ∃ S : Solution H A,
      S.numSteps = T - 1 ∧ S.numSwaps = networkFlowSwapCount H T x ∧
        ∀ (t : Fin T) (p : Q) (i : V),
          w t p i = if stepBijection S.init S.matchings t.1 p = i then 1 else 0 := by
  obtain ⟨init, matchings, hlen, hmatch, hw_eq, hnat, _⟩ :=
    backbone_extract_matchings hT hfeas.1
  let S : Solution H A :=
    { init := init
      matchings := matchings
      isMatching := hmatch
      adj_cond := fun p q hpq ↦ by
        have hgate := hfeas.2 p q hpq
        by_contra hnone
        push Not at hnone
        have hzero : ∑ t : Fin T, ∑ ij ∈ directedEdges H, w t p ij.1 * w t q ij.2 = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun ij hij ↦ ?_
          rw [hw_eq, hw_eq]
          by_cases hp : stepBijection init matchings t.1 p = ij.1
          · by_cases hq : stepBijection init matchings t.1 q = ij.2
            · exfalso
              have hadj : H.Adj ij.1 ij.2 := mem_directedEdges_iff.mp hij
              rw [← hp, ← hq] at hadj
              exact hnone t.1 (by omega) hadj
            · simp [hq]
          · simp [hp]
        omega }
  refine ⟨S, S.numSteps_def.trans hlen, ?_, hw_eq⟩
  rw [Solution.numSwaps_def, networkFlowSwapCount_def, hnat, Nat.mul_div_right _ (by decide)]

/-- Feasibility equivalence between `IsFeasibleNetworkFlow H A T` and `Solution H A` at step budget
`T - 1` (for `1 ≤ T`). -/
theorem exists_isFeasibleNetworkFlow_iff {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (∃ w x, IsFeasibleNetworkFlow H A T w x) ↔ ∃ S : Solution H A, S.numSteps = T - 1 := by
  constructor
  · rintro ⟨w, x, h⟩
    obtain ⟨S, hsteps, _, _⟩ := h.exists_solution hT
    exact ⟨S, hsteps⟩
  · rintro ⟨S, hsteps⟩
    obtain ⟨w, x, h, _⟩ := S.exists_isFeasibleNetworkFlow hT hsteps
    exact ⟨w, x, h⟩

/-- **Optimal Value Exactness of the Network Flow Model**: for `1 ≤ T`, minimizing
`networkFlowSwapCount H T` over feasible points of `IsFeasibleNetworkFlow H A T` computes
`minSwapsAt H A (T - 1)`. -/
theorem iInf_networkFlowSwapCount_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2},
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) = minSwapsAt H A (T - 1) := by
  apply le_antisymm
  · rw [minSwapsAt_def]
    refine le_iInf₂ fun S hsteps ↦ ?_
    obtain ⟨w, x, hfeas, hswaps⟩ := S.exists_isFeasibleNetworkFlow hT hsteps
    exact (iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) ⟨(w, x), hfeas⟩).trans_eq
      (congrArg Nat.cast hswaps)
  · refine le_iInf fun wx ↦ ?_
    obtain ⟨S, hsteps, hswaps, _⟩ := wx.2.exists_solution hT
    rw [← hswaps]
    exact S.minSwapsAt_le hsteps

end NetworkFlowModel

/-! ### McCormick (`YEQ`) and Strengthened RLT (`YIEQ`) Linearizations -/

section McCormickAndRLT

/-- Standard McCormick linearization `YEQ` of the TMP network flow model over horizon `T`. -/
def IsFeasibleYEQ {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (y : Fin T → Q → Q → V → V → ℤ) : Prop :=
  IsFeasibleFlowBackbone H T w x ∧
  (∀ p q : Q, A.Adj p q →
    1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
    y t p q ij.1 ij.2 ≤ w t p ij.1) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
    y t p q ij.1 ij.2 ≤ w t q ij.2) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
    w t p ij.1 + w t q ij.2 - 1 ≤ y t p q ij.1 ij.2) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
    y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1)

theorem isFeasibleYEQ_def {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (y : Fin T → Q → Q → V → V → ℤ) :
    IsFeasibleYEQ H A T w x y =
      (IsFeasibleFlowBackbone H T w x ∧
       (∀ p q : Q, A.Adj p q →
         1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
         y t p q ij.1 ij.2 ≤ w t p ij.1) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
         y t p q ij.1 ij.2 ≤ w t q ij.2) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
         w t p ij.1 + w t q ij.2 - 1 ≤ y t p q ij.1 ij.2) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
         y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1)) := by rfl

@[simp, grind =]
theorem isFeasibleYEQ_iff {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {y : Fin T → Q → Q → V → V → ℤ} :
    IsFeasibleYEQ H A T w x y ↔
      IsFeasibleFlowBackbone H T w x ∧
      (∀ p q : Q, A.Adj p q →
        1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
        y t p q ij.1 ij.2 ≤ w t p ij.1) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
        y t p q ij.1 ij.2 ≤ w t q ij.2) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
        w t p ij.1 + w t q ij.2 - 1 ≤ y t p q ij.1 ij.2) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
        y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1) := by rfl

/-- Strengthened Reformulation–Linearization Technique (`YIEQ`) model of the TMP over horizon `T`,
replacing edgewise McCormick bounds by star-sum inequalities over `H.neighborFinset i`. -/
def IsFeasibleYIEQ {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (y : Fin T → Q → Q → V → V → ℤ) : Prop :=
  IsFeasibleFlowBackbone H T w x ∧
  (∀ p q : Q, A.Adj p q →
    1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
    y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    ∑ j ∈ H.neighborFinset i, y t p q i j ≤ w t p i) ∧
  (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
    ∑ j ∈ H.neighborFinset i, y t p q j i ≤ w t q i)

theorem isFeasibleYIEQ_def {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ)
    (y : Fin T → Q → Q → V → V → ℤ) :
    IsFeasibleYIEQ H A T w x y =
      (IsFeasibleFlowBackbone H T w x ∧
       (∀ p q : Q, A.Adj p q →
         1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
         y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         ∑ j ∈ H.neighborFinset i, y t p q i j ≤ w t p i) ∧
       (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
         ∑ j ∈ H.neighborFinset i, y t p q j i ≤ w t q i)) := by rfl

@[simp, grind =]
theorem isFeasibleYIEQ_iff {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {y : Fin T → Q → Q → V → V → ℤ} :
    IsFeasibleYIEQ H A T w x y ↔
      IsFeasibleFlowBackbone H T w x ∧
      (∀ p q : Q, A.Adj p q →
        1 ≤ ∑ t : Fin T, ∑ ij ∈ directedEdges H, y t p q ij.1 ij.2) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ ij ∈ directedEdges H,
        y t p q ij.1 ij.2 = 0 ∨ y t p q ij.1 ij.2 = 1) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        ∑ j ∈ H.neighborFinset i, y t p q i j ≤ w t p i) ∧
      (∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ i : V,
        ∑ j ∈ H.neighborFinset i, y t p q j i ≤ w t q i) := by rfl

/-- Every feasible `(w, x, y)` of `YEQ` is also feasible for `YIEQ`. -/
theorem IsFeasibleYEQ.toYIEQ {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {y : Fin T → Q → Q → V → V → ℤ} (h : IsFeasibleYEQ H A T w x y) :
    IsFeasibleYIEQ H A T w x y := by
  rcases h with ⟨hb, hgate, hm1, hm2, hm3, hybin⟩
  have hw_row := hb.2.1
  have hw_bin := hb.2.2.2.2.2.1
  have hw_nn : ∀ t p i, 0 ≤ w t p i := fun t p i ↦ by
    rcases hw_bin t p i with h0 | h1 <;> omega
  have hy_prod : ∀ (t : Fin T) (p q : Q), A.Adj p q → ∀ (i j : V), H.Adj i j →
      y t p q i j = w t p i * w t q j := by
    intro t p q hpq i j hij
    have hmem : (i, j) ∈ directedEdges H := mem_directedEdges_iff.mpr hij
    have h1 := hm1 t p q hpq (i, j) hmem
    have h2 := hm2 t p q hpq (i, j) hmem
    have h3 := hm3 t p q hpq (i, j) hmem
    have h4 := hybin t p q hpq (i, j) hmem
    dsimp only at h1 h2 h3 h4
    rcases hw_bin t p i with hpi | hpi <;> rcases hw_bin t q j with hqj | hqj <;>
      rcases h4 with hy | hy <;> first | omega | (rw [hpi, hqj, hy]; norm_num)
  refine ⟨hb, hgate, hybin, fun t p q hpq i ↦ ?_, fun t p q hpq i ↦ ?_⟩
  · have hsum_eq : ∑ j ∈ H.neighborFinset i, y t p q i j =
        w t p i * ∑ j ∈ H.neighborFinset i, w t q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        hy_prod t p q hpq i j ((H.mem_neighborFinset i j).mp hj)
    rw [hsum_eq]
    have hsub : ∑ j ∈ H.neighborFinset i, w t q j ≤ 1 := by
      rw [← hw_row t q]
      exact Finset.sum_le_univ_sum_of_nonneg (hw_nn t q)
    calc w t p i * ∑ j ∈ H.neighborFinset i, w t q j
        ≤ w t p i * 1 := mul_le_mul_of_nonneg_left hsub (hw_nn t p i)
      _ = w t p i := mul_one _
  · have hsum_eq : ∑ j ∈ H.neighborFinset i, y t p q j i =
        (∑ j ∈ H.neighborFinset i, w t p j) * w t q i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦
        hy_prod t p q hpq j i ((H.adj_comm i j).mp ((H.mem_neighborFinset i j).mp hj))
    rw [hsum_eq]
    have hsub : ∑ j ∈ H.neighborFinset i, w t p j ≤ 1 := by
      rw [← hw_row t p]
      exact Finset.sum_le_univ_sum_of_nonneg (hw_nn t p)
    calc (∑ j ∈ H.neighborFinset i, w t p j) * w t q i
        ≤ 1 * w t q i := mul_le_mul_of_nonneg_right hsub (hw_nn t q i)
      _ = w t q i := one_mul _

/-- Projection of `IsFeasibleYIEQ` onto `(w, x)` implies `IsFeasibleNetworkFlow`. -/
theorem IsFeasibleYIEQ.toNetworkFlow {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {y : Fin T → Q → Q → V → V → ℤ} (h : IsFeasibleYIEQ H A T w x y) :
    IsFeasibleNetworkFlow H A T w x := by
  rcases h with ⟨hb, hgate, hybin, hrlt1, hrlt2⟩
  have hw_bin := hb.2.2.2.2.2.1
  refine ⟨hb, fun p q hpq ↦ ?_⟩
  refine (hgate p q hpq).trans (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun ij hij ↦ ?_)
  have hadj : H.Adj ij.1 ij.2 := mem_directedEdges_iff.mp hij
  have hy_nn : ∀ d ∈ directedEdges H, 0 ≤ y t p q d.1 d.2 := fun d hd ↦ by
    rcases hybin t p q hpq d hd with h0 | h1 <;> omega
  have hle1 : y t p q ij.1 ij.2 ≤ w t p ij.1 := by
    refine (Finset.single_le_sum (fun j hj ↦ ?_) ((H.mem_neighborFinset ij.1 ij.2).mpr hadj)).trans
      (hrlt1 t p q hpq ij.1)
    exact hy_nn (ij.1, j) (mem_directedEdges_iff.mpr ((H.mem_neighborFinset ij.1 j).mp hj))
  have hle2 : y t p q ij.1 ij.2 ≤ w t q ij.2 := by
    refine (Finset.single_le_sum (fun j hj ↦ ?_)
      ((H.mem_neighborFinset ij.2 ij.1).mpr hadj.symm)).trans (hrlt2 t p q hpq ij.2)
    exact hy_nn (j, ij.2) (mem_directedEdges_iff.mpr ((H.mem_neighborFinset ij.2 j).mp hj).symm)
  rcases hw_bin t p ij.1 with h1 | h1 <;>
    rcases hw_bin t q ij.2 with h2 | h2 <;>
    simp only [h1, h2, mul_zero, mul_one] at hle1 hle2 ⊢ <;>
    rcases hybin t p q hpq ij hij with hy | hy <;>
    omega

/-- Exact projection equivalence
`(∃ y, IsFeasibleYEQ H A T w x y) ↔ IsFeasibleNetworkFlow H A T w x`. -/
theorem exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ y, IsFeasibleYEQ H A T w x y) ↔ IsFeasibleNetworkFlow H A T w x := by
  constructor
  · rintro ⟨y, hy⟩
    exact hy.toYIEQ.toNetworkFlow
  · rintro ⟨hb, hgate⟩
    refine ⟨fun t p q i j ↦ w t p i * w t q j, hb, hgate, ?_, ?_, ?_, ?_⟩
    all_goals
      intro t p q _ ij _
      rcases hb.2.2.2.2.2.1 t p ij.1 with h1 | h1 <;>
        rcases hb.2.2.2.2.2.1 t q ij.2 with h2 | h2 <;> simp [h1, h2]

/-- Exact projection equivalence
`(∃ y, IsFeasibleYIEQ H A T w x y) ↔ IsFeasibleNetworkFlow H A T w x`. -/
theorem exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ y, IsFeasibleYIEQ H A T w x y) ↔ IsFeasibleNetworkFlow H A T w x := by
  constructor
  · rintro ⟨y, hy⟩
    exact hy.toNetworkFlow
  · intro hnf
    obtain ⟨y, hy⟩ := (exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow H A T w x).mpr hnf
    exact ⟨y, hy.toYIEQ⟩

/-- Exact equivalence between projections of `YEQ` and `YIEQ` onto `(w, x)`. -/
theorem exists_isFeasibleYEQ_iff_exists_isFeasibleYIEQ {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (x : Fin (T - 1) → Q → V → V → ℤ) :
    (∃ y, IsFeasibleYEQ H A T w x y) ↔ (∃ y, IsFeasibleYIEQ H A T w x y) :=
  (exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow H A T w x).trans
    (exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow H A T w x).symm

/-- Optimal value of `YEQ` equals `minSwapsAt H A (T - 1)` for `1 ≤ T`. -/
theorem iInf_isFeasibleYEQ_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYEQ H A T wxy.1 wxy.2.1 wxy.2.2},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) := by
  rw [← iInf_networkFlowSwapCount_eq_minSwapsAt H A hT]
  apply le_antisymm
  · refine le_iInf fun wx ↦ ?_
    obtain ⟨y, hy⟩ := (exists_isFeasibleYEQ_iff_isFeasibleNetworkFlow H A T wx.1.1 wx.1.2).mpr wx.2
    exact iInf_le (fun wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYEQ H A T wxy.1 wxy.2.1 wxy.2.2} ↦
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) ⟨(wx.1.1, wx.1.2, y), hy⟩
  · refine le_iInf fun wxy ↦ ?_
    exact iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) ⟨(wxy.1.1, wxy.1.2.1), wxy.2.toYIEQ.toNetworkFlow⟩

/-- Optimal value of `YIEQ` equals `minSwapsAt H A (T - 1)` for `1 ≤ T`. -/
theorem iInf_isFeasibleYIEQ_eq_minSwapsAt {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) {T : ℕ} (hT : 1 ≤ T) :
    (⨅ wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYIEQ H A T wxy.1 wxy.2.1 wxy.2.2},
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) = minSwapsAt H A (T - 1) := by
  rw [← iInf_networkFlowSwapCount_eq_minSwapsAt H A hT]
  apply le_antisymm
  · refine le_iInf fun wx ↦ ?_
    obtain ⟨y, hy⟩ :=
      (exists_isFeasibleYIEQ_iff_isFeasibleNetworkFlow H A T wx.1.1 wx.1.2).mpr wx.2
    exact iInf_le (fun wxy : {wxy : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) ×
        (Fin T → Q → Q → V → V → ℤ) //
        IsFeasibleYIEQ H A T wxy.1 wxy.2.1 wxy.2.2} ↦
      (networkFlowSwapCount H T wxy.1.2.1 : ℕ∞)) ⟨(wx.1.1, wx.1.2, y), hy⟩
  · refine le_iInf fun wxy ↦ ?_
    exact iInf_le (fun wx : {wx : (Fin T → Q → V → ℤ) × (Fin (T - 1) → Q → V → V → ℤ) //
        IsFeasibleNetworkFlow H A T wx.1 wx.2} ↦
      (networkFlowSwapCount H T wx.1.2 : ℕ∞)) ⟨(wxy.1.1, wxy.1.2.1), wxy.2.toNetworkFlow⟩

/-- Real-valued connection slice `(w_p, w_q, y_{pq})` extracted from `(w, y)` for a token pair
`(p, q)`. -/
def connectionSliceY {V Q : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (y : Fin T → Q → Q → V → V → ℤ) (p q : Q) :
    (Fin T × V → ℝ) × (Fin T × V → ℝ) × (Fin T × directedEdges H → ℝ) :=
  (fun ti ↦ (w ti.1 p ti.2 : ℝ),
   fun tj ↦ (w tj.1 q tj.2 : ℝ),
   fun te ↦ (y te.1 p q te.2.1.1 te.2.1.2 : ℝ))

theorem connectionSliceY_def {V Q : Type*} [Fintype V] (H : SimpleGraph V) (T : ℕ)
    (w : Fin T → Q → V → ℤ) (y : Fin T → Q → Q → V → V → ℤ) (p q : Q) :
    connectionSliceY H T w y p q =
      (fun ti ↦ (w ti.1 p ti.2 : ℝ),
       fun tj ↦ (w tj.1 q tj.2 : ℝ),
       fun te ↦ (y te.1 p q te.2.1.1 te.2.1.2 : ℝ)) := by rfl

/-- **Polyhedral Bridge for `YIEQ`**: for every feasible `(w, x, y)` of `IsFeasibleYIEQ H A T w x y`
and every connection `A.Adj p q`, the connection slice `connectionSliceY H T w y p q` belongs to the
exact RLT sub-polytope `subPolytopeYLe H T` via `subPolytopeYLe_eq_linear`. -/
theorem connectionSliceY_mem_subPolytopeYLe {V Q : Type*}
    [Fintype V] [DecidableEq V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} {T : ℕ}
    {w : Fin T → Q → V → ℤ} {x : Fin (T - 1) → Q → V → V → ℤ}
    {y : Fin T → Q → Q → V → V → ℤ}
    (hy : IsFeasibleYIEQ H A T w x y) {p q : Q} (hpq : A.Adj p q) :
    connectionSliceY H T w y p q ∈ subPolytopeYLe H T := by
  rw [subPolytopeYLe_eq_linear H T, mem_subPolytopeYLeRelaxation_iff]
  rcases hy with ⟨hb, hgate, hybin, hrlt1, hrlt2⟩
  have hw_row := hb.2.1
  have hw_bin := hb.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ti
    rcases hw_bin ti.1 p ti.2 with h | h <;> simp [connectionSliceY, h]
  · intro tj
    rcases hw_bin tj.1 q tj.2 with h | h <;> simp [connectionSliceY, h]
  · intro te
    rcases hybin te.1 p q hpq te.2.1 te.2.2 with h | h <;> simp [connectionSliceY, h]
  · intro t
    dsimp only [connectionSliceY]
    exact_mod_cast hw_row t p
  · intro t
    dsimp only [connectionSliceY]
    exact_mod_cast hw_row t q
  · have hsum_eq : ∑ te : Fin T × directedEdges H, (y te.1 p q te.2.1.1 te.2.1.2 : ℝ) =
        ∑ t : Fin T, ∑ ij ∈ directedEdges H, (y t p q ij.1 ij.2 : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact Finset.sum_coe_sort (directedEdges H) (fun ij ↦ (y t p q ij.1 ij.2 : ℝ))
    dsimp only [connectionSliceY]
    rw [hsum_eq]
    exact_mod_cast hgate p q hpq
  · intro t i
    have hbij : (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.1 = i),
          (y t p q e.1.1 e.1.2 : ℝ)) =
        ∑ j ∈ H.neighborFinset i, (y t p q i j : ℝ) := by
      refine Finset.sum_nbij (fun e ↦ e.1.2) ?_ ?_ ?_ ?_
      · intro e he
        have he' := (Finset.mem_filter.mp he).2
        have hadj : H.Adj i e.1.2 := he' ▸ mem_directedEdges_iff.mp e.2
        exact (H.mem_neighborFinset i e.1.2).mpr hadj
      · intro e₁ he₁ e₂ he₂ heq
        apply Subtype.ext
        exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
      · intro j hj
        have hadj : H.Adj i j := (H.mem_neighborFinset i j).mp hj
        refine ⟨⟨(i, j), mem_directedEdges_iff.mpr hadj⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro e he
        rw [(Finset.mem_filter.mp he).2]
    dsimp only [connectionSliceY]
    rw [hbij]
    exact_mod_cast hrlt1 t p q hpq i
  · intro t i
    have hbij : (∑ e ∈ Finset.univ.filter (fun e : directedEdges H ↦ e.1.2 = i),
          (y t p q e.1.1 e.1.2 : ℝ)) =
        ∑ j ∈ H.neighborFinset i, (y t p q j i : ℝ) := by
      refine Finset.sum_nbij (fun e ↦ e.1.1) ?_ ?_ ?_ ?_
      · intro e he
        have he' := (Finset.mem_filter.mp he).2
        have hadj : H.Adj e.1.1 i := he' ▸ mem_directedEdges_iff.mp e.2
        exact (H.mem_neighborFinset i e.1.1).mpr hadj.symm
      · intro e₁ he₁ e₂ he₂ heq
        apply Subtype.ext
        exact Prod.ext heq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
      · intro j hj
        have hadj : H.Adj j i := ((H.mem_neighborFinset i j).mp hj).symm
        refine ⟨⟨(j, i), mem_directedEdges_iff.mpr hadj⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro e he
        rw [(Finset.mem_filter.mp he).2]
    dsimp only [connectionSliceY]
    rw [hbij]
    exact_mod_cast hrlt2 t p q hpq i

end McCormickAndRLT

end Papers.arxiv_2507_12199

