module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.Positivity

/-!
# Graph Neural Networks, Support Matrices, and Permutation Equivariance

Formalizes graph neighborhoods, graph convolutional and UniMP attention support matrices, the
$L$-layer graph neural network (GNN) architecture, and permutation equivariance from John Cao and
Luca Furieri, *"Distributed Control of Network Systems in the Space of Stabilizing Graph Neural
Network Policies"* (`arXiv:2512.18540v2`).

## Main declarations

- **Graph neighborhoods and support matrices**:
  `closedNeighbors`, `closedNeighbors_def`, `mem_closedNeighbors_iff`, `self_mem_closedNeighbors`,
  `closedNeighbors_nonempty`, `IsGraphSupport`, `isGraphSupport_def`, `isGraphSupport_iff`,
  `closedAdjMatrix`, `closedAdjMatrix_def`, `closedAdjMatrix_apply`,
  `isGraphSupport_closedAdjMatrix`, `gcnSupportMatrix`, `gcnSupportMatrix_def`,
  `gcnSupportMatrix_apply`, `isGraphSupport_gcnSupportMatrix`,
  `gcnSupportMatrix_closedAdjMatrix_rowSum_eq_one`, `unimpAttentionLogit`,
  `unimpAttentionLogit_def`, `unimpAttentionMatrix`, `unimpAttentionMatrix_def`,
  `unimpAttentionMatrix_apply`, `isGraphSupport_unimpAttentionMatrix`,
  `unimpAttentionMatrix_nonneg`, `unimpAttentionMatrix_rowSum_eq_one`.
- **Graph neural network architecture and permutation equivariance**:
  `GNNParams`, `gnnLayer`, `gnnLayer_def`, `gnnLayer_apply`, `gnnHidden`, `gnnHidden_def`,
  `gnnHidden_zero`, `gnnHidden_succ`, `gnnForward`, `gnnForward_def`, `gnnForward_zero`,
  `gcnLayer`, `gcnLayer_def`, `gcnLayer_apply`, `permMatrix_mul_apply`,
  `gnnLayer_perm_equivariant`, `gnnHidden_perm_equivariant`, `gnnForward_perm_equivariant`,
  `gcnSupportMatrix_perm`, `gcnLayer_perm_equivariant`, `unimpAttentionMatrix_perm_equivariant`.

## Source correspondence

Compiled TeX (`ifacconf.tex`, `arXiv:2512.18540v2`):
- Section 1.3 (*Notation*): `closedNeighbors`, `IsGraphSupport`.
- Section 2.3 (*The Benefits of GNNs for Distributed Control*, label `perm_eq`): `gcnSupportMatrix`,
  `GNNParams`, `gnnLayer`, `gnnHidden`, `gnnForward`, `gcnLayer`, `gnnLayer_perm_equivariant`,
  `gnnForward_perm_equivariant`, `gcnLayer_perm_equivariant`.
- Section 3.2 (*Robustness Against Perturbations*, labels `gnn_forward`, `generic_gnn`):
  `unimpAttentionMatrix`, `isGraphSupport_unimpAttentionMatrix`,
  `unimpAttentionMatrix_rowSum_eq_one`, `unimpAttentionMatrix_perm_equivariant`.
-/

@[expose] public section

namespace Papers.arxiv_2512_18540

open Finset Matrix

/-! ### 1. Graph neighborhoods, support matrices, and attention weights -/

section GraphSupport

/-- The closed neighborhood of a vertex `i` in a simple graph `G`, consisting of `i` together with
all neighbors of `i`. -/
noncomputable def closedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) : Finset V :=
  let _ := Classical.decRel G.Adj
  insert i (G.neighborFinset i)

/-- Definitional equation for `closedNeighbors`. -/
theorem closedNeighbors_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    closedNeighbors G i =
      let _ := Classical.decRel G.Adj
      insert i (G.neighborFinset i) := rfl

/-- Membership characterization for the closed neighborhood `closedNeighbors G i`. -/
@[simp, grind =]
theorem mem_closedNeighbors_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i j : V) :
    j ∈ closedNeighbors G i ↔ j = i ∨ G.Adj i j := by
  classical
  simp [closedNeighbors_def]

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    i ∈ closedNeighbors G i := by
  simp

/-- The closed neighborhood of any vertex is nonempty. -/
theorem closedNeighbors_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    (closedNeighbors G i).Nonempty :=
  ⟨i, self_mem_closedNeighbors G i⟩

/-- A matrix `S` is a graph support matrix for `G` if `S i j = 0` whenever `j` does not lie in
the closed neighborhood of `i`. -/
def IsGraphSupport {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) : Prop :=
  ∀ i j, j ∉ closedNeighbors G i → S i j = 0

/-- Definitional equation for `IsGraphSupport`. -/
theorem isGraphSupport_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) :
    IsGraphSupport G S ↔ ∀ i j, j ∉ closedNeighbors G i → S i j = 0 := Iff.rfl

/-- Characterization of `IsGraphSupport` in terms of vertex inequality and non-adjacency. -/
@[simp, grind =]
theorem isGraphSupport_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) :
    IsGraphSupport G S ↔ ∀ i j, j ≠ i → ¬ G.Adj i j → S i j = 0 := by
  simp [isGraphSupport_def, not_or]

/-- The self-loop-augmented adjacency matrix of `G`, having entry `1` on closed neighbors and `0`
elsewhere. -/
noncomputable def closedAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if j ∈ closedNeighbors G i then 1 else 0

/-- Definitional equation for `closedAdjMatrix`. -/
theorem closedAdjMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    closedAdjMatrix G = Matrix.of fun i j ↦ if j ∈ closedNeighbors G i then 1 else 0 := rfl

/-- Entrywise evaluation of `closedAdjMatrix`. -/
@[simp, grind =]
theorem closedAdjMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i j : V) :
    closedAdjMatrix G i j = if j ∈ closedNeighbors G i then 1 else 0 := rfl

/-- `closedAdjMatrix G` is a graph support matrix for `G`. -/
theorem isGraphSupport_closedAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsGraphSupport G (closedAdjMatrix G) := by
  intro i j hij
  simp [closedAdjMatrix_apply, hij]

/-- The row-normalized GCN support matrix `D⁻¹ * S`, where `D = diag(|N_i|)`. -/
noncomputable def gcnSupportMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ((closedNeighbors G i).card : ℝ)⁻¹) * S

/-- Definitional equation for `gcnSupportMatrix`. -/
theorem gcnSupportMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) :
    gcnSupportMatrix G S = Matrix.diagonal (fun i ↦ ((closedNeighbors G i).card : ℝ)⁻¹) * S := rfl

/-- Entrywise evaluation of `gcnSupportMatrix`. -/
@[simp, grind =]
theorem gcnSupportMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) (i j : V) :
    gcnSupportMatrix G S i j = ((closedNeighbors G i).card : ℝ)⁻¹ * S i j := by
  simp [gcnSupportMatrix_def]

/-- Left multiplication by `D⁻¹` preserves the graph support property. -/
theorem isGraphSupport_gcnSupportMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Matrix V V ℝ} (hS : IsGraphSupport G S) :
    IsGraphSupport G (gcnSupportMatrix G S) := by
  rw [isGraphSupport_def] at hS ⊢
  intro i j hij
  simp [gcnSupportMatrix_apply, hS i j hij]

/-- Every row of `gcnSupportMatrix G (closedAdjMatrix G)` sums to `1`. -/
theorem gcnSupportMatrix_closedAdjMatrix_rowSum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    ∑ j : V, gcnSupportMatrix G (closedAdjMatrix G) i j = 1 := by
  have hcard : ((closedNeighbors G i).card : ℝ) ≠ 0 := by
    exact_mod_cast (closedNeighbors_nonempty G i).card_pos.ne'
  simp [gcnSupportMatrix_apply, closedAdjMatrix_apply, mul_inv_cancel₀ hcard]

/-- Scaled dot-product attention logit between node features `xᵢ`, `xⱼ` and edge feature `eᵢⱼ`. -/
noncomputable def unimpAttentionLogit {d_node d_edge d_attn : ℕ}
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (xᵢ xⱼ : Fin d_node → ℝ) (eᵢⱼ : Fin d_edge → ℝ) : ℝ :=
  dotProduct (W₁ *ᵥ xᵢ) (W₂ *ᵥ xⱼ + W₃ *ᵥ eᵢⱼ) / Real.sqrt (d_attn : ℝ)

/-- Definitional equation for `unimpAttentionLogit`. -/
theorem unimpAttentionLogit_def {d_node d_edge d_attn : ℕ}
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (xᵢ xⱼ : Fin d_node → ℝ) (eᵢⱼ : Fin d_edge → ℝ) :
    unimpAttentionLogit W₁ W₂ W₃ xᵢ xⱼ eᵢⱼ =
      dotProduct (W₁ *ᵥ xᵢ) (W₂ *ᵥ xⱼ + W₃ *ᵥ eᵢⱼ) / Real.sqrt (d_attn : ℝ) := rfl

/-- The UniMP neighborhood-masked softmax attention matrix over `G`. -/
noncomputable def unimpAttentionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if j ∈ closedNeighbors G i then
      Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X j) (E i j)) /
        ∑ k ∈ closedNeighbors G i, Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X k) (E i k))
    else 0

/-- Definitional equation for `unimpAttentionMatrix`. -/
theorem unimpAttentionMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) :
    unimpAttentionMatrix G W₁ W₂ W₃ X E = Matrix.of fun i j ↦
      if j ∈ closedNeighbors G i then
        Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X j) (E i j)) /
          ∑ k ∈ closedNeighbors G i, Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X k) (E i k))
      else 0 := rfl

/-- Entrywise evaluation of `unimpAttentionMatrix`. -/
@[simp, grind =]
theorem unimpAttentionMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) (i j : V) :
    unimpAttentionMatrix G W₁ W₂ W₃ X E i j =
      if j ∈ closedNeighbors G i then
        Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X j) (E i j)) /
          ∑ k ∈ closedNeighbors G i, Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X k) (E i k))
      else 0 := rfl

/-- The UniMP attention matrix respects the sparsity pattern of `G`. -/
theorem isGraphSupport_unimpAttentionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) :
    IsGraphSupport G (unimpAttentionMatrix G W₁ W₂ W₃ X E) := by
  rw [isGraphSupport_def]
  intro i j hij
  simp [unimpAttentionMatrix_apply, hij]

/-- Every entry of the UniMP attention matrix is nonnegative. -/
theorem unimpAttentionMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) (i j : V) :
    0 ≤ unimpAttentionMatrix G W₁ W₂ W₃ X E i j := by
  rw [unimpAttentionMatrix_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Every row of the UniMP attention matrix sums to `1`. -/
theorem unimpAttentionMatrix_rowSum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) (i : V) :
    ∑ j : V, unimpAttentionMatrix G W₁ W₂ W₃ X E i j = 1 := by
  simp only [unimpAttentionMatrix_apply, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  have hpos : 0 < ∑ k ∈ closedNeighbors G i,
      Real.exp (unimpAttentionLogit W₁ W₂ W₃ (X i) (X k) (E i k)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) (closedNeighbors_nonempty G i)
  exact div_self hpos.ne'

end GraphSupport

/-! ### 2. L-layer Graph Neural Networks and permutation equivariance -/

section GNNArchitecture

/-- Learnable parameters `(W^l, B^l)` of an `L`-layer graph neural network with layer feature
dimensions `F : Fin (L + 1) → ℕ`. -/
@[ext]
structure GNNParams (L : ℕ) (F : Fin (L + 1) → ℕ) where
  /-- Neighborhood aggregation weight matrices `W^l` at each layer `l`. -/
  weights : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ
  /-- Self-feature skip-connection matrices `B^l` at each layer `l`. -/
  biases : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ

/-- Single GNN layer update `H ↦ σ(S * H * W + H * B)` applied entrywise. -/
def gnnLayer {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    (W B : Matrix (Fin d₁) (Fin d₂) ℝ) (H : Matrix V (Fin d₁) ℝ) : Matrix V (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ σ ((S * H * W + H * B) i j)

/-- Definitional equation for `gnnLayer`. -/
theorem gnnLayer_def {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    (W B : Matrix (Fin d₁) (Fin d₂) ℝ) (H : Matrix V (Fin d₁) ℝ) :
    gnnLayer σ S W B H = Matrix.of fun i j ↦ σ ((S * H * W + H * B) i j) := rfl

/-- Entrywise evaluation of `gnnLayer`. -/
@[simp, grind =]
theorem gnnLayer_apply {V : Type*} [Fintype V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    (W B : Matrix (Fin d₁) (Fin d₂) ℝ) (H : Matrix V (Fin d₁) ℝ) (i : V) (j : Fin d₂) :
    gnnLayer σ S W B H i j = σ ((S * H * W + H * B) i j) := rfl

/-- Hidden node representations `H^l` across layers `l = 0, ..., L` of an `L`-layer GNN. -/
def gnnHidden {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    (l : Fin (L + 1)) → Matrix V (Fin (F l)) ℝ :=
  Fin.induction X (fun l H ↦ gnnLayer σ S (θ.weights l) (θ.biases l) H)

/-- Definitional equation for `gnnHidden`. -/
theorem gnnHidden_def {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    gnnHidden σ S θ X = Fin.induction X (fun l H ↦ gnnLayer σ S (θ.weights l) (θ.biases l) H) :=
  rfl

/-- Base case `l = 0` of `gnnHidden`. -/
@[simp]
theorem gnnHidden_zero {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    gnnHidden σ S θ X 0 = X :=
  Fin.induction_zero _ _

/-- Inductive step `l.succ` of `gnnHidden`. -/
@[simp]
theorem gnnHidden_succ {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) (l : Fin L) :
    gnnHidden σ S θ X l.succ =
      gnnLayer σ S (θ.weights l) (θ.biases l) (gnnHidden σ S θ X l.castSucc) :=
  Fin.induction_succ _ _ l

/-- Output embedding `H^L` of an `L`-layer GNN on input node features `X`. -/
def gnnForward {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    Matrix V (Fin (F (Fin.last L))) ℝ :=
  gnnHidden σ S θ X (Fin.last L)

/-- Definitional equation for `gnnForward`. -/
theorem gnnForward_def {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ}
    {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) (X : Matrix V (Fin (F 0)) ℝ) :
    gnnForward σ S θ X = gnnHidden σ S θ X (Fin.last L) := rfl

/-- Zero-layer GNN forward pass is the identity on input features `X`. -/
@[simp]
theorem gnnForward_zero {V : Type*} [Fintype V] (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    {F : Fin 1 → ℕ} (θ : GNNParams 0 F) (X : Matrix V (Fin (F 0)) ℝ) :
    gnnForward σ S θ X = X := by
  simp [gnnForward_def]

/-- Single Graph Convolutional Network (GCN) layer `H ↦ σ(D⁻¹ * S * H * W)`. -/
noncomputable def gcnLayer {V : Type*} [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ)
    (G : SimpleGraph V) (S : Matrix V V ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H : Matrix V (Fin d₁) ℝ) : Matrix V (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ σ ((gcnSupportMatrix G S * H * W) i j)

/-- Definitional equation for `gcnLayer`. -/
theorem gcnLayer_def {V : Type*} [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ)
    (G : SimpleGraph V) (S : Matrix V V ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H : Matrix V (Fin d₁) ℝ) :
    gcnLayer σ G S W H = Matrix.of fun i j ↦ σ ((gcnSupportMatrix G S * H * W) i j) := rfl

/-- Entrywise evaluation of `gcnLayer`. -/
@[simp, grind =]
theorem gcnLayer_apply {V : Type*} [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ} (σ : ℝ → ℝ)
    (G : SimpleGraph V) (S : Matrix V V ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H : Matrix V (Fin d₁) ℝ) (i : V) (j : Fin d₂) :
    gcnLayer σ G S W H i j = σ ((gcnSupportMatrix G S * H * W) i j) := rfl

private theorem permMatrix_transpose_mul {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) :
    (Equiv.Perm.permMatrix ℝ π)ᵀ * Equiv.Perm.permMatrix ℝ π = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Left multiplication by a permutation matrix permutes rows according to `π`. -/
theorem permMatrix_mul_apply {V m : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (M : Matrix V m ℝ) (i : V) (j : m) :
    (Equiv.Perm.permMatrix ℝ π * M) i j = M (π i) j := by
  simp [Matrix.mul_apply]

private theorem permMatrix_conj_apply {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (S : Matrix V V ℝ) (i j : V) :
    (Equiv.Perm.permMatrix ℝ π * S * (Equiv.Perm.permMatrix ℝ π)ᵀ) i j = S (π i) (π j) := by
  rw [Matrix.mul_assoc, permMatrix_mul_apply, ← Matrix.transpose_transpose (S * _),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_apply,
    permMatrix_mul_apply, Matrix.transpose_apply]

/-- Single GNN layers are equivariant under vertex permutations. -/
theorem gnnLayer_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ}
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) (W B : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H : Matrix V (Fin d₁) ℝ) (π : Equiv.Perm V) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * gnnLayer σ S W B H = gnnLayer σ (P * S * Pᵀ) W B (P * H) := by
  intro P
  have hP : Pᵀ * P = 1 := permMatrix_transpose_mul π
  have hlin : P * (S * H * W + H * B) = (P * S * Pᵀ) * (P * H) * W + (P * H) * B := by
    calc
      P * (S * H * W + H * B) = P * S * ((1 : Matrix V V ℝ) * H) * W + (P * H) * B := by
        simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul]
      _ = P * S * (Pᵀ * P * H) * W + (P * H) * B := by rw [hP]
      _ = (P * S * Pᵀ) * (P * H) * W + (P * H) * B := by simp only [Matrix.mul_assoc]
  ext i j
  rw [permMatrix_mul_apply, gnnLayer_apply, gnnLayer_apply, ← hlin, permMatrix_mul_apply]

/-- Every hidden layer of an `L`-layer GNN is equivariant under vertex permutations. -/
theorem gnnHidden_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V]
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (X : Matrix V (Fin (F 0)) ℝ) (π : Equiv.Perm V) (l : Fin (L + 1)) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * gnnHidden σ S θ X l = gnnHidden σ (P * S * Pᵀ) θ (P * X) l := by
  intro P
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
      rw [gnnHidden_succ, gnnHidden_succ, gnnLayer_perm_equivariant, ih]

/-- An `L`-layer GNN forward pass is equivariant under vertex permutations. -/
theorem gnnForward_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V]
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (X : Matrix V (Fin (F 0)) ℝ) (π : Equiv.Perm V) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * gnnForward σ S θ X = gnnForward σ (P * S * Pᵀ) θ (P * X) := by
  intro P
  exact gnnHidden_perm_equivariant σ S θ X π (Fin.last L)

private theorem card_closedNeighbors_comap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Equiv.Perm V) (i : V) :
    (closedNeighbors (G.comap π) i).card = (closedNeighbors G (π i)).card := by
  refine Finset.card_bij (fun j _ ↦ π j) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
  · intro j hj
    rw [mem_closedNeighbors_iff, SimpleGraph.comap_adj] at hj
    rw [mem_closedNeighbors_iff, π.injective.eq_iff]
    exact hj
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    rw [mem_closedNeighbors_iff] at hj
    rw [mem_closedNeighbors_iff, SimpleGraph.comap_adj, Equiv.apply_symm_apply,
      Equiv.symm_apply_eq]
    exact hj

/-- Conjugating `gcnSupportMatrix G S` by a permutation matrix permutes both `G` and `S`. -/
theorem gcnSupportMatrix_perm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Matrix V V ℝ) (π : Equiv.Perm V) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * gcnSupportMatrix G S * Pᵀ = gcnSupportMatrix (G.comap π) (P * S * Pᵀ) := by
  intro P
  ext i j
  rw [permMatrix_conj_apply, gcnSupportMatrix_apply, gcnSupportMatrix_apply,
    permMatrix_conj_apply, card_closedNeighbors_comap]

/-- Single GCN layers are equivariant under vertex permutations. -/
theorem gcnLayer_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ}
    (σ : ℝ → ℝ) (G : SimpleGraph V) (S : Matrix V V ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H : Matrix V (Fin d₁) ℝ) (π : Equiv.Perm V) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * gcnLayer σ G S W H = gcnLayer σ (G.comap π) (P * S * Pᵀ) W (P * H) := by
  intro P
  have hP : Pᵀ * P = 1 := permMatrix_transpose_mul π
  have hlin : P * (gcnSupportMatrix G S * H * W) =
      gcnSupportMatrix (G.comap π) (P * S * Pᵀ) * (P * H) * W := by
    calc
      P * (gcnSupportMatrix G S * H * W)
          = P * gcnSupportMatrix G S * ((1 : Matrix V V ℝ) * H) * W := by
            simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = P * gcnSupportMatrix G S * (Pᵀ * P * H) * W := by rw [hP]
      _ = (P * gcnSupportMatrix G S * Pᵀ) * (P * H) * W := by simp only [Matrix.mul_assoc]
      _ = gcnSupportMatrix (G.comap π) (P * S * Pᵀ) * (P * H) * W := by
            rw [gcnSupportMatrix_perm]
  ext i j
  rw [permMatrix_mul_apply, gcnLayer_apply, gcnLayer_apply, ← hlin, permMatrix_mul_apply]

/-- UniMP attention matrices are equivariant under vertex permutations. -/
theorem unimpAttentionMatrix_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V]
    {d_node d_edge d_attn : ℕ} (G : SimpleGraph V)
    (W₁ W₂ : Matrix (Fin d_attn) (Fin d_node) ℝ) (W₃ : Matrix (Fin d_attn) (Fin d_edge) ℝ)
    (X : Matrix V (Fin d_node) ℝ) (E : V → V → (Fin d_edge → ℝ)) (π : Equiv.Perm V) :
    let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ π
    P * unimpAttentionMatrix G W₁ W₂ W₃ X E * Pᵀ =
      unimpAttentionMatrix (G.comap π) W₁ W₂ W₃ (P * X) (fun a b ↦ E (π a) (π b)) := by
  intro P
  ext i j
  rw [permMatrix_conj_apply, unimpAttentionMatrix_apply, unimpAttentionMatrix_apply]
  have hmem : ∀ a : V, π a ∈ closedNeighbors G (π i) ↔ a ∈ closedNeighbors (G.comap π) i := by
    intro a
    simp [π.injective.eq_iff]
  have hrow : ∀ a : V, (P * X) a = X (π a) := fun a ↦ funext (permMatrix_mul_apply π X a)
  simp_rw [hrow]
  by_cases h1 : π j ∈ closedNeighbors G (π i)
  · have h2 : j ∈ closedNeighbors (G.comap π) i := (hmem j).mp h1
    simp only [h1, h2, reduceIte]
    congr 1
    rw [← Finset.univ_inter (closedNeighbors G (π i)), ← Finset.sum_ite_mem,
      ← Equiv.sum_comp π]
    simp_rw [hmem]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · have h2 : j ∉ closedNeighbors (G.comap π) i := mt (hmem j).mpr h1
    simp only [h1, h2, reduceIte]

end GNNArchitecture

end Papers.arxiv_2512_18540
