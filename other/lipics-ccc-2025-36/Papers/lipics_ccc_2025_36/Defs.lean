/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Foundations.Data.BitString.Graph
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting with Colourful Sunflowers — Core Definitions

Core definitions and structural bridges for the formalization of *Lifting with Colourful
Sunflowers* by Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC 2025,
`doi:10.4230/LIPIcs.CCC.2025.36`).

## Main definitions

* `Papers.lipics_ccc_2025_36.CommRel`, `QueryRel`, `indGadget`, `indGadgetN`, `composeInd`:
  communication problems, query search relations, the indexing gadget `Ind_m`, and lifted
  relations `S ∘ Ind_m^n`.
* `Papers.lipics_ccc_2025_36.PartialAssign`, `SubcubeDAG`, `relWidth`: subcube-DAG protocols
  and query width `w(S)`.
* `Papers.lipics_ccc_2025_36.IsRectangle`, `IsTriangle`, `RectangleDAG`, `TriangleDAG`:
  rectangle-DAG and triangle-DAG communication protocols.
* `Papers.lipics_ccc_2025_36.CommReduction`: reductions between communication problems, with
  size-preserving pullbacks for rectangle-DAGs and triangle-DAGs.
* `Papers.lipics_ccc_2025_36.MonotoneRealCircuit`: monotone real circuits with bridges from
  `Cslib.Circuits.Circuit Monotone.signature` and to `TriangleDAG` for `mKW`.
* `Papers.lipics_ccc_2025_36.BipartiteAdjGraph`, `cPHPSearch`, `IsBipartiteExpander`,
  `IsOnlineMatching`: bipartite adjacency-list graphs, `Search(cPHP(G))`, vertex expanders, and
  online matchings.
* `Papers.lipics_ccc_2025_36.SemanticCPRefutation`, `bitPHPCNF`, `bitPHPSearch`: semantic
  cutting planes refutations, `bitPHP`, and bridges from `Cslib.Logic.PL.CuttingPlanes.IsProof`
  to `TriangleDAG`.
-/

public section

namespace Papers.lipics_ccc_2025_36

open Cslib.BitString.Graph Cslib.Circuits Cslib.Communication Cslib.Logic.PL

/-! ### 1. Communication Problems, Query Relations, and Indexing Gadgets -/

/-- A two-party communication search relation `S : X × Y → Z`. -/
abbrev CommRel (X Y Z : Type*) := X → Y → Z → Prop

/-- A query search relation `S : Λ^n → Z`. -/
abbrev QueryRel (n : ℕ) (Λ Z : Type*) := (Fin n → Λ) → Z → Prop

/-- The single-coordinate indexing gadget `Ind_m(x, y) = y_x`. -/
@[expose] def indGadget {m : ℕ} {Λ : Type*} (x : Fin m) (y : Fin m → Λ) : Λ :=
  y x

/-- The `n`-fold indexing gadget `Ind_m^n(x, y)_i = y_{i, x_i}`. -/
@[expose] def indGadgetN {n m : ℕ} {Λ : Type*} (x : Fin n → Fin m)
    (y : Fin n → Fin m → Λ) : Fin n → Λ :=
  fun i ↦ y i (x i)

/-- Coordinate evaluation of `indGadgetN`. -/
theorem indGadgetN_coord {n m : ℕ} {Λ : Type*} (x : Fin n → Fin m)
    (y : Fin n → Fin m → Λ) (i : Fin n) : indGadgetN x y i = y i (x i) :=
  rfl

/-- The lifted communication relation `S ∘ Ind_m^n`. -/
@[expose] def composeInd {n m : ℕ} {Λ Z : Type*} (S : QueryRel n Λ Z) :
    CommRel (Fin n → Fin m) (Fin n → Fin m → Λ) Z :=
  fun x y z ↦ S (indGadgetN x y) z

/-- Characterization of `composeInd S x y z`. -/
theorem composeInd_iff {n m : ℕ} {Λ Z : Type*} (S : QueryRel n Λ Z)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Λ) (z : Z) :
    composeInd S x y z ↔ S (indGadgetN x y) z :=
  Iff.rfl

/-! ### 2. Subcube-DAG Protocols and Width -/

/-- A partial assignment on `n` variables over alphabet `Λ`. -/
abbrev PartialAssign (n : ℕ) (Λ : Type*) := Fin n → Option Λ

/-- The set of coordinates fixed by a partial assignment `ρ`. -/
@[expose] def PartialAssign.support {n : ℕ} {Λ : Type*} (ρ : PartialAssign n Λ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (ρ i).isSome

/-- Membership in `ρ.support` means `ρ i` is `some`. -/
theorem PartialAssign.mem_support_iff {n : ℕ} {Λ : Type*} {ρ : PartialAssign n Λ} {i : Fin n} :
    i ∈ ρ.support ↔ (ρ i).isSome := by
  simp [PartialAssign.support]

/-- Non-membership in `ρ.support` means `ρ i = none`. -/
theorem PartialAssign.notMem_support_iff {n : ℕ} {Λ : Type*} {ρ : PartialAssign n Λ} {i : Fin n} :
    i ∉ ρ.support ↔ ρ i = none := by
  simp [PartialAssign.support]

/-- The width (codimension) of a partial assignment `ρ`. -/
@[expose] def PartialAssign.width {n : ℕ} {Λ : Type*} (ρ : PartialAssign n Λ) : ℕ :=
  ρ.support.card

/-- The width of `ρ` equals the cardinality of its support. -/
theorem PartialAssign.width_eq_card_support {n : ℕ} {Λ : Type*} (ρ : PartialAssign n Λ) :
    ρ.width = ρ.support.card :=
  rfl

/-- The subcube of `Λ^n` consistent with a partial assignment `ρ`. -/
@[expose] def PartialAssign.subcube {n : ℕ} {Λ : Type*} (ρ : PartialAssign n Λ) :
    Set (Fin n → Λ) :=
  {z | ∀ i a, ρ i = some a → z i = a}

/-- Membership in `ρ.subcube` means agreeing with `ρ` on all fixed coordinates. -/
theorem PartialAssign.mem_subcube_iff {n : ℕ} {Λ : Type*} {ρ : PartialAssign n Λ}
    {z : Fin n → Λ} :
    z ∈ ρ.subcube ↔ ∀ i a, ρ i = some a → z i = a :=
  Iff.rfl

/-- The empty partial assignment fixes no coordinates. -/
@[simp] theorem PartialAssign.support_none (n : ℕ) (Λ : Type*) :
    PartialAssign.support (fun _ : Fin n ↦ (none : Option Λ)) = ∅ := by
  simp [PartialAssign.support]

/-- The empty partial assignment has width `0`. -/
@[simp] theorem PartialAssign.width_none (n : ℕ) (Λ : Type*) :
    PartialAssign.width (fun _ : Fin n ↦ (none : Option Λ)) = 0 := by
  simp [PartialAssign.width]

/-- The subcube of the empty partial assignment is `Set.univ`. -/
@[simp] theorem PartialAssign.subcube_none (n : ℕ) (Λ : Type*) :
    PartialAssign.subcube (fun _ : Fin n ↦ (none : Option Λ)) = Set.univ := by
  ext z; simp [PartialAssign.subcube]

/-- A subcube-DAG protocol over `Λ^n` with outputs in `Z`. Nodes are topologically indexed by
`Fin size`, with the root at `size - 1` labelled by the empty partial assignment and every
internal node covered by at most `|Λ|` children of strictly smaller index. -/
structure SubcubeDAG (n : ℕ) (Λ Z : Type*) [Fintype Λ] where
  /-- Number of nodes in the DAG. -/
  size : ℕ
  /-- A DAG has at least one node (its root). -/
  size_pos : 0 < size
  /-- Partial assignment (subcube) attached to each node. -/
  assign : Fin size → PartialAssign n Λ
  /-- Whether a node is a leaf. -/
  isLeaf : Fin size → Bool
  /-- Output label at each node (used at leaves). -/
  label : Fin size → Z
  /-- Children of node `v` (strictly earlier indices guarantee acyclicity). -/
  children : (v : Fin size) → Finset (Fin v.val)
  /-- The root node represents the full space `Λ^n`. -/
  root_empty : assign ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = fun _ ↦ none
  /-- Fan-out of every internal node is at most `|Λ|`. -/
  fanout_le : ∀ v, isLeaf v = false → (children v).card ≤ Fintype.card Λ
  /-- Every internal node's subcube is covered by the subcubes of its children. -/
  internal_cover : ∀ v, isLeaf v = false →
    (assign v).subcube ⊆ ⋃ u ∈ children v,
      (assign ⟨u.val, lt_trans u.isLt v.isLt⟩).subcube

/-- A subcube-DAG solves `S` if every leaf label is a valid output for every assignment in its
subcube. -/
@[expose] def SubcubeDAG.Solves {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (D : SubcubeDAG n Λ Z) (S : QueryRel n Λ Z) : Prop :=
  ∀ v, D.isLeaf v = true → ∀ z ∈ (D.assign v).subcube, S z (D.label v)

/-- The width of a subcube-DAG is the maximum codimension of any node. -/
@[expose] def SubcubeDAG.width {n : ℕ} {Λ Z : Type*} [Fintype Λ] (D : SubcubeDAG n Λ Z) : ℕ :=
  Finset.univ.sup fun v ↦ (D.assign v).width

/-- Every node's partial assignment has width at most `D.width`. -/
theorem SubcubeDAG.width_assign_le {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (D : SubcubeDAG n Λ Z) (v : Fin D.size) : (D.assign v).width ≤ D.width :=
  Finset.le_sup (f := fun u ↦ (D.assign u).width) (Finset.mem_univ v)

/-- The width `w(S)` of a query relation `S` is the minimum width of any subcube-DAG solving `S`. -/
@[expose] noncomputable def relWidth {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (S : QueryRel n Λ Z) : ℕ :=
  sInf {w : ℕ | ∃ D : SubcubeDAG n Λ Z, D.Solves S ∧ D.width ≤ w}

/-- Any subcube-DAG solving `S` has width at least `relWidth S`. -/
theorem relWidth_le_width {n : ℕ} {Λ Z : Type*} [Fintype Λ] {S : QueryRel n Λ Z}
    (D : SubcubeDAG n Λ Z) (hD : D.Solves S) : relWidth S ≤ D.width :=
  Nat.sInf_le ⟨D, hD, le_rfl⟩

/-! ### 3. Combinatorial Rectangles, Triangles, and DAG-like Communication Protocols -/

/-- A subset of `X × Y` is a combinatorial rectangle if it is a Cartesian product `A × B`. -/
@[expose] def IsRectangle {X Y : Type*} (R : Set (X × Y)) : Prop :=
  ∃ (A : Set X) (B : Set Y), R = A ×ˢ B

/-- A subset of `X × Y` is a combinatorial triangle if it has the form `{(x, y) | a x < b y}`. -/
@[expose] def IsTriangle {X Y : Type*} (T : Set (X × Y)) : Prop :=
  ∃ (a : X → ℝ) (b : Y → ℝ), T = {p | a p.1 < b p.2}

/-- Every combinatorial rectangle is a combinatorial triangle. -/
theorem IsRectangle.isTriangle {X Y : Type*} {R : Set (X × Y)} (hR : IsRectangle R) :
    IsTriangle R := by
  classical
  rcases hR with ⟨A, B, rfl⟩
  refine ⟨fun x ↦ if x ∈ A then 0 else 2, fun y ↦ if y ∈ B then 1 else -1, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]; norm_num

/-- A triangle-DAG communication protocol of fan-out `2` with `size` nodes, indexed topologically
by `Fin size` with root at `size - 1`. -/
structure TriangleDAG (X Y Z : Type*) where
  /-- Number of nodes in the triangle-DAG. -/
  size : ℕ
  /-- A DAG has at least one node (its root). -/
  size_pos : 0 < size
  /-- Alice's real-valued threshold function at each node. -/
  leftVal : Fin size → X → ℝ
  /-- Bob's real-valued threshold function at each node. -/
  rightVal : Fin size → Y → ℝ
  /-- Whether a node is a leaf. -/
  isLeaf : Fin size → Bool
  /-- Leaf output label. -/
  label : Fin size → Z
  /-- First child of an internal node. -/
  leftChild : Fin size → Fin size
  /-- Second child of an internal node. -/
  rightChild : Fin size → Fin size
  /-- First child has strictly smaller topological index. -/
  leftChild_lt : ∀ v, isLeaf v = false → (leftChild v).val < v.val
  /-- Second child has strictly smaller topological index. -/
  rightChild_lt : ∀ v, isLeaf v = false → (rightChild v).val < v.val

/-- The combinatorial triangle `{(x, y) | leftVal v x < rightVal v y}` associated with node `v`. -/
@[expose] def TriangleDAG.region {X Y Z : Type*} (D : TriangleDAG X Y Z) (v : Fin D.size) :
    Set (X × Y) :=
  {p | D.leftVal v p.1 < D.rightVal v p.2}

/-- Every node region of a `TriangleDAG` is a combinatorial triangle. -/
theorem TriangleDAG.isTriangle_region {X Y Z : Type*} (D : TriangleDAG X Y Z) (v : Fin D.size) :
    IsTriangle (D.region v) :=
  ⟨D.leftVal v, D.rightVal v, rfl⟩

/-- The root index of a `TriangleDAG`. -/
@[expose] def TriangleDAG.root {X Y Z : Type*} (D : TriangleDAG X Y Z) : Fin D.size :=
  ⟨D.size - 1, Nat.sub_lt D.size_pos Nat.one_pos⟩

/-- The numeric index of `D.root` is `D.size - 1`. -/
@[simp] theorem TriangleDAG.val_root {X Y Z : Type*} (D : TriangleDAG X Y Z) :
    D.root.val = D.size - 1 :=
  rfl

/-- A triangle-DAG solves a communication relation `S` on domain `A × B`. -/
@[expose] def TriangleDAG.SolvesOn {X Y Z : Type*} (D : TriangleDAG X Y Z)
    (S : CommRel X Y Z) (A : Set X) (B : Set Y) : Prop :=
  (A ×ˢ B ⊆ D.region D.root) ∧
  (∀ v, D.isLeaf v = false →
    D.region v ∩ (A ×ˢ B) ⊆ D.region (D.leftChild v) ∪ D.region (D.rightChild v)) ∧
  (∀ v, D.isLeaf v = true →
    ∀ p ∈ D.region v ∩ (A ×ˢ B), S p.1 p.2 (D.label v))

/-- A triangle-DAG solves a total communication relation `S` on `X × Y`. -/
@[expose] def TriangleDAG.Solves {X Y Z : Type*} (D : TriangleDAG X Y Z)
    (S : CommRel X Y Z) : Prop :=
  D.SolvesOn S Set.univ Set.univ

/-- A rectangle-DAG communication protocol of fan-out `2` with `size` nodes. -/
structure RectangleDAG (X Y Z : Type*) where
  /-- Number of nodes in the rectangle-DAG. -/
  size : ℕ
  /-- A DAG has at least one node. -/
  size_pos : 0 < size
  /-- Alice's set at each node. -/
  rowSet : Fin size → Set X
  /-- Bob's set at each node. -/
  colSet : Fin size → Set Y
  /-- Whether a node is a leaf. -/
  isLeaf : Fin size → Bool
  /-- Leaf output label. -/
  label : Fin size → Z
  /-- First child of an internal node. -/
  leftChild : Fin size → Fin size
  /-- Second child of an internal node. -/
  rightChild : Fin size → Fin size
  /-- First child has strictly smaller topological index. -/
  leftChild_lt : ∀ v, isLeaf v = false → (leftChild v).val < v.val
  /-- Second child has strictly smaller topological index. -/
  rightChild_lt : ∀ v, isLeaf v = false → (rightChild v).val < v.val

/-- The combinatorial rectangle `rowSet v ×ˢ colSet v` associated with node `v`. -/
@[expose] def RectangleDAG.region {X Y Z : Type*} (D : RectangleDAG X Y Z) (v : Fin D.size) :
    Set (X × Y) :=
  D.rowSet v ×ˢ D.colSet v

/-- The root index of a `RectangleDAG`. -/
@[expose] def RectangleDAG.root {X Y Z : Type*} (D : RectangleDAG X Y Z) : Fin D.size :=
  ⟨D.size - 1, Nat.sub_lt D.size_pos Nat.one_pos⟩

/-- The numeric index of `D.root` is `D.size - 1`. -/
@[simp] theorem RectangleDAG.val_root {X Y Z : Type*} (D : RectangleDAG X Y Z) :
    D.root.val = D.size - 1 :=
  rfl

/-- A rectangle-DAG solves `S` on domain `A × B`. -/
@[expose] def RectangleDAG.SolvesOn {X Y Z : Type*} (D : RectangleDAG X Y Z)
    (S : CommRel X Y Z) (A : Set X) (B : Set Y) : Prop :=
  (A ×ˢ B ⊆ D.region D.root) ∧
  (∀ v, D.isLeaf v = false →
    D.region v ∩ (A ×ˢ B) ⊆ D.region (D.leftChild v) ∪ D.region (D.rightChild v)) ∧
  (∀ v, D.isLeaf v = true →
    ∀ p ∈ D.region v ∩ (A ×ˢ B), S p.1 p.2 (D.label v))

/-- Every `RectangleDAG` embeds as a `TriangleDAG` of the exact same size. -/
@[expose] noncomputable def RectangleDAG.toTriangleDAG {X Y Z : Type*}
    (D : RectangleDAG X Y Z) : TriangleDAG X Y Z where
  size := D.size
  size_pos := D.size_pos
  leftVal v x := by classical exact if x ∈ D.rowSet v then 0 else 2
  rightVal v y := by classical exact if y ∈ D.colSet v then 1 else -1
  isLeaf := D.isLeaf
  label := D.label
  leftChild := D.leftChild
  rightChild := D.rightChild
  leftChild_lt := D.leftChild_lt
  rightChild_lt := D.rightChild_lt

/-- `RectangleDAG.toTriangleDAG` preserves `size`. -/
@[simp] theorem RectangleDAG.size_toTriangleDAG {X Y Z : Type*} (D : RectangleDAG X Y Z) :
    D.toTriangleDAG.size = D.size := by rfl

/-- `RectangleDAG.toTriangleDAG` preserves node regions. -/
theorem RectangleDAG.region_toTriangleDAG {X Y Z : Type*} (D : RectangleDAG X Y Z)
    (v : Fin D.size) : D.toTriangleDAG.region v = D.region v := by
  classical
  ext ⟨x, y⟩
  simp only [TriangleDAG.region, RectangleDAG.region, RectangleDAG.toTriangleDAG,
    Set.mem_ofPred_eq, Set.mem_prod]
  by_cases hx : x ∈ D.rowSet v <;> by_cases hy : y ∈ D.colSet v
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]; norm_num

/-- `RectangleDAG.toTriangleDAG` preserves solving `S` on `A × B`. -/
theorem RectangleDAG.SolvesOn.toTriangleDAG {X Y Z : Type*} {D : RectangleDAG X Y Z}
    {S : CommRel X Y Z} {A : Set X} {B : Set Y} (hD : D.SolvesOn S A B) :
    D.toTriangleDAG.SolvesOn S A B := by
  rcases hD with ⟨hroot, hcov, hleaf⟩
  refine ⟨?_, ?_, ?_⟩
  · change A ×ˢ B ⊆ D.toTriangleDAG.region D.root
    rwa [RectangleDAG.region_toTriangleDAG]
  · intro v hv
    let v' : Fin D.size := v
    change D.toTriangleDAG.region v' ∩ (A ×ˢ B) ⊆
      D.toTriangleDAG.region (D.leftChild v') ∪ D.toTriangleDAG.region (D.rightChild v')
    rw [RectangleDAG.region_toTriangleDAG D v',
      RectangleDAG.region_toTriangleDAG D (D.leftChild v'),
      RectangleDAG.region_toTriangleDAG D (D.rightChild v')]
    exact hcov v' hv
  · intro v hv p hp
    let v' : Fin D.size := v
    have hp' : p ∈ D.region v' ∩ (A ×ˢ B) := by
      rwa [← RectangleDAG.region_toTriangleDAG D v']
    exact hleaf v' hv p hp'

/-! ### 4. Communication Reductions -/

/-- A deterministic (zero-communication) reduction `(μ_A, μ_B, μ_O)` from communication problem
`(S₁, A₁, B₁)` to `(S₂, A₂, B₂)`. -/
structure CommReduction {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (S₁ : CommRel X₁ Y₁ Z₁) (A₁ : Set X₁) (B₁ : Set Y₁)
    (S₂ : CommRel X₂ Y₂ Z₂) (A₂ : Set X₂) (B₂ : Set Y₂) where
  /-- Reduction map on Alice's inputs. -/
  mapAlice : X₁ → X₂
  /-- Reduction map on Bob's inputs. -/
  mapBob : Y₁ → Y₂
  /-- Map translating valid target answers back to source answers. -/
  mapOut : Z₂ → Z₁
  /-- Alice's domain maps into target Alice's domain. -/
  alice_mem : ∀ x ∈ A₁, mapAlice x ∈ A₂
  /-- Bob's domain maps into target Bob's domain. -/
  bob_mem : ∀ y ∈ B₁, mapBob y ∈ B₂
  /-- Valid target answers pull back to valid source answers. -/
  correct : ∀ x ∈ A₁, ∀ y ∈ B₁, ∀ z, S₂ (mapAlice x) (mapBob y) z → S₁ x y (mapOut z)

/-- Composition of communication reductions. -/
@[expose] def CommReduction.trans {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : Type*}
    {S₁ : CommRel X₁ Y₁ Z₁} {A₁ : Set X₁} {B₁ : Set Y₁}
    {S₂ : CommRel X₂ Y₂ Z₂} {A₂ : Set X₂} {B₂ : Set Y₂}
    {S₃ : CommRel X₃ Y₃ Z₃} {A₃ : Set X₃} {B₃ : Set Y₃}
    (R₁ : CommReduction S₁ A₁ B₁ S₂ A₂ B₂)
    (R₂ : CommReduction S₂ A₂ B₂ S₃ A₃ B₃) :
    CommReduction S₁ A₁ B₁ S₃ A₃ B₃ where
  mapAlice := R₂.mapAlice ∘ R₁.mapAlice
  mapBob := R₂.mapBob ∘ R₁.mapBob
  mapOut := R₁.mapOut ∘ R₂.mapOut
  alice_mem x hx := R₂.alice_mem _ (R₁.alice_mem x hx)
  bob_mem y hy := R₂.bob_mem _ (R₁.bob_mem y hy)
  correct x hx y hy z hz :=
    R₁.correct x hx y hy _ (R₂.correct _ (R₁.alice_mem x hx) _ (R₁.bob_mem y hy) z hz)

/-- Pull back a `TriangleDAG` along a `CommReduction` without changing its size. -/
@[expose] def CommReduction.pullbackTriangleDAG {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {S₁ : CommRel X₁ Y₁ Z₁} {A₁ : Set X₁} {B₁ : Set Y₁}
    {S₂ : CommRel X₂ Y₂ Z₂} {A₂ : Set X₂} {B₂ : Set Y₂}
    (R : CommReduction S₁ A₁ B₁ S₂ A₂ B₂) (D : TriangleDAG X₂ Y₂ Z₂) :
    TriangleDAG X₁ Y₁ Z₁ where
  size := D.size
  size_pos := D.size_pos
  leftVal v x := D.leftVal v (R.mapAlice x)
  rightVal v y := D.rightVal v (R.mapBob y)
  isLeaf := D.isLeaf
  label v := R.mapOut (D.label v)
  leftChild := D.leftChild
  rightChild := D.rightChild
  leftChild_lt := D.leftChild_lt
  rightChild_lt := D.rightChild_lt

/-- Pulling back a `TriangleDAG` preserves `size`. -/
@[simp] theorem CommReduction.size_pullbackTriangleDAG {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {S₁ : CommRel X₁ Y₁ Z₁} {A₁ : Set X₁} {B₁ : Set Y₁}
    {S₂ : CommRel X₂ Y₂ Z₂} {A₂ : Set X₂} {B₂ : Set Y₂}
    (R : CommReduction S₁ A₁ B₁ S₂ A₂ B₂) (D : TriangleDAG X₂ Y₂ Z₂) :
    (R.pullbackTriangleDAG D).size = D.size := by rfl

/-- Pulling back a solving `TriangleDAG` along a `CommReduction` yields a solving `TriangleDAG`. -/
theorem CommReduction.solvesOn_pullbackTriangleDAG {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {S₁ : CommRel X₁ Y₁ Z₁} {A₁ : Set X₁} {B₁ : Set Y₁}
    {S₂ : CommRel X₂ Y₂ Z₂} {A₂ : Set X₂} {B₂ : Set Y₂}
    (R : CommReduction S₁ A₁ B₁ S₂ A₂ B₂) {D : TriangleDAG X₂ Y₂ Z₂}
    (hD : D.SolvesOn S₂ A₂ B₂) :
    (R.pullbackTriangleDAG D).SolvesOn S₁ A₁ B₁ := by
  rcases hD with ⟨hroot, hcov, hleaf⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, y⟩ ⟨hx, hy⟩
    exact hroot (Set.mk_mem_prod (R.alice_mem x hx) (R.bob_mem y hy))
  · intro v hv ⟨x, y⟩ ⟨hreg, hx, hy⟩
    exact hcov v hv ⟨hreg, Set.mk_mem_prod (R.alice_mem x hx) (R.bob_mem y hy)⟩
  · intro v hv ⟨x, y⟩ ⟨hreg, hx, hy⟩
    exact R.correct x hx y hy (D.label v)
      (hleaf v hv (R.mapAlice x, R.mapBob y) ⟨hreg, R.alice_mem x hx, R.bob_mem y hy⟩)

/-! ### 5. Monotone Real Circuits and Bridges to `TriangleDAG` and `Cslib` Monotone Circuits -/

/-- A node in a monotone real circuit on `n` Boolean inputs, positioned at topological index `v`. -/
inductive MonotoneRealGate (n v : ℕ) where
  /-- An input wire reading coordinate `i` as `0` or `1`. -/
  | input (i : Fin n)
  /-- A real constant gate. -/
  | const (c : ℝ)
  /-- A binary monotone real gate combining two strictly earlier nodes. -/
  | bin (l r : Fin v) (op : ℝ → ℝ → ℝ)
      (mono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)

/-- A monotone real circuit on `n` Boolean inputs (Pudlák 1997), with `size` total nodes (inputs,
constants, and binary monotone real gates) and output at node `size - 1`. -/
structure MonotoneRealCircuit (n : ℕ) where
  /-- Total number of nodes (gates and input/constant leaves). -/
  size : ℕ
  /-- A circuit has at least one node (its output). -/
  size_pos : 0 < size
  /-- Gate description at each node `v : Fin size`. -/
  gate : (v : Fin size) → MonotoneRealGate n v.val

/-- Evaluate node `v` of a monotone real circuit on Boolean input `x`. -/
@[expose] def MonotoneRealCircuit.evalNode {n : ℕ} (C : MonotoneRealCircuit n)
    (v : Fin C.size) (x : Fin n → Bool) : ℝ :=
  match C.gate v with
  | .input i => if x i then 1 else 0
  | .const c => c
  | .bin l r op _ =>
    op (C.evalNode ⟨l.val, lt_trans l.isLt v.isLt⟩ x)
       (C.evalNode ⟨r.val, lt_trans r.isLt v.isLt⟩ x)
termination_by v.val

/-- Evaluating an input node reads coordinate `i` as `0`/`1`. -/
theorem MonotoneRealCircuit.evalNode_of_input {n : ℕ} (C : MonotoneRealCircuit n)
    {v : Fin C.size} {i : Fin n} (hv : C.gate v = .input i) (x : Fin n → Bool) :
    C.evalNode v x = if x i then 1 else 0 := by
  rw [MonotoneRealCircuit.evalNode.eq_1, hv]

/-- Evaluating a constant node returns its real constant. -/
theorem MonotoneRealCircuit.evalNode_of_const {n : ℕ} (C : MonotoneRealCircuit n)
    {v : Fin C.size} {c : ℝ} (hv : C.gate v = .const c) (x : Fin n → Bool) :
    C.evalNode v x = c := by
  rw [MonotoneRealCircuit.evalNode.eq_1, hv]

/-- Evaluating a binary monotone gate node applies `op` to its two child node values. -/
theorem MonotoneRealCircuit.evalNode_of_bin {n : ℕ} (C : MonotoneRealCircuit n)
    {v : Fin C.size} {l r : Fin v.val} {op : ℝ → ℝ → ℝ}
    {hmono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂}
    (hv : C.gate v = .bin l r op hmono) (x : Fin n → Bool) :
    C.evalNode v x =
      op (C.evalNode ⟨l.val, lt_trans l.isLt v.isLt⟩ x)
         (C.evalNode ⟨r.val, lt_trans r.isLt v.isLt⟩ x) := by
  rw [MonotoneRealCircuit.evalNode.eq_1, hv]

/-- Evaluate the output wire of a monotone real circuit on `x`. -/
@[expose] def MonotoneRealCircuit.eval {n : ℕ} (C : MonotoneRealCircuit n) (x : Fin n → Bool) :
    ℝ :=
  C.evalNode ⟨C.size - 1, Nat.sub_lt C.size_pos Nat.one_pos⟩ x

/-- A monotone real circuit separates `1`-inputs `A` from `0`-inputs `B` if it outputs `1` on `A`
and `0` on `B`. -/
@[expose] def MonotoneRealCircuit.Separates {n : ℕ} (C : MonotoneRealCircuit n)
    (A B : Set (Fin n → Bool)) : Prop :=
  (∀ x ∈ A, C.eval x = 1) ∧ (∀ y ∈ B, C.eval y = 0)

/-- Any monotone real circuit `C` separating `A` from `B` yields a `TriangleDAG` of the exact same
size `C.size` solving the monotone Karchmer–Wigderson game `ExceedsAt` on `A × B`
(Sokolov 2017; Hrubeš–Pudlák 2017). -/
@[expose] def MonotoneRealCircuit.toTriangleDAG {n : ℕ} [NeZero n] (C : MonotoneRealCircuit n) :
    TriangleDAG (Fin n → Bool) (Fin n → Bool) (Fin n) where
  size := C.size
  size_pos := C.size_pos
  leftVal v x := -C.evalNode v x
  rightVal v y := -C.evalNode v y
  isLeaf v := match C.gate v with
    | .bin _ _ _ _ => false
    | _ => true
  label v := match C.gate v with
    | .input i => i
    | _ => ⟨0, NeZero.pos n⟩
  leftChild v := match C.gate v with
    | .bin l _ _ _ => ⟨l.val, lt_trans l.isLt v.isLt⟩
    | _ => v
  rightChild v := match C.gate v with
    | .bin _ r _ _ => ⟨r.val, lt_trans r.isLt v.isLt⟩
    | _ => v
  leftChild_lt v hv := by
    cases h : C.gate v with
    | input _ => simp [h] at hv
    | const _ => simp [h] at hv
    | bin l _ _ _ => exact l.isLt
  rightChild_lt v hv := by
    cases h : C.gate v with
    | input _ => simp [h] at hv
    | const _ => simp [h] at hv
    | bin _ r _ _ => exact r.isLt

/-- `MonotoneRealCircuit.toTriangleDAG` preserves size. -/
@[simp] theorem MonotoneRealCircuit.size_toTriangleDAG {n : ℕ} [NeZero n]
    (C : MonotoneRealCircuit n) : C.toTriangleDAG.size = C.size := by rfl

/-- If `C` separates `A` from `B`, then `C.toTriangleDAG` solves `ExceedsAt` on `A × B`. -/
theorem MonotoneRealCircuit.Separates.toTriangleDAG {n : ℕ} [NeZero n]
    {C : MonotoneRealCircuit n} {A B : Set (Fin n → Bool)} (hC : C.Separates A B) :
    C.toTriangleDAG.SolvesOn ExceedsAt A B := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, y⟩ ⟨hx, hy⟩
    change -C.eval x < -C.eval y
    rw [hC.1 x hx, hC.2 y hy]
    norm_num
  · intro v hv ⟨x, y⟩ ⟨hreg, _, _⟩
    let v' : Fin C.size := v
    cases h : C.gate v' with
    | input _ => simp [MonotoneRealCircuit.toTriangleDAG, v', h] at hv
    | const _ => simp [MonotoneRealCircuit.toTriangleDAG, v', h] at hv
    | bin l r op hmono =>
      have hreg' : -C.evalNode v' x < -C.evalNode v' y := hreg
      rw [MonotoneRealCircuit.evalNode.eq_1 C v' x, MonotoneRealCircuit.evalNode.eq_1 C v' y,
        h] at hreg'
      dsimp only at hreg'
      simp only [Set.mem_union, TriangleDAG.region, Set.mem_ofPred_eq,
        MonotoneRealCircuit.toTriangleDAG, show C.gate v = C.gate v' from rfl, h]
      by_contra hnot
      push Not at hnot
      have h1 : C.evalNode ⟨l.val, lt_trans l.isLt v'.isLt⟩ x ≤
          C.evalNode ⟨l.val, lt_trans l.isLt v'.isLt⟩ y := by linarith [hnot.1]
      have h2 : C.evalNode ⟨r.val, lt_trans r.isLt v'.isLt⟩ x ≤
          C.evalNode ⟨r.val, lt_trans r.isLt v'.isLt⟩ y := by linarith [hnot.2]
      have hop := hmono _ _ _ _ h1 h2
      linarith
  · intro v hv ⟨x, y⟩ ⟨hreg, _, _⟩
    let v' : Fin C.size := v
    have hreg' : -C.evalNode v' x < -C.evalNode v' y := hreg
    cases h : C.gate v' with
    | const c =>
      rw [MonotoneRealCircuit.evalNode.eq_1 C v' x, MonotoneRealCircuit.evalNode.eq_1 C v' y,
        h] at hreg'
      dsimp only at hreg'
      linarith
    | bin _ _ _ _ => simp [MonotoneRealCircuit.toTriangleDAG, v', h] at hv
    | input i =>
      rw [MonotoneRealCircuit.evalNode.eq_1 C v' x, MonotoneRealCircuit.evalNode.eq_1 C v' y,
        h] at hreg'
      dsimp only at hreg'
      simp only [MonotoneRealCircuit.toTriangleDAG, show C.gate v =
        C.gate v' from rfl, h, ExceedsAt]
      cases hx : x i <;> cases hy : y i
      · simp [hx, hy] at hreg'
      · simp [hx, hy] at hreg'; norm_num at hreg'
      · exact ⟨rfl, rfl⟩
      · simp [hx, hy] at hreg'

/-- Convert a `Cslib.Circuits.Circuit Monotone.signature n 1` of `s` internal gates into a
`MonotoneRealCircuit n` of size `3 * s + 1` computing the exact same Boolean function (as `0`/`1`).
Each internal gate `j` allocates two leaf slots (`3*j`, `3*j + 1`) for any direct input wire
operands and one gate slot (`3*j + 2`), plus a final output slot `3 * s`. -/
private def programLine {n : ℕ} :
    ∀ {s : ℕ}, Program Monotone.signature n s → (j : Fin s) → Line Monotone.signature n j.val
  | 0, .empty, j => j.elim0
  | _ + 1, .gate p line, j =>
    Fin.lastCases line (fun j' ↦ programLine p j') j

private lemma eval_programLine {n : ℕ} :
    ∀ {s : ℕ} (p : Program Monotone.signature n s) (x : Fin n → Bool) (j : Fin s),
      p.eval Monotone.interpretation x j =
        (programLine p j).eval Monotone.interpretation x
          (fun k ↦ p.eval Monotone.interpretation x ⟨k.val, lt_trans k.isLt j.isLt⟩)
  | 0, .empty, _, j => j.elim0
  | s + 1, .gate p line, x, j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [Program.eval_gate_last, programLine, Fin.lastCases_last]
      congr 1
      funext k
      exact (Program.eval_gate_castSucc p line Monotone.interpretation x k).symm
    · intro j'
      simp only [Program.eval_gate_castSucc, programLine, Fin.lastCases_castSucc]
      rw [eval_programLine p x j']
      congr 1
      funext k
      exact (Program.eval_gate_castSucc p line Monotone.interpretation x
        ⟨k.val, lt_trans k.isLt j'.isLt⟩).symm

private def wireGate {n v s : ℕ} (w : Wire n s) : MonotoneRealGate n v :=
  match w with
  | .input i => .input i
  | .gate _ => .const 0

private def lineToRealGate {n s v : ℕ} (line : Line Monotone.signature n s)
    (hv : v / 3 = s) : MonotoneRealGate n v :=
  if h0 : v % 3 = 0 then
    match hop : line.op with
    | .const _ => .const 0
    | .and => wireGate (line.wires (hop ▸ (0 : Fin 2)))
    | .or => wireGate (line.wires (hop ▸ (0 : Fin 2)))
  else if h1 : v % 3 = 1 then
    match hop : line.op with
    | .const _ => .const 0
    | .and => wireGate (line.wires (hop ▸ (1 : Fin 2)))
    | .or => wireGate (line.wires (hop ▸ (1 : Fin 2)))
  else
    match hop : line.op with
    | .const b => .const (if b then 1 else 0)
    | .and =>
      let wl := line.wires (hop ▸ (0 : Fin 2))
      let wr := line.wires (hop ▸ (1 : Fin 2))
      let il : Fin v := match wl with
        | .input _ => ⟨3 * s, by omega⟩
        | .gate g => ⟨3 * g.val + 2, by have := g.isLt; omega⟩
      let ir : Fin v := match wr with
        | .input _ => ⟨3 * s + 1, by omega⟩
        | .gate g => ⟨3 * g.val + 2, by have := g.isLt; omega⟩
      .bin il ir min (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2)
    | .or =>
      let wl := line.wires (hop ▸ (0 : Fin 2))
      let wr := line.wires (hop ▸ (1 : Fin 2))
      let il : Fin v := match wl with
        | .input _ => ⟨3 * s, by omega⟩
        | .gate g => ⟨3 * g.val + 2, by have := g.isLt; omega⟩
      let ir : Fin v := match wr with
        | .input _ => ⟨3 * s + 1, by omega⟩
        | .gate g => ⟨3 * g.val + 2, by have := g.isLt; omega⟩
      .bin il ir max (fun _ _ _ _ h1 h2 ↦ max_le_max h1 h2)

private def circuitToRealGate {n : ℕ} (C : Circuit Monotone.signature n 1) (v : Fin (3 * C.size +
    1)) :
    MonotoneRealGate n v.val :=
  if hv : v.val < 3 * C.size then
    lineToRealGate (programLine C.program ⟨v.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩) rfl
  else
    match C.outputs 0 with
    | .input i => .input i
    | .gate g =>
      let ig : Fin v.val := ⟨3 * g.val + 2, by have := g.isLt; omega⟩
      .bin ig ig (fun a _ ↦ a) (fun _ _ _ _ h1 _ ↦ h1)

/-- Convert any `Cslib` monotone Boolean circuit `C` into a `MonotoneRealCircuit` of size
`3 * C.size + 1`. -/
def monotoneCircuitToReal {n : ℕ} (C : Circuit Monotone.signature n 1) :
    MonotoneRealCircuit n where
  size := 3 * C.size + 1
  size_pos := Nat.succ_pos _
  gate := circuitToRealGate C

/-- The converted real circuit has size `3 * C.size + 1`. -/
@[simp] theorem size_monotoneCircuitToReal {n : ℕ} (C : Circuit Monotone.signature n 1) :
    (monotoneCircuitToReal C).size = 3 * C.size + 1 := by rfl

private lemma circuitToRealGate_of_eq {n : ℕ} (C : Circuit Monotone.signature n 1)
    (j : Fin C.size) (r : ℕ) (hr : r < 3) :
    circuitToRealGate C ⟨3 * j.val + r, by omega⟩ =
      lineToRealGate (programLine C.program j)
        (by change (3 * j.val + r) / 3 = j.val; omega) := by
  have hlt : 3 * j.val + r < 3 * C.size := by omega
  have hdiv : (3 * j.val + r) / 3 = j.val := by omega
  have hfin : (⟨(3 * j.val + r) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin C.size) = j :=
    Fin.ext hdiv
  simp only [circuitToRealGate, hlt, ↓reduceDIte]
  have hgen : ∀ (j₁ j₂ : Fin C.size) (h : j₁ = j₂)
      (h1 : (3 * j.val + r) / 3 = j₁.val) (h2 : (3 * j.val + r) / 3 = j₂.val),
      lineToRealGate (programLine C.program j₁) h1 =
        lineToRealGate (programLine C.program j₂) h2 := by
    intro j₁ j₂ h _ _
    subst h
    rfl
  exact hgen _ j hfin rfl hdiv

private lemma evalNode_congr {n : ℕ} (C : MonotoneRealCircuit n) {v₁ v₂ : Fin C.size}
    (h : v₁.val = v₂.val) (x : Fin n → Bool) :
    C.evalNode v₁ x = C.evalNode v₂ x :=
  congrArg (fun v ↦ C.evalNode v x) (Fin.ext h)

private lemma evalNode_monotoneCircuitToReal_gate {n : ℕ} (C : Circuit Monotone.signature n 1)
    (x : Fin n → Bool) (j : Fin C.size) :
    (monotoneCircuitToReal C).evalNode
      ⟨3 * j.val + 2, by rw [size_monotoneCircuitToReal]; omega⟩ x =
      if C.program.eval Monotone.interpretation x j then 1 else 0 := by
  have hgen : ∀ (k : ℕ) (hk : k < C.size),
      (monotoneCircuitToReal C).evalNode
        ⟨3 * k + 2, by rw [size_monotoneCircuitToReal]; omega⟩ x =
        if C.program.eval Monotone.interpretation x ⟨k, hk⟩ then 1 else 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let j : Fin C.size := ⟨k, hk⟩
      have hmod0 : ¬ (3 * k + 2) % 3 = 0 := by omega
      have hmod1 : ¬ (3 * k + 2) % 3 = 1 := by omega
      have hg2 : (monotoneCircuitToReal C).gate
          ⟨3 * k + 2, by rw [size_monotoneCircuitToReal]; omega⟩ =
          lineToRealGate (programLine C.program j)
            (by change (3 * k + 2) / 3 = j.val; dsimp [j]; omega) :=
        circuitToRealGate_of_eq C j 2 (by omega)
      have hg0 : (monotoneCircuitToReal C).gate
          ⟨3 * k, by rw [size_monotoneCircuitToReal]; omega⟩ =
          lineToRealGate (programLine C.program j)
            (by change (3 * k) / 3 = j.val; dsimp [j]; omega) :=
        circuitToRealGate_of_eq C j 0 (by omega)
      have hg1 : (monotoneCircuitToReal C).gate
          ⟨3 * k + 1, by rw [size_monotoneCircuitToReal]; omega⟩ =
          lineToRealGate (programLine C.program j)
            (by change (3 * k + 1) / 3 = j.val; dsimp [j]; omega) :=
        circuitToRealGate_of_eq C j 1 (by omega)
      rw [MonotoneRealCircuit.evalNode.eq_1, eval_programLine C.program x j, hg2]
      generalize hline : programLine C.program j = line
      rw [hline] at hg0 hg1
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
        simp only [lineToRealGate, hmod0, hmod1, ↓reduceDIte, Line.eval, Monotone.interpretation]
        cases b <;> rfl
      | and =>
        have hval_eval : ({ op := Monotone.Op.and, wires := wires } :
            Line Monotone.signature n j.val).eval Monotone.interpretation x
            (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) =
            (Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) &&
             Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1)) := rfl
        rw [hval_eval]
        simp only [lineToRealGate, hmod0, hmod1, ↓reduceDIte]
        have hwire0 : ∀ (u : Fin (monotoneCircuitToReal C).size),
            u.val = (match wires 0 with | .input _ => 3 * k | .gate g => 3 * g.val + 2) →
            (monotoneCircuitToReal C).evalNode u x =
              if Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
                ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) then 1 else 0 := by
          intro u hu
          cases hw0 : wires 0 with
          | input i =>
            rw [hw0] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * k, by rw [size_monotoneCircuitToReal]; omega⟩) hu x,
              MonotoneRealCircuit.evalNode.eq_1, hg0]
            have h0 : 3 * k % 3 = 0 := by omega
            simp only [lineToRealGate, h0, ↓reduceDIte, wireGate, hw0, Wire.elim]
            by_cases hx : x i = true <;> simp [hx]
          | gate g =>
            rw [hw0] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * g.val + 2, by rw [size_monotoneCircuitToReal]; have := g.isLt; omega⟩)
                hu x]
            exact ih g.val g.isLt (lt_trans g.isLt hk)
        have hwire1 : ∀ (u : Fin (monotoneCircuitToReal C).size),
            u.val = (match wires 1 with | .input _ => 3 * k + 1 | .gate g => 3 * g.val + 2) →
            (monotoneCircuitToReal C).evalNode u x =
              if Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
                ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1) then 1 else 0 := by
          intro u hu
          cases hw1 : wires 1 with
          | input i =>
            rw [hw1] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * k + 1, by rw [size_monotoneCircuitToReal]; omega⟩) hu x,
              MonotoneRealCircuit.evalNode.eq_1, hg1]
            have h11 : (3 * k + 1) % 3 = 1 := by omega
            simp only [lineToRealGate, h11, ↓reduceDIte, wireGate, hw1, Wire.elim]
            by_cases hx : x i = true <;> simp [hx]
          | gate g =>
            rw [hw1] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * g.val + 2, by rw [size_monotoneCircuitToReal]; have := g.isLt; omega⟩)
                hu x]
            exact ih g.val g.isLt (lt_trans g.isLt hk)
        rw [hwire0 _ (by cases wires 0 <;> rfl), hwire1 _ (by cases wires 1 <;> rfl)]
        cases Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
          ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) <;>
        cases Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
          ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1) <;> norm_num
      | or =>
        have hval_eval : ({ op := Monotone.Op.or, wires := wires } :
            Line Monotone.signature n j.val).eval Monotone.interpretation x
            (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) =
            (Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) ||
             Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
              ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1)) := rfl
        rw [hval_eval]
        simp only [lineToRealGate, hmod0, hmod1, ↓reduceDIte]
        have hwire0 : ∀ (u : Fin (monotoneCircuitToReal C).size),
            u.val = (match wires 0 with | .input _ => 3 * k | .gate g => 3 * g.val + 2) →
            (monotoneCircuitToReal C).evalNode u x =
              if Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
                ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) then 1 else 0 := by
          intro u hu
          cases hw0 : wires 0 with
          | input i =>
            rw [hw0] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * k, by rw [size_monotoneCircuitToReal]; omega⟩) hu x,
              MonotoneRealCircuit.evalNode.eq_1, hg0]
            have h0 : 3 * k % 3 = 0 := by omega
            simp only [lineToRealGate, h0, ↓reduceDIte, wireGate, hw0, Wire.elim]
            by_cases hx : x i = true <;> simp [hx]
          | gate g =>
            rw [hw0] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * g.val + 2, by rw [size_monotoneCircuitToReal]; have := g.isLt; omega⟩)
                hu x]
            exact ih g.val g.isLt (lt_trans g.isLt hk)
        have hwire1 : ∀ (u : Fin (monotoneCircuitToReal C).size),
            u.val = (match wires 1 with | .input _ => 3 * k + 1 | .gate g => 3 * g.val + 2) →
            (monotoneCircuitToReal C).evalNode u x =
              if Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
                ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1) then 1 else 0 := by
          intro u hu
          cases hw1 : wires 1 with
          | input i =>
            rw [hw1] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * k + 1, by rw [size_monotoneCircuitToReal]; omega⟩) hu x,
              MonotoneRealCircuit.evalNode.eq_1, hg1]
            have h11 : (3 * k + 1) % 3 = 1 := by omega
            simp only [lineToRealGate, h11, ↓reduceDIte, wireGate, hw1, Wire.elim]
            by_cases hx : x i = true <;> simp [hx]
          | gate g =>
            rw [hw1] at hu
            rw [evalNode_congr (monotoneCircuitToReal C)
                (v₂ := ⟨3 * g.val + 2, by rw [size_monotoneCircuitToReal]; have := g.isLt; omega⟩)
                hu x]
            exact ih g.val g.isLt (lt_trans g.isLt hk)
        rw [hwire0 _ (by cases wires 0 <;> rfl), hwire1 _ (by cases wires 1 <;> rfl)]
        cases Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
          ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 0) <;>
        cases Wire.elim x (fun m ↦ C.program.eval Monotone.interpretation x
          ⟨m.val, lt_trans m.isLt j.isLt⟩) (wires 1) <;> norm_num
  exact hgen j.val j.isLt

/-- `monotoneCircuitToReal C` evaluates to `1` when `C` outputs `true` and `0` when `C` outputs
`false`. -/
theorem eval_monotoneCircuitToReal {n : ℕ} (C : Circuit Monotone.signature n 1)
    (x : Fin n → Bool) :
    (monotoneCircuitToReal C).eval x = if C.eval Monotone.interpretation x 0 then 1 else 0 := by
  unfold MonotoneRealCircuit.eval
  unfold MonotoneRealCircuit.evalNode
  have hgate : (monotoneCircuitToReal C).gate ⟨(monotoneCircuitToReal C).size - 1,
      Nat.sub_lt (monotoneCircuitToReal C).size_pos Nat.one_pos⟩ =
      match C.outputs 0 with
      | .input i => .input i
      | .gate g =>
        let ig : Fin (3 * C.size) := ⟨3 * g.val + 2, by have := g.isLt; omega⟩
        .bin ig ig (fun a _ ↦ a) (fun _ _ _ _ h1 _ ↦ h1) := by
    simp [monotoneCircuitToReal, circuitToRealGate]
  have hce : C.eval Monotone.interpretation x 0 =
      Wire.elim x (C.program.eval Monotone.interpretation x) (C.outputs 0) := rfl
  rw [hce]
  cases ho : C.outputs 0 with
  | input i =>
    rw [ho] at hgate
    rw [hgate]
    rfl
  | gate g =>
    rw [ho] at hgate
    simp only [hgate, Wire.elim_gate]
    exact evalNode_monotoneCircuitToReal_gate C x g

/-! ### 6. Bipartite Graphs, `cPHP`, Expanders, and Online Matchings -/

/-- A bipartite graph on `Fin m` left vertices and `Fin n` right vertices with left degree at most
`d`, represented by an adjacency list `Γ : Fin m → Fin d → Fin n`. -/
@[ext]
structure BipartiteAdjGraph (m n d : ℕ) where
  /-- `Γ p i` is the `i`-th right neighbour of left vertex `p`. -/
  nbr : Fin m → Fin d → Fin n

/-- The right neighbourhood `N(S) ⊆ Fin n` of a left subset `S ⊆ Fin m`. -/
@[expose] def BipartiteAdjGraph.neighborhood {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (S : Finset (Fin m)) : Finset (Fin n) :=
  S.biUnion fun p ↦ Finset.univ.image (G.nbr p)

/-- Membership in `G.neighborhood S`. -/
theorem BipartiteAdjGraph.mem_neighborhood {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    {S : Finset (Fin m)} {h : Fin n} :
    h ∈ G.neighborhood S ↔ ∃ p ∈ S, ∃ i : Fin d, G.nbr p i = h := by
  simp [BipartiteAdjGraph.neighborhood]

/-- The neighbourhood of the empty set is empty. -/
@[simp] theorem BipartiteAdjGraph.neighborhood_empty {m n d : ℕ} (G : BipartiteAdjGraph m n d) :
    G.neighborhood ∅ = ∅ := by
  simp [BipartiteAdjGraph.neighborhood]

/-- An `(m, n, d, r, e)`-bipartite vertex expander: every left subset `S` of size at most `r` has
at least `e * |S|` right neighbours. -/
@[expose] def BipartiteAdjGraph.IsExpander {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (r : ℕ) (e : ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ r → e * (S.card : ℝ) ≤ ((G.neighborhood S).card : ℝ)

/-- Failure of bipartite vertex expansion yields a small subset with few neighbours. -/
theorem BipartiteAdjGraph.not_isExpander_iff {m n d : ℕ} {G : BipartiteAdjGraph m n d}
    {r : ℕ} {e : ℝ} :
    ¬ G.IsExpander r e ↔
      ∃ S : Finset (Fin m), S.card ≤ r ∧ ((G.neighborhood S).card : ℝ) < e * (S.card : ℝ) := by
  unfold BipartiteAdjGraph.IsExpander
  push Not
  rfl

/-- The falsified-constraint search problem `Search(cPHP(G))` over alphabet `Fin d`: given an
assignment `z : Fin m → Fin d`, find distinct left vertices `(p, p')` colliding at the same right
vertex `G.nbr p (z p) = G.nbr p' (z p')`. -/
@[expose] def cPHPSearch {m n d : ℕ} (G : BipartiteAdjGraph m n d) :
    QueryRel m (Fin d) (Fin m × Fin m) :=
  fun z ans ↦ ans.1 ≠ ans.2 ∧ G.nbr ans.1 (z ans.1) = G.nbr ans.2 (z ans.2)

/-- Characterization of a valid answer to `cPHPSearch G`. -/
theorem cPHPSearch_iff {m n d : ℕ} {G : BipartiteAdjGraph m n d} {z : Fin m → Fin d}
    {ans : Fin m × Fin m} :
    cPHPSearch G z ans ↔ ans.1 ≠ ans.2 ∧ G.nbr ans.1 (z ans.1) = G.nbr ans.2 (z ans.2) :=
  Iff.rfl

/-- A partial matching of `G` is a finite set of edges `(p, h)` that appear in `G` and are
injective on both left and right endpoints. -/
@[expose] def BipartiteAdjGraph.IsMatching {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (M : Finset (Fin m × Fin n)) : Prop :=
  (∀ e ∈ M, ∃ i : Fin d, G.nbr e.1 i = e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- An `s`-online matching of `G` (using a real threshold `s` so `(e - 1) * r / 2` requires no
rounding): a downward-closed nonempty family `ℳ` of matchings such that any `M ∈ ℳ` of size `< s`
can be extended at any uncovered left vertex `p`. -/
@[expose] def BipartiteAdjGraph.IsOnlineMatching {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (s : ℝ) (ℳ : Set (Finset (Fin m × Fin n))) : Prop :=
  (∀ M ∈ ℳ, G.IsMatching M) ∧
  (∅ ∈ ℳ) ∧
  (∀ M ∈ ℳ, ∀ M' ⊆ M, M' ∈ ℳ) ∧
  (∀ M ∈ ℳ, (M.card : ℝ) < s → ∀ p : Fin m, (∀ h, (p, h) ∉ M) →
    ∃ h : Fin n, insert (p, h) M ∈ ℳ)

/-! ### 7. Graph Separation Problems: Clique-Colouring and Colouring-Cocolouring -/

/-- The set of `n`-vertex edge-words whose graph contains a `k`-clique. -/
@[expose] def hasCliqueSet (n k : ℕ) : Set (Fin (edgeCount n) → Bool) :=
  {x | ∃ s : Finset (Fin n), (graph x).IsNClique k s}

/-- Membership in `hasCliqueSet n k` means `graph x` contains a `k`-clique. -/
theorem mem_hasCliqueSet {n k : ℕ} {x : Fin (edgeCount n) → Bool} :
    x ∈ hasCliqueSet n k ↔ ∃ s : Finset (Fin n), (graph x).IsNClique k s :=
  Iff.rfl

/-- The set of `n`-vertex edge-words whose graph is `c`-colourable. -/
@[expose] def colorableSet (n c : ℕ) : Set (Fin (edgeCount n) → Bool) :=
  {x | (graph x).Colorable c}

/-- Membership in `colorableSet n c` means `graph x` is `c`-colourable. -/
theorem mem_colorableSet {n c : ℕ} {x : Fin (edgeCount n) → Bool} :
    x ∈ colorableSet n c ↔ (graph x).Colorable c :=
  Iff.rfl

/-- The set of `n`-vertex edge-words whose complement graph is `c`-colourable (`c`-cocolourable). -/
@[expose] def cocolorableSet (n c : ℕ) : Set (Fin (edgeCount n) → Bool) :=
  {x | (graph x)ᶜ.Colorable c}

/-- Membership in `cocolorableSet n c` means `(graph x)ᶜ` is `c`-colourable. -/
theorem mem_cocolorableSet {n c : ℕ} {x : Fin (edgeCount n) → Bool} :
    x ∈ cocolorableSet n c ↔ (graph x)ᶜ.Colorable c :=
  Iff.rfl

/-- `hasCliqueSet n k` agrees with `Cslib.Circuits.clique n k x = true`. -/
theorem mem_hasCliqueSet_iff {n k : ℕ} {x : Fin (edgeCount n) → Bool} :
    x ∈ hasCliqueSet n k ↔ clique n k x = true :=
  clique_eq_true_iff.symm

/-- A `Cslib` monotone Boolean circuit separating `k`-clique from `c`-colourable yields a
`MonotoneRealCircuit` separating `hasCliqueSet n k` from `colorableSet n c`. -/
theorem separates_monotoneCircuitToReal_of_clique_separates {n k c : ℕ}
    {C : Circuit Monotone.signature (edgeCount n) 1}
    (hC : Clique.Separates k c fun x ↦ C.eval Monotone.interpretation x 0) :
    (monotoneCircuitToReal C).Separates (hasCliqueSet n k) (colorableSet n c) := by
  constructor
  · intro x hx
    have h1 : C.eval Monotone.interpretation x 0 = true := hC.1 x (mem_hasCliqueSet_iff.mp hx)
    rw [eval_monotoneCircuitToReal, h1]
    rfl
  · intro y hy
    have h2 : C.eval Monotone.interpretation y 0 = false := hC.2 y hy
    rw [eval_monotoneCircuitToReal, h2]
    rfl

/-! ### 8. Semantic Cutting Planes and the Bit Pigeonhole Principle -/

/-- A semantic cutting planes refutation of a set `Γ` of integer linear inequalities over `V`:
a sequence `line : Fin size → Ineq V` ending at `Ineq.contra` (`0 ≥ 1`) where each line is either
in `Γ`, a tautology on `{0, 1}^V`, or semantically implied on `{0, 1}^V` by two earlier lines. -/
structure SemanticCPRefutation {V : Type*} (Γ : Set (Ineq V)) where
  /-- Number of lines in the refutation. -/
  size : ℕ
  /-- A refutation has at least one line. -/
  size_pos : 0 < size
  /-- Sequence of linear inequalities. -/
  line : Fin size → Ineq V
  /-- The last line is the contradiction `0 ≥ 1`. -/
  last_contra : line ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = Ineq.contra
  /-- Every line is either in `Γ`, holds on all `0/1` assignments, or is semantically implied by
  two earlier lines. -/
  valid : ∀ j : Fin size,
    line j ∈ Γ ∨
    (∀ σ : V → Bool, (line j).Holds σ) ∨
    ∃ i₁ i₂ : Fin size, i₁.val < j.val ∧ i₂.val < j.val ∧
      ∀ σ : V → Bool, (line i₁).Holds σ → (line i₂).Holds σ → (line j).Holds σ

/-- Convert any syntactic `Cslib.Logic.PL.CuttingPlanes.IsProof` refutation of `Γ` into a
`SemanticCPRefutation Γ` of size at most `ls.length`. -/
theorem cuttingPlanesIsProofToSemantic {V : Type*} {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (hproof : CuttingPlanes.IsProof Γ ls) (hcontra : Ineq.contra ∈ ls) :
    ∃ R : SemanticCPRefutation Γ, R.size ≤ ls.length := by
  have hprefix : ∀ (l : List (Ineq V)), CuttingPlanes.IsProof Γ l → Ineq.contra ∈ l →
      ∃ l', CuttingPlanes.IsProof Γ l' ∧ l'.head? = some Ineq.contra ∧ l'.length ≤ l.length := by
    intro l hp hc
    induction hp with
    | nil => cases hc
    | @hyp ls I h hI ih =>
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨Ineq.contra :: ls, .hyp h hI, rfl, le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
    | @nonneg ls h v ih =>
      rcases List.mem_cons.mp hc with heq | hmem
      · exact ⟨Ineq.nonneg v :: ls, .nonneg h v, by simp [heq], le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
    | @leOne ls h v ih =>
      rcases List.mem_cons.mp hc with heq | hmem
      · exact ⟨Ineq.leOne v :: ls, .leOne h v, by simp [heq], le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
    | @add ls I J h hI hJ ih =>
      rcases List.mem_cons.mp hc with heq | hmem
      · exact ⟨(I + J) :: ls, .add h hI hJ, by simp [heq], le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
    | @smul ls I h c hc_pos hI ih =>
      rcases List.mem_cons.mp hc with heq | hmem
      · exact ⟨(c • I) :: ls, .smul h c hc_pos hI, by simp [heq], le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
    | @div ls I h c hc_pos hdvd hI ih =>
      rcases List.mem_cons.mp hc with heq | hmem
      · exact ⟨I.div c :: ls, .div h c hc_pos hdvd hI, by simp [heq], le_rfl⟩
      · obtain ⟨l', hp', hh', hl'⟩ := ih hmem
        exact ⟨l', hp', hh', by simp; omega⟩
  have hvalid_gen : ∀ (l : List (Ineq V)), CuttingPlanes.IsProof Γ l →
      ∀ (k : ℕ) (hk : k < l.length),
        l.reverse[k]'(by rw [List.length_reverse]; exact hk) ∈ Γ ∨
        (∀ σ : V → Bool, (l.reverse[k]'(by rw [List.length_reverse]; exact hk)).Holds σ) ∨
        ∃ i₁ i₂ : Fin l.length, i₁.val < k ∧ i₂.val < k ∧
          ∀ σ : V → Bool, (l.reverse[i₁.val]'(by rw [List.length_reverse]; exact i₁.isLt)).Holds σ →
            (l.reverse[i₂.val]'(by rw [List.length_reverse]; exact i₂.isLt)).Holds σ →
            (l.reverse[k]'(by rw [List.length_reverse]; exact hk)).Holds σ := by
    intro l hp
    induction hp with
    | nil => intro k hk; simp at hk
    | @hyp ls I h hI ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          ((I :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · left; subst hlast; simpa [List.reverse_cons] using hI
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
    | @nonneg ls h v ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          ((Ineq.nonneg v :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · right; left; subst hlast; intro σ
        simpa [List.reverse_cons] using Ineq.holds_nonneg σ v
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
    | @leOne ls h v ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          ((Ineq.leOne v :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · right; left; subst hlast; intro σ
        simpa [List.reverse_cons] using Ineq.holds_leOne σ v
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
    | @add ls I J h hI hJ ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          (((I + J) :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · right; right
        obtain ⟨i₁, hi1, hEq1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hI)
        obtain ⟨i₂, hi2, hEq2⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hJ)
        have hi1' : i₁ < ls.length := by simpa using hi1
        have hi2' : i₂ < ls.length := by simpa using hi2
        refine ⟨⟨i₁, by simp; omega⟩, ⟨i₂, by simp; omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        intro σ h1 h2
        rw [hget i₁ hi1', hEq1] at h1
        rw [hget i₂ hi2', hEq2] at h2
        subst hlast
        simpa [List.reverse_cons] using h1.add h2
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
    | @smul ls I h c hc_pos hI ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          (((c • I) :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · right; right
        obtain ⟨i₁, hi1, hEq1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hI)
        have hi1' : i₁ < ls.length := by simpa using hi1
        refine ⟨⟨i₁, by simp; omega⟩, ⟨i₁, by simp; omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        intro σ h1 _
        rw [hget i₁ hi1', hEq1] at h1
        subst hlast
        simpa [List.reverse_cons] using h1.nsmul c
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
    | @div ls I h c hc_pos hdvd hI ih =>
      intro k hk
      have hget : ∀ (t : ℕ) (ht : t < ls.length),
          (((I.div c) :: ls).reverse)[t]'(by simp; omega) =
            ls.reverse[t]'(by rw [List.length_reverse]; exact ht) := by
        intro t ht
        simp [List.reverse_cons,
          List.getElem_append_left
            (by rw [List.length_reverse]; exact ht : t < ls.reverse.length)]
      by_cases hlast : k = ls.length
      · right; right
        obtain ⟨i₁, hi1, hEq1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hI)
        have hi1' : i₁ < ls.length := by simpa using hi1
        refine ⟨⟨i₁, by simp; omega⟩, ⟨i₁, by simp; omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        intro σ h1 _
        rw [hget i₁ hi1', hEq1] at h1
        subst hlast
        simpa [List.reverse_cons] using h1.div hdvd
      · have hk' : k < ls.length := by simp at hk; omega
        rw [hget k hk']
        rcases ih k hk' with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨⟨i₁.val, by simp⟩, ⟨i₂.val, by simp⟩, hi1, hi2, ?_⟩)
          intro σ h1 h2
          rw [hget i₁.val i₁.isLt] at h1; rw [hget i₂.val i₂.isLt] at h2
          exact hsem σ h1 h2
  obtain ⟨l', hp', hhead, hlen⟩ := hprefix ls hproof hcontra
  cases l' with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨⟨(Ineq.contra :: t).length, Nat.succ_pos _,
      fun j ↦ (Ineq.contra :: t).reverse[j.val]'(by rw [List.length_reverse]; exact j.isLt),
      by simp [List.reverse_cons], fun j ↦ hvalid_gen (Ineq.contra :: t) hp' j.val j.isLt⟩, hlen⟩

/-- The falsified-inequality communication search relation `Search^{X, Y}(Γ)` for a set of
linear inequalities `Γ` over `X ⊕ Y`. -/
@[expose] def searchIneqs {X Y : Type*} (Γ : Set (Ineq (X ⊕ Y))) :
    CommRel (X → Bool) (Y → Bool) (Ineq (X ⊕ Y)) :=
  fun x y I ↦ I ∈ Γ ∧ ¬ I.Holds (Sum.elim x y)

/-- Every semantic cutting planes refutation of `Γ` of size `L` yields a `TriangleDAG` of size `L`
solving `searchIneqs Γ` (Sokolov 2017; Hrubeš–Pudlák 2017). -/
@[expose] noncomputable def SemanticCPRefutation.toTriangleDAG {X Y : Type*} [Fintype X] [Fintype Y]
    {Γ : Set (Ineq (X ⊕ Y))} (R : SemanticCPRefutation Γ) :
    TriangleDAG (X → Bool) (Y → Bool) (Ineq (X ⊕ Y)) where
  size := R.size
  size_pos := R.size_pos
  leftVal j x := ∑ u : X, ((R.line j).coeff (.inl u) : ℝ) * (if x u then 1 else 0)
  rightVal j y :=
    ((R.line j).bound : ℝ) -
      ∑ v : Y, ((R.line j).coeff (.inr v) : ℝ) * (if y v then 1 else 0)
  isLeaf j := by
    classical exact if R.line j ∈ Γ ∨ (∀ σ, (R.line j).Holds σ) then true else false
  label := R.line
  leftChild j := by
    classical
    exact if h : R.line j ∈ Γ ∨ (∀ σ, (R.line j).Holds σ) then j
    else
      have hex : ∃ i₁ i₂ : Fin R.size, i₁.val < j.val ∧ i₂.val < j.val ∧
          ∀ σ, (R.line i₁).Holds σ → (R.line i₂).Holds σ → (R.line j).Holds σ := by
        rcases R.valid j with h1 | h2 | h3
        · exact absurd (Or.inl h1) h
        · exact absurd (Or.inr h2) h
        · exact h3
      hex.choose
  rightChild j := by
    classical
    exact if h : R.line j ∈ Γ ∨ (∀ σ, (R.line j).Holds σ) then j
    else
      have hex : ∃ i₁ i₂ : Fin R.size, i₁.val < j.val ∧ i₂.val < j.val ∧
          ∀ σ, (R.line i₁).Holds σ → (R.line i₂).Holds σ → (R.line j).Holds σ := by
        rcases R.valid j with h1 | h2 | h3
        · exact absurd (Or.inl h1) h
        · exact absurd (Or.inr h2) h
        · exact h3
      hex.choose_spec.choose
  leftChild_lt j hj := by
    classical
    simp only [ite_eq_right_iff, Bool.true_eq_false, imp_false] at hj
    simp only [hj, ↓reduceDIte]
    have hex : ∃ i₁ i₂ : Fin R.size, i₁.val < j.val ∧ i₂.val < j.val ∧
        ∀ σ, (R.line i₁).Holds σ → (R.line i₂).Holds σ → (R.line j).Holds σ := by
      rcases R.valid j with h1 | h2 | h3
      · exact absurd (Or.inl h1) hj
      · exact absurd (Or.inr h2) hj
      · exact h3
    exact hex.choose_spec.choose_spec.1
  rightChild_lt j hj := by
    classical
    simp only [ite_eq_right_iff, Bool.true_eq_false, imp_false] at hj
    simp only [hj, ↓reduceDIte]
    have hex : ∃ i₁ i₂ : Fin R.size, i₁.val < j.val ∧ i₂.val < j.val ∧
        ∀ σ, (R.line i₁).Holds σ → (R.line i₂).Holds σ → (R.line j).Holds σ := by
      rcases R.valid j with h1 | h2 | h3
      · exact absurd (Or.inl h1) hj
      · exact absurd (Or.inr h2) hj
      · exact h3
    exact hex.choose_spec.choose_spec.2.1

/-- `SemanticCPRefutation.toTriangleDAG` preserves size. -/
@[simp] theorem SemanticCPRefutation.size_toTriangleDAG {X Y : Type*} [Fintype X] [Fintype Y]
    {Γ : Set (Ineq (X ⊕ Y))} (R : SemanticCPRefutation Γ) :
    R.toTriangleDAG.size = R.size := by rfl

private lemma mem_region_semanticCP_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {Γ : Set (Ineq (X ⊕ Y))} (R : SemanticCPRefutation Γ) (j : Fin R.size)
    (x : X → Bool) (y : Y → Bool) :
    (x, y) ∈ R.toTriangleDAG.region j ↔ ¬ (R.line j).Holds (Sum.elim x y) := by
  have hlhs : ((R.line j).lhs (Sum.elim x y) : ℝ) =
      (∑ u : X, ((R.line j).coeff (.inl u) : ℝ) * (if x u then 1 else 0)) +
      (∑ v : Y, ((R.line j).coeff (.inr v) : ℝ) * (if y v then 1 else 0)) := by
    rw [Ineq.lhs_eq_sum, Fintype.sum_sum_type]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      cases hx : x u <;> simp [hx]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases hy : y v <;> simp [hy]
  simp only [TriangleDAG.region, Set.mem_ofPred_eq, SemanticCPRefutation.toTriangleDAG,
    Ineq.Holds, not_le]
  have hcast : ((R.line j).lhs (Sum.elim x y) : ℝ) < ((R.line j).bound : ℝ) ↔
      (R.line j).lhs (Sum.elim x y) < (R.line j).bound := Int.cast_lt
  rw [← hcast, hlhs]
  constructor <;> intro h <;> linarith

/-- `SemanticCPRefutation.toTriangleDAG` solves `searchIneqs Γ`. -/
theorem SemanticCPRefutation.solves_toTriangleDAG {X Y : Type*} [Fintype X] [Fintype Y]
    {Γ : Set (Ineq (X ⊕ Y))} (R : SemanticCPRefutation Γ) :
    R.toTriangleDAG.Solves (searchIneqs Γ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x, y⟩ _
    exact (mem_region_semanticCP_iff R ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ x y).mpr
      (by rw [R.last_contra]; exact Ineq.not_holds_contra _)
  · intro j hj ⟨x, y⟩ ⟨hreg, _⟩
    have hj' : ¬ (R.line j ∈ Γ ∨ (∀ σ, (R.line j).Holds σ)) := by
      simpa only [SemanticCPRefutation.toTriangleDAG, ite_eq_right_iff, Bool.true_eq_false,
        imp_false] using hj
    have hreg' : ¬ (R.line j).Holds (Sum.elim x y) := (mem_region_semanticCP_iff R j x y).mp hreg
    have hex : ∃ i₁ i₂ : Fin R.size, i₁.val < j.val ∧ i₂.val < j.val ∧
        ∀ σ, (R.line i₁).Holds σ → (R.line i₂).Holds σ → (R.line j).Holds σ := by
      rcases R.valid j with h1 | h2 | h3
      · exact absurd (Or.inl h1) hj'
      · exact absurd (Or.inr h2) hj'
      · exact h3
    have hsem := hex.choose_spec.choose_spec.2.2 (Sum.elim x y)
    have hlc : R.toTriangleDAG.leftChild j = hex.choose := by
      simp [SemanticCPRefutation.toTriangleDAG, hj']
    have hrc : R.toTriangleDAG.rightChild j = hex.choose_spec.choose := by
      simp [SemanticCPRefutation.toTriangleDAG, hj']
    rw [Set.mem_union, hlc, hrc, mem_region_semanticCP_iff, mem_region_semanticCP_iff]
    by_contra hboth
    push Not at hboth
    exact hreg' (hsem hboth.1 hboth.2)
  · intro j hj ⟨x, y⟩ ⟨hreg, _⟩
    have hreg' : ¬ (R.line j).Holds (Sum.elim x y) := (mem_region_semanticCP_iff R j x y).mp hreg
    have hj' : R.line j ∈ Γ ∨ (∀ σ, (R.line j).Holds σ) := by
      simpa only [SemanticCPRefutation.toTriangleDAG, ite_eq_left_iff, Bool.false_eq_true,
        imp_false, not_not] using hj
    rcases hj' with hmem | htaut
    · exact ⟨hmem, hreg'⟩
    · exact absurd (htaut (Sum.elim x y)) hreg'

/-- The bit pigeonhole principle CNF `bitPHP_{2^b}^n` over `Fin n × Fin b` Boolean variables:
for each pair of distinct pigeons `i < i'` and each hole `h : Fin b → Bool`, a clause forbidding
both pigeon `i` and pigeon `i'` from taking value `h`. -/
def bitPHPClause {n b : ℕ} (i i' : Fin n) (h : Fin b → Bool) : Clause (Fin n × Fin b) :=
  (List.finRange b).map (fun j ↦ ((i, j), !h j)) ++
  (List.finRange b).map (fun j ↦ ((i', j), !h j))

/-- The CNF encoding of `bitPHP_{2^b}^n`. -/
noncomputable def bitPHPCNF (n b : ℕ) : CNF (Fin n × Fin b) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun i' ↦ i.val < i'.val)).flatMap fun i' ↦
      (Fintype.elems (α := Fin b → Bool)).toList.map fun h ↦ bitPHPClause i i' h

/-- Evaluation of a single `bitPHPClause`: it is falsified iff both pigeons `i` and `i'` equal
`h`. -/
theorem eval_bitPHPClause_eq_false_iff {n b : ℕ} (σ : Fin n × Fin b → Bool)
    (i i' : Fin n) (h : Fin b → Bool) :
    (bitPHPClause i i' h).eval σ = false ↔
      (∀ j : Fin b, σ (i, j) = h j) ∧ (∀ j : Fin b, σ (i', j) = h j) := by
  simp only [bitPHPClause, Clause.eval, List.any_append, Bool.or_eq_false_iff,
    List.any_eq_false, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Literal.eval_mk]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · specialize h1 j; cases hσ : σ (i, j) <;> cases hh : h j <;> simp_all
    · specialize h2 j; cases hσ : σ (i', j) <;> cases hh : h j <;> simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [h1 j]; cases h j <;> decide
    · rw [h2 j]; cases h j <;> decide

/-- Membership of a clause in `bitPHPCNF n b`. -/
theorem mem_bitPHPCNF_iff {n b : ℕ} {c : Clause (Fin n × Fin b)} :
    c ∈ bitPHPCNF n b ↔ ∃ (i i' : Fin n) (h : Fin b → Bool),
      i.val < i'.val ∧ c = bitPHPClause i i' h := by
  simp only [bitPHPCNF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    decide_eq_true_eq, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨i, i', hii', h, _, rfl⟩
    exact ⟨i, i', h, hii', rfl⟩
  · rintro ⟨i, i', h, hii', rfl⟩
    exact ⟨i, i', hii', h, Finset.mem_univ h, rfl⟩

/-- The variable partition equivalence splitting `Fin n × Fin (b₁ + b₂)` into
`(Fin n × Fin b₁) ⊕ (Fin n × Fin b₂)`. -/
@[expose] def bitPHPVarEquiv (n b₁ b₂ : ℕ) :
    (Fin n × Fin (b₁ + b₂)) ≃ ((Fin n × Fin b₁) ⊕ (Fin n × Fin b₂)) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _)

/-- `bitPHPVarEquiv` sends a left-block bit `(i, finSumFinEquiv (.inl j))` to `.inl (i, j)`. -/
theorem bitPHPVarEquiv_inl {n b₁ b₂ : ℕ} (i : Fin n) (j : Fin b₁) :
    bitPHPVarEquiv n b₁ b₂ (i, finSumFinEquiv (.inl j)) = .inl (i, j) := by
  simp [bitPHPVarEquiv]

/-- `bitPHPVarEquiv` sends a right-block bit `(i, finSumFinEquiv (.inr j))` to `.inr (i, j)`. -/
theorem bitPHPVarEquiv_inr {n b₁ b₂ : ℕ} (i : Fin n) (j : Fin b₂) :
    bitPHPVarEquiv n b₁ b₂ (i, finSumFinEquiv (.inr j)) = .inr (i, j) := by
  simp [bitPHPVarEquiv]

/-- The CSP search problem `Search^{X, Y}(bitPHP_{2^(b₁ + b₂)}^n)` returning a colliding pair of
distinct pigeons `(i, i')`. -/
@[expose] def bitPHPSearch (n b₁ b₂ : ℕ) :
    CommRel (Fin n × Fin b₁ → Bool) (Fin n × Fin b₂ → Bool) (Fin n × Fin n) :=
  fun x y ans ↦ ans.1 ≠ ans.2 ∧
    (∀ j : Fin b₁, x (ans.1, j) = x (ans.2, j)) ∧
    (∀ j : Fin b₂, y (ans.1, j) = y (ans.2, j))

end Papers.lipics_ccc_2025_36
