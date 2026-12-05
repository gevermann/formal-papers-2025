module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Directed Graphs, Walks, and Parallel Cost Accounting

Formalizes the directed-graph, walk, scaling, star-augmentation, and structural parallel
work-depth cost primitives from Sections 2–3 of Haeupler–Jiang–Saranurak,
*Reducing Shortcut and Hopset Constructions to Shallow Graphs* (`arXiv:2508.20302`).

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph`: directed graphs with positive integral edge
  lengths `weight : V → V → Option ℕ+`, linked to Mathlib's `Digraph V`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.Walk`: directed walks with `hopLength`, `weight`,
  edge lists, and loop erasure (`Walk.exists_nodup_le`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.ParCost`: structural work-depth and oracle-call
  accounting for parallel reductions.
-/

public section

namespace Papers.arxiv_2508_20302

/-- A directed graph on vertex type `V` with positive integral edge lengths `ℓ : E → ℕ+`.
An absent edge has `weight u v = none`; an edge `(u, v)` of length `c : ℕ+` has
`weight u v = some c`. -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Optional positive integer length of the directed edge `(u, v)`. -/
  weight : V → V → Option ℕ+

namespace WeightedDigraph

variable {V : Type*}

/-- Underlying unweighted `Digraph V` of a `WeightedDigraph V`. -/
@[expose]
def toDigraph (G : WeightedDigraph V) : Digraph V where
  Adj u v := (G.weight u v).isSome

/-- Directed adjacency predicate `(u, v) ∈ E(G)`. -/
@[expose]
def Adj (G : WeightedDigraph V) (u v : V) : Prop :=
  (G.weight u v).isSome

/-- Computable decidability of directed adjacency on `WeightedDigraph V`. -/
instance instDecidableRelAdj (G : WeightedDigraph V) : DecidableRel G.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((G.weight u v).isSome = true))

/-- Computable decidability of adjacency on the underlying unweighted `Digraph V`. -/
instance instDecidableRelToDigraphAdj (G : WeightedDigraph V) : DecidableRel G.toDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((G.weight u v).isSome = true))

/-- Unit-length embedding of an unweighted `Digraph V` into `WeightedDigraph V`. -/
@[expose]
def ofDigraph (G : Digraph V) [DecidableRel G.Adj] : WeightedDigraph V where
  weight u v := if G.Adj u v then some 1 else none

/-- Empty weighted digraph with no edges. -/
@[expose]
def empty (V : Type*) : WeightedDigraph V where
  weight _ _ := none

instance instInhabited (V : Type*) : Inhabited (WeightedDigraph V) :=
  ⟨empty V⟩

/-- Positive integer length of a present directed edge `h : G.Adj u v`. -/
@[expose]
def edgeLen (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) : ℕ+ :=
  (G.weight u v).get h

/-- Reversed weighted digraph obtained by reversing every directed edge while preserving
its length. -/
@[expose]
def reverse (G : WeightedDigraph V) : WeightedDigraph V where
  weight u v := G.weight v u

/-- Union of two weighted digraphs on the same vertex set; if an edge `(u, v)` appears in
both graphs, the smaller positive length is kept (preserving all shortest and `h`-restricted
path lengths without introducing parallel edges). -/
@[expose]
def union (G H : WeightedDigraph V) : WeightedDigraph V where
  weight u v :=
    match G.weight u v, H.weight u v with
    | none, none => none
    | some a, none => some a
    | none, some b => some b
    | some a, some b => some (min a b)

/-- Induced subgraph `G[S]` on vertex subset `S : Finset V`, represented on the ambient
vertex type `V` by retaining exactly edges with both endpoints in `S`. -/
@[expose]
def restrict [DecidableEq V] (G : WeightedDigraph V) (S : Finset V) : WeightedDigraph V where
  weight u v := if u ∈ S ∧ v ∈ S then G.weight u v else none

/-- Subgraph `G - F` obtained by deleting all edges in `F : Finset (V × V)`. -/
@[expose]
def deleteEdges [DecidableEq V] (G : WeightedDigraph V) (F : Finset (V × V)) :
    WeightedDigraph V where
  weight u v := if (u, v) ∈ F then none else G.weight u v

/-- Positive integer ceiling `⌈c / σ⌉` for `c σ : ℕ+`. -/
@[expose]
def ceilDivPNat (c σ : ℕ+) : ℕ+ :=
  ⟨(c.1 + σ.1 - 1) / σ.1, by
    have hc : 1 ≤ c.1 := c.2
    have hσ : 1 ≤ σ.1 := σ.2
    exact Nat.div_pos (by omega) hσ⟩

/-- Edge-length scale-down `ℓ_σ(e) = ⌈ℓ(e) / σ⌉` for `σ : ℕ+`. -/
@[expose]
def scaleDown (G : WeightedDigraph V) (σ : ℕ+) : WeightedDigraph V where
  weight u v := (G.weight u v).map (fun c ↦ ceilDivPNat c σ)

/-- Edge-length scale-up `σ · ℓ(e)` for `σ : ℕ+`. -/
@[expose]
def scaleUp (G : WeightedDigraph V) (σ : ℕ+) : WeightedDigraph V where
  weight u v := (G.weight u v).map (fun c ↦ σ * c)

/-- Single bidirected star on a vertex set `C` centered at `center` with edge length `d`
connecting `center` to and from every other vertex in `C`. -/
@[expose]
def starGraph [DecidableEq V] (C : Finset V) (center : V) (d : ℕ+) : WeightedDigraph V where
  weight u v :=
    if center ∈ C ∧ u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ (u = center ∨ v = center) then some d else none

/-- Finite union of a list of weighted digraphs. -/
@[expose]
def unionList (Gs : List (WeightedDigraph V)) : WeightedDigraph V :=
  Gs.foldl union (empty V)

/-- Finite set of directed edges of `G`. -/
@[expose]
def edgeSet [Fintype V] (G : WeightedDigraph V) : Finset (V × V) :=
  Finset.univ.filter (fun e ↦ G.Adj e.1 e.2)

/-- Number of directed edges `|E(G)|`. -/
@[expose]
def edgeCount [Fintype V] (G : WeightedDigraph V) : ℕ :=
  G.edgeSet.card

/-- Edge count of an unweighted `Digraph V`. -/
@[expose]
def digraphEdgeCount [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  (ofDigraph G).edgeCount

/-- Maximum edge weight in `G` (or `0` if `G` has no edges). -/
@[expose]
def maxEdgeWeight [Fintype V] (G : WeightedDigraph V) : ℕ :=
  G.edgeSet.sup (fun e ↦ match G.weight e.1 e.2 with | none => 0 | some c => c.1)

/-- Outgoing cut `δ⁺(A)` of edges in `G` leaving `A`. -/
@[expose]
def outCut [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (A : Finset V) :
    Finset (V × V) :=
  G.edgeSet.filter (fun e ↦ e.1 ∈ A ∧ e.2 ∉ A)

/-- Incoming cut `δ⁻(A)` of edges in `G` entering `A`. -/
@[expose]
def inCut [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (A : Finset V) :
    Finset (V × V) :=
  G.edgeSet.filter (fun e ↦ e.1 ∉ A ∧ e.2 ∈ A)

/-- Non-isolated vertices of `G` (incident to at least one edge). -/
@[expose]
def nonIsolated [Fintype V] (G : WeightedDigraph V) : Finset V :=
  Finset.univ.filter (fun v ↦ ∃ w, G.Adj v w ∨ G.Adj w v)

/-! ### Basic graph API lemmas -/

/-- `edgeLen` is always at least `1`. -/
theorem one_le_edgeLen (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    1 ≤ (G.edgeLen h : ℕ) :=
  (G.edgeLen h).2

/-- Reversing twice recovers `G`. -/
@[simp]
theorem reverse_reverse (G : WeightedDigraph V) : G.reverse.reverse = G := by
  ext u v; rfl

/-- Adjacency in `G.reverse` is swapped adjacency in `G`. -/
@[simp]
theorem adj_reverse (G : WeightedDigraph V) (u v : V) : G.reverse.Adj u v ↔ G.Adj v u :=
  Iff.rfl

/-- Edge length in `G.reverse` equals the corresponding edge length in `G`. -/
@[simp]
theorem edgeLen_reverse (G : WeightedDigraph V) {u v : V} (h : G.reverse.Adj u v) :
    G.reverse.edgeLen h = G.edgeLen h :=
  rfl

/-- Adjacency in `ofDigraph G` matches `G.Adj`. -/
@[simp]
theorem adj_ofDigraph (G : Digraph V) [DecidableRel G.Adj] (u v : V) :
    (ofDigraph G).Adj u v ↔ G.Adj u v := by
  simp only [Adj, ofDigraph]
  split_ifs with h <;> simp [h]

/-- Every edge of `ofDigraph G` has length `1`. -/
@[simp]
theorem edgeLen_ofDigraph (G : Digraph V) [DecidableRel G.Adj] {u v : V}
    (h : (ofDigraph G).Adj u v) : (ofDigraph G).edgeLen h = 1 := by
  have hadj : G.Adj u v := (adj_ofDigraph G u v).mp h
  simp [edgeLen, ofDigraph, hadj]

/-- `toDigraph (ofDigraph G) = G`. -/
@[simp]
theorem toDigraph_ofDigraph (G : Digraph V) [DecidableRel G.Adj] :
    (ofDigraph G).toDigraph = G := by
  ext u v
  exact adj_ofDigraph G u v

/-- No edges exist in `empty V`. -/
@[simp]
theorem adj_empty (u v : V) : ¬(empty V).Adj u v := by
  simp [Adj, empty]

/-- `empty V` is a left identity for `union`. -/
@[simp]
theorem empty_union (G : WeightedDigraph V) : (empty V).union G = G := by
  ext u v
  cases h : G.weight u v <;> simp [union, empty, h]

/-- `empty V` is a right identity for `union`. -/
@[simp]
theorem union_empty (G : WeightedDigraph V) : G.union (empty V) = G := by
  ext u v
  cases h : G.weight u v <;> simp [union, empty, h]

/-- `union` is commutative. -/
theorem union_comm (G H : WeightedDigraph V) : G.union H = H.union G := by
  ext u v
  cases h₁ : G.weight u v <;> cases h₂ : H.weight u v <;> simp [union, h₁, h₂, min_comm]

/-- `union` is associative. -/
theorem union_assoc (G H K : WeightedDigraph V) :
    (G.union H).union K = G.union (H.union K) := by
  ext u v
  cases h₁ : G.weight u v <;> cases h₂ : H.weight u v <;> cases h₃ : K.weight u v <;>
    simp [union, h₁, h₂, h₃, min_assoc]

/-- `union` is idempotent. -/
@[simp]
theorem union_self (G : WeightedDigraph V) : G.union G = G := by
  ext u v
  cases h : G.weight u v <;> simp [union, h]

/-- Adjacency in `G.union H` is the disjunction of adjacencies. -/
theorem adj_union_iff (G H : WeightedDigraph V) (u v : V) :
    (G.union H).Adj u v ↔ G.Adj u v ∨ H.Adj u v := by
  cases h₁ : G.weight u v <;> cases h₂ : H.weight u v <;> simp [Adj, union, h₁, h₂]

/-- Left adjacency implies adjacency in `G.union H`. -/
theorem adj_union_left {G H : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    (G.union H).Adj u v :=
  (adj_union_iff G H u v).mpr (Or.inl h)

/-- Right adjacency implies adjacency in `G.union H`. -/
theorem adj_union_right {G H : WeightedDigraph V} {u v : V} (h : H.Adj u v) :
    (G.union H).Adj u v :=
  (adj_union_iff G H u v).mpr (Or.inr h)

/-- Edge length in `G.union H` is at most the edge length in `G`. -/
theorem edgeLen_union_le_left {G H : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    (G.union H).edgeLen (adj_union_left h) ≤ G.edgeLen h := by
  cases h₁ : G.weight u v with
  | none => simp [Adj, h₁] at h
  | some a =>
    cases h₂ : H.weight u v with
    | none => simp [edgeLen, union, h₁, h₂]
    | some b => simp [edgeLen, union, h₁, h₂]

/-- Edge length in `G.union H` is at most the edge length in `H`. -/
theorem edgeLen_union_le_right {G H : WeightedDigraph V} {u v : V} (h : H.Adj u v) :
    (G.union H).edgeLen (adj_union_right h) ≤ H.edgeLen h := by
  cases h₁ : G.weight u v with
  | none =>
    cases h₂ : H.weight u v with
    | none => simp [Adj, h₂] at h
    | some b => simp [edgeLen, union, h₁, h₂]
  | some a =>
    cases h₂ : H.weight u v with
    | none => simp [Adj, h₂] at h
    | some b => simp [edgeLen, union, h₁, h₂]

/-- Every edge of `G.union H` achieves its length in either `G` or `H`. -/
theorem edgeLen_union_eq_left_or_right {G H : WeightedDigraph V} {u v : V}
    (h : (G.union H).Adj u v) :
    (∃ hG : G.Adj u v, (G.union H).edgeLen h = G.edgeLen hG) ∨
      (∃ hH : H.Adj u v, (G.union H).edgeLen h = H.edgeLen hH) := by
  cases h₁ : G.weight u v with
  | none =>
    cases h₂ : H.weight u v with
    | none => simp [Adj, union, h₁, h₂] at h
    | some b =>
      right
      refine ⟨by simp [Adj, h₂], ?_⟩
      simp [edgeLen, union, h₁, h₂]
  | some a =>
    cases h₂ : H.weight u v with
    | none =>
      left
      refine ⟨by simp [Adj, h₁], ?_⟩
      simp [edgeLen, union, h₁, h₂]
    | some b =>
      rcases le_total a b with hab | hba
      · left
        refine ⟨by simp [Adj, h₁], ?_⟩
        simp [edgeLen, union, h₁, h₂, min_eq_left hab]
      · right
        refine ⟨by simp [Adj, h₂], ?_⟩
        simp [edgeLen, union, h₁, h₂, min_eq_right hba]

/-- `toDigraph` turns `union` into lattice join `⊔`. -/
theorem toDigraph_union (G H : WeightedDigraph V) :
    (G.union H).toDigraph = G.toDigraph ⊔ H.toDigraph := by
  ext u v
  exact adj_union_iff G H u v

/-- Adjacency in `G.restrict S`. -/
theorem adj_restrict_iff [DecidableEq V] (G : WeightedDigraph V) (S : Finset V) (u v : V) :
    (G.restrict S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  simp only [Adj, restrict]
  split_ifs with h
  · simp [h]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro hu hv
    exact False.elim (h ⟨hu, hv⟩)

/-- Edge length in `G.restrict S` equals the edge length in `G`. -/
theorem edgeLen_restrict [DecidableEq V] (G : WeightedDigraph V) (S : Finset V) {u v : V}
    (h : (G.restrict S).Adj u v) :
    (G.restrict S).edgeLen h = G.edgeLen ((adj_restrict_iff G S u v).mp h).2.2 := by
  have hS := (adj_restrict_iff G S u v).mp h
  simp [edgeLen, restrict, hS.1, hS.2.1]

/-- Adjacency in `G.deleteEdges F`. -/
theorem adj_deleteEdges_iff [DecidableEq V] (G : WeightedDigraph V) (F : Finset (V × V))
    (u v : V) : (G.deleteEdges F).Adj u v ↔ (u, v) ∉ F ∧ G.Adj u v := by
  simp only [Adj, deleteEdges]
  split_ifs with h <;> simp [h]

/-- Edge length in `G.deleteEdges F` equals the edge length in `G`. -/
theorem edgeLen_deleteEdges [DecidableEq V] (G : WeightedDigraph V) (F : Finset (V × V))
    {u v : V} (h : (G.deleteEdges F).Adj u v) :
    (G.deleteEdges F).edgeLen h = G.edgeLen ((adj_deleteEdges_iff G F u v).mp h).2 := by
  have hF := ((adj_deleteEdges_iff G F u v).mp h).1
  simp [edgeLen, deleteEdges, hF]

/-- Adjacency in `G.scaleDown σ` equals adjacency in `G`. -/
@[simp]
theorem adj_scaleDown (G : WeightedDigraph V) (σ : ℕ+) (u v : V) :
    (G.scaleDown σ).Adj u v ↔ G.Adj u v := by
  cases h : G.weight u v <;> simp [Adj, scaleDown, h]

/-- Edge length in `G.scaleDown σ`. -/
theorem edgeLen_scaleDown (G : WeightedDigraph V) (σ : ℕ+) {u v : V}
    (h : (G.scaleDown σ).Adj u v) :
    (G.scaleDown σ).edgeLen h = ceilDivPNat (G.edgeLen ((adj_scaleDown G σ u v).mp h)) σ := by
  cases hw : G.weight u v with
  | none => simp [Adj, scaleDown, hw] at h
  | some c => simp [edgeLen, scaleDown, hw]

/-- Adjacency in `G.scaleUp σ` equals adjacency in `G`. -/
@[simp]
theorem adj_scaleUp (G : WeightedDigraph V) (σ : ℕ+) (u v : V) :
    (G.scaleUp σ).Adj u v ↔ G.Adj u v := by
  cases h : G.weight u v <;> simp [Adj, scaleUp, h]

/-- Edge length in `G.scaleUp σ`. -/
theorem edgeLen_scaleUp (G : WeightedDigraph V) (σ : ℕ+) {u v : V}
    (h : (G.scaleUp σ).Adj u v) :
    (G.scaleUp σ).edgeLen h = σ * G.edgeLen ((adj_scaleUp G σ u v).mp h) := by
  cases hw : G.weight u v with
  | none => simp [Adj, scaleUp, hw] at h
  | some c => simp [edgeLen, scaleUp, hw]

/-- `c ≤ σ * ⌈c / σ⌉` in `ℕ`. -/
theorem le_mul_ceilDivPNat (c σ : ℕ+) : (c : ℕ) ≤ (σ : ℕ) * (ceilDivPNat c σ : ℕ) := by
  change c.1 ≤ σ.1 * ((c.1 + σ.1 - 1) / σ.1)
  have hσ : 0 < σ.1 := σ.2
  have hdiv := Nat.div_add_mod (c.1 + σ.1 - 1) σ.1
  have hmod : (c.1 + σ.1 - 1) % σ.1 < σ.1 := Nat.mod_lt _ hσ
  omega

/-- `(ceilDivPNat c σ : ℝ) < (c : ℝ) / (σ : ℝ) + 1`. -/
theorem ceilDivPNat_lt_div_add_one (c σ : ℕ+) :
    ((ceilDivPNat c σ : ℕ) : ℝ) < (c.1 : ℝ) / (σ.1 : ℝ) + 1 := by
  have hσ : (0 : ℝ) < (σ.1 : ℝ) := Nat.cast_pos.mpr σ.2
  have hnat : σ.1 * ((c.1 + σ.1 - 1) / σ.1) ≤ c.1 + σ.1 - 1 := Nat.mul_div_le _ _
  have hlt : σ.1 * ((c.1 + σ.1 - 1) / σ.1) < c.1 + σ.1 := by
    have : 1 ≤ σ.1 := σ.2
    omega
  have hreal : ((σ.1 * ((c.1 + σ.1 - 1) / σ.1) : ℕ) : ℝ) < ((c.1 + σ.1 : ℕ) : ℝ) := by
    exact_mod_cast hlt
  push_cast at hreal
  have hmul : ((ceilDivPNat c σ : ℕ) : ℝ) * (σ.1 : ℝ) <
      ((c.1 : ℝ) / (σ.1 : ℝ) + 1) * (σ.1 : ℝ) := by
    have hdiv : ((c.1 : ℝ) / (σ.1 : ℝ) + 1) * (σ.1 : ℝ) = (c.1 : ℝ) + (σ.1 : ℝ) := by
      field_simp
    rw [hdiv]
    change (((c.1 + σ.1 - 1) / σ.1 : ℕ) : ℝ) * (σ.1 : ℝ) < (c.1 : ℝ) + (σ.1 : ℝ)
    linarith
  exact lt_of_mul_lt_mul_right hmul hσ.le

/-- `(c : ℝ) / (σ : ℝ) ≤ (ceilDivPNat c σ : ℕ)`. -/
theorem div_le_ceilDivPNat (c σ : ℕ+) :
    (c.1 : ℝ) / (σ.1 : ℝ) ≤ ((ceilDivPNat c σ : ℕ) : ℝ) := by
  have hσ : (0 : ℝ) < (σ.1 : ℝ) := Nat.cast_pos.mpr σ.2
  rw [div_le_iff₀ hσ]
  have hnat : (c : ℕ) ≤ (ceilDivPNat c σ : ℕ) * (σ : ℕ) := by
    rw [mul_comm]
    exact le_mul_ceilDivPNat c σ
  exact_mod_cast hnat

/-- Membership in `G.edgeSet`. -/
@[simp]
theorem mem_edgeSet [Fintype V] (G : WeightedDigraph V) (e : V × V) :
    e ∈ G.edgeSet ↔ G.Adj e.1 e.2 := by
  simp [edgeSet]

/-- `edgeSet` of `empty` is empty. -/
@[simp]
theorem edgeSet_empty [Fintype V] : (empty V).edgeSet = ∅ := by
  ext e; simp

/-- `edgeCount` of `empty` is `0`. -/
@[simp]
theorem edgeCount_empty [Fintype V] : (empty V).edgeCount = 0 := by
  simp [edgeCount]

/-- `edgeSet (G.union H) = G.edgeSet ∪ H.edgeSet`. -/
theorem edgeSet_union [Fintype V] [DecidableEq V] (G H : WeightedDigraph V) :
    (G.union H).edgeSet = G.edgeSet ∪ H.edgeSet := by
  ext e
  simp [adj_union_iff]

/-- Subadditivity of `edgeCount` under `union`. -/
theorem edgeCount_union_le [Fintype V] (G H : WeightedDigraph V) :
    (G.union H).edgeCount ≤ G.edgeCount + H.edgeCount := by
  classical
  simp only [edgeCount, edgeSet_union]
  exact Finset.card_union_le _ _

/-- `edgeCount` is monotone under `union` on the left. -/
theorem edgeCount_le_union_left [Fintype V] (G H : WeightedDigraph V) :
    G.edgeCount ≤ (G.union H).edgeCount := by
  classical
  simp only [edgeCount, edgeSet_union]
  exact Finset.card_le_card Finset.subset_union_left

/-- `edgeCount` is monotone under `union` on the right. -/
theorem edgeCount_le_union_right [Fintype V] (G H : WeightedDigraph V) :
    H.edgeCount ≤ (G.union H).edgeCount := by
  classical
  simp only [edgeCount, edgeSet_union]
  exact Finset.card_le_card Finset.subset_union_right

/-- `edgeSet` of `restrict` is a subset of `G.edgeSet`. -/
theorem edgeSet_restrict_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (S : Finset V) : (G.restrict S).edgeSet ⊆ G.edgeSet := by
  intro e he
  exact (mem_edgeSet _ _).mpr ((adj_restrict_iff G S e.1 e.2).mp ((mem_edgeSet _ _).mp he)).2.2

/-- `edgeCount (G.restrict S) ≤ G.edgeCount`. -/
theorem edgeCount_restrict_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (S : Finset V) : (G.restrict S).edgeCount ≤ G.edgeCount :=
  Finset.card_le_card (edgeSet_restrict_subset G S)

/-- `edgeSet` of `deleteEdges` is a subset of `G.edgeSet`. -/
theorem edgeSet_deleteEdges_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (F : Finset (V × V)) : (G.deleteEdges F).edgeSet ⊆ G.edgeSet := by
  intro e he
  exact (mem_edgeSet _ _).mpr ((adj_deleteEdges_iff G F e.1 e.2).mp ((mem_edgeSet _ _).mp he)).2

/-- `edgeCount (G.deleteEdges F) ≤ G.edgeCount`. -/
theorem edgeCount_deleteEdges_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (F : Finset (V × V)) : (G.deleteEdges F).edgeCount ≤ G.edgeCount :=
  Finset.card_le_card (edgeSet_deleteEdges_subset G F)

/-- Scaling down preserves `edgeCount`. -/
@[simp]
theorem edgeCount_scaleDown [Fintype V] (G : WeightedDigraph V) (σ : ℕ+) :
    (G.scaleDown σ).edgeCount = G.edgeCount := by
  simp only [edgeCount, edgeSet, adj_scaleDown]

/-- Scaling up preserves `edgeCount`. -/
@[simp]
theorem edgeCount_scaleUp [Fintype V] (G : WeightedDigraph V) (σ : ℕ+) :
    (G.scaleUp σ).edgeCount = G.edgeCount := by
  simp only [edgeCount, edgeSet, adj_scaleUp]

/-- `edgeCount` of `unionList` is at most the sum of `edgeCount`s. -/
theorem edgeCount_unionList_le [Fintype V] (Gs : List (WeightedDigraph V)) :
    (unionList Gs).edgeCount ≤ (Gs.map edgeCount).sum := by
  suffices ∀ (acc : WeightedDigraph V) (Ls : List (WeightedDigraph V)),
      (Ls.foldl union acc).edgeCount ≤ acc.edgeCount + (Ls.map edgeCount).sum by
    simpa [unionList] using this (empty V) Gs
  intro acc Ls
  induction Ls generalizing acc with
  | nil => simp
  | cons G Ls ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (acc.union G)
    have h2 := edgeCount_union_le acc G
    omega

/-- Number of edges in a star on `C` is at most `2 * (C.card - 1)`. -/
theorem edgeCount_starGraph_le [Fintype V] [DecidableEq V] (C : Finset V) (center : V)
    (d : ℕ+) : (starGraph C center d).edgeCount ≤ 2 * (C.card - 1) := by
  by_cases hc : center ∈ C
  · have hsub : (starGraph C center d).edgeSet ⊆
        ((C.erase center).image (fun v ↦ (center, v))) ∪
          ((C.erase center).image (fun v ↦ (v, center))) := by
      intro e he
      simp only [mem_edgeSet, Adj, starGraph] at he
      split_ifs at he with h
      · rcases h with ⟨_, hu, hv, hne, rfl | rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨e.2, Finset.mem_erase.mpr ⟨hne.symm, hv⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.1, Finset.mem_erase.mpr ⟨hne, hu⟩, rfl⟩)
      · simp at he
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le
      ((C.erase center).image (fun v ↦ (center, v)))
      ((C.erase center).image (fun v ↦ (v, center)))
    have h1 : ((C.erase center).image (fun v ↦ (center, v))).card ≤ (C.erase center).card :=
      Finset.card_image_le
    have h2 : ((C.erase center).image (fun v ↦ (v, center))).card ≤ (C.erase center).card :=
      Finset.card_image_le
    have herase : (C.erase center).card = C.card - 1 := Finset.card_erase_of_mem hc
    exact le_trans hcard (le_trans hunion (by omega))
  · have hemp : (starGraph C center d).edgeSet = ∅ := by
      ext e
      simp [starGraph, Adj, hc]
    simp [edgeCount, hemp]

/-- Every edge weight in `G` is at most `G.maxEdgeWeight`. -/
theorem edgeLen_le_maxEdgeWeight [Fintype V] (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    (G.edgeLen h : ℕ) ≤ G.maxEdgeWeight := by
  have hmem : (u, v) ∈ G.edgeSet := (mem_edgeSet G (u, v)).mpr h
  have hle := Finset.le_sup (f := fun e : V × V ↦
    match G.weight e.1 e.2 with | none => 0 | some c => c.1) hmem
  cases hw : G.weight u v with
  | none => simp [Adj, hw] at h
  | some c =>
    have hlhs : (G.edgeLen h : ℕ) = c.1 := by
      simp [edgeLen, hw]
      rfl
    rw [hlhs]
    simpa [maxEdgeWeight, hw] using hle

/-! ### Directed walks -/

/-- A directed walk from `u` to `v` in `G`. -/
inductive Walk (G : WeightedDigraph V) : V → V → Type _
  | nil {u : V} : Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

/-- Number of edges (hoplength) of a directed walk. -/
@[expose]
def hopLength {G : WeightedDigraph V} : ∀ {u v : V}, Walk G u v → ℕ
  | _, _, nil => 0
  | _, _, cons _ p => p.hopLength + 1

/-- Total edge length (weight) of a directed walk. -/
@[expose]
def weight {G : WeightedDigraph V} : ∀ {u v : V}, Walk G u v → ℕ
  | _, _, nil => 0
  | _, _, cons h p => (G.edgeLen h : ℕ) + p.weight

/-- List of directed edges traversed by a walk. -/
@[expose]
def edges {G : WeightedDigraph V} : ∀ {u v : V}, Walk G u v → List (V × V)
  | _, _, nil => []
  | u, _, cons (v := v) _ p => (u, v) :: p.edges

/-- List of vertices visited by a walk (including both endpoints). -/
@[expose]
def vertices {G : WeightedDigraph V} : ∀ {u v : V}, Walk G u v → List V
  | u, _, nil => [u]
  | u, _, cons _ p => u :: p.vertices

/-- Concatenation of two walks. -/
@[expose]
def append {G : WeightedDigraph V} : ∀ {u v w : V}, Walk G u v → Walk G v w → Walk G u w
  | _, _, _, nil, q => q
  | _, _, _, cons h p, q => cons h (p.append q)

/-- Single-edge walk. -/
@[expose]
def single {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) : Walk G u v :=
  cons h nil

/-- Reversal of a walk into `G.reverse`. -/
@[expose]
def reverse {G : WeightedDigraph V} : ∀ {u v : V}, Walk G u v → Walk G.reverse v u
  | _, _, nil => nil
  | _, _, cons h p => p.reverse.append (single (G := G.reverse) ((adj_reverse G _ _).mpr h))

/-- Transport a walk along an adjacency-preserving map between weighted digraphs on `V`. -/
@[expose]
def map {G H : WeightedDigraph V} (hsub : ∀ {x y}, G.Adj x y → H.Adj x y) :
    ∀ {u v : V}, Walk G u v → Walk H u v
  | _, _, nil => nil
  | _, _, cons h p => cons (hsub h) (p.map hsub)

@[simp]
theorem hopLength_nil {G : WeightedDigraph V} {u : V} : (nil : Walk G u u).hopLength = 0 := rfl

@[simp]
theorem hopLength_cons {G : WeightedDigraph V} {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (cons h p).hopLength = p.hopLength + 1 := rfl

@[simp]
theorem weight_nil {G : WeightedDigraph V} {u : V} : (nil : Walk G u u).weight = 0 := rfl

@[simp]
theorem weight_cons {G : WeightedDigraph V} {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (cons h p).weight = (G.edgeLen h : ℕ) + p.weight := rfl

@[simp]
theorem hopLength_single {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    (single h).hopLength = 1 := rfl

@[simp]
theorem weight_single {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    (single h).weight = (G.edgeLen h : ℕ) := by
  simp [single]

@[simp]
theorem hopLength_append {G : WeightedDigraph V} {u v w : V}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).hopLength = p.hopLength + q.hopLength := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih]; omega

@[simp]
theorem weight_append {G : WeightedDigraph V} {u v w : V}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih, add_assoc]

@[simp]
theorem edges_nil {G : WeightedDigraph V} {u : V} : (nil : Walk G u u).edges = [] := rfl

@[simp]
theorem edges_cons {G : WeightedDigraph V} {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (cons h p).edges = (u, v) :: p.edges := rfl

@[simp]
theorem edges_append {G : WeightedDigraph V} {u v w : V}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih]

@[simp]
theorem length_edges {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    p.edges.length = p.hopLength := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp]
theorem length_vertices {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    p.vertices.length = p.hopLength + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [vertices, ih]

/-- Start vertex lies in `p.vertices`. -/
theorem start_mem_vertices {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    u ∈ p.vertices := by
  cases p <;> simp [vertices]

/-- End vertex lies in `p.vertices`. -/
theorem end_mem_vertices {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    v ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every edge in `p.edges` is an edge of `G`. -/
theorem adj_of_mem_edges {G : WeightedDigraph V} {u v : V} {p : Walk G u v} {e : V × V}
    (he : e ∈ p.edges) : G.Adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons h _ ih =>
    simp only [edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact h
    · exact ih hmem

/-- Because every edge length is a positive integer, `p.hopLength ≤ p.weight`. -/
theorem hopLength_le_weight {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    p.hopLength ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih =>
    have h1 := one_le_edgeLen G h
    simp only [hopLength_cons, weight_cons]
    omega

/-- In a unit-weighted graph `ofDigraph G`, `p.weight = p.hopLength`. -/
@[simp]
theorem weight_ofDigraph {G : Digraph V} [DecidableRel G.Adj] {u v : V}
    (p : Walk (ofDigraph G) u v) : p.weight = p.hopLength := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    simp only [weight_cons, hopLength_cons, edgeLen_ofDigraph, PNat.val_ofNat, ih]
    omega

@[simp]
theorem hopLength_reverse {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    p.reverse.hopLength = p.hopLength := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [reverse, ih]

@[simp]
theorem weight_reverse {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    p.reverse.weight = p.weight := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [reverse, weight_append, weight_single, edgeLen_reverse, weight_cons, ih]
    omega

@[simp]
theorem hopLength_map {G H : WeightedDigraph V} (hsub : ∀ {x y}, G.Adj x y → H.Adj x y)
    {u v : V} (p : Walk G u v) : (p.map hsub).hopLength = p.hopLength := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

/-- Weight monotonicity under `Walk.map` when edge lengths do not increase. -/
theorem weight_map_le {G H : WeightedDigraph V} (hsub : ∀ {x y}, G.Adj x y → H.Adj x y)
    (hle : ∀ {x y} (h : G.Adj x y), (H.edgeLen (hsub h) : ℕ) ≤ (G.edgeLen h : ℕ))
    {u v : V} (p : Walk G u v) : (p.map hsub).weight ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih =>
    simp only [map, weight_cons]
    exact add_le_add (hle h) ih

/-- Weight preservation under `Walk.map` when edge lengths are identical. -/
theorem weight_map_eq {G H : WeightedDigraph V} (hsub : ∀ {x y}, G.Adj x y → H.Adj x y)
    (heq : ∀ {x y} (h : G.Adj x y), (H.edgeLen (hsub h) : ℕ) = (G.edgeLen h : ℕ))
    {u v : V} (p : Walk G u v) : (p.map hsub).weight = p.weight := by
  induction p with
  | nil => rfl
  | cons h _ ih => simp [map, heq h, ih]

/-- Scaling up a walk multiplies its weight by `σ`. -/
theorem weight_map_scaleUp {G : WeightedDigraph V} (σ : ℕ+) {u v : V} (p : Walk G u v) :
    (p.map (fun h ↦ (adj_scaleUp G σ _ _).mpr h)).weight = (σ : ℕ) * p.weight := by
  induction p with
  | nil => simp [map]
  | cons h p ih =>
    simp only [map, weight_cons, edgeLen_scaleUp, PNat.mul_coe, ih]
    ring

/-- Mapping a walk from `G.scaleDown σ` back to `G` multiplies weight by at most `σ`. -/
theorem weight_map_of_scaleDown_le {G : WeightedDigraph V} (σ : ℕ+) {u v : V}
    (p : Walk (G.scaleDown σ) u v) :
    (p.map (fun h ↦ (adj_scaleDown G σ _ _).mp h)).weight ≤ (σ : ℕ) * p.weight := by
  induction p with
  | nil => simp [map]
  | cons h p ih =>
    have h1 : (G.edgeLen ((adj_scaleDown G σ _ _).mp h) : ℕ) ≤
        (σ : ℕ) * ((G.scaleDown σ).edgeLen h : ℕ) := by
      rw [edgeLen_scaleDown]
      exact le_mul_ceilDivPNat _ σ
    simp only [map, weight_cons, mul_add]
    omega

/-- Clean suffix extraction preserving `Nodup`, weight, and hoplength on a `Nodup` walk. -/
private theorem dropUntil_nodup {G : WeightedDigraph V} {u v x : V} (q : Walk G u v)
    (hnodup : q.vertices.Nodup) (hx : x ∈ q.vertices) :
    ∃ r : Walk G x v, r.vertices.Nodup ∧ r.hopLength ≤ q.hopLength ∧ r.weight ≤ q.weight := by
  induction q with
  | nil =>
    simp only [vertices, List.mem_singleton] at hx
    subst hx
    exact ⟨nil, hnodup, le_rfl, le_rfl⟩
  | @cons a b c h p ih =>
    simp only [vertices, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨cons h p, hnodup, le_rfl, le_rfl⟩
    · obtain ⟨r, hrn, hrl, hrw⟩ := ih (List.nodup_cons.mp hnodup).2 hmem
      exact ⟨r, hrn, by simp; omega, by simp; omega⟩

/-- Loop erasure for walks: every walk `p : Walk G u v` admits a vertex-simple walk
`q : Walk G u v` with `q.hopLength ≤ p.hopLength` and `q.weight ≤ p.weight`. -/
theorem exists_nodup_le {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    ∃ q : Walk G u v, q.vertices.Nodup ∧ q.hopLength ≤ p.hopLength ∧ q.weight ≤ p.weight := by
  classical
  induction p with
  | nil => exact ⟨nil, by simp [vertices], le_rfl, le_rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨q, hnodup, hlen, hw⟩ := ih
    by_cases ha : a ∈ q.vertices
    · obtain ⟨r, hrn, hrl, hrw⟩ := dropUntil_nodup q hnodup ha
      exact ⟨r, hrn, by simp; omega, by simp; omega⟩
    · exact ⟨cons h q, List.nodup_cons.mpr ⟨ha, hnodup⟩, by simp; omega, by simp; omega⟩

/-- Any vertex-simple walk in a finite graph has hoplength at most `Fintype.card V - 1`. -/
theorem hopLength_le_card_sub_one [Fintype V] {G : WeightedDigraph V} {u v : V}
    (q : Walk G u v) (hnodup : q.vertices.Nodup) :
    q.hopLength ≤ Fintype.card V - 1 := by
  have hle : q.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  rw [q.length_vertices] at hle
  omega

/-- Every walk has weight at most `p.hopLength * G.maxEdgeWeight`. -/
theorem weight_le_hopLength_mul_maxEdgeWeight [Fintype V] {G : WeightedDigraph V} {u v : V}
    (p : Walk G u v) : p.weight ≤ p.hopLength * G.maxEdgeWeight := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have he := edgeLen_le_maxEdgeWeight G h
    simp only [weight_cons, hopLength_cons, add_mul, one_mul]
    omega

end Walk

/-! ### Parallel work-depth oracle cost accounting -/

/-- Structural work-depth and oracle-call cost summary for a parallel oracle algorithm.
Sequential composition adds work, depth, and sequential oracle calls; parallel composition
adds work and takes the maximum of depths across parallel branches. -/
@[ext]
structure ParCost where
  /-- Additional parallel work outside oracle calls. -/
  addWork : ℕ
  /-- Additional parallel depth outside oracle calls. -/
  addDepth : ℕ
  /-- Number of sequential calls to the shallow-graph oracle `A₀`. -/
  seqOracleCalls : ℕ
  /-- Maximum number of edges in any graph queried to `A₀`. -/
  maxOracleEdges : ℕ
  deriving DecidableEq, Repr

namespace ParCost

/-- Zero cost. -/
@[expose]
def zero : ParCost := ⟨0, 0, 0, 0⟩

instance : Inhabited ParCost := ⟨zero⟩

/-- Cost of a single local parallel primitive with `w` work and `d` depth (0 oracle calls). -/
@[expose]
def localOp (w d : ℕ) : ParCost := ⟨w, d, 0, 0⟩

/-- Cost of a single oracle call on a graph with `m₀` edges. -/
@[expose]
def oracleCall (m₀ : ℕ) : ParCost := ⟨0, 0, 1, m₀⟩

/-- Sequential composition of two parallel stages: work, depth, and sequential oracle calls add;
maximum oracle graph size takes `max`. -/
@[expose]
def seq (c₁ c₂ : ParCost) : ParCost :=
  ⟨c₁.addWork + c₂.addWork, c₁.addDepth + c₂.addDepth,
    c₁.seqOracleCalls + c₂.seqOracleCalls, max c₁.maxOracleEdges c₂.maxOracleEdges⟩

/-- Parallel fork-join composition of two independent branches: work adds, depth takes `max`,
and sequential oracle calls are conservatively summed. -/
@[expose]
def par (c₁ c₂ : ParCost) : ParCost :=
  ⟨c₁.addWork + c₂.addWork, max c₁.addDepth c₂.addDepth,
    c₁.seqOracleCalls + c₂.seqOracleCalls, max c₁.maxOracleEdges c₂.maxOracleEdges⟩

/-- Sequential composition of a list of stages. -/
@[expose]
def seqList (cs : List ParCost) : ParCost :=
  cs.foldl seq zero

/-- Parallel composition of a list of branches (adds work, takes max depth). -/
@[expose]
def parList (cs : List ParCost) : ParCost :=
  cs.foldl par zero

@[simp]
theorem seq_zero_left (c : ParCost) : seq zero c = c := by
  cases c; simp [seq, zero]

@[simp]
theorem seq_zero_right (c : ParCost) : seq c zero = c := by
  cases c; simp [seq, zero]

@[simp]
theorem par_zero_left (c : ParCost) : par zero c = c := by
  cases c; simp [par, zero]

@[simp]
theorem par_zero_right (c : ParCost) : par c zero = c := by
  cases c; simp [par, zero]

/-- Exact `seqList` work. -/
theorem seqList_addWork (cs : List ParCost) :
    (seqList cs).addWork = (cs.map addWork).sum := by
  suffices ∀ acc (ls : List ParCost),
      (ls.foldl seq acc).addWork = acc.addWork + (ls.map addWork).sum by
    simpa [seqList, zero] using this zero cs
  intro acc ls
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih => simp [seq, ih, add_assoc]

/-- Exact `seqList` depth. -/
theorem seqList_addDepth (cs : List ParCost) :
    (seqList cs).addDepth = (cs.map addDepth).sum := by
  suffices ∀ acc (ls : List ParCost),
      (ls.foldl seq acc).addDepth = acc.addDepth + (ls.map addDepth).sum by
    simpa [seqList, zero] using this zero cs
  intro acc ls
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih => simp [seq, ih, add_assoc]

/-- Exact `seqList` oracle call count. -/
theorem seqList_seqOracleCalls (cs : List ParCost) :
    (seqList cs).seqOracleCalls = (cs.map seqOracleCalls).sum := by
  suffices ∀ acc (ls : List ParCost),
      (ls.foldl seq acc).seqOracleCalls = acc.seqOracleCalls + (ls.map seqOracleCalls).sum by
    simpa [seqList, zero] using this zero cs
  intro acc ls
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih => simp [seq, ih, add_assoc]

/-- Upper bound on `seqList` `maxOracleEdges`. -/
theorem seqList_maxOracleEdges_le (cs : List ParCost) {M : ℕ}
    (h : ∀ c ∈ cs, c.maxOracleEdges ≤ M) : (seqList cs).maxOracleEdges ≤ M := by
  suffices ∀ acc (ls : List ParCost),
      acc.maxOracleEdges ≤ M → (∀ c ∈ ls, c.maxOracleEdges ≤ M) →
      (ls.foldl seq acc).maxOracleEdges ≤ M by
    exact this zero cs (Nat.zero_le M) h
  intro acc ls hacc hls
  induction ls generalizing acc with
  | nil => exact hacc
  | cons c ls ih =>
    exact ih (seq acc c)
      (max_le hacc (hls c List.mem_cons_self))
      (fun x hx ↦ hls x (List.mem_cons_of_mem c hx))

/-- Exact `parList` work. -/
theorem parList_addWork (cs : List ParCost) :
    (parList cs).addWork = (cs.map addWork).sum := by
  suffices ∀ acc (ls : List ParCost),
      (ls.foldl par acc).addWork = acc.addWork + (ls.map addWork).sum by
    simpa [parList, zero] using this zero cs
  intro acc ls
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih => simp [par, ih, add_assoc]

/-- Upper bound on `parList` depth. -/
theorem parList_addDepth_le (cs : List ParCost) {D : ℕ}
    (h : ∀ c ∈ cs, c.addDepth ≤ D) : (parList cs).addDepth ≤ D := by
  suffices ∀ acc (ls : List ParCost),
      acc.addDepth ≤ D → (∀ c ∈ ls, c.addDepth ≤ D) →
      (ls.foldl par acc).addDepth ≤ D by
    exact this zero cs (Nat.zero_le D) h
  intro acc ls hacc hls
  induction ls generalizing acc with
  | nil => exact hacc
  | cons c ls ih =>
    exact ih (par acc c)
      (max_le hacc (hls c List.mem_cons_self))
      (fun x hx ↦ hls x (List.mem_cons_of_mem c hx))

/-- Exact `parList` oracle call count. -/
theorem parList_seqOracleCalls (cs : List ParCost) :
    (parList cs).seqOracleCalls = (cs.map seqOracleCalls).sum := by
  suffices ∀ acc (ls : List ParCost),
      (ls.foldl par acc).seqOracleCalls = acc.seqOracleCalls + (ls.map seqOracleCalls).sum by
    simpa [parList, zero] using this zero cs
  intro acc ls
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih => simp [par, ih, add_assoc]

/-- Upper bound on `parList` `maxOracleEdges`. -/
theorem parList_maxOracleEdges_le (cs : List ParCost) {M : ℕ}
    (h : ∀ c ∈ cs, c.maxOracleEdges ≤ M) : (parList cs).maxOracleEdges ≤ M := by
  suffices ∀ acc (ls : List ParCost),
      acc.maxOracleEdges ≤ M → (∀ c ∈ ls, c.maxOracleEdges ≤ M) →
      (ls.foldl par acc).maxOracleEdges ≤ M by
    exact this zero cs (Nat.zero_le M) h
  intro acc ls hacc hls
  induction ls generalizing acc with
  | nil => exact hacc
  | cons c ls ih =>
    exact ih (par acc c)
      (max_le hacc (hls c List.mem_cons_self))
      (fun x hx ↦ hls x (List.mem_cons_of_mem c hx))

end ParCost

end WeightedDigraph

end Papers.arxiv_2508_20302
