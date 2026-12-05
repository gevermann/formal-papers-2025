module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A combinatorial proof of the
   trace Cayley-Hamilton theorem", arXiv:2511.06689, https://arxiv.org/abs/2511.06689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Permutation.PermCycle.Basic
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Walks, Closed Walks, and Linear Subdigraphs for Weighted Digraphs

This module establishes the foundational combinatorial structures for weighted directed graphs
associated with square matrices `A : Matrix V V K` over a commutative semiring or ring `K`:

1. **Walks and Closed Walks**: `Walk V k` models directed walks of length `k` via vertex maps
   `Fin (k + 1) → V`, `ClosedWalk V k` selects walks with matching endpoints, `closedWalkWeightSum`
   computes total closed-walk weights $c_r$, and `ClosedWalk.IsSimpleCycle` characterizes simple
   directed cycles.
2. **Linear Subdigraphs**: `LinearSubdigraph V` models vertex-disjoint collections of concrete
   directed cycles (`Equiv.Perm.ConcreteCycle V`), together with vertex supports, cycle counts,
   total lengths, matrix-entry weights, insertion/erasure, associated permutations, and the
   signed weight sum $\ell_r$ (`lsdSignedWeightSum`).
3. **Simple-Cycle Bijection**: `ClosedWalk.toConcreteCycle` and `concreteCycleToClosedWalk` give
   inverse constructions between simple closed walks of length `r` and pointed concrete cycles
   `(b, x)` with `x ∈ b.support`.

## Main declarations

- `Walk`, `Walk.start`, `Walk.finish`, `Walk.weight`: directed walks and edge-weight products.
- `ClosedWalk`, `closedWalkWeightSum`, `ClosedWalk.IsSimpleCycle`: closed walks, total closed-walk
  weight $c_r$, and simplicity predicate.
- `cycleLength`, `cycleWeight`, `LinearSubdigraph`, `LinearSubdigraph.empty`,
  `LinearSubdigraph.insert`, `LinearSubdigraph.erase`, `LinearSubdigraph.toPerm`,
  `linearSubdigraphsOfLength`, `lsdSignedWeightSum`: linear subdigraphs and $\ell_r$.
- `ClosedWalk.toConcreteCycle`, `concreteCycleToClosedWalk`: correspondence between simple closed
  walks and pointed concrete cycles.
-/

@[expose] public section

open scoped Finset
open PaperLib

namespace Papers.arxiv_2511_06689

/-! ### Walks and Closed Walks -/

/-- A directed walk of length `k` on vertex type `V`, represented by a sequence of `k + 1`
vertices `Fin (k + 1) → V`. -/
@[ext]
structure Walk (V : Type*) (k : ℕ) where
  /-- The sequence of `k + 1` vertices along the walk. -/
  vertices : Fin (k + 1) → V
  deriving DecidableEq

/-- Finiteness of `Walk V k` when `V` is a finite type. -/
instance instFintypeWalk {V : Type*} [Fintype V] {k : ℕ} : Fintype (Walk V k) :=
  Fintype.ofEquiv (Fin (k + 1) → V)
    { toFun := Walk.mk
      invFun := Walk.vertices
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

namespace Walk

@[simp]
theorem vertices_mk {V : Type*} {k : ℕ} (f : Fin (k + 1) → V) :
    (Walk.mk f).vertices = f := rfl

/-- The initial vertex `w.vertices 0` of a walk `w : Walk V k`. -/
def start {V : Type*} {k : ℕ} (w : Walk V k) : V :=
  w.vertices 0

theorem start_def {V : Type*} {k : ℕ} (w : Walk V k) : w.start = w.vertices 0 := rfl

@[simp, grind =]
theorem start_mk {V : Type*} {k : ℕ} (f : Fin (k + 1) → V) : (Walk.mk f).start = f 0 := rfl

/-- The terminal vertex `w.vertices (Fin.last k)` of a walk `w : Walk V k`. -/
def finish {V : Type*} {k : ℕ} (w : Walk V k) : V :=
  w.vertices (Fin.last k)

theorem finish_def {V : Type*} {k : ℕ} (w : Walk V k) :
    w.finish = w.vertices (Fin.last k) := rfl

@[simp, grind =]
theorem finish_mk {V : Type*} {k : ℕ} (f : Fin (k + 1) → V) :
    (Walk.mk f).finish = f (Fin.last k) := rfl

/-- The edge-weight product $\prod_{t=0}^{k-1} A(x_t, x_{t+1})$ of a walk `w : Walk V k` in the
weighted digraph of `A : Matrix V V K`. -/
def weight {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K) (w : Walk V k) : K :=
  ∏ t : Fin k, A (w.vertices t.castSucc) (w.vertices t.succ)

theorem weight_def {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K) (w : Walk V k) :
    w.weight A = ∏ t : Fin k, A (w.vertices t.castSucc) (w.vertices t.succ) := rfl

@[simp, grind =]
theorem weight_zero {V K : Type*} [CommSemiring K] (A : Matrix V V K) (w : Walk V 0) :
    w.weight A = 1 := by
  rw [weight_def, Fin.prod_univ_zero]

@[simp, grind =]
theorem weight_succ {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K)
    (w : Walk V (k + 1)) :
    w.weight A =
      A (w.vertices 0) (w.vertices 1) * (Walk.mk (fun t ↦ w.vertices t.succ)).weight A := by
  rw [weight_def, weight_def, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rfl

end Walk

/-- A closed walk of length `k` on vertex type `V`: a walk whose initial and terminal vertices
coincide. -/
def ClosedWalk (V : Type*) (k : ℕ) : Type _ :=
  { w : Walk V k // w.start = w.finish }

/-- Decidable equality on `ClosedWalk V k` when vertex equality is decidable. -/
instance instDecidableEqClosedWalk {V : Type*} [DecidableEq V] {k : ℕ} :
    DecidableEq (ClosedWalk V k) :=
  inferInstanceAs (DecidableEq { w : Walk V k // w.start = w.finish })

/-- Finiteness of `ClosedWalk V k` when `V` is finite with decidable equality. -/
instance instFintypeClosedWalk {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    Fintype (ClosedWalk V k) :=
  inferInstanceAs (Fintype { w : Walk V k // w.start = w.finish })

namespace ClosedWalk

/-- The underlying directed walk of a closed walk `c : ClosedWalk V k`. -/
def walk {V : Type*} {k : ℕ} (c : ClosedWalk V k) : Walk V k :=
  c.1

theorem walk_def {V : Type*} {k : ℕ} (c : ClosedWalk V k) : c.walk = c.1 := rfl

@[simp, grind =]
theorem walk_mk {V : Type*} {k : ℕ} (w : Walk V k) (hw : w.start = w.finish) :
    ClosedWalk.walk ⟨w, hw⟩ = w := rfl

/-- The sequence of `k + 1` vertices along a closed walk `c : ClosedWalk V k`. -/
def vertices {V : Type*} {k : ℕ} (c : ClosedWalk V k) : Fin (k + 1) → V :=
  c.walk.vertices

theorem vertices_def {V : Type*} {k : ℕ} (c : ClosedWalk V k) :
    c.vertices = c.walk.vertices := rfl

@[simp, grind =]
theorem vertices_mk {V : Type*} {k : ℕ} (w : Walk V k) (hw : w.start = w.finish) :
    ClosedWalk.vertices ⟨w, hw⟩ = w.vertices := rfl

/-- The endpoint coincidence `c.walk.start = c.walk.finish` of a closed walk `c`. -/
theorem closed {V : Type*} {k : ℕ} (c : ClosedWalk V k) :
    c.walk.start = c.walk.finish :=
  c.2

/-- Endpoint equality in terms of vertex indexing: `c.vertices 0 = c.vertices (Fin.last k)`. -/
theorem vertices_zero_eq_last {V : Type*} {k : ℕ} (c : ClosedWalk V k) :
    c.vertices 0 = c.vertices (Fin.last k) :=
  c.2

/-- Extensionality for closed walks by pointwise equality of vertices. -/
@[ext]
theorem ext {V : Type*} {k : ℕ} {c₁ c₂ : ClosedWalk V k}
    (h : ∀ t, c₁.vertices t = c₂.vertices t) : c₁ = c₂ :=
  Subtype.ext (Walk.ext (funext h))

/-- The edge-weight product of a closed walk `c : ClosedWalk V k` with respect to `A`. -/
def weight {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K)
    (c : ClosedWalk V k) : K :=
  c.walk.weight A

theorem weight_def {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K)
    (c : ClosedWalk V k) : c.weight A = c.walk.weight A := rfl

@[simp, grind =]
theorem weight_mk {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K)
    (w : Walk V k) (hw : w.start = w.finish) :
    ClosedWalk.weight A ⟨w, hw⟩ = w.weight A := rfl

@[simp, grind =]
theorem weight_zero {V K : Type*} [CommSemiring K] (A : Matrix V V K) (c : ClosedWalk V 0) :
    c.weight A = 1 :=
  Walk.weight_zero A c.walk

@[simp, grind =]
theorem weight_succ {V K : Type*} [CommSemiring K] {k : ℕ} (A : Matrix V V K)
    (c : ClosedWalk V (k + 1)) :
    c.weight A =
      A (c.vertices 0) (c.vertices 1) * (Walk.mk (fun t ↦ c.vertices t.succ)).weight A :=
  Walk.weight_succ A c.walk

/-- A closed walk `c : ClosedWalk V r` is a simple cycle if `1 ≤ r` and its first `r`
vertices `t ↦ c.vertices t.castSucc` (`t : Fin r`) are pairwise distinct. -/
def IsSimpleCycle {V : Type*} {r : ℕ} (c : ClosedWalk V r) : Prop :=
  1 ≤ r ∧ Function.Injective (fun t : Fin r ↦ c.vertices t.castSucc)

theorem isSimpleCycle_def {V : Type*} {r : ℕ} (c : ClosedWalk V r) :
    c.IsSimpleCycle = (1 ≤ r ∧ Function.Injective (fun t : Fin r ↦ c.vertices t.castSucc)) :=
  rfl

theorem isSimpleCycle_iff {V : Type*} {r : ℕ} (c : ClosedWalk V r) :
    c.IsSimpleCycle ↔ 1 ≤ r ∧ Function.Injective (fun t : Fin r ↦ c.vertices t.castSucc) :=
  Iff.rfl

end ClosedWalk

/-- Decidability of `ClosedWalk.IsSimpleCycle` when vertex equality is decidable. -/
instance instDecidablePredIsSimpleCycle {V : Type*} [DecidableEq V] {r : ℕ} :
    DecidablePred (fun c : ClosedWalk V r ↦ c.IsSimpleCycle) :=
  fun c ↦ decidable_of_iff
    (1 ≤ r ∧ ∀ t₁ t₂ : Fin r, c.vertices t₁.castSucc = c.vertices t₂.castSucc → t₁ = t₂)
    (by rfl)

/-- The total weight $c_r = \sum_{c} w(c)$ over all closed walks `c` of length `r` in `A`. -/
def closedWalkWeightSum {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (r : ℕ) : K :=
  ∑ c : ClosedWalk V r, c.weight A

theorem closedWalkWeightSum_def {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (r : ℕ) :
    closedWalkWeightSum A r = ∑ c : ClosedWalk V r, c.weight A := rfl

/-! ### Directed Cycles and Linear Subdigraphs -/

/-- Fintype instance for `Equiv.Perm.ConcreteCycle V` on a finite type `V`. -/
noncomputable instance instFintypeConcreteCycle {V : Type*} [Fintype V] :
    Fintype (Equiv.Perm.ConcreteCycle V) :=
  Fintype.ofFinite _

/-- The length of a concrete cycle `b`, given by the cardinality `#b.support` of its support. -/
def cycleLength {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) : ℕ :=
  #b.support

theorem cycleLength_def {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) : cycleLength b = #b.support := rfl

@[simp, grind =]
theorem cycleLength_singleton {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    cycleLength (.singleton x) = 1 := by
  rw [cycleLength_def, Equiv.Perm.ConcreteCycle.support_def, Finset.card_singleton]

@[simp, grind =]
theorem cycleLength_ofIsCycle {V : Type*} [Fintype V] [DecidableEq V]
    (c : Equiv.Perm V) (hc : c.IsCycle) :
    cycleLength (.ofIsCycle c hc) = #c.support := by
  rw [cycleLength_def, Equiv.Perm.ConcreteCycle.support_def]

/-- Every concrete cycle has length at least `1`. -/
theorem one_le_cycleLength {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) : 1 ≤ cycleLength b :=
  b.one_le_card_support

/-- The edge-weight product $\prod_{x \in \mathrm{supp}(b)} A(x, b(x))$ of a concrete cycle
`b` in `A : Matrix V V K`. -/
def cycleWeight {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (b : Equiv.Perm.ConcreteCycle V) : K :=
  ∏ x ∈ b.support, A x (b.toPerm x)

theorem cycleWeight_def {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (b : Equiv.Perm.ConcreteCycle V) :
    cycleWeight A b = ∏ x ∈ b.support, A x (b.toPerm x) := rfl

@[simp, grind =]
theorem cycleWeight_singleton {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (x : V) : cycleWeight A (.singleton x) = A x x := by
  rw [cycleWeight_def, Equiv.Perm.ConcreteCycle.support_def, Finset.prod_singleton,
    Equiv.Perm.ConcreteCycle.toPerm_def, Equiv.Perm.one_apply]

@[simp, grind =]
theorem cycleWeight_ofIsCycle {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (c : Equiv.Perm V) (hc : c.IsCycle) :
    cycleWeight A (.ofIsCycle c hc) = ∏ x ∈ c.support, A x (c x) := by
  rw [cycleWeight_def, Equiv.Perm.ConcreteCycle.support_def,
    Equiv.Perm.ConcreteCycle.toPerm_def]

/-- A linear subdigraph on vertex type `V`: a finite collection of pairwise vertex-disjoint
concrete directed cycles. -/
def LinearSubdigraph (V : Type*) [Fintype V] [DecidableEq V] : Type _ :=
  { cycles : Finset (Equiv.Perm.ConcreteCycle V) //
    (cycles : Set (Equiv.Perm.ConcreteCycle V)).PairwiseDisjoint
      Equiv.Perm.ConcreteCycle.support }

/-- Decidable equality on `LinearSubdigraph V`. -/
instance instDecidableEqLinearSubdigraph {V : Type*} [Fintype V] [DecidableEq V] :
    DecidableEq (LinearSubdigraph V) :=
  inferInstanceAs
    (DecidableEq
      { cycles : Finset (Equiv.Perm.ConcreteCycle V) //
        (cycles : Set (Equiv.Perm.ConcreteCycle V)).PairwiseDisjoint
          Equiv.Perm.ConcreteCycle.support })

/-- Fintype instance for `LinearSubdigraph V`. -/
noncomputable instance instFintypeLinearSubdigraph {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype (LinearSubdigraph V) := by
  classical
  exact inferInstanceAs
    (Fintype
      { cycles : Finset (Equiv.Perm.ConcreteCycle V) //
        (cycles : Set (Equiv.Perm.ConcreteCycle V)).PairwiseDisjoint
          Equiv.Perm.ConcreteCycle.support })

namespace LinearSubdigraph

/-- The finite set of concrete cycles comprising a linear subdigraph `γ`. -/
def cycles {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    Finset (Equiv.Perm.ConcreteCycle V) :=
  γ.1

theorem cycles_def {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    γ.cycles = γ.1 := rfl

@[simp, grind =]
theorem cycles_mk {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset (Equiv.Perm.ConcreteCycle V))
    (hs : (s : Set (Equiv.Perm.ConcreteCycle V)).PairwiseDisjoint
      Equiv.Perm.ConcreteCycle.support) :
    LinearSubdigraph.cycles ⟨s, hs⟩ = s := rfl

/-- Distinct concrete cycles in a linear subdigraph `γ` have disjoint supports. -/
theorem pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    (γ.cycles : Set (Equiv.Perm.ConcreteCycle V)).PairwiseDisjoint
      Equiv.Perm.ConcreteCycle.support :=
  γ.2

/-- Extensionality for linear subdigraphs by equality of their underlying cycle sets. -/
@[ext]
theorem ext {V : Type*} [Fintype V] [DecidableEq V] {γ₁ γ₂ : LinearSubdigraph V}
    (h : γ₁.cycles = γ₂.cycles) : γ₁ = γ₂ :=
  Subtype.ext h

/-- The empty linear subdigraph containing no cycles. -/
def empty {V : Type*} [Fintype V] [DecidableEq V] : LinearSubdigraph V :=
  ⟨∅, by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩

@[simp, grind =]
theorem cycles_empty {V : Type*} [Fintype V] [DecidableEq V] :
    (empty : LinearSubdigraph V).cycles = ∅ := rfl

/-- The finite set of vertices covered by a linear subdigraph `γ`. -/
def vertices {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) : Finset V :=
  γ.cycles.biUnion Equiv.Perm.ConcreteCycle.support

theorem vertices_def {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    γ.vertices = γ.cycles.biUnion Equiv.Perm.ConcreteCycle.support := rfl

/-- The number of directed cycles $c(\gamma)$ in a linear subdigraph `γ`. -/
def cycleCount {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) : ℕ :=
  #γ.cycles

theorem cycleCount_def {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    γ.cycleCount = #γ.cycles := rfl

/-- The total length $L(\gamma)$ (number of vertices or edges) of a linear subdigraph `γ`. -/
def length {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) : ℕ :=
  #γ.vertices

theorem length_def {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    γ.length = #γ.vertices := rfl

/-- The edge-weight product $w(\gamma)$ of a linear subdigraph `γ` in `A : Matrix V V K`. -/
def weight {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (γ : LinearSubdigraph V) : K :=
  ∏ b ∈ γ.cycles, cycleWeight A b

theorem weight_def {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (γ : LinearSubdigraph V) :
    γ.weight A = ∏ b ∈ γ.cycles, cycleWeight A b := rfl

@[simp, grind =]
theorem vertices_empty {V : Type*} [Fintype V] [DecidableEq V] :
    (empty : LinearSubdigraph V).vertices = ∅ := by
  rw [vertices_def, cycles_empty, Finset.biUnion_empty]

@[simp, grind =]
theorem cycleCount_empty {V : Type*} [Fintype V] [DecidableEq V] :
    (empty : LinearSubdigraph V).cycleCount = 0 := by
  rw [cycleCount_def, cycles_empty, Finset.card_empty]

@[simp, grind =]
theorem length_empty {V : Type*} [Fintype V] [DecidableEq V] :
    (empty : LinearSubdigraph V).length = 0 := by
  rw [length_def, vertices_empty, Finset.card_empty]

@[simp, grind =]
theorem weight_empty {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) : (empty : LinearSubdigraph V).weight A = 1 := by
  rw [weight_def, cycles_empty, Finset.prod_empty]

/-- The length of a linear subdigraph equals the sum of the lengths of its cycles. -/
theorem length_eq_sum_cycleLength {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) : γ.length = ∑ b ∈ γ.cycles, cycleLength b := by
  rw [length_def, vertices_def, Finset.card_biUnion γ.pairwiseDisjoint]
  rfl

/-- The length of a linear subdigraph is bounded above by `Fintype.card V`. -/
theorem length_le_card {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) :
    γ.length ≤ Fintype.card V :=
  Finset.card_le_univ γ.vertices

/-- A concrete cycle whose support is disjoint from `γ.vertices` cannot belong to `γ.cycles`. -/
theorem notMem_cycles_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : Disjoint b.support γ.vertices) :
    b ∉ γ.cycles := by
  intro hmem
  have hsub : b.support ⊆ γ.vertices :=
    Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hmem
  have hne : b.support.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one b.one_le_card_support)
  exact hne.ne_empty (disjoint_self.mp (hb.mono_right hsub))

/-- Insert a concrete cycle `b` whose support is disjoint from `γ.vertices` into `γ`. -/
def insert {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (b : Equiv.Perm.ConcreteCycle V)
    (hb : Disjoint b.support γ.vertices) : LinearSubdigraph V :=
  ⟨Insert.insert b γ.cycles, by
    rw [Finset.coe_insert]
    exact γ.pairwiseDisjoint.insert fun c hc _ ↦
      hb.mono_right (Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hc)⟩

@[simp, grind =]
theorem cycles_insert {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : Disjoint b.support γ.vertices) :
    (γ.insert b hb).cycles = Insert.insert b γ.cycles := rfl

@[simp, grind =]
theorem vertices_insert {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : Disjoint b.support γ.vertices) :
    (γ.insert b hb).vertices = b.support ∪ γ.vertices := by
  rw [vertices_def, cycles_insert, Finset.biUnion_insert]; rfl

@[simp, grind =]
theorem cycleCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : Disjoint b.support γ.vertices) :
    (γ.insert b hb).cycleCount = γ.cycleCount + 1 := by
  rw [cycleCount_def, cycles_insert, Finset.card_insert_of_notMem (notMem_cycles_of_disjoint hb)]
  rfl

@[simp, grind =]
theorem length_insert {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : Disjoint b.support γ.vertices) :
    (γ.insert b hb).length = cycleLength b + γ.length := by
  rw [length_def, vertices_insert, Finset.card_union_of_disjoint hb]; rfl

@[simp, grind =]
theorem weight_insert {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : Disjoint b.support γ.vertices) :
    (γ.insert b hb).weight A = cycleWeight A b * γ.weight A := by
  rw [weight_def, cycles_insert, Finset.prod_insert (notMem_cycles_of_disjoint hb)]; rfl

/-- Remove a concrete cycle `b` from the linear subdigraph `γ`. -/
def erase {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (b : Equiv.Perm.ConcreteCycle V) : LinearSubdigraph V :=
  ⟨γ.cycles.erase b,
    γ.pairwiseDisjoint.subset (Finset.coe_subset.mpr (Finset.erase_subset b γ.cycles))⟩

@[simp, grind =]
theorem cycles_erase {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) (b : Equiv.Perm.ConcreteCycle V) :
    (γ.erase b).cycles = γ.cycles.erase b := rfl

/-- When `b ∈ γ.cycles`, `b.support` is disjoint from `(γ.erase b).vertices`. -/
theorem disjoint_support_vertices_erase {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) :
    Disjoint b.support (γ.erase b).vertices := by
  rw [vertices_def, Finset.disjoint_biUnion_right]
  intro c hc
  rw [cycles_erase, Finset.mem_erase] at hc
  exact γ.pairwiseDisjoint hb hc.2 hc.1.symm

/-- Removing `b ∈ γ.cycles` and re-inserting `b` recovers `γ`. -/
theorem insert_erase {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) :
    (γ.erase b).insert b (disjoint_support_vertices_erase hb) = γ := by
  ext c
  rw [cycles_insert, cycles_erase, Finset.insert_erase hb]

@[simp, grind =]
theorem vertices_erase {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) :
    (γ.erase b).vertices = γ.vertices \ b.support := by
  have hvert : b.support ∪ (γ.erase b).vertices = γ.vertices := by
    rw [← vertices_insert (disjoint_support_vertices_erase hb), insert_erase hb]
  rw [← hvert, Finset.union_sdiff_left,
    Finset.sdiff_eq_self_of_disjoint (disjoint_support_vertices_erase hb).symm]

@[simp, grind =]
theorem cycleCount_erase {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) :
    (γ.erase b).cycleCount = γ.cycleCount - 1 := by
  rw [cycleCount_def, cycles_erase, Finset.card_erase_of_mem hb]; rfl

@[simp, grind =]
theorem length_erase {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles) :
    (γ.erase b).length = γ.length - cycleLength b := by
  have hlen := congrArg LinearSubdigraph.length (insert_erase hb)
  rw [length_insert] at hlen
  omega

@[simp, grind =]
theorem weight_erase {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V}
    (hb : b ∈ γ.cycles) : cycleWeight A b * (γ.erase b).weight A = γ.weight A := by
  rw [← weight_insert A (disjoint_support_vertices_erase hb), insert_erase hb]

private lemma support_toPerm_subset {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) : b.toPerm.support ⊆ b.support := fun _ hx ↦ by
  by_contra hnot
  exact Equiv.Perm.mem_support.mp hx
    (Equiv.Perm.ConcreteCycle.toPerm_eq_self_of_notMem_support hnot)

/-- Distinct concrete cycles in a linear subdigraph `γ` have commuting permutations. -/
theorem pairwise_commute_toPerm {V : Type*} [Fintype V] [DecidableEq V]
    (γ : LinearSubdigraph V) :
    (γ.cycles : Set (Equiv.Perm.ConcreteCycle V)).Pairwise
      (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm) := by
  intro b₁ hb₁ b₂ hb₂ hne
  exact Equiv.Perm.Disjoint.commute <| Equiv.Perm.disjoint_iff_disjoint_support.mpr <|
    (γ.pairwiseDisjoint hb₁ hb₂ hne).mono
      (support_toPerm_subset b₁) (support_toPerm_subset b₂)

/-- The permutation on `V` defined as the product of the cycle permutations in `γ`. -/
def toPerm {V : Type*} [Fintype V] [DecidableEq V] (γ : LinearSubdigraph V) : Equiv.Perm V :=
  γ.cycles.noncommProd Equiv.Perm.ConcreteCycle.toPerm (pairwise_commute_toPerm γ)

/-- Every vertex outside `γ.vertices` is fixed by `γ.toPerm`. -/
theorem toPerm_eq_self_of_notMem_vertices {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {x : V} (hx : x ∉ γ.vertices) : γ.toPerm x = x := by
  by_contra hne
  obtain ⟨b, hb, hxb⟩ := Equiv.Perm.mem_support_of_mem_noncommProd_support
    (Equiv.Perm.mem_support.mpr hne)
  exact hx (Finset.mem_biUnion.mpr ⟨b, hb, support_toPerm_subset b hxb⟩)

/-- On the support of any cycle `b ∈ γ.cycles`, `γ.toPerm` agrees with `b.toPerm`. -/
theorem toPerm_apply_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    {γ : LinearSubdigraph V} {b : Equiv.Perm.ConcreteCycle V} (hb : b ∈ γ.cycles)
    {x : V} (hx : x ∈ b.support) : γ.toPerm x = b.toPerm x := by
  have hfix : (γ.erase b).toPerm x = x :=
    toPerm_eq_self_of_notMem_vertices
      (Finset.disjoint_left.mp (disjoint_support_vertices_erase hb) hx)
  have hcomm : (↑(Insert.insert b (γ.cycles.erase b)) :
      Set (Equiv.Perm.ConcreteCycle V)).Pairwise (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm) := by
    rw [Finset.insert_erase hb]
    exact pairwise_commute_toPerm γ
  have hprod : γ.toPerm = b.toPerm * (γ.erase b).toPerm :=
    (Finset.noncommProd_congr (Finset.insert_erase hb) (fun _ _ ↦ rfl) hcomm).symm.trans
      (Finset.noncommProd_insert_of_notMem (γ.cycles.erase b) b
        Equiv.Perm.ConcreteCycle.toPerm hcomm (Finset.notMem_erase b γ.cycles))
  rw [hprod, Equiv.Perm.mul_apply, hfix]

/-- The weight of `γ` equals the product of `A x (γ.toPerm x)` over `x ∈ γ.vertices`. -/
theorem weight_eq_prod_vertices {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) (γ : LinearSubdigraph V) :
    γ.weight A = ∏ x ∈ γ.vertices, A x (γ.toPerm x) := by
  rw [weight_def, vertices_def, Finset.prod_biUnion γ.pairwiseDisjoint]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [cycleWeight_def]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [γ.toPerm_apply_mem_support hb hx]

end LinearSubdigraph

/-- The finite set $L_r$ of all linear subdigraphs on `V` having length `r`. -/
noncomputable def linearSubdigraphsOfLength (V : Type*) [Fintype V] [DecidableEq V]
    (r : ℕ) : Finset (LinearSubdigraph V) :=
  Finset.univ.filter (fun γ ↦ γ.length = r)

theorem linearSubdigraphsOfLength_def (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    linearSubdigraphsOfLength V r = Finset.univ.filter (fun γ ↦ γ.length = r) := rfl

@[simp, grind =]
theorem mem_linearSubdigraphsOfLength_iff {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {γ : LinearSubdigraph V} :
    γ ∈ linearSubdigraphsOfLength V r ↔ γ.length = r := by
  simp [linearSubdigraphsOfLength_def]

@[simp]
theorem linearSubdigraphsOfLength_zero (V : Type*) [Fintype V] [DecidableEq V] :
    linearSubdigraphsOfLength V 0 = {LinearSubdigraph.empty} := by
  ext γ
  rw [mem_linearSubdigraphsOfLength_iff, Finset.mem_singleton]
  refine ⟨fun hlen ↦ ?_, fun h ↦ by rw [h, LinearSubdigraph.length_empty]⟩
  ext b
  simp only [LinearSubdigraph.cycles_empty, Finset.notMem_empty, iff_false]
  intro hb
  have hvert : γ.vertices = ∅ := by
    rw [← Finset.card_eq_zero, ← LinearSubdigraph.length_def, hlen]
  have hsub : b.support ⊆ γ.vertices :=
    Finset.subset_biUnion_of_mem Equiv.Perm.ConcreteCycle.support hb
  rw [hvert, Finset.subset_empty] at hsub
  have hne : b.support.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one b.one_le_card_support)
  exact hne.ne_empty hsub

/-- No linear subdigraph on `V` can have length strictly greater than `Fintype.card V`. -/
theorem linearSubdigraphsOfLength_eq_empty_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : Fintype.card V < r) :
    linearSubdigraphsOfLength V r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  have hlen := (mem_linearSubdigraphsOfLength_iff.mp hγ)
  have hle := γ.length_le_card
  omega

/-- The sign-weighted sum $\ell_r = \sum_{\gamma \in L_r} (-1)^{c(\gamma)} w(\gamma)$ over
linear subdigraphs of length `r`. -/
noncomputable def lsdSignedWeightSum {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) : K :=
  ∑ γ ∈ linearSubdigraphsOfLength V r, (-1 : K) ^ γ.cycleCount * γ.weight A

theorem lsdSignedWeightSum_def {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) (r : ℕ) :
    lsdSignedWeightSum A r =
      ∑ γ ∈ linearSubdigraphsOfLength V r, (-1 : K) ^ γ.cycleCount * γ.weight A := rfl

@[simp]
theorem lsdSignedWeightSum_zero {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (A : Matrix V V K) : lsdSignedWeightSum A 0 = 1 := by
  rw [lsdSignedWeightSum_def, linearSubdigraphsOfLength_zero, Finset.sum_singleton]
  simp

/-- For `Fintype.card V < r`, the signed weight sum $\ell_r$ vanishes. -/
theorem lsdSignedWeightSum_eq_zero_of_card_lt {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] (A : Matrix V V K) {r : ℕ} (hr : Fintype.card V < r) :
    lsdSignedWeightSum A r = 0 := by
  rw [lsdSignedWeightSum_def, linearSubdigraphsOfLength_eq_empty_of_card_lt hr, Finset.sum_empty]

/-! ### Simple Closed Walks and Pointed Concrete Cycles -/

/-- For a simple closed walk `c` of length `r ≠ 1`, `List.formPerm` on its vertices is a cycle. -/
theorem ClosedWalk.isCycle_formPerm_vertices {V : Type*} [DecidableEq V] {r : ℕ}
    (c : ClosedWalk V r) (hc : c.IsSimpleCycle) (hr : r ≠ 1) :
    (List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc)).formPerm.IsCycle := by
  have hl : (List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc)).Nodup :=
    List.nodup_ofFn.mpr hc.2
  have hlen : 2 ≤ (List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc)).length := by
    rw [List.length_ofFn]
    have hr1 : 1 ≤ r := hc.1
    omega
  exact List.isCycle_formPerm hl hlen

/-- Convert a simple closed walk `c : ClosedWalk V r` into its corresponding concrete cycle on `V`,
using `.singleton` for `r = 1` and `List.formPerm` for `r ≥ 2`. -/
def ClosedWalk.toConcreteCycle {V : Type*} [DecidableEq V] {r : ℕ}
    (c : ClosedWalk V r) (hc : c.IsSimpleCycle) : Equiv.Perm.ConcreteCycle V :=
  if hr : r = 1 then
    .singleton (c.vertices 0)
  else
    .ofIsCycle (List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc)).formPerm
      (c.isCycle_formPerm_vertices hc hr)

/-- The support of `c.toConcreteCycle hc` equals the image of `t ↦ c.vertices t.castSucc`. -/
theorem support_toConcreteCycle {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : ClosedWalk V r) (hc : c.IsSimpleCycle) :
    (c.toConcreteCycle hc).support = Finset.univ.image (fun t : Fin r ↦ c.vertices t.castSucc) := by
  rw [ClosedWalk.toConcreteCycle]
  split_ifs with hr
  · subst hr
    rw [Equiv.Perm.ConcreteCycle.support_def]
    ext v
    simp [Fin.eq_zero]
  · rw [Equiv.Perm.ConcreteCycle.support_def]
    dsimp only
    have hlen : 2 ≤ (List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc)).length := by
      rw [List.length_ofFn]; have hr1 : 1 ≤ r := hc.1; omega
    have hne : ∀ x : V, List.ofFn (fun t : Fin r ↦ c.vertices t.castSucc) ≠ [x] := by
      intro x hx
      have h1 := congrArg List.length hx
      simp only [List.length_singleton] at h1
      omega
    rw [List.support_formPerm_of_nodup _ (List.nodup_ofFn.mpr hc.2) hne]
    ext v
    simp [List.mem_toFinset, List.mem_ofFn]

/-- The cycle length of `c.toConcreteCycle hc` equals `r`. -/
theorem cycleLength_toConcreteCycle {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : ClosedWalk V r) (hc : c.IsSimpleCycle) :
    cycleLength (c.toConcreteCycle hc) = r := by
  rw [cycleLength_def, support_toConcreteCycle, Finset.card_image_of_injective _ hc.2,
    Finset.card_fin]

/-- For every step `t : Fin r`, `(c.toConcreteCycle hc).toPerm` maps `c.vertices t.castSucc`
to `c.vertices t.succ`. -/
theorem toPerm_toConcreteCycle_apply {V : Type*} [DecidableEq V] {r : ℕ}
    (c : ClosedWalk V r) (hc : c.IsSimpleCycle) (t : Fin r) :
    (c.toConcreteCycle hc).toPerm (c.vertices t.castSucc) = c.vertices t.succ := by
  rw [ClosedWalk.toConcreteCycle]
  split_ifs with hr
  · subst hr
    rw [Equiv.Perm.ConcreteCycle.toPerm_def, Equiv.Perm.one_apply,
      Subsingleton.elim t 0, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    exact c.vertices_zero_eq_last
  · rw [Equiv.Perm.ConcreteCycle.toPerm_def]
    dsimp only
    set l : List V := List.ofFn (fun s : Fin r ↦ c.vertices s.castSucc)
    have hl : l.Nodup := List.nodup_ofFn.mpr hc.2
    have hlt : t.1 < l.length := by simp [l]
    have hget : c.vertices t.castSucc = l[t.1]'hlt := by simp [l]
    rw [hget, List.formPerm_apply_getElem l hl t.1 hlt]
    have hlen : l.length = r := List.length_ofFn
    by_cases hstep : t.1 + 1 < r
    · have hmod : (t.1 + 1) % l.length = t.1 + 1 := by
        rw [hlen, Nat.mod_eq_of_lt hstep]
      simp only [l, hmod, List.getElem_ofFn]
      rfl
    · have hlast : t.1 + 1 = r := by omega
      have hmod : (t.1 + 1) % l.length = 0 := by rw [hlen, hlast, Nat.mod_self]
      have hrpos : 0 < r := hc.1
      simp only [l, hmod, List.getElem_ofFn]
      have hsucc : t.succ = Fin.last r := by
        ext; simp [hlast]
      have h0 : (⟨0, hrpos⟩ : Fin r).castSucc = 0 := Fin.ext rfl
      rw [hsucc, h0, ← c.vertices_zero_eq_last]

/-- The cycle weight of `c.toConcreteCycle hc` equals the walk weight `c.weight A`. -/
theorem cycleWeight_toConcreteCycle {V K : Type*} [Fintype V] [DecidableEq V] [CommSemiring K]
    (A : Matrix V V K) {r : ℕ} (c : ClosedWalk V r) (hc : c.IsSimpleCycle) :
    cycleWeight A (c.toConcreteCycle hc) = c.weight A := by
  rw [cycleWeight_def, support_toConcreteCycle,
    Finset.prod_image (fun t₁ _ t₂ _ h ↦ hc.2 h), ClosedWalk.weight_def, Walk.weight_def]
  exact Finset.prod_congr rfl fun t _ ↦ by
    rw [toPerm_toConcreteCycle_apply c hc t]; rfl

private lemma pow_cycleLength_apply {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) : (b.toPerm ^ cycleLength b) x = x := by
  cases b with
  | singleton y => simp
  | ofIsCycle σ hσ =>
    rw [cycleLength_ofIsCycle, Equiv.Perm.ConcreteCycle.toPerm_def,
      ← hσ.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Construct a closed walk of length `cycleLength b` starting at `x ∈ b.support` by iterating
`b.toPerm`. -/
def concreteCycleToClosedWalk {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) (_hx : x ∈ b.support) :
    ClosedWalk V (cycleLength b) :=
  ⟨Walk.mk (fun t ↦ (b.toPerm ^ t.1) x), by
    rw [Walk.start_mk, Walk.finish_mk, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
      Fin.val_last, pow_cycleLength_apply]⟩

@[simp, grind =]
theorem concreteCycleToClosedWalk_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) (hx : x ∈ b.support)
    (t : Fin (cycleLength b + 1)) :
    (concreteCycleToClosedWalk b x hx).vertices t = (b.toPerm ^ t.1) x := rfl

/-- The closed walk `concreteCycleToClosedWalk b x hx` is a simple cycle. -/
theorem concreteCycleToClosedWalk_isSimpleCycle {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) (hx : x ∈ b.support) :
    (concreteCycleToClosedWalk b x hx).IsSimpleCycle := by
  refine ⟨one_le_cycleLength b, fun t₁ t₂ ht ↦ ?_⟩
  simp only [concreteCycleToClosedWalk_vertices, Fin.val_castSucc] at ht
  cases b with
  | singleton y =>
    have hlen : cycleLength (.singleton y) = 1 := cycleLength_singleton y
    ext
    have h1 : t₁.1 < 1 := hlen ▸ t₁.2
    have h2 : t₂.1 < 1 := hlen ▸ t₂.2
    omega
  | ofIsCycle σ hσ =>
    have hco : σ.IsCycleOn (σ.support : Set V) := by
      rw [Equiv.Perm.coe_support_eq_set_support]
      exact hσ.isCycleOn
    rw [Equiv.Perm.ConcreteCycle.support_def] at hx
    rw [Equiv.Perm.ConcreteCycle.toPerm_def] at ht
    dsimp only at hx ht
    have hinj := hco.injOn_pow_apply hx
    have hlt₁ : t₁.1 < #σ.support := by simpa [cycleLength_ofIsCycle] using t₁.2
    have hlt₂ : t₂.1 < #σ.support := by simpa [cycleLength_ofIsCycle] using t₂.2
    exact Fin.ext (hinj hlt₁ hlt₂ ht)

/-- Converting a pointed concrete cycle `(b, x)` to a closed walk and back recovers `b`. -/
theorem toConcreteCycle_concreteCycleToClosedWalk {V : Type*} [Fintype V] [DecidableEq V]
    (b : Equiv.Perm.ConcreteCycle V) (x : V) (hx : x ∈ b.support) :
    (concreteCycleToClosedWalk b x hx).toConcreteCycle
      (concreteCycleToClosedWalk_isSimpleCycle b x hx) = b := by
  let c := concreteCycleToClosedWalk b x hx
  have hc := concreteCycleToClosedWalk_isSimpleCycle b x hx
  cases b with
  | singleton y =>
    rw [Equiv.Perm.ConcreteCycle.support_def, Finset.mem_singleton] at hx
    subst hx
    rw [ClosedWalk.toConcreteCycle]
    split_ifs with hr
    · simp
    · exact absurd (cycleLength_singleton x) hr
  | ofIsCycle σ hσ =>
    have h2 : 2 ≤ #σ.support := hσ.two_le_card_support
    have hne1 : cycleLength (.ofIsCycle σ hσ) ≠ 1 := by
      rw [cycleLength_ofIsCycle]; omega
    rw [ClosedWalk.toConcreteCycle]
    split_ifs with hr
    · exact absurd hr hne1
    congr 1
    set l : List V :=
      List.ofFn (fun t : Fin (cycleLength (.ofIsCycle σ hσ)) ↦ c.vertices t.castSucc)
    have hl : l.Nodup := List.nodup_ofFn.mpr hc.2
    have hlen : 2 ≤ l.length := by
      simpa [l, cycleLength_ofIsCycle] using h2
    have hcyc : l.formPerm.IsCycle := List.isCycle_formPerm hl hlen
    have hsupp : l.formPerm.support = l.toFinset := by
      refine List.support_formPerm_of_nodup l hl fun z hz ↦ ?_
      have h1 := congrArg List.length hz
      simp only [List.length_singleton] at h1
      omega
    have hsub : l.formPerm.support ⊆ σ.support := by
      intro y hy
      rw [hsupp, List.mem_toFinset, List.mem_ofFn] at hy
      obtain ⟨t, rfl⟩ := hy
      simp only [c, concreteCycleToClosedWalk_vertices, Fin.val_castSucc,
        Equiv.Perm.ConcreteCycle.toPerm_def]
      rw [Equiv.Perm.ConcreteCycle.support_def] at hx
      dsimp only at hx
      exact Equiv.Perm.pow_apply_mem_support.mpr hx
    refine hcyc.support_congr hσ hsub fun y hy ↦ ?_
    have hy' : y ∈ l.toFinset := by rwa [← hsupp]
    rw [List.mem_toFinset, List.mem_ofFn] at hy'
    obtain ⟨t, rfl⟩ := hy'
    have hstep := toPerm_toConcreteCycle_apply c hc t
    rw [ClosedWalk.toConcreteCycle] at hstep
    split_ifs at hstep
    rw [Equiv.Perm.ConcreteCycle.toPerm_def] at hstep
    dsimp only at hstep
    rw [hstep]
    simp only [c, concreteCycleToClosedWalk_vertices, Fin.val_castSucc, Fin.val_succ,
      Equiv.Perm.ConcreteCycle.toPerm_def, pow_succ', Equiv.Perm.mul_apply]

/-- The walk weight of `concreteCycleToClosedWalk b x hx` equals `cycleWeight A b`. -/
theorem concreteCycleToClosedWalk_weight {V K : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring K] (A : Matrix V V K) (b : Equiv.Perm.ConcreteCycle V)
    (x : V) (hx : x ∈ b.support) :
    (concreteCycleToClosedWalk b x hx).weight A = cycleWeight A b := by
  rw [← cycleWeight_toConcreteCycle A (concreteCycleToClosedWalk b x hx)
    (concreteCycleToClosedWalk_isSimpleCycle b x hx),
    toConcreteCycle_concreteCycleToClosedWalk]

/-- The initial vertex of any simple closed walk `c` belongs to `(c.toConcreteCycle hc).support`. -/
theorem vertices_zero_mem_support_toConcreteCycle {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (c : ClosedWalk V r) (hc : c.IsSimpleCycle) :
    c.vertices 0 ∈ (c.toConcreteCycle hc).support := by
  rw [support_toConcreteCycle]
  refine Finset.mem_image.mpr ⟨⟨0, hc.1⟩, Finset.mem_univ _, ?_⟩
  simp

private lemma toConcreteCycle_toPerm_pow_apply_zero {V : Type*} [DecidableEq V]
    {r : ℕ} (c : ClosedWalk V r) (hc : c.IsSimpleCycle) :
    ∀ k : ℕ, (hk : k ≤ r) →
      ((c.toConcreteCycle hc).toPerm ^ k) (c.vertices 0) =
        c.vertices ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    rw [pow_succ', Equiv.Perm.mul_apply, toConcreteCycle_toPerm_pow_apply_zero c hc k hk']
    have hlt : k < r := hk
    have hstep := toPerm_toConcreteCycle_apply c hc ⟨k, hlt⟩
    simpa [Fin.castSucc_mk, Fin.succ_mk] using hstep

private lemma eq_rec_closedWalk_ext {V : Type*} {m n : ℕ} (h : m = n)
    (w : ClosedWalk V m) (c : ClosedWalk V n)
    (hvert : ∀ (t : ℕ) (ht : t < n + 1), w.vertices ⟨t, h ▸ ht⟩ = c.vertices ⟨t, ht⟩) :
    h ▸ w = c := by
  subst h
  ext t
  exact hvert t.1 t.2

/-- Converting a simple closed walk `c` to a concrete cycle and back (starting at `c.vertices 0`)
recovers `c` after casting along `cycleLength_toConcreteCycle`. -/
theorem concreteCycleToClosedWalk_toConcreteCycle {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (c : ClosedWalk V r) (hc : c.IsSimpleCycle)
    (hx : c.vertices 0 ∈ (c.toConcreteCycle hc).support) :
    cycleLength_toConcreteCycle c hc ▸
      concreteCycleToClosedWalk (c.toConcreteCycle hc) (c.vertices 0) hx = c := by
  refine eq_rec_closedWalk_ext (cycleLength_toConcreteCycle c hc) _ c fun t ht ↦ ?_
  rw [concreteCycleToClosedWalk_vertices]
  exact toConcreteCycle_toPerm_pow_apply_zero c hc t (Nat.lt_succ_iff.mp ht)

end Papers.arxiv_2511_06689
