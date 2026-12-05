module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Binomial Heap Forest with Lazy Tags: Structures and Representation Invariants

This module defines the concrete slot-based binomial heap forest with lazy additive tags
(`Node`, `HeapRef`, `HeapForest`) and its inductive representation invariant (`LazyTree`,
`ValidHeap`, `ValidForest`, `IsValidForest`) for Table 1 (`table:operation`, `main.tex:342-359`)
and Appendix A (`app:lazy_tag`, `main.tex:682-705`) of Ruixi Luo, Taikun Zhu, and Kai Jin,
*Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`).

## Main definitions

* `Papers.arxiv_2503_11526.BinomialHeap.Node`, `HeapRef`, `HeapForest`: concrete slot-indexed
  binomial heap forest with lazy tags and cached minimum root pointer.
* `Papers.arxiv_2503_11526.BinomialHeap.LazyTree`: inductive witness for a binomial tree with
  lazy tags stored in a `HeapForest`.
* `Papers.arxiv_2503_11526.BinomialHeap.ValidHeap`, `ValidForest`, `IsValidForest`, `heapMap`:
  structural validity invariants and abstract partial-map view of each heap in the forest.

## Main results

* `Papers.arxiv_2503_11526.BinomialHeap.LazyTree.IsBinomial.size_eq_two_pow`: every binomial
  tree of order `k` has `2^k` nodes.
* `Papers.arxiv_2503_11526.BinomialHeap.ValidForest.order_le_log`, `roots_length_le`: every
  tree has order `≤ Nat.log 2 n` and every heap has `≤ Nat.log 2 n + 1` roots.
* `Papers.arxiv_2503_11526.BinomialHeap.heapMap_eq_some_iff`: exact equivalence between
  `heapMap` lookup and entry membership under vertex disjointness.
-/

public section

namespace Papers.arxiv_2503_11526.BinomialHeap

open Cslib.Algorithms.Lean

/-! ### Concrete slot-based binomial heap forest -/

/-- A node slot in the binomial heap forest with a lazy additive tag (`app:lazy_tag`). -/
@[ext]
structure Node (n : ℕ) (K : Type*) where
  /-- The tree vertex currently stored at this slot. -/
  vertex : Fin n
  /-- Stored key prior to accumulating ancestor lazy tags. -/
  rawKey : K
  /-- Lazy additive tag applied to this slot and all its descendants. -/
  tag : K
  /-- Binomial order `k` (subtree size `2^k`, number of children `k`). -/
  order : ℕ
  /-- Parent slot, or `none` if this slot is a root of its binomial tree. -/
  parent : Option ℕ
  /-- Child slots in strictly decreasing order `k - 1, ..., 0`. -/
  children : List ℕ

/-- A single binomial heap represented by its strictly-increasing-order root list and cached
minimum root slot (giving `O(1)` `find-min`). -/
@[ext]
structure HeapRef where
  /-- Root slots in strictly increasing binomial order. -/
  roots : List ℕ
  /-- Cached root slot minimizing effective key (`rawKey + tag`), or `none` if `roots = []`. -/
  minRoot : Option ℕ

/-- An empty heap reference. -/
@[expose] def HeapRef.empty : HeapRef := ⟨[], none⟩

@[simp] theorem HeapRef.empty_roots : HeapRef.empty.roots = [] := rfl

@[simp] theorem HeapRef.empty_minRoot : HeapRef.empty.minRoot = none := rfl

/-- A forest of `n` vertex-disjoint lazy-tag binomial min-heaps over vertices `Fin n`. -/
structure HeapForest (n : ℕ) (K : Type*) where
  /-- Slot table indexed by `ℕ`. -/
  nodes : ℕ → Node n K
  /-- Locator mapping each currently present vertex to its slot. -/
  loc : Fin n → Option ℕ
  /-- Next fresh slot ID to allocate on `insert`. -/
  nextSlot : ℕ
  /-- The `n` heaps in this family. -/
  heaps : Fin n → HeapRef

/-- Initialize an empty forest of `n` binomial heaps (given `0 < n`). -/
def HeapForest.empty {n : ℕ} {K : Type*} [Zero K] (hn : 0 < n) : HeapForest n K where
  nodes _ := ⟨⟨0, hn⟩, 0, 0, 0, none, []⟩
  loc _ := none
  nextSlot := 0
  heaps _ := HeapRef.empty

/-- Test in `O(1)` whether vertex `u` is currently stored in some heap of the forest. -/
def HeapForest.mem {n : ℕ} {K : Type*} (f : HeapForest n K) (u : Fin n) : Bool :=
  (f.loc u).isSome

theorem HeapForest.mem_eq_isSome {n : ℕ} {K : Type*} (f : HeapForest n K) (u : Fin n) :
    f.mem u = (f.loc u).isSome := by rfl

/-- Update a single slot in the node table. -/
@[expose] def updateNode {n : ℕ} {K : Type*} (nodes : ℕ → Node n K) (s : ℕ) (nd : Node n K) :
    ℕ → Node n K :=
  fun s' ↦ if s' = s then nd else nodes s'

/-- Update a single locator entry. -/
@[expose] def updateLoc {n : ℕ} (loc : Fin n → Option ℕ) (u : Fin n) (val : Option ℕ) :
    Fin n → Option ℕ :=
  fun u' ↦ if u' = u then val else loc u'

/-- Update a single heap reference. -/
@[expose] def updateHeap {n : ℕ} (heaps : Fin n → HeapRef) (h : Fin n) (ref : HeapRef) :
    Fin n → HeapRef :=
  fun h' ↦ if h' = h then ref else heaps h'

@[simp]
theorem updateNode_self {n : ℕ} {K : Type*} (nodes : ℕ → Node n K) (s : ℕ) (nd : Node n K) :
    updateNode nodes s nd s = nd := by simp [updateNode]

@[simp]
theorem updateNode_ne {n : ℕ} {K : Type*} (nodes : ℕ → Node n K) {s s' : ℕ} (h : s' ≠ s)
    (nd : Node n K) : updateNode nodes s nd s' = nodes s' := by simp [updateNode, h]

@[simp]
theorem updateLoc_self {n : ℕ} (loc : Fin n → Option ℕ) (u : Fin n) (val : Option ℕ) :
    updateLoc loc u val u = val := by simp [updateLoc]

@[simp]
theorem updateLoc_ne {n : ℕ} (loc : Fin n → Option ℕ) {u u' : Fin n} (h : u' ≠ u)
    (val : Option ℕ) : updateLoc loc u val u' = loc u' := by simp [updateLoc, h]

@[simp]
theorem updateHeap_self {n : ℕ} (heaps : Fin n → HeapRef) (h : Fin n) (ref : HeapRef) :
    updateHeap heaps h ref h = ref := by simp [updateHeap]

@[simp]
theorem updateHeap_ne {n : ℕ} (heaps : Fin n → HeapRef) {h h' : Fin n} (hne : h' ≠ h)
    (ref : HeapRef) : updateHeap heaps h ref h' = heaps h' := by simp [updateHeap, hne]

/-! ### Inductive binomial tree witness and representation invariants -/

/-- Pure inductive witness for a lazy-tag binomial tree backed by slots in a `HeapForest`. -/
inductive LazyTree (n : ℕ) (K : Type*) where
  | mk (slot : ℕ) (vertex : Fin n) (rawKey : K) (tag : K) (order : ℕ)
      (children : List (LazyTree n K))

namespace LazyTree

variable {n : ℕ} {K : Type*}

/-- Root slot ID of a `LazyTree`. -/
@[expose] def slot : LazyTree n K → ℕ
  | .mk s _ _ _ _ _ => s

/-- Root vertex of a `LazyTree`. -/
@[expose] def vertex : LazyTree n K → Fin n
  | .mk _ v _ _ _ _ => v

/-- Root raw key of a `LazyTree`. -/
@[expose] def rawKey : LazyTree n K → K
  | .mk _ _ rk _ _ _ => rk

/-- Root lazy tag of a `LazyTree`. -/
@[expose] def tag : LazyTree n K → K
  | .mk _ _ _ t _ _ => t

/-- Binomial order of a `LazyTree`. -/
@[expose] def order : LazyTree n K → ℕ
  | .mk _ _ _ _ o _ => o

/-- Immediate children of a `LazyTree`. -/
@[expose] def children : LazyTree n K → List (LazyTree n K)
  | .mk _ _ _ _ _ cs => cs

@[simp] theorem slot_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).slot = s := rfl

@[simp] theorem vertex_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).vertex = v := rfl

@[simp] theorem rawKey_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).rawKey = rk := rfl

@[simp] theorem tag_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).tag = tg := rfl

@[simp] theorem order_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).order = o := rfl

@[simp] theorem children_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).children = cs := rfl

/-- List of all slots in a `LazyTree` (pre-order). -/
def slots : LazyTree n K → List ℕ
  | .mk s _ _ _ _ cs => s :: (cs.map slots).flatten

@[simp]
theorem slots_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).slots = s :: (cs.map slots).flatten := by rw [slots]

theorem slot_mem_slots (t : LazyTree n K) : t.slot ∈ t.slots := by
  cases t; simp

/-- List of all `(vertex, effectiveKey)` entries in a `LazyTree`, given ancestor tag sum `acc`. -/
def entries [Add K] (acc : K) : LazyTree n K → List (Fin n × K)
  | .mk _ v rk t _ cs =>
      let acc' := t + acc
      (v, rk + acc') :: (cs.map (entries acc')).flatten

@[simp]
theorem entries_mk [Add K] (acc : K) (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ)
    (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).entries acc =
      (v, rk + (tg + acc)) :: (cs.map (entries (tg + acc))).flatten := by rw [entries]

/-- List of all vertices in a `LazyTree`. -/
def vertices : LazyTree n K → List (Fin n)
  | .mk _ v _ _ _ cs => v :: (cs.map vertices).flatten

@[simp]
theorem vertices_mk (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).vertices = v :: (cs.map vertices).flatten := by rw [vertices]

theorem vertex_mem_vertices (t : LazyTree n K) : t.vertex ∈ t.vertices := by
  cases t; simp

/-- Number of nodes in a `LazyTree`. -/
def size : LazyTree n K → ℕ
  | .mk _ _ _ _ _ cs => 1 + (cs.map size).sum

theorem length_slots (t : LazyTree n K) : t.slots.length = t.size := by
  match t with
  | .mk s v rk tg ord cs =>
    simp only [slots_mk, size, List.length_cons, List.length_flatten, List.map_map]
    rw [Nat.add_comm 1]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun c _ ↦ length_slots c)

theorem length_vertices (t : LazyTree n K) : t.vertices.length = t.size := by
  match t with
  | .mk s v rk tg ord cs =>
    simp only [vertices_mk, size, List.length_cons, List.length_flatten, List.map_map]
    rw [Nat.add_comm 1]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun c _ ↦ length_vertices c)

theorem map_fst_entries [Add K] (acc : K) (t : LazyTree n K) :
    (t.entries acc).map Prod.fst = t.vertices := by
  match t with
  | .mk s v rk tg ord cs =>
    simp only [entries_mk, vertices_mk, List.map_cons, List.map_flatten, List.map_map]
    congr 2
    exact List.map_congr_left fun c _ ↦ map_fst_entries (tg + acc) c

/-- Shifting the root tag of `t` by `Δ` adds `Δ` to every effective key in `t`. -/
def shiftTag [Add K] (Δ : K) : LazyTree n K → LazyTree n K
  | .mk s v rk t o cs => .mk s v rk (t + Δ) o cs

@[simp]
theorem shiftTag_mk [Add K] (Δ : K) (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ)
    (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).shiftTag Δ = .mk s v rk (tg + Δ) o cs := by rfl

@[simp]
theorem slot_shiftTag [Add K] (Δ : K) (t : LazyTree n K) : (t.shiftTag Δ).slot = t.slot := by
  cases t; rfl

@[simp]
theorem order_shiftTag [Add K] (Δ : K) (t : LazyTree n K) : (t.shiftTag Δ).order = t.order := by
  cases t; rfl

@[simp]
theorem slots_shiftTag [Add K] (Δ : K) (t : LazyTree n K) : (t.shiftTag Δ).slots = t.slots := by
  cases t; simp

@[simp]
theorem vertices_shiftTag [Add K] (Δ : K) (t : LazyTree n K) :
    (t.shiftTag Δ).vertices = t.vertices := by
  cases t; simp

theorem entries_add_acc [AddCommMonoid K] (acc Δ : K) (t : LazyTree n K) :
    t.entries (acc + Δ) = (t.entries acc).map (fun p ↦ (p.1, p.2 + Δ)) := by
  match t with
  | .mk s v rk tg ord cs =>
    simp only [entries_mk, List.map_cons, List.map_flatten, List.map_map]
    have h1 : rk + (tg + (acc + Δ)) = rk + (tg + acc) + Δ := by ac_rfl
    rw [h1]
    congr 2
    refine List.map_congr_left fun c _ ↦ ?_
    have h2 : tg + (acc + Δ) = (tg + acc) + Δ := by ac_rfl
    rw [h2]
    exact entries_add_acc (tg + acc) Δ c

theorem entries_shiftTag [AddCommMonoid K] (acc Δ : K) (t : LazyTree n K) :
    (t.shiftTag Δ).entries acc = (t.entries acc).map (fun p ↦ (p.1, p.2 + Δ)) := by
  cases t with
  | mk s v rk tg ord cs =>
    simp only [shiftTag_mk, entries_mk, List.map_cons, List.map_flatten, List.map_map]
    have h1 : rk + (tg + Δ + acc) = rk + (tg + acc) + Δ := by ac_rfl
    rw [h1]
    congr 2
    refine List.map_congr_left fun c _ ↦ ?_
    have h2 : tg + Δ + acc = (tg + acc) + Δ := by ac_rfl
    rw [h2]
    exact entries_add_acc (tg + acc) Δ c

/-- Expected child orders for a binomial tree of order `k`: `[k - 1, k - 2, ..., 0]`. -/
def expectedChildOrders : ℕ → List ℕ
  | 0 => []
  | k + 1 => k :: expectedChildOrders k

@[simp]
theorem expectedChildOrders_zero : expectedChildOrders 0 = [] := by rfl

@[simp]
theorem expectedChildOrders_succ (k : ℕ) :
    expectedChildOrders (k + 1) = k :: expectedChildOrders k := by rfl

theorem length_expectedChildOrders (k : ℕ) : (expectedChildOrders k).length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

theorem expectedChildOrders_reverse_pairwise (k : ℕ) :
    (expectedChildOrders k).reverse.Pairwise (· < ·) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [expectedChildOrders_succ, List.reverse_cons, List.pairwise_append,
      List.pairwise_singleton, List.mem_singleton, forall_eq]
    refine ⟨ih, trivial, fun m hm ↦ ?_⟩
    rw [List.mem_reverse] at hm
    clear ih
    induction k with
    | zero => simp at hm
    | succ j ihj =>
      rcases List.mem_cons.mp hm with rfl | htail
      · omega
      · have := ihj htail; omega

/-- Structural binomial-tree shape invariant: children have exact orders `[k-1, ..., 0]` and
are recursively binomial trees. -/
def IsBinomial : LazyTree n K → Prop
  | .mk _ _ _ _ o cs =>
      cs.map order = expectedChildOrders o ∧ ∀ c ∈ cs, IsBinomial c

theorem isBinomial_mk_iff {s : ℕ} {v : Fin n} {rk tg : K} {o : ℕ} {cs : List (LazyTree n K)} :
    (LazyTree.mk s v rk tg o cs).IsBinomial ↔
      cs.map order = expectedChildOrders o ∧ ∀ c ∈ cs, c.IsBinomial := by rw [IsBinomial]

theorem IsBinomial.shiftTag [Add K] (Δ : K) {t : LazyTree n K} (h : t.IsBinomial) :
    (t.shiftTag Δ).IsBinomial := by
  cases t; simpa [shiftTag_mk, isBinomial_mk_iff] using h

private theorem sum_two_pow_expectedChildOrders (o : ℕ) :
    1 + ((expectedChildOrders o).map (2 ^ ·)).sum = 2 ^ o := by
  induction o with
  | zero => simp
  | succ k ih =>
    simp only [expectedChildOrders_succ, List.map_cons, List.sum_cons]
    have : 1 + (2 ^ k + ((expectedChildOrders k).map (2 ^ ·)).sum) =
        2 ^ k + (1 + ((expectedChildOrders k).map (2 ^ ·)).sum) := by omega
    rw [this, ih, pow_succ]
    omega

/-- Every binomial tree of order `k` has exactly `2^k` nodes. -/
theorem IsBinomial.size_eq_two_pow : ∀ {t : LazyTree n K}, t.IsBinomial → t.size = 2 ^ t.order
  | .mk _ _ _ _ o cs, h => by
    obtain ⟨hords, hrec⟩ := isBinomial_mk_iff.mp h
    simp only [size, order]
    have hmap : cs.map size = (expectedChildOrders o).map (2 ^ ·) := by
      rw [← hords, List.map_map]
      exact List.map_congr_left fun c hc ↦ IsBinomial.size_eq_two_pow (hrec c hc)
    rw [hmap]
    exact sum_two_pow_expectedChildOrders o

/-- Exact match between a `LazyTree` and the concrete node table `nodes`, given parent slot
`parentOpt`. -/
def Represents (nodes : ℕ → Node n K) (parentOpt : Option ℕ) : LazyTree n K → Prop
  | .mk s v rk t o cs =>
      nodes s = ⟨v, rk, t, o, parentOpt, cs.map slot⟩ ∧
      ∀ c ∈ cs, Represents nodes (some s) c

theorem represents_mk_iff {nodes : ℕ → Node n K} {p : Option ℕ}
    {s : ℕ} {v : Fin n} {rk tg : K} {o : ℕ} {cs : List (LazyTree n K)} :
    (LazyTree.mk s v rk tg o cs).Represents nodes p ↔
      nodes s = ⟨v, rk, tg, o, p, cs.map slot⟩ ∧
        ∀ c ∈ cs, c.Represents nodes (some s) := by rw [Represents]

theorem Represents.root_eq {nodes : ℕ → Node n K} {p : Option ℕ} {t : LazyTree n K}
    (h : t.Represents nodes p) :
    nodes t.slot = ⟨t.vertex, t.rawKey, t.tag, t.order, p, t.children.map slot⟩ := by
  cases t; exact (represents_mk_iff.mp h).1

/-- Effective key of the root of `t` under ancestor tag sum `acc`. -/
@[expose] def rootEffKey [Add K] (acc : K) (t : LazyTree n K) : K :=
  t.rawKey + (t.tag + acc)

@[simp]
theorem rootEffKey_mk [Add K] (acc : K) (s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ)
    (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).rootEffKey acc = rk + (tg + acc) := rfl

theorem rootEffKey_zero [AddZeroClass K] (t : LazyTree n K) :
    t.rootEffKey 0 = t.rawKey + t.tag := by
  simp [rootEffKey]

theorem root_mem_entries [Add K] (acc : K) (t : LazyTree n K) :
    (t.vertex, t.rootEffKey acc) ∈ t.entries acc := by
  cases t; simp [rootEffKey]

/-- Min-heap ordering on effective keys under ancestor tag sum `acc`. -/
def IsMinHeap [Add K] [LE K] (acc : K) : LazyTree n K → Prop
  | .mk _ _ rk t _ cs =>
      let acc' := t + acc
      ∀ c ∈ cs, rk + acc' ≤ c.rootEffKey acc' ∧ c.IsMinHeap acc'

theorem isMinHeap_mk_iff [Add K] [LE K] {acc : K} {s : ℕ} {v : Fin n} {rk tg : K} {o : ℕ}
    {cs : List (LazyTree n K)} :
    (LazyTree.mk s v rk tg o cs).IsMinHeap acc ↔
      ∀ c ∈ cs, rk + (tg + acc) ≤ c.rootEffKey (tg + acc) ∧ c.IsMinHeap (tg + acc) := by
  rw [IsMinHeap]

/-- The root of a valid min-heap binomial tree has effective key `≤` every entry in the tree. -/
theorem IsMinHeap.root_le_of_mem_entries [Add K] [Preorder K] {acc : K} {t : LazyTree n K}
    (hh : t.IsMinHeap acc) {u : Fin n} {k : K} (hmem : (u, k) ∈ t.entries acc) :
    t.rootEffKey acc ≤ k := by
  match t with
  | .mk s v rk tg ord cs =>
    rw [isMinHeap_mk_iff] at hh
    simp only [entries_mk, List.mem_cons, Prod.mk.injEq, List.mem_flatten, List.mem_map] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨l, ⟨c, hc_mem, rfl⟩, huk⟩
    · exact le_rfl
    · obtain ⟨hle, hch⟩ := hh c hc_mem
      exact le_trans hle (IsMinHeap.root_le_of_mem_entries hch huk)

/-- Shifting `acc` preserves `IsMinHeap`. -/
theorem IsMinHeap.shift_acc [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {acc : K} (Δ : K) {t : LazyTree n K} (hh : t.IsMinHeap acc) :
    t.IsMinHeap (acc + Δ) := by
  match t with
  | .mk s v rk tg ord cs =>
    rw [isMinHeap_mk_iff] at hh ⊢
    intro c hc
    obtain ⟨hle, hch⟩ := hh c hc
    have hacc : tg + (acc + Δ) = (tg + acc) + Δ := by ac_rfl
    rw [hacc]
    refine ⟨?_, IsMinHeap.shift_acc Δ hch⟩
    simp only [rootEffKey] at hle ⊢
    have h1 : rk + (tg + acc + Δ) = (rk + (tg + acc)) + Δ := by ac_rfl
    have h2 : c.rawKey + (c.tag + (tg + acc + Δ)) =
        (c.rawKey + (c.tag + (tg + acc))) + Δ := by ac_rfl
    rw [h1, h2]
    gcongr

/-- Shifting the root tag preserves `IsMinHeap`. -/
theorem IsMinHeap.shiftTag [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {acc : K} (Δ : K) {t : LazyTree n K} (hh : t.IsMinHeap acc) :
    (t.shiftTag Δ).IsMinHeap acc := by
  cases t with
  | mk s v rk tg ord cs =>
    rw [shiftTag_mk, isMinHeap_mk_iff]
    rw [isMinHeap_mk_iff] at hh
    intro c hc
    obtain ⟨hle, hch⟩ := hh c hc
    have hacc : tg + Δ + acc = (tg + acc) + Δ := by ac_rfl
    rw [hacc]
    refine ⟨?_, IsMinHeap.shift_acc Δ hch⟩
    simp only [rootEffKey] at hle ⊢
    have h1 : rk + (tg + acc + Δ) = (rk + (tg + acc)) + Δ := by ac_rfl
    have h2 : c.rawKey + (c.tag + (tg + acc + Δ)) =
        (c.rawKey + (c.tag + (tg + acc))) + Δ := by ac_rfl
    rw [h1, h2]
    gcongr

/-- `Represents` is invariant under updates to slots outside `t.slots`. -/
theorem Represents.of_agree {nodes₁ nodes₂ : ℕ → Node n K} {parentOpt : Option ℕ}
    {t : LazyTree n K} (hrep : t.Represents nodes₁ parentOpt)
    (hagree : ∀ s ∈ t.slots, nodes₂ s = nodes₁ s) :
    t.Represents nodes₂ parentOpt := by
  match t with
  | .mk s v rk tg ord cs =>
    rw [represents_mk_iff] at hrep ⊢
    refine ⟨(hagree s (by simp)).trans hrep.1, fun c hc ↦ ?_⟩
    refine Represents.of_agree (hrep.2 c hc) fun s' hs' ↦ hagree s' ?_
    simp only [slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
    exact Or.inr ⟨c.slots, ⟨c, hc, rfl⟩, hs'⟩

/-- Every slot in a represented tree stores a vertex in `t.vertices`. -/
theorem Represents.vertex_mem_of_mem_slots {nodes : ℕ → Node n K} {p : Option ℕ}
    {t : LazyTree n K} (hrep : t.Represents nodes p) {s : ℕ} (hs : s ∈ t.slots) :
    (nodes s).vertex ∈ t.vertices := by
  match t with
  | .mk s0 v rk tg ord cs =>
    rw [represents_mk_iff] at hrep
    simp only [slots_mk, List.mem_cons, List.mem_flatten, List.mem_map] at hs
    simp only [vertices_mk, List.mem_cons, List.mem_flatten, List.mem_map]
    rcases hs with rfl | ⟨_, ⟨c, hc, rfl⟩, hsc⟩
    · exact Or.inl (by rw [hrep.1])
    · exact Or.inr ⟨c.vertices, ⟨c, hc, rfl⟩,
        Represents.vertex_mem_of_mem_slots (hrep.2 c hc) hsc⟩

/-- Every vertex in `t.vertices` sits at some slot `s ∈ t.slots` with `(nodes s).vertex = u`. -/
theorem Represents.exists_slot_of_mem_vertices {nodes : ℕ → Node n K} {p : Option ℕ}
    {t : LazyTree n K} (hrep : t.Represents nodes p) {u : Fin n} (hu : u ∈ t.vertices) :
    ∃ s ∈ t.slots, (nodes s).vertex = u := by
  match t with
  | .mk s0 v rk tg ord cs =>
    rw [represents_mk_iff] at hrep
    simp only [vertices_mk, List.mem_cons, List.mem_flatten, List.mem_map] at hu
    rcases hu with rfl | ⟨_, ⟨c, hc, rfl⟩, huc⟩
    · exact ⟨s0, by simp, by rw [hrep.1]⟩
    · obtain ⟨s, hs, hvu⟩ := Represents.exists_slot_of_mem_vertices (hrep.2 c hc) huc
      refine ⟨s, ?_, hvu⟩
      simp only [slots_mk, List.mem_cons, List.mem_flatten, List.mem_map]
      exact Or.inr ⟨c.slots, ⟨c, hc, rfl⟩, hs⟩

/-- Depth of a slot inside a `LazyTree` (`0` at root). -/
def slotDepth (target : ℕ) : LazyTree n K → Option ℕ
  | .mk s _ _ _ _ cs =>
      if s = target then some 0
      else (cs.attach.findSome? fun ⟨c, _⟩ ↦ slotDepth target c).map (· + 1)

theorem slotDepth_mk (target s : ℕ) (v : Fin n) (rk tg : K) (o : ℕ) (cs : List (LazyTree n K)) :
    (LazyTree.mk s v rk tg o cs).slotDepth target =
      if s = target then some 0
      else (cs.attach.findSome? fun ⟨c, _⟩ ↦ slotDepth target c).map (· + 1) := by
  rw [slotDepth]

private theorem lt_of_mem_expectedChildOrders {o m : ℕ}
    (h : m ∈ expectedChildOrders o) : m < o := by
  induction o with
  | zero => cases h
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | htail
    · omega
    · have := ih htail; omega

theorem slotDepth_le_order {t : LazyTree n K} (hbin : t.IsBinomial) {s d : ℕ}
    (hd : t.slotDepth s = some d) : d ≤ t.order := by
  match t with
  | .mk s0 v rk tg o cs =>
    obtain ⟨hords, hrec⟩ := isBinomial_mk_iff.mp hbin
    unfold slotDepth at hd
    simp only [order]
    by_cases h : s0 = s
    · simp only [h, ↓reduceIte, Option.some.injEq] at hd
      omega
    · simp only [h, ↓reduceIte, Option.map_eq_some_iff] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      obtain ⟨_, ⟨c, hc_mem⟩, _, _, hc_d, _⟩ := List.findSome?_eq_some_iff.mp hd'
      have hle_c : d' ≤ c.order := slotDepth_le_order (hrec c hc_mem) hc_d
      have hord_lt : c.order < o :=
        lt_of_mem_expectedChildOrders (hords ▸ List.mem_map_of_mem hc_mem)
      omega

theorem mem_slots_iff_exists_slotDepth {t : LazyTree n K} {s : ℕ} :
    s ∈ t.slots ↔ ∃ d, t.slotDepth s = some d := by
  match t with
  | .mk s0 v rk tg o cs =>
    unfold slotDepth
    rw [slots_mk]
    by_cases h : s0 = s
    · subst h
      simp
    · have hne : s ≠ s0 := Ne.symm h
      simp only [List.mem_cons, hne, false_or, h, ↓reduceIte, List.mem_flatten, List.mem_map,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨c, hc_mem, rfl⟩, hs_in⟩
        obtain ⟨d, hd⟩ := mem_slots_iff_exists_slotDepth.mp hs_in
        have hne_none : (cs.attach.findSome? fun ⟨c', _⟩ ↦ slotDepth s c') ≠ none := by
          intro hnone
          have h0 := List.findSome?_eq_none_iff.mp hnone ⟨c, hc_mem⟩ (List.mem_attach _ _)
          simp [hd] at h0
        obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp hne_none
        exact ⟨d' + 1, d', hd', rfl⟩
      · rintro ⟨_, d', hd', _⟩
        obtain ⟨_, ⟨c, hc_mem⟩, _, _, hc_d, _⟩ := List.findSome?_eq_some_iff.mp hd'
        exact ⟨c.slots, ⟨c, hc_mem, rfl⟩, mem_slots_iff_exists_slotDepth.mpr ⟨d', hc_d⟩⟩

end LazyTree

/-! ### Forest validity invariant and abstract map view -/

/-- Strictly increasing binomial orders on a list of trees. -/
def OrdersStrictInc {n : ℕ} {K : Type*} (ts : List (LazyTree n K)) : Prop :=
  (ts.map LazyTree.order).Pairwise (· < ·)

theorem ordersStrictInc_iff {n : ℕ} {K : Type*} (ts : List (LazyTree n K)) :
    OrdersStrictInc ts ↔ (ts.map LazyTree.order).Pairwise (· < ·) := by rfl

theorem ordersStrictInc_nil {n : ℕ} {K : Type*} :
    OrdersStrictInc ([] : List (LazyTree n K)) :=
  List.Pairwise.nil

theorem ordersStrictInc_singleton {n : ℕ} {K : Type*} (t : LazyTree n K) :
    OrdersStrictInc [t] := by
  rw [ordersStrictInc_iff]
  simp

theorem ordersStrictInc_cons_iff {n : ℕ} {K : Type*} {t : LazyTree n K} {ts : List (LazyTree n K)} :
    OrdersStrictInc (t :: ts) ↔ (∀ t' ∈ ts, t.order < t'.order) ∧ OrdersStrictInc ts := by
  rw [ordersStrictInc_iff, ordersStrictInc_iff, List.map_cons, List.pairwise_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t' ht' ↦ h1 t'.order (List.mem_map_of_mem ht'), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun o ho ↦ ?_, h2⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ho
    exact h1 t' ht'

/-- A valid heap witness `ts` for a single `HeapRef` inside `nodes`. -/
structure ValidHeap {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    (nodes : ℕ → Node n K) (ref : HeapRef) (ts : List (LazyTree n K)) : Prop where
  /-- Root list matches tree root slots. -/
  roots_eq : ref.roots = ts.map LazyTree.slot
  /-- Binomial orders of root trees are strictly increasing. -/
  strictInc : OrdersStrictInc ts
  /-- Each tree is a valid binomial tree represented in `nodes` and satisfying min-heap order. -/
  trees_valid : ∀ t ∈ ts, t.IsBinomial ∧ t.Represents nodes none ∧ t.IsMinHeap 0
  /-- Cached `minRoot` attains the minimum root effective key when nonempty, and is `none` iff
  empty. -/
  minRoot_spec : match ref.minRoot with
    | none => ts = []
    | some mr =>
        ∃ t ∈ ts, t.slot = mr ∧ ∀ t' ∈ ts, t.rootEffKey 0 ≤ t'.rootEffKey 0

/-- Full forest invariant for `HeapForest n K` paired with a witness tree family `trees`. -/
structure ValidForest {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    (f : HeapForest n K) (trees : Fin n → List (LazyTree n K)) : Prop where
  /-- Every heap `h` is validly represented by `trees h`. -/
  validHeap : ∀ h : Fin n, ValidHeap f.nodes (f.heaps h) (trees h)
  /-- All slots across all trees in all heaps are pairwise distinct. -/
  nodup_slots : (((List.finRange n).flatMap trees).flatMap LazyTree.slots).Nodup
  /-- All vertices across all trees in all heaps are pairwise distinct. -/
  nodup_vertices : (((List.finRange n).flatMap trees).flatMap LazyTree.vertices).Nodup
  /-- All active slots are strictly below `nextSlot`. -/
  slot_lt_nextSlot : ∀ s ∈ ((List.finRange n).flatMap trees).flatMap LazyTree.slots,
    s < f.nextSlot
  /-- Exact locator correspondence `f.loc u = some s`. -/
  loc_iff : ∀ (u : Fin n) (s : ℕ), f.loc u = some s ↔
    ∃ h : Fin n, ∃ t ∈ trees h, s ∈ t.slots ∧ (f.nodes s).vertex = u

/-- Abstract key-value map of heap `h` given tree witness `trees`. -/
def heapMap {n : ℕ} {K : Type*} [AddCommMonoid K] (trees : Fin n → List (LazyTree n K))
    (h : Fin n) (u : Fin n) : Option K :=
  ((trees h).flatMap (LazyTree.entries 0)).lookup u

theorem heapMap_congr {n : ℕ} {K : Type*} [AddCommMonoid K]
    {trees₁ trees₂ : Fin n → List (LazyTree n K)} {h : Fin n} (heq : trees₁ h = trees₂ h)
    (u : Fin n) :
    heapMap trees₁ h u = heapMap trees₂ h u := by
  simp [heapMap, heq]

/-- Existential forest validity predicate hiding the internal `LazyTree` witnesses behind the
abstract partial-map family `m : Fin n → Fin n → Option K`. -/
def IsValidForest {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    (f : HeapForest n K) (m : Fin n → Fin n → Option K) : Prop :=
  ∃ trees : Fin n → List (LazyTree n K), ValidForest f trees ∧ ∀ h u, heapMap trees h u = m h u

theorem isValidForest_iff {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {m : Fin n → Fin n → Option K} :
    IsValidForest f m ↔
      ∃ trees : Fin n → List (LazyTree n K),
        ValidForest f trees ∧ ∀ h u, heapMap trees h u = m h u := by rfl

/-- Under pairwise-distinct first components, `List.lookup` equals `some k` iff `(u, k) ∈ l`. -/
theorem list_lookup_eq_some_iff {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {u : α} {k : β} :
    l.lookup u = some k ↔ (u, k) ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha_not, htl_nd⟩ := hnd
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases hau : u = a
    · subst hau
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (rfl | hmem)
        · rfl
        · exact (ha_not (List.mem_map.mpr ⟨(u, k), hmem, rfl⟩)).elim
    · have hbeq : (u == a) = false := beq_false_of_ne hau
      rw [hbeq, ih htl_nd]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (fun ⟨heq, _⟩ ↦ hau heq)⟩

theorem ValidForest.nodup_heap_vertices {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {trees : Fin n → List (LazyTree n K)}
    (hv : ValidForest f trees) (h : Fin n) :
    ((trees h).flatMap LazyTree.vertices).Nodup := by
  have hflat : ((List.finRange n).flatMap fun h' ↦ (trees h').flatMap LazyTree.vertices).Nodup := by
    simpa [List.flatMap_assoc] using hv.nodup_vertices
  exact (List.nodup_flatMap.mp hflat).1 h (List.mem_finRange h)

/-- In a valid forest, `heapMap trees h u = some k` iff `(u, k)` is an entry of some tree in
`trees h`. -/
theorem ValidForest.heapMap_eq_some_iff {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {trees : Fin n → List (LazyTree n K)}
    (hv : ValidForest f trees) {h u : Fin n} {k : K} :
    heapMap trees h u = some k ↔ ∃ t ∈ trees h, (u, k) ∈ t.entries 0 := by
  unfold heapMap
  have hmap_fst : (((trees h).flatMap (LazyTree.entries 0)).map Prod.fst) =
      (trees h).flatMap LazyTree.vertices := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t _ ↦ ?_
    exact LazyTree.map_fst_entries 0 t
  rw [list_lookup_eq_some_iff (hmap_fst ▸ hv.nodup_heap_vertices h), List.mem_flatMap]

theorem ValidForest.heapMap_eq_none_iff {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {trees : Fin n → List (LazyTree n K)}
    (hv : ValidForest f trees) {h u : Fin n} :
    heapMap trees h u = none ↔ ∀ t ∈ trees h, u ∉ t.vertices := by
  constructor
  · intro hnone t ht hu
    rw [← LazyTree.map_fst_entries 0 t, List.mem_map] at hu
    obtain ⟨⟨u', k⟩, huk, rfl⟩ := hu
    have hsome := hv.heapMap_eq_some_iff.mpr ⟨t, ht, huk⟩
    simp [hnone] at hsome
  · intro hnot
    cases hval : heapMap trees h u with
    | none => rfl
    | some k =>
      obtain ⟨t, ht, huk⟩ := hv.heapMap_eq_some_iff.mp hval
      have hu : u ∈ t.vertices := by
        rw [← LazyTree.map_fst_entries 0 t]
        exact List.mem_map.mpr ⟨(u, k), huk, rfl⟩
      exact (hnot t ht hu).elim

/-- Every tree in a valid forest has order at most `Nat.log 2 n`. -/
theorem ValidForest.order_le_log {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {trees : Fin n → List (LazyTree n K)}
    (hv : ValidForest f trees) {h : Fin n} {t : LazyTree n K} (ht : t ∈ trees h) :
    t.order ≤ Nat.log 2 n := by
  have hbin : t.IsBinomial := ((hv.validHeap h).trees_valid t ht).1
  have hnd : t.vertices.Nodup := by
    have ht_all : t ∈ (List.finRange n).flatMap trees :=
      List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ht⟩
    exact (List.nodup_flatMap.mp hv.nodup_vertices).1 t ht_all
  have hlen : t.vertices.length ≤ n := by
    have hcard : t.vertices.toFinset.card ≤ Fintype.card (Fin n) :=
      Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hcard
    exact hcard
  rw [LazyTree.length_vertices, hbin.size_eq_two_pow] at hlen
  exact Nat.le_log_of_pow_le (by omega) hlen

/-- Every strictly-increasing-order list of trees with bounded order has length
`≤ Nat.log 2 n + 1`. -/
theorem length_le_log_add_one_of_ordersStrictInc {n : ℕ} {K : Type*}
    {ts : List (LazyTree n K)} (hinc : OrdersStrictInc ts)
    (hbound : ∀ t ∈ ts, t.order ≤ Nat.log 2 n) :
    ts.length ≤ Nat.log 2 n + 1 := by
  have hnd : (ts.map LazyTree.order).Nodup := (ordersStrictInc_iff ts |>.mp hinc).imp ne_of_lt
  have hsub : (ts.map LazyTree.order).toFinset ⊆ Finset.range (Nat.log 2 n + 1) := by
    intro o ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound t ht))
  calc ts.length = (ts.map LazyTree.order).length := (List.length_map _).symm
    _ = (ts.map LazyTree.order).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range (Nat.log 2 n + 1)).card := Finset.card_le_card hsub
    _ = Nat.log 2 n + 1 := Finset.card_range _

/-- In a valid forest, every heap has at most `Nat.log 2 n + 1` roots. -/
theorem ValidForest.roots_length_le {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {trees : Fin n → List (LazyTree n K)}
    (hv : ValidForest f trees) (h : Fin n) :
    (f.heaps h).roots.length ≤ Nat.log 2 n + 1 := by
  rw [(hv.validHeap h).roots_eq, List.length_map]
  exact length_le_log_add_one_of_ordersStrictInc (hv.validHeap h).strictInc
    (fun t ht ↦ hv.order_le_log ht)

/-- An empty forest is valid with empty tree lists. -/
theorem validForest_empty {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K] (hn : 0 < n) :
    ValidForest (HeapForest.empty (K := K) hn) (fun _ ↦ []) := by
  have hnil : (List.finRange n).flatMap (fun _ ↦ ([] : List (LazyTree n K))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  refine ⟨fun h ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [HeapForest.empty, HeapRef.empty], List.Pairwise.nil,
      (fun _ hc ↦ nomatch hc), by simp [HeapForest.empty, HeapRef.empty]⟩
  · simp [hnil]
  · simp [hnil]
  · simp [hnil]
  · intro u s
    simp [HeapForest.empty]

/-- An empty forest satisfies `IsValidForest` with the identically `none` map. -/
theorem isValidForest_empty {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K] (hn : 0 < n) :
    IsValidForest (HeapForest.empty (K := K) hn) (fun _ _ ↦ none) :=
  ⟨fun _ ↦ [], validForest_empty hn, fun _ _ ↦ rfl⟩

/-- `f.mem u = true` iff `u` is present in some heap of `f`. -/
theorem isValidForest_mem_iff {n : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    {f : HeapForest n K} {m : Fin n → Fin n → Option K}
    (hv : IsValidForest f m) (u : Fin n) :
    f.mem u = true ↔ ∃ h k, m h u = some k := by
  obtain ⟨trees, hvf, hm⟩ := hv
  rw [HeapForest.mem_eq_isSome, Option.isSome_iff_exists]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h, t, ht, hs_in, hvu⟩ := (hvf.loc_iff u s).mp hs
    have hrep := ((hvf.validHeap h).trees_valid t ht).2.1
    have hu_v : u ∈ t.vertices := hvu ▸ hrep.vertex_mem_of_mem_slots hs_in
    rw [← LazyTree.map_fst_entries 0 t, List.mem_map] at hu_v
    obtain ⟨⟨u', k⟩, huk, rfl⟩ := hu_v
    exact ⟨h, k, (hm h u').symm.trans (hvf.heapMap_eq_some_iff.mpr ⟨t, ht, huk⟩)⟩
  · rintro ⟨h, k, hmu⟩
    obtain ⟨t, ht, huk⟩ := hvf.heapMap_eq_some_iff.mp ((hm h u).trans hmu)
    have hu_v : u ∈ t.vertices := by
      rw [← LazyTree.map_fst_entries 0 t]
      exact List.mem_map.mpr ⟨(u, k), huk, rfl⟩
    have hrep := ((hvf.validHeap h).trees_valid t ht).2.1
    obtain ⟨s, hs_in, hvu⟩ := hrep.exists_slot_of_mem_vertices hu_v
    exact ⟨s, (hvf.loc_iff u s).mpr ⟨h, t, ht, hs_in, hvu⟩⟩

end Papers.arxiv_2503_11526.BinomialHeap
