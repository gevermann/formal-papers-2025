module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Query-Driven Space-Efficient Range Searching

This module defines the mathematical objects from *A Query-Driven Approach to Space-Efficient
Range Searching* (Dimitris Fotakis, Andreas Kalavas, Ioannis Psarros, `arXiv:2502.13653`):

- Section 2: metric rings/annuli, doubling constants, partition trees,
  stabbing predicates, visiting numbers $\zeta(T, q)$, empirical means $\mu_f(\vec{x})$, and the
  relative-deviation metric $d_\eta(r, s) = |r - s| / (\eta + r + s)$.
- Section 3: graph and path stabbing numbers $\sigma(G, q)$ and $\sigma(\Pi, q)$.
- Section 4: ring separators $\varrho(p, r_s)$, ring trees, recursive query search
  (Algorithm 2), space complexity, and $(\alpha, r)$-sparse distributions.

## Main definitions

- `Papers.arxiv_2502_13653.stabs`, `edgeStabbed`, `graphStabbingNumber`, `pathStabbingNumber`
- `Papers.arxiv_2502_13653.PartitionTree`, `PartitionTree.visitingNumber`
- `Papers.arxiv_2502_13653.empiricalMean`, `dEta`, `HasDoublingBound`, `doublingConst`
- `Papers.arxiv_2502_13653.RingSeparator`, `RingTree`, `RingTree.query`, `RingTree.queryNodes`
- `Papers.arxiv_2502_13653.IsSparseMeasure`, `IsSparsePDF`
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_13653

/-! ### Section 2: Relative-Deviation Metric and Empirical Mean -/

/-- The empirical mean `m⁻¹ ∑_{i=1}^m f(x_i)` of a Boolean indicator `f : X → Bool` on a sample
`x : Fin m → X` (Section 2, `main.tex:172`). -/
noncomputable def empiricalMean {X : Type*} {m : ℕ} (f : X → Bool) (x : Fin m → X) : ℝ :=
  ((Finset.univ.filter fun i : Fin m => f (x i) = true).card : ℝ) / m

/-- Equation lemma for `empiricalMean`. -/
lemma empiricalMean_eq {X : Type*} {m : ℕ} (f : X → Bool) (x : Fin m → X) :
    empiricalMean f x = ((Finset.univ.filter fun i : Fin m => f (x i) = true).card : ℝ) / m := by
  unfold empiricalMean; rfl

/-- The relative-deviation metric `d_η(r, s) = |r - s| / (η + r + s)` for `η > 0`, `r, s ≥ 0`
(Section 2, `main.tex:172`). -/
noncomputable def dEta (η r s : ℝ) : ℝ :=
  |r - s| / (η + r + s)

/-- Equation lemma for `dEta`. -/
lemma dEta_eq (η r s : ℝ) : dEta η r s = |r - s| / (η + r + s) := by
  unfold dEta; rfl

/-- Empirical mean of a Boolean function is nonnegative. -/
lemma empiricalMean_nonneg {X : Type*} {m : ℕ} (f : X → Bool) (x : Fin m → X) :
    0 ≤ empiricalMean f x := by
  unfold empiricalMean
  positivity

/-- Empirical mean of a Boolean function is at most `1`. -/
lemma empiricalMean_le_one {X : Type*} {m : ℕ} (f : X → Bool) (x : Fin m → X) :
    empiricalMean f x ≤ 1 := by
  unfold empiricalMean
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.2 hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Symmetry of the relative-deviation metric `d_η`. -/
lemma dEta_symm (η r s : ℝ) : dEta η r s = dEta η s r := by
  unfold dEta
  rw [abs_sub_comm, show η + r + s = η + s + r by ring]

/-- Nonnegativity of `d_η(r, s)` for `η > 0` and `r, s ≥ 0`. -/
lemma dEta_nonneg {η r s : ℝ} (hη : 0 < η) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ dEta η r s := by
  unfold dEta
  exact div_nonneg (abs_nonneg _) (by linarith)

/-- Multiplicative characterization of `d_η(r, s) ≤ ε`. -/
lemma dEta_le_iff {η r s ε : ℝ} (hpos : 0 < η + r + s) :
    dEta η r s ≤ ε ↔ |r - s| ≤ ε * (η + r + s) := by
  unfold dEta
  exact div_le_iff₀ hpos

/-! ### Section 2 & 3: Stabbing, Graphs, Spanning Paths, and Partition Trees -/

/-- A query range `q : Set α` *stabs* a set `S : Set α` if `S ∩ q ≠ ∅` and `S ∩ q ≠ S`,
equivalently `S` meets both `q` and `qᶜ` (Section 2, `main.tex:134`). -/
def stabs {α : Type*} (S q : Set α) : Prop :=
  (S ∩ q).Nonempty ∧ (S \ q).Nonempty

/-- Characterization of `stabs` in terms of `S ∩ q` and `S \ q`. -/
lemma stabs_iff {α : Type*} (S q : Set α) :
    stabs S q ↔ (S ∩ q).Nonempty ∧ (S \ q).Nonempty := by
  unfold stabs; rfl

/-- Equivalence with the paper's definition `S ∩ q ≠ ∅ ∧ S ∩ q ≠ S`. -/
lemma stabs_iff_inter_ne {α : Type*} (S q : Set α) :
    stabs S q ↔ S ∩ q ≠ ∅ ∧ S ∩ q ≠ S := by
  unfold stabs
  constructor
  · rintro ⟨hne, ⟨x, hxS, hxq⟩⟩
    refine ⟨hne.ne_empty, fun h => ?_⟩
    have hx : x ∈ S ∩ q := h.symm ▸ hxS
    exact hxq hx.2
  · rintro ⟨hne, hneS⟩
    refine ⟨Set.nonempty_iff_ne_empty.2 hne, ?_⟩
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hneS (Set.inter_eq_left.2 h)

/-- Monotonicity of stabbing with respect to set inclusion. -/
lemma stabs_mono {α : Type*} {S T q : Set α} (hST : S ⊆ T) (hS : stabs S q) : stabs T q :=
  ⟨hS.1.mono (Set.inter_subset_inter_left q hST), hS.2.mono (Set.sdiff_subset_sdiff_left hST)⟩

/-- No singleton set is stabbed by any query range. -/
lemma not_stabs_singleton {α : Type*} (x : α) (q : Set α) : ¬ stabs ({x} : Set α) q := by
  rintro ⟨⟨a, rfl, haq⟩, ⟨b, rfl, hbq⟩⟩
  exact hbq haq

/-- A query range `q : Set α` stabs an undirected edge `e : Sym2 α` when one endpoint lies in `q`
and the other lies outside `q` (Section 3, `main.tex:212`). -/
def edgeStabbed {α : Type*} (q : Set α) (e : Sym2 α) : Prop :=
  Sym2.lift ⟨fun a b => (a ∈ q ∧ b ∉ q) ∨ (a ∉ q ∧ b ∈ q), fun _ _ => by
    simp [and_comm, or_comm]⟩ e

/-- Evaluation of `edgeStabbed` on an unordered pair `s(a, b)`. -/
@[simp]
lemma edgeStabbed_mk {α : Type*} (q : Set α) (a b : α) :
    edgeStabbed q s(a, b) ↔ (a ∈ q ∧ b ∉ q) ∨ (a ∉ q ∧ b ∈ q) := by
  unfold edgeStabbed
  rfl

/-- An edge `s(a, b)` is stabbed iff the two-point set `{a, b}` is stabbed. -/
lemma edgeStabbed_iff_stabs {α : Type*} (q : Set α) (a b : α) :
    edgeStabbed q s(a, b) ↔ stabs ({a, b} : Set α) q := by
  simp only [edgeStabbed_mk, stabs]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩⟩
    · exact ⟨⟨b, Or.inr rfl, hb⟩, ⟨a, Or.inl rfl, ha⟩⟩
  · rintro ⟨⟨x, hx, hxq⟩, ⟨y, hy, hyq⟩⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd hxq hyq
    · exact Or.inl ⟨hxq, hyq⟩
    · exact Or.inr ⟨hyq, hxq⟩
    · exact absurd hxq hyq

/-- A self-loop `s(a, a)` is never stabbed. -/
lemma not_edgeStabbed_diag {α : Type*} (q : Set α) (a : α) : ¬ edgeStabbed q s(a, a) := by
  simp

/-- The stabbing number `σ(G, q)` of a simple graph `G` on a finite vertex set `V` with respect to
a query range `q : Set V`: the number of edges of `G` stabbed by `q` (Section 3, `main.tex:212`). -/
noncomputable def graphStabbingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : Set V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => edgeStabbed q e).card

/-- Characterization of `graphStabbingNumber` as the cardinality of stabbed edges in
`G.edgeFinset`. -/
lemma graphStabbingNumber_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : Set V) [DecidablePred (edgeStabbed q)] :
    graphStabbingNumber G q = (G.edgeFinset.filter fun e => edgeStabbed q e).card := by
  classical
  unfold graphStabbingNumber
  congr 1
  ext e
  simp

/-- Expressing `graphStabbingNumber` as a sum of edge indicators. -/
lemma graphStabbingNumber_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : Set V) [DecidablePred (edgeStabbed q)] :
    (graphStabbingNumber G q : ℝ) =
      ∑ e ∈ G.edgeFinset, if edgeStabbed q e then (1 : ℝ) else 0 := by
  classical
  unfold graphStabbingNumber
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr (by ext e; simp) fun e _ => ?_
  split_ifs <;> simp

/-- Consecutive unordered edges along a vertex list `π`. -/
def pathEdges {V : Type*} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: pathEdges (b :: rest)

/-- `pathEdges` of the empty list is empty. -/
@[simp]
lemma pathEdges_nil {V : Type*} : pathEdges ([] : List V) = [] := by
  unfold pathEdges; rfl

/-- `pathEdges` of a singleton list is empty. -/
@[simp]
lemma pathEdges_singleton {V : Type*} (a : V) : pathEdges [a] = [] := by
  unfold pathEdges; rfl

/-- Recursive step for `pathEdges` on a list of length at least two. -/
@[simp]
lemma pathEdges_cons_cons {V : Type*} (a b : V) (rest : List V) :
    pathEdges (a :: b :: rest) = s(a, b) :: pathEdges (b :: rest) := by
  conv_lhs => rw [pathEdges]

/-- A list of length `k` has `k - 1` consecutive path edges. -/
lemma length_pathEdges {V : Type*} (l : List V) : (pathEdges l).length = l.length - 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      simp only [pathEdges_cons_cons, List.length_cons, ih]
      omega

/-- The stabbing number `σ(Π, q)` of a vertex sequence (spanning path) `π : List V` with respect
to a query range `q : Set V`: the number of consecutive edges of `π` stabbed by `q`. -/
noncomputable def pathStabbingNumber {V : Type*} (π : List V) (q : Set V) : ℕ := by
  classical
  exact ((pathEdges π).filter fun e => decide (edgeStabbed q e)).length

/-- Characterization of `pathStabbingNumber` via filtered `pathEdges`. -/
lemma pathStabbingNumber_eq {V : Type*} (π : List V) (q : Set V) [DecidablePred (edgeStabbed q)] :
    pathStabbingNumber π q = ((pathEdges π).filter fun e => decide (edgeStabbed q e)).length := by
  classical
  unfold pathStabbingNumber
  congr 1
  refine List.filter_congr fun e _ => ?_
  by_cases h : edgeStabbed q e <;> simp [h]

/-- Empty path has stabbing number `0`. -/
@[simp]
lemma pathStabbingNumber_nil {V : Type*} (q : Set V) :
    pathStabbingNumber ([] : List V) q = 0 := by
  classical
  simp [pathStabbingNumber]

/-- Singleton path has stabbing number `0`. -/
@[simp]
lemma pathStabbingNumber_singleton {V : Type*} (a : V) (q : Set V) :
    pathStabbingNumber [a] q = 0 := by
  classical
  simp [pathStabbingNumber]

/-- Step equation for `pathStabbingNumber` when the leading edge is stabbed. -/
lemma pathStabbingNumber_cons_cons_of_stabbed {V : Type*} {a b : V} {rest : List V} {q : Set V}
    (h : edgeStabbed q s(a, b)) :
    pathStabbingNumber (a :: b :: rest) q = 1 + pathStabbingNumber (b :: rest) q := by
  classical
  unfold pathStabbingNumber
  simp [pathEdges_cons_cons, h, Nat.add_comm]

/-- Step equation for `pathStabbingNumber` when the leading edge is not stabbed. -/
lemma pathStabbingNumber_cons_cons_of_not_stabbed {V : Type*} {a b : V} {rest : List V} {q : Set V}
    (h : ¬ edgeStabbed q s(a, b)) :
    pathStabbingNumber (a :: b :: rest) q = pathStabbingNumber (b :: rest) q := by
  classical
  unfold pathStabbingNumber
  simp [pathEdges_cons_cons, h]

/-- A rooted partition tree on point type `V`, where each leaf holds a single point and each
internal node partitions its point set across its ordered list of child subtrees
(Section 2, `main.tex:134`). -/
inductive PartitionTree (V : Type*) where
  | leaf (x : V) : PartitionTree V
  | node (children : List (PartitionTree V)) : PartitionTree V

namespace PartitionTree

/-- The left-to-right list of points stored at the leaves of a partition tree. -/
def leaves {V : Type*} : PartitionTree V → List V
  | leaf x => [x]
  | node cs => cs.flatMap leaves

/-- Leaves of a single leaf node. -/
@[simp]
lemma leaves_leaf {V : Type*} (x : V) : (leaf x).leaves = [x] := by
  unfold leaves; rfl

/-- Leaves of an internal node. -/
@[simp]
lemma leaves_node {V : Type*} (cs : List (PartitionTree V)) :
    (node cs).leaves = cs.flatMap leaves := by
  unfold leaves; rfl

/-- The subset `P_v ⊆ V` associated with the root of a partition tree. -/
def pointSet {V : Type*} (T : PartitionTree V) : Set V :=
  {x | x ∈ T.leaves}

/-- Set equality characterizing `pointSet`. -/
lemma pointSet_eq {V : Type*} (T : PartitionTree V) : T.pointSet = {x | x ∈ T.leaves} := by
  unfold pointSet; rfl

/-- Membership in `pointSet` is membership in `leaves`. -/
@[simp]
lemma mem_pointSet {V : Type*} {T : PartitionTree V} {x : V} :
    x ∈ T.pointSet ↔ x ∈ T.leaves :=
  Iff.rfl

/-- Every internal node in `T` has at least one child (so no subtree is empty). -/
def HasNonemptyNodes {V : Type*} : PartitionTree V → Prop
  | leaf _ => True
  | node cs => cs ≠ [] ∧ ∀ c ∈ cs, c.HasNonemptyNodes

/-- A leaf vacuously has nonempty internal nodes. -/
lemma hasNonemptyNodes_leaf {V : Type*} (x : V) : (leaf x).HasNonemptyNodes := by
  unfold HasNonemptyNodes; trivial

/-- Nonempty-node characterization for internal nodes. -/
lemma hasNonemptyNodes_node_iff {V : Type*} {cs : List (PartitionTree V)} :
    (node cs).HasNonemptyNodes ↔ cs ≠ [] ∧ ∀ c ∈ cs, c.HasNonemptyNodes := by
  rw [HasNonemptyNodes]

/-- Every internal node in `T` has exactly two children. -/
def IsBinary {V : Type*} : PartitionTree V → Prop
  | leaf _ => True
  | node cs => cs.length = 2 ∧ ∀ c ∈ cs, c.IsBinary

/-- A leaf is binary. -/
lemma isBinary_leaf {V : Type*} (x : V) : (leaf x).IsBinary := by
  unfold IsBinary; trivial

/-- Binary-tree characterization for internal nodes. -/
lemma isBinary_node_iff {V : Type*} {cs : List (PartitionTree V)} :
    (node cs).IsBinary ↔ cs.length = 2 ∧ ∀ c ∈ cs, c.IsBinary := by
  rw [IsBinary]

/-- `T` is a valid partition tree on vertex set `V` when its internal nodes are nonempty and its
leaves partition `V` (every point of `V` appears in exactly one leaf). -/
def IsValidOn {V : Type*} (T : PartitionTree V) : Prop :=
  T.HasNonemptyNodes ∧ T.leaves.Nodup ∧ ∀ x : V, x ∈ T.leaves

/-- Characterization of `IsValidOn`. -/
lemma isValidOn_iff {V : Type*} (T : PartitionTree V) :
    T.IsValidOn ↔ T.HasNonemptyNodes ∧ T.leaves.Nodup ∧ ∀ x : V, x ∈ T.leaves := by
  unfold IsValidOn; rfl

/-- A partition tree with nonempty internal nodes has a nonempty leaf list. -/
lemma leaves_nonempty_of_hasNonemptyNodes {V : Type*} {T : PartitionTree V}
    (hT : T.HasNonemptyNodes) : T.leaves ≠ [] := by
  cases T with
  | leaf x => simp
  | node cs =>
    obtain ⟨hne, hcs⟩ := hasNonemptyNodes_node_iff.1 hT
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      have hc : c.leaves ≠ [] :=
        leaves_nonempty_of_hasNonemptyNodes (hcs c (List.mem_cons_self ..))
      intro h
      simp only [leaves_node, List.flatMap_cons, List.append_eq_nil_iff] at h
      exact hc h.1

/-- Total number of nodes (internal and leaf) in a partition tree. -/
def numNodes {V : Type*} : PartitionTree V → ℕ
  | leaf _ => 1
  | node cs => 1 + (cs.map numNodes).sum

/-- Number of nodes of a leaf is `1`. -/
@[simp]
lemma numNodes_leaf {V : Type*} (x : V) : (leaf x).numNodes = 1 := by
  unfold numNodes; rfl

/-- Number of nodes of an internal node. -/
@[simp]
lemma numNodes_node {V : Type*} (cs : List (PartitionTree V)) :
    (node cs).numNodes = 1 + (cs.map numNodes).sum := by
  unfold numNodes; rfl

/-- The visiting number `ζ(T, q)` of a partition tree `T` on query range `q`: the number of nodes
in `T` which are either the root or whose parent's point set is stabbed by `q`
(Section 2, `main.tex:135-136`). -/
noncomputable def visitingNumber {V : Type*} (T : PartitionTree V) (q : Set V) : ℕ := by
  classical
  exact match T with
  | leaf _ => 1
  | node cs =>
      1 + if stabs (node cs).pointSet q then (cs.map fun c => c.visitingNumber q).sum else 0

/-- Visiting number of a leaf is `1`. -/
@[simp]
lemma visitingNumber_leaf {V : Type*} (x : V) (q : Set V) :
    (leaf x).visitingNumber q = 1 := by
  classical
  simp [visitingNumber]

/-- Visiting number of a stabbed internal node equals `1` plus the sum of its children's visiting
numbers. -/
lemma visitingNumber_node_of_stabs {V : Type*} {cs : List (PartitionTree V)} {q : Set V}
    (h : stabs (node cs).pointSet q) :
    (node cs).visitingNumber q = 1 + (cs.map fun c => c.visitingNumber q).sum := by
  classical
  conv_lhs => rw [visitingNumber]
  simp [h]

/-- Visiting number of an unstabbed internal node is `1` (only the node itself is visited). -/
lemma visitingNumber_node_of_not_stabs {V : Type*} {cs : List (PartitionTree V)} {q : Set V}
    (h : ¬ stabs (node cs).pointSet q) :
    (node cs).visitingNumber q = 1 := by
  classical
  conv_lhs => rw [visitingNumber]
  simp [h]

/-- The root of a partition tree is always visited, so `1 ≤ ζ(T, q)`. -/
lemma one_le_visitingNumber {V : Type*} (T : PartitionTree V) (q : Set V) :
    1 ≤ T.visitingNumber q := by
  cases T with
  | leaf x => simp
  | node cs =>
    by_cases h : stabs (node cs).pointSet q
    · rw [visitingNumber_node_of_stabs h]; omega
    · rw [visitingNumber_node_of_not_stabs h]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The visiting number never exceeds the total number of nodes in the tree. -/
lemma visitingNumber_le_numNodes {V : Type*} (T : PartitionTree V) (q : Set V) :
    T.visitingNumber q ≤ T.numNodes := by
  match T with
  | leaf x => simp
  | node cs =>
    rw [numNodes_node]
    by_cases h : stabs (node cs).pointSet q
    · rw [visitingNumber_node_of_stabs h]
      have hsum : (cs.map fun c => c.visitingNumber q).sum ≤ (cs.map numNodes).sum :=
        list_sum_map_le cs _ _ fun c hc => visitingNumber_le_numNodes c q
      omega
    · rw [visitingNumber_node_of_not_stabs h]
      omega

/-- Number of internal nodes in `T` whose associated point set is stabbed by `q`. -/
noncomputable def stabbedInternalNodes {V : Type*} (T : PartitionTree V) (q : Set V) : ℕ := by
  classical
  exact match T with
  | leaf _ => 0
  | node cs =>
      (if stabs (node cs).pointSet q then 1 else 0) +
        (cs.map fun c => c.stabbedInternalNodes q).sum

/-- A leaf has `0` stabbed internal nodes. -/
@[simp]
lemma stabbedInternalNodes_leaf {V : Type*} (x : V) (q : Set V) :
    (leaf x).stabbedInternalNodes q = 0 := by
  classical
  simp [stabbedInternalNodes]

/-- Stabbed internal nodes of a stabbed internal node. -/
lemma stabbedInternalNodes_node_of_stabs {V : Type*} {cs : List (PartitionTree V)} {q : Set V}
    (h : stabs (node cs).pointSet q) :
    (node cs).stabbedInternalNodes q =
      1 + (cs.map fun c => c.stabbedInternalNodes q).sum := by
  classical
  conv_lhs => rw [stabbedInternalNodes]
  simp [h]

/-- Stabbed internal nodes of an unstabbed internal node. -/
lemma stabbedInternalNodes_node_of_not_stabs {V : Type*} {cs : List (PartitionTree V)} {q : Set V}
    (h : ¬ stabs (node cs).pointSet q) :
    (node cs).stabbedInternalNodes q = (cs.map fun c => c.stabbedInternalNodes q).sum := by
  classical
  conv_lhs => rw [stabbedInternalNodes]
  simp [h]

/-- If `T`'s root point set is not stabbed, then no internal node of `T` is stabbed. -/
lemma stabbedInternalNodes_eq_zero_of_not_stabs {V : Type*} {T : PartitionTree V} {q : Set V}
    (h : ¬ stabs T.pointSet q) : T.stabbedInternalNodes q = 0 := by
  match T with
  | leaf x => exact stabbedInternalNodes_leaf x q
  | node cs =>
    rw [stabbedInternalNodes_node_of_not_stabs h]
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
    refine stabbedInternalNodes_eq_zero_of_not_stabs fun hsc => h (stabs_mono ?_ hsc)
    intro x hx
    rw [mem_pointSet, leaves_node]
    exact List.mem_flatMap.2 ⟨c, hc, hx⟩

/-- For any binary partition tree, `ζ(T, q) = 1 + 2 * stabbedInternalNodes T q`. -/
lemma visitingNumber_eq_of_isBinary {V : Type*} {T : PartitionTree V} (hbin : T.IsBinary)
    (q : Set V) : T.visitingNumber q = 1 + 2 * T.stabbedInternalNodes q := by
  match T with
  | leaf x => simp
  | node cs =>
    obtain ⟨hlen, hcs⟩ := isBinary_node_iff.1 hbin
    match cs, hlen with
    | [c₁, c₂], _ =>
      by_cases hs : stabs (node [c₁, c₂]).pointSet q
      · rw [visitingNumber_node_of_stabs hs, stabbedInternalNodes_node_of_stabs hs]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [visitingNumber_eq_of_isBinary (hcs c₁ (by simp)) q,
          visitingNumber_eq_of_isBinary (hcs c₂ (by simp)) q]
        omega
      · rw [visitingNumber_node_of_not_stabs hs, stabbedInternalNodes_node_of_not_stabs hs]
        have h1 : c₁.stabbedInternalNodes q = 0 :=
          stabbedInternalNodes_eq_zero_of_not_stabs fun hsc => hs (stabs_mono (fun x hx => by
            rw [mem_pointSet, leaves_node]
            exact List.mem_flatMap.2 ⟨c₁, by simp, hx⟩) hsc)
        have h2 : c₂.stabbedInternalNodes q = 0 :=
          stabbedInternalNodes_eq_zero_of_not_stabs fun hsc => hs (stabs_mono (fun x hx => by
            rw [mem_pointSet, leaves_node]
            exact List.mem_flatMap.2 ⟨c₂, by simp, hx⟩) hsc)
        simp [h1, h2]

end PartitionTree

/-! ### Section 2 & 4: Metric Rings, Doubling Constants, Ring Separators, and Ring Trees -/

/-- The half-open metric ring `R_M(p, r₁, r₂) = B_M(p, r₂) \ B_M(p, r₁)` (Section 2,
`main.tex:132`). -/
def metricRing {M : Type*} [PseudoMetricSpace M] (p : M) (r₁ r₂ : ℝ) : Set M :=
  closedBall p r₂ \ closedBall p r₁

/-- The closed metric ring `{x ∈ M | r₁ ≤ d_M(x, p) ≤ r₂}` (Lemma 4.2, `main.tex:420` and
Algorithm 2, `main.tex:355`). -/
def closedRing {M : Type*} [PseudoMetricSpace M] (p : M) (r₁ r₂ : ℝ) : Set M :=
  {x : M | r₁ ≤ dist x p ∧ dist x p ≤ r₂}

/-- Membership characterization for `closedRing`. -/
@[simp]
lemma mem_closedRing {M : Type*} [PseudoMetricSpace M] {p x : M} {r₁ r₂ : ℝ} :
    x ∈ closedRing p r₁ r₂ ↔ r₁ ≤ dist x p ∧ dist x p ≤ r₂ :=
  Iff.rfl

/-- A metric space `M` has doubling constant bounded by `c : ℕ` if every closed ball of radius
`r > 0` can be covered by at most `c` closed balls of radius `r / 2` (Section 2,
`main.tex:132`). -/
def HasDoublingBound (M : Type*) [PseudoMetricSpace M] (c : ℕ) : Prop :=
  ∀ (p : M) (r : ℝ), 0 < r →
    ∃ centers : Finset M, centers.card ≤ c ∧
      closedBall p r ⊆ ⋃ x ∈ centers, closedBall x (r / 2)

/-- Characterization of `HasDoublingBound`. -/
lemma hasDoublingBound_iff {M : Type*} [PseudoMetricSpace M] {c : ℕ} :
    HasDoublingBound M c ↔
      ∀ (p : M) (r : ℝ), 0 < r →
        ∃ centers : Finset M, centers.card ≤ c ∧
          closedBall p r ⊆ ⋃ x ∈ centers, closedBall x (r / 2) := by
  unfold HasDoublingBound; rfl

/-- The doubling constant of a metric space `M`: the smallest natural number `c` such that every
closed ball of radius `r > 0` is covered by at most `c` closed balls of radius `r / 2`
(Section 2, `main.tex:132`). -/
noncomputable def doublingConst (M : Type*) [PseudoMetricSpace M] : ℕ :=
  sInf {c : ℕ | HasDoublingBound M c}

/-- If a metric space admits some finite doubling bound, then `doublingConst M` is itself a valid
doubling bound. -/
lemma hasDoublingBound_doublingConst {M : Type*} [PseudoMetricSpace M]
    (h : ∃ c : ℕ, HasDoublingBound M c) : HasDoublingBound M (doublingConst M) :=
  Nat.sInf_mem (s := {c : ℕ | HasDoublingBound M c}) h

/-- Any valid doubling bound is an upper bound on `doublingConst M`. -/
lemma doublingConst_le {M : Type*} [PseudoMetricSpace M] {c : ℕ} (h : HasDoublingBound M c) :
    doublingConst M ≤ c :=
  Nat.sInf_le h

/-- A ring separator `ϱ(p, r_s)` parameterized by its center `p` and inner radius `r_s`
(Section 4, Definition 4.1, `main.tex:317-319`). -/
@[ext]
structure RingSeparator (M : Type*) where
  /-- Center `p` of the concentric spheres. -/
  center : M
  /-- Inner radius `r_s` of the separator ring `[r_s, r_s + 2r]`. -/
  innerRadius : ℝ

namespace RingSeparator

/-- The middle radius `r_s + r` splitting the point set into inner and outer subsets. -/
def midRadius {M : Type*} (ϱ : RingSeparator M) (r : ℝ) : ℝ :=
  ϱ.innerRadius + r

/-- Equation lemma for `midRadius`. -/
lemma midRadius_eq {M : Type*} (ϱ : RingSeparator M) (r : ℝ) :
    ϱ.midRadius r = ϱ.innerRadius + r := by
  unfold midRadius; rfl

/-- The outer radius `r_s + 2r` of the separator ring. -/
def outerRadius {M : Type*} (ϱ : RingSeparator M) (r : ℝ) : ℝ :=
  ϱ.innerRadius + 2 * r

/-- Equation lemma for `outerRadius`. -/
lemma outerRadius_eq {M : Type*} (ϱ : RingSeparator M) (r : ℝ) :
    ϱ.outerRadius r = ϱ.innerRadius + 2 * r := by
  unfold outerRadius; rfl

/-- Inner subset `{x | d(x, p) < r_s + r}` defined by `ϱ` for search radius `r`. -/
def innerSet {M : Type*} [PseudoMetricSpace M] (ϱ : RingSeparator M) (r : ℝ) : Set M :=
  {x | dist x ϱ.center < ϱ.midRadius r}

/-- Outer subset `{x | d(x, p) ≥ r_s + r}` defined by `ϱ` for search radius `r`. -/
def outerSet {M : Type*} [PseudoMetricSpace M] (ϱ : RingSeparator M) (r : ℝ) : Set M :=
  {x | ϱ.midRadius r ≤ dist x ϱ.center}

/-- The ring `R(ϱ) = {x | r_s ≤ d(x, p) ≤ r_s + 2r}` of queries that traverse both children
in Algorithm 2 (`main.tex:318, 355, 420`). -/
def ringSet {M : Type*} [PseudoMetricSpace M] (ϱ : RingSeparator M) (r : ℝ) : Set M :=
  closedRing ϱ.center ϱ.innerRadius (ϱ.outerRadius r)

/-- Membership characterization for `innerSet`. -/
@[simp]
lemma mem_innerSet {M : Type*} [PseudoMetricSpace M] {ϱ : RingSeparator M} {r : ℝ} {x : M} :
    x ∈ ϱ.innerSet r ↔ dist x ϱ.center < ϱ.midRadius r :=
  Iff.rfl

/-- Membership characterization for `outerSet`. -/
@[simp]
lemma mem_outerSet {M : Type*} [PseudoMetricSpace M] {ϱ : RingSeparator M} {r : ℝ} {x : M} :
    x ∈ ϱ.outerSet r ↔ ϱ.midRadius r ≤ dist x ϱ.center :=
  Iff.rfl

/-- Membership characterization for `ringSet`. -/
@[simp]
lemma mem_ringSet {M : Type*} [PseudoMetricSpace M] {ϱ : RingSeparator M} {r : ℝ} {x : M} :
    x ∈ ϱ.ringSet r ↔ ϱ.innerRadius ≤ dist x ϱ.center ∧ dist x ϱ.center ≤ ϱ.outerRadius r :=
  Iff.rfl

/-- The inner and outer sets of a ring separator are disjoint. -/
lemma innerSet_disjoint_outerSet {M : Type*} [PseudoMetricSpace M]
    (ϱ : RingSeparator M) (r : ℝ) : Disjoint (ϱ.innerSet r) (ϱ.outerSet r) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_innerSet] at hx1
  rw [mem_outerSet] at hx2
  exact not_lt.2 hx2 hx1

/-- The inner and outer sets of a ring separator partition the ambient space. -/
lemma innerSet_union_outerSet {M : Type*} [PseudoMetricSpace M]
    (ϱ : RingSeparator M) (r : ℝ) : ϱ.innerSet r ∪ ϱ.outerSet r = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_innerSet, mem_outerSet, Set.mem_univ, iff_true]
  exact lt_or_ge _ _

end RingSeparator

/-- A binary ring tree for Fixed-Radius-Ball (FRB) range searching (Section 4.1, Algorithms 1–2,
`main.tex:337-388`). -/
inductive RingTree (M : Type*) where
  | leaf (pts : Finset M) : RingTree M
  | node (sep : RingSeparator M) (left right : RingTree M) : RingTree M

namespace RingTree

/-- Validity of a ring tree `T` built on pointset `P` for search radius `r`: leaves store their
sub-pointsets, and every internal node splits its pointset into the inner and outer halves of its
ring separator. -/
def IsValid {M : Type*} [PseudoMetricSpace M] [DecidableEq M] (r : ℝ) :
    Finset M → RingTree M → Prop
  | P, leaf pts => pts = P
  | P, node sep l rt => by
      classical
      exact l.IsValid r (P.filter fun x => dist x sep.center < sep.midRadius r) ∧
        rt.IsValid r (P.filter fun x => sep.midRadius r ≤ dist x sep.center)

/-- Validity of a leaf ring tree. -/
lemma isValid_leaf_iff {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ}
    {P pts : Finset M} : (leaf pts).IsValid r P ↔ pts = P := by
  rw [IsValid]

/-- Validity of an internal ring tree node, stated independently of `Decidable` instances. -/
lemma isValid_node_iff {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ}
    {P : Finset M} {sep : RingSeparator M} {l rt : RingTree M} :
    (node sep l rt).IsValid r P ↔
      ∃ P₁ P₂ : Finset M,
        (∀ x, x ∈ P₁ ↔ x ∈ P ∧ x ∈ sep.innerSet r) ∧
        (∀ x, x ∈ P₂ ↔ x ∈ P ∧ x ∈ sep.outerSet r) ∧
        l.IsValid r P₁ ∧ rt.IsValid r P₂ := by
  classical
  rw [IsValid]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨P.filter fun x => dist x sep.center < sep.midRadius r,
      P.filter fun x => sep.midRadius r ≤ dist x sep.center, ?_, ?_, hl, hr⟩
    · intro x; simp
    · intro x; simp
  · rintro ⟨P₁, P₂, h₁, h₂, hl, hr⟩
    have hP1 : P₁ = P.filter fun x => dist x sep.center < sep.midRadius r := by
      ext x; simpa using h₁ x
    have hP2 : P₂ = P.filter fun x => sep.midRadius r ≤ dist x sep.center := by
      ext x; simpa using h₂ x
    exact ⟨hP1 ▸ hl, hP2 ▸ hr⟩

/-- Algorithm 2 (`\label{qtree}`, `main.tex:357-388`): recursive FRB query search on a ring tree. -/
noncomputable def query {M : Type*} [PseudoMetricSpace M] [DecidableEq M] (r : ℝ) (q : M) :
    RingTree M → Finset M
  | leaf pts => by
      classical
      exact pts.filter fun p => dist p q ≤ r
  | node sep l rt => by
      classical
      exact if dist q sep.center < sep.innerRadius then
        l.query r q
      else if sep.outerRadius r < dist q sep.center then
        rt.query r q
      else
        l.query r q ∪ rt.query r q

/-- Membership in the output of `query` on a leaf node. -/
lemma mem_query_leaf {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ} {q x : M}
    {pts : Finset M} : x ∈ (leaf pts).query r q ↔ x ∈ pts ∧ dist x q ≤ r := by
  classical
  simp [query]

/-- `query` descends left when `d(q, p) < r_s`. -/
lemma query_node_left {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ} {q : M}
    {sep : RingSeparator M} {l rt : RingTree M} (h : dist q sep.center < sep.innerRadius) :
    (node sep l rt).query r q = l.query r q := by
  classical
  simp [query, h]

/-- `query` descends right when `d(q, p) > r_s + 2r` (assuming `0 ≤ r`). -/
lemma query_node_right {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ} {q : M}
    {sep : RingSeparator M} {l rt : RingTree M} (hr : 0 ≤ r)
    (h : sep.outerRadius r < dist q sep.center) :
    (node sep l rt).query r q = rt.query r q := by
  classical
  have hnot : ¬ dist q sep.center < sep.innerRadius := by
    rw [sep.outerRadius_eq] at h; linarith
  simp [query, hnot, h]

/-- `query` searches both children when `q ∈ sep.ringSet r`. -/
lemma query_node_both {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {r : ℝ} {q : M}
    {sep : RingSeparator M} {l rt : RingTree M} (h : q ∈ sep.ringSet r) :
    (node sep l rt).query r q = l.query r q ∪ rt.query r q := by
  classical
  have h1 : ¬ dist q sep.center < sep.innerRadius := not_lt.2 h.1
  have h2 : ¬ sep.outerRadius r < dist q sep.center := not_lt.2 h.2
  simp [query, h1, h2]

/-- Height of a ring tree (number of edges on the longest root-to-leaf path). -/
def height {M : Type*} : RingTree M → ℕ
  | leaf _ => 0
  | node _ l rt => 1 + max l.height rt.height

/-- Height of a leaf is `0`. -/
@[simp]
lemma height_leaf {M : Type*} (pts : Finset M) : (leaf pts).height = 0 := by
  unfold height; rfl

/-- Height of an internal node. -/
@[simp]
lemma height_node {M : Type*} (sep : RingSeparator M) (l rt : RingTree M) :
    (node sep l rt).height = 1 + max l.height rt.height := by
  conv_lhs => rw [height]

/-- Number of internal (separator) nodes in a ring tree. -/
def numInternalNodes {M : Type*} : RingTree M → ℕ
  | leaf _ => 0
  | node _ l rt => 1 + l.numInternalNodes + rt.numInternalNodes

/-- A leaf has `0` internal nodes. -/
@[simp]
lemma numInternalNodes_leaf {M : Type*} (pts : Finset M) : (leaf pts).numInternalNodes = 0 := by
  unfold numInternalNodes; rfl

/-- Internal node count of a branch node. -/
@[simp]
lemma numInternalNodes_node {M : Type*} (sep : RingSeparator M) (l rt : RingTree M) :
    (node sep l rt).numInternalNodes = 1 + l.numInternalNodes + rt.numInternalNodes := by
  conv_lhs => rw [numInternalNodes]

/-- List of all separators stored at internal nodes of a ring tree. -/
def separators {M : Type*} : RingTree M → List (RingSeparator M)
  | leaf _ => []
  | node sep l rt => sep :: (l.separators ++ rt.separators)

/-- A leaf stores no separators. -/
@[simp]
lemma separators_leaf {M : Type*} (pts : Finset M) : (leaf pts).separators = [] := by
  unfold separators; rfl

/-- Separators of an internal node. -/
@[simp]
lemma separators_node {M : Type*} (sep : RingSeparator M) (l rt : RingTree M) :
    (node sep l rt).separators = sep :: (l.separators ++ rt.separators) := by
  conv_lhs => rw [separators]

/-- The number of separators listed equals the number of internal nodes. -/
lemma length_separators {M : Type*} (T : RingTree M) :
    T.separators.length = T.numInternalNodes := by
  induction T with
  | leaf _ => unfold separators numInternalNodes; rfl
  | node sep l rt ihl ihr =>
    unfold separators numInternalNodes
    simp only [List.length_cons, List.length_append, ihl, ihr]
    omega

/-- Number of nodes visited by Algorithm 2 on query `q`. -/
noncomputable def queryNodes {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) :
    RingTree M → ℕ
  | leaf _ => 1
  | node sep l rt => by
      classical
      exact if dist q sep.center < sep.innerRadius then
        1 + l.queryNodes r q
      else if sep.outerRadius r < dist q sep.center then
        1 + rt.queryNodes r q
      else
        1 + l.queryNodes r q + rt.queryNodes r q

/-- Number of leaves visited by Algorithm 2 on query `q`. -/
noncomputable def queryLeaves {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) :
    RingTree M → ℕ
  | leaf _ => 1
  | node sep l rt => by
      classical
      exact if dist q sep.center < sep.innerRadius then
        l.queryLeaves r q
      else if sep.outerRadius r < dist q sep.center then
        rt.queryLeaves r q
      else
        l.queryLeaves r q + rt.queryLeaves r q

/-- Number of "bad" (branching) nodes where query `q` follows both children in Algorithm 2
(Section 4.4, `main.tex:515-518`). -/
noncomputable def queryBadNodes {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) :
    RingTree M → ℕ
  | leaf _ => 0
  | node sep l rt => by
      classical
      exact if dist q sep.center < sep.innerRadius then
        l.queryBadNodes r q
      else if sep.outerRadius r < dist q sep.center then
        rt.queryBadNodes r q
      else
        1 + l.queryBadNodes r q + rt.queryBadNodes r q

/-- Total number of separators in `T` whose ring contains `q` (an upper bound on
`queryBadNodes`). -/
noncomputable def stabbedSeparators {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) :
    RingTree M → ℕ
  | leaf _ => 0
  | node sep l rt => by
      classical
      exact (if q ∈ sep.ringSet r then 1 else 0) +
        l.stabbedSeparators r q + rt.stabbedSeparators r q

/-- At least the root is always visited during query search. -/
lemma one_le_queryNodes {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) (T : RingTree M) :
    1 ≤ T.queryNodes r q := by
  cases T with
  | leaf _ => simp [queryNodes]
  | node sep l rt =>
    simp only [queryNodes]
    split_ifs <;> omega

/-- The number of visited leaves equals the number of branching ("bad") nodes plus `1`. -/
lemma queryLeaves_eq_badNodes_add_one {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M)
    (T : RingTree M) : T.queryLeaves r q = T.queryBadNodes r q + 1 := by
  induction T with
  | leaf _ => simp [queryLeaves, queryBadNodes]
  | node sep l rt ihl ihr =>
    simp only [queryLeaves, queryBadNodes]
    split_ifs <;> omega

/-- Total visited nodes is bounded by visited leaves times `(height + 1)`
(Section 4.4, `main.tex:517-518`). -/
lemma queryNodes_le_leaves_mul_height_add_one {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M)
    (T : RingTree M) : T.queryNodes r q ≤ T.queryLeaves r q * (T.height + 1) := by
  induction T with
  | leaf _ => simp [queryNodes, queryLeaves]
  | node sep l rt ihl ihr =>
    simp only [queryNodes, queryLeaves, height_node]
    have h1l : l.height ≤ max l.height rt.height := le_max_left _ _
    have h1r : rt.height ≤ max l.height rt.height := le_max_right _ _
    have hql : 1 ≤ l.queryLeaves r q := by
      rw [queryLeaves_eq_badNodes_add_one]; omega
    have hqr : 1 ≤ rt.queryLeaves r q := by
      rw [queryLeaves_eq_badNodes_add_one]; omega
    split_ifs
    · calc 1 + l.queryNodes r q
          ≤ 1 + l.queryLeaves r q * (l.height + 1) := by omega
        _ ≤ l.queryLeaves r q + l.queryLeaves r q * (max l.height rt.height + 1) := by
            have := Nat.mul_le_mul_left (l.queryLeaves r q) (Nat.add_le_add_right h1l 1)
            omega
        _ = l.queryLeaves r q * (1 + max l.height rt.height + 1) := by ring
    · calc 1 + rt.queryNodes r q
          ≤ 1 + rt.queryLeaves r q * (rt.height + 1) := by omega
        _ ≤ rt.queryLeaves r q + rt.queryLeaves r q * (max l.height rt.height + 1) := by
            have := Nat.mul_le_mul_left (rt.queryLeaves r q) (Nat.add_le_add_right h1r 1)
            omega
        _ = rt.queryLeaves r q * (1 + max l.height rt.height + 1) := by ring
    · have hl' : l.queryNodes r q ≤ l.queryLeaves r q * (max l.height rt.height + 1) :=
        ihl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1l 1))
      have hr' : rt.queryNodes r q ≤ rt.queryLeaves r q * (max l.height rt.height + 1) :=
        ihr.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1r 1))
      calc 1 + l.queryNodes r q + rt.queryNodes r q
          ≤ (l.queryLeaves r q + rt.queryLeaves r q) +
              (l.queryLeaves r q + rt.queryLeaves r q) * (max l.height rt.height + 1) := by
            have : (l.queryLeaves r q + rt.queryLeaves r q) * (max l.height rt.height + 1) =
                l.queryLeaves r q * (max l.height rt.height + 1) +
                rt.queryLeaves r q * (max l.height rt.height + 1) := by ring
            omega
        _ = (l.queryLeaves r q + rt.queryLeaves r q) * (1 + max l.height rt.height + 1) := by ring

/-- Every branching node encountered during search has `q` inside its separator ring. -/
lemma queryBadNodes_le_stabbedSeparators {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M)
    (T : RingTree M) : T.queryBadNodes r q ≤ T.stabbedSeparators r q := by
  induction T with
  | leaf _ => simp [queryBadNodes, stabbedSeparators]
  | node sep l rt ihl ihr =>
    simp only [queryBadNodes, stabbedSeparators]
    by_cases h1 : dist q sep.center < sep.innerRadius
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : sep.outerRadius r < dist q sep.center
      · simp only [h1, h2, ↓reduceIte]; omega
      · have hring : q ∈ sep.ringSet r := ⟨not_lt.1 h1, not_lt.1 h2⟩
        simp only [h1, h2, hring, ↓reduceIte]
        omega

/-- `stabbedSeparators` equals the number of entries in `T.separators` whose ring contains `q`. -/
lemma stabbedSeparators_eq_sum_separators {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M)
    (T : RingTree M) :
    (T.stabbedSeparators r q : ℝ) =
      (T.separators.map fun sep =>
        Set.indicator (sep.ringSet r) (fun _ => (1 : ℝ)) q).sum := by
  classical
  induction T with
  | leaf _ => simp [stabbedSeparators]
  | node sep l rt ihl ihr =>
    simp only [stabbedSeparators, separators_node, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Nat.cast_add, ihl, ihr, Set.indicator]
    split_ifs <;> simp [add_assoc]

/-- Space complexity (in scalar coordinates) of a ring tree storing points in `ℝ^d`: each leaf
point uses `d` scalars and each internal separator `(p, r_s)` uses `d + 1` scalars
(Section 4.4, `main.tex:503, 522`). -/
def spaceWords {M : Type*} (d : ℕ) : RingTree M → ℕ
  | leaf pts => d * pts.card
  | node _ l rt => (d + 1) + l.spaceWords d + rt.spaceWords d

/-- Space of a leaf ring tree. -/
@[simp]
lemma spaceWords_leaf {M : Type*} (d : ℕ) (pts : Finset M) :
    (leaf pts).spaceWords d = d * pts.card := by
  unfold spaceWords; rfl

/-- Space of an internal ring tree node. -/
@[simp]
lemma spaceWords_node {M : Type*} (d : ℕ) (sep : RingSeparator M) (l rt : RingTree M) :
    (node sep l rt).spaceWords d = (d + 1) + l.spaceWords d + rt.spaceWords d := by
  conv_lhs => rw [spaceWords]

/-- Leaf value of `queryNodes`. -/
@[simp]
lemma queryNodes_leaf {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M) (pts : Finset M) :
    (leaf pts).queryNodes r q = 1 := by
  unfold queryNodes; rfl

/-- Branching recursion for `queryNodes` in indicator form. -/
lemma queryNodes_node_eq {M : Type*} [PseudoMetricSpace M] (r : ℝ) (q : M)
    (sep : RingSeparator M) (l rt : RingTree M) :
    (node sep l rt).queryNodes r q =
      by
        classical
        exact if dist q sep.center < sep.innerRadius then 1 + l.queryNodes r q
        else if sep.outerRadius r < dist q sep.center then 1 + rt.queryNodes r q
        else 1 + l.queryNodes r q + rt.queryNodes r q := by
  conv_lhs => rw [queryNodes]

end RingTree

/-! ### Section 4.2: `(α, r)`-Sparse Distributions -/

/-- A probability measure `μ` on a metric space `M` is `(α, r)`-sparse if every closed ball of
radius `r` has measure at most `α` (generalizing Section 4.2, Definition at `main.tex:400-402`). -/
def IsSparseMeasure {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (α r : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ p : M, μ (closedBall p r) ≤ ENNReal.ofReal α

/-- Characterization of `IsSparseMeasure`. -/
lemma isSparseMeasure_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} {α r : ℝ} :
    IsSparseMeasure μ α r ↔
      IsProbabilityMeasure μ ∧ ∀ p : M, μ (closedBall p r) ≤ ENNReal.ofReal α := by
  unfold IsSparseMeasure; rfl

/-- A nonnegative measurable PDF `f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞` defines an `(α, r)`-sparse
distribution over `ℝ^d` when `∫ f dλ = 1` and `∫_B f dλ ≤ α` for every Euclidean ball `B` of
radius `r` (Section 4.2, Definition at `main.tex:400-402`). -/
def IsSparsePDF {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (α r : ℝ) : Prop :=
  Measurable f ∧
  (∫⁻ x, f x ∂volume = 1) ∧
  ∀ p : EuclideanSpace ℝ (Fin d), ∫⁻ x in closedBall p r, f x ∂volume ≤ ENNReal.ofReal α

/-- Characterization of `IsSparsePDF`. -/
lemma isSparsePDF_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {α r : ℝ} :
    IsSparsePDF f α r ↔
      Measurable f ∧ (∫⁻ x, f x ∂volume = 1) ∧
      ∀ p : EuclideanSpace ℝ (Fin d),
        ∫⁻ x in closedBall p r, f x ∂volume ≤ ENNReal.ofReal α := by
  unfold IsSparsePDF; rfl

/-- Any `(α, r)`-sparse PDF induces an `(α, r)`-sparse Borel probability measure via
`volume.withDensity f`. -/
lemma IsSparsePDF.isSparseMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {α r : ℝ}
    (hf : IsSparsePDF f α r) : IsSparseMeasure (volume.withDensity f) α r := by
  refine ⟨⟨?_⟩, fun p => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hf.2.1
  · rw [withDensity_apply _ measurableSet_closedBall]
    exact hf.2.2 p

end Papers.arxiv_2502_13653
