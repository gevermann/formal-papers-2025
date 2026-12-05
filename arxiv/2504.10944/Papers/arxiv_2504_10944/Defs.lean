module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Chystiakov, Oleh Komendant, Kyrylo
   Riabov, "Cartesian Merkle Tree", arXiv:2504.10944, https://arxiv.org/abs/2504.10944. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import CslibFrontier.DataStructure.SearchTree.Cost
public import Mathlib.Data.Tree.Basic

/-!
# Cartesian Merkle Tree: Core Definitions, Invariants, and Determinism

This module formalizes the core data structure and invariants of the Cartesian Merkle Tree (CMT)
introduced in Section 3 (`main.tex:87-207`) of Artem Chystiakov, Oleh Komendant, and Kyrylo
Riabov, *Cartesian Merkle Tree* (`arXiv:2504.10944`).

## Main definitions

* `CMTNode`, `CMTree`: node records `(k, p, mh)` and binary trees built directly on Mathlib's
  `BinaryTree`.
* `keyTree`, `elements`, `contains`, `Ordered`: BST key projection, represented finite set,
  membership lookup, and strict BST ordering reusing `Cslib.DataStructure.SearchTree`.
* `calculateMH`, `rootMH`, `mkNode`: sorted-child Merkle hash computation (`alg:utils`,
  `main.tex:171-179`) with absent-child hash `0` (`main.tex:97`).
* `PriorityConsistent`, `MerkleConsistent`, `IsMaxHeap`, `IsMinHeap`, `Valid`: the structural,
  priority, max-heap (`main.tex:104`), and Merkle-hash invariants of a CMT.
* `rotateRight`, `rotateLeft`: tree rotations updating node Merkle hashes (`alg:utils`,
  `main.tex:181-205`).
* `depth`: search-path depth of a key in a CMT.

## Main results

* `calculateMH_comm`, `calculateMH_eq_min_max`: child-order symmetry of `calculateMH`.
* `card_elements_eq_numNodes`: exact `n`-node space invariant (`main.tex:55, 65`).
* `Valid.eq_of_elements_eq`: determinism / canonicality theorem — when priorities are distinct
  on the stored key set, the entire CMT and its root Merkle hash are uniquely determined by the
  represented set of keys (`main.tex:63, 89`).
* `exists_distinct_trees_same_elements_of_equal_priority`: sharpness showing priority injectivity
  is necessary for insertion-order determinism.
* `rotateRight` and `rotateLeft` invariant-preservation theorems.
-/

public section

namespace Papers.arxiv_2504_10944

open Cslib.DataStructure

/-- A node `(k, p, mh)` of a Cartesian Merkle Tree (`main.tex:93`). -/
@[ext]
structure CMTNode (K P H : Type*) where
  /-- The ordered key `k` stored in the node. -/
  key : K
  /-- The priority `p = P_H(k)` determining heap placement. -/
  priority : P
  /-- The cached Merkle hash `mh` of the subtree rooted at this node. -/
  merkleHash : H
  deriving DecidableEq, Repr

/-- A Cartesian Merkle Tree is a binary tree of `CMTNode` records (`main.tex:89-98`). -/
abbrev CMTree (K P H : Type*) := BinaryTree (CMTNode K P H)

section CoreDefs

variable {K P H : Type*}

/-- Project a CMT to its underlying binary tree of keys. -/
def keyTree (t : CMTree K P H) : BinaryTree K :=
  t.map CMTNode.key

/-- Equation lemma for `keyTree` on an empty tree. -/
@[simp] theorem keyTree_nil : keyTree (.nil : CMTree K P H) = .nil := by
  simp [keyTree, BinaryTree.map]

/-- Equation lemma for `keyTree` on a nonempty node. -/
@[simp] theorem keyTree_node (n : CMTNode K P H) (l r : CMTree K P H) :
    keyTree (.node n l r) = .node n.key (keyTree l) (keyTree r) := by
  simp [keyTree, BinaryTree.map]

/-- Projecting to keys preserves the number of nodes. -/
@[simp] theorem numNodes_keyTree (t : CMTree K P H) : (keyTree t).numNodes = t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r ihl ihr =>
    simp [BinaryTree.numNodes, ihl, ihr]

/-- Projecting to keys preserves the tree height. -/
@[simp] theorem height_keyTree (t : CMTree K P H) : (keyTree t).height = t.height := by
  induction t with
  | nil => simp [BinaryTree.height]
  | node _ l r ihl ihr =>
    simp [BinaryTree.height, ihl, ihr]

/-- The Merkle hash at the root of a CMT, using `0` for an absent child (`main.tex:97`). -/
def rootMH [Zero H] : CMTree K P H → H
  | .nil => 0
  | .node n _ _ => n.merkleHash

/-- The Merkle hash of an empty tree is `0`. -/
@[simp] theorem rootMH_nil [Zero H] : rootMH (.nil : CMTree K P H) = 0 := by
  simp [rootMH]

/-- The Merkle hash of a nonempty tree is its root node's cached hash. -/
@[simp] theorem rootMH_node [Zero H] (n : CMTNode K P H) (l r : CMTree K P H) :
    rootMH (.node n l r) = n.merkleHash := by
  simp [rootMH]

/-- Sorted-child Merkle hash computation (`CalculateMH`, `alg:utils`, `main.tex:171-179`). -/
def calculateMH [LinearOrder H] (hashFn : K → H → H → H) (k : K) (leftMH rightMH : H) : H :=
  if leftMH < rightMH then hashFn k leftMH rightMH else hashFn k rightMH leftMH

/-- `calculateMH` hashes `(k, min l r, max l r)` (`main.tex:94-97, 171-179`). -/
theorem calculateMH_eq_min_max [LinearOrder H] (hashFn : K → H → H → H) (k : K) (l r : H) :
    calculateMH hashFn k l r = hashFn k (min l r) (max l r) := by
  unfold calculateMH
  split_ifs with h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right (le_of_not_gt h), max_eq_left (le_of_not_gt h)]

/-- `calculateMH` is symmetric in its two child-hash arguments. -/
theorem calculateMH_comm [LinearOrder H] (hashFn : K → H → H → H) (k : K) (l r : H) :
    calculateMH hashFn k l r = calculateMH hashFn k r l := by
  rw [calculateMH_eq_min_max, calculateMH_eq_min_max, min_comm, max_comm]

/-- If `l ≤ r`, then `calculateMH hashFn k l r = hashFn k l r`. -/
theorem calculateMH_of_le [LinearOrder H] (hashFn : K → H → H → H) (k : K) {l r : H}
    (h : l ≤ r) : calculateMH hashFn k l r = hashFn k l r := by
  rw [calculateMH_eq_min_max, min_eq_left h, max_eq_right h]

/-- Construct a node whose Merkle hash is computed from its key and child root hashes. -/
def mkNode [LinearOrder H] [Zero H] (hashFn : K → H → H → H) (k : K) (p : P)
    (l r : CMTree K P H) : CMTree K P H :=
  .node ⟨k, p, calculateMH hashFn k (rootMH l) (rootMH r)⟩ l r

/-- Equation lemma exposing the constructed node of `mkNode`. -/
theorem mkNode_eq [LinearOrder H] [Zero H] (hashFn : K → H → H → H) (k : K) (p : P)
    (l r : CMTree K P H) :
    mkNode hashFn k p l r =
      .node ⟨k, p, calculateMH hashFn k (rootMH l) (rootMH r)⟩ l r := by
  simp [mkNode]

/-- The root Merkle hash of `mkNode` is `calculateMH` applied to the child root hashes. -/
@[simp] theorem rootMH_mkNode [LinearOrder H] [Zero H] (hashFn : K → H → H → H) (k : K) (p : P)
    (l r : CMTree K P H) :
    rootMH (mkNode hashFn k p l r) = calculateMH hashFn k (rootMH l) (rootMH r) := by
  simp [mkNode]

/-- The key tree of `mkNode` places `k` at the root above `keyTree l` and `keyTree r`. -/
@[simp] theorem keyTree_mkNode [LinearOrder H] [Zero H] (hashFn : K → H → H → H) (k : K) (p : P)
    (l r : CMTree K P H) :
    keyTree (mkNode hashFn k p l r) = .node k (keyTree l) (keyTree r) := by
  simp [mkNode]

/-- Every node's priority is deterministically derived via `prioFn` (`main.tex:91`). -/
def PriorityConsistent (prioFn : K → P) : CMTree K P H → Prop
  | .nil => True
  | .node n l r => n.priority = prioFn n.key ∧ PriorityConsistent prioFn l ∧
      PriorityConsistent prioFn r

/-- The empty tree is vacuously priority-consistent. -/
@[simp] theorem priorityConsistent_nil (prioFn : K → P) :
    PriorityConsistent prioFn (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `PriorityConsistent`. -/
theorem priorityConsistent_node_iff (prioFn : K → P) (n : CMTNode K P H) (l r : CMTree K P H) :
    PriorityConsistent prioFn (.node n l r) ↔
      n.priority = prioFn n.key ∧ PriorityConsistent prioFn l ∧ PriorityConsistent prioFn r :=
  Iff.rfl

/-- `mkNode` preserves `PriorityConsistent` when its priority equals `prioFn k`. -/
theorem priorityConsistent_mkNode [LinearOrder H] [Zero H] {prioFn : K → P}
    {hashFn : K → H → H → H} {k : K} {l r : CMTree K P H}
    (hl : PriorityConsistent prioFn l) (hr : PriorityConsistent prioFn r) :
    PriorityConsistent prioFn (mkNode hashFn k (prioFn k) l r) :=
  ⟨rfl, hl, hr⟩

/-- Every node's cached Merkle hash matches `calculateMH` of its key and child hashes
(`main.tex:94-97`). -/
def MerkleConsistent [LinearOrder H] [Zero H] (hashFn : K → H → H → H) : CMTree K P H → Prop
  | .nil => True
  | .node n l r =>
    n.merkleHash = calculateMH hashFn n.key (rootMH l) (rootMH r) ∧
      MerkleConsistent hashFn l ∧ MerkleConsistent hashFn r

/-- The empty tree is vacuously Merkle-consistent. -/
@[simp] theorem merkleConsistent_nil [LinearOrder H] [Zero H] (hashFn : K → H → H → H) :
    MerkleConsistent hashFn (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `MerkleConsistent`. -/
theorem merkleConsistent_node_iff [LinearOrder H] [Zero H] (hashFn : K → H → H → H)
    (n : CMTNode K P H) (l r : CMTree K P H) :
    MerkleConsistent hashFn (.node n l r) ↔
      n.merkleHash = calculateMH hashFn n.key (rootMH l) (rootMH r) ∧
        MerkleConsistent hashFn l ∧ MerkleConsistent hashFn r :=
  Iff.rfl

/-- `mkNode` preserves `MerkleConsistent`. -/
theorem merkleConsistent_mkNode [LinearOrder H] [Zero H] {hashFn : K → H → H → H}
    {k : K} {p : P} {l r : CMTree K P H}
    (hl : MerkleConsistent hashFn l) (hr : MerkleConsistent hashFn r) :
    MerkleConsistent hashFn (mkNode hashFn k p l r) :=
  ⟨rfl, hl, hr⟩

/-- Predicate stating that a subtree's root (if nonempty) has priority at most `p`. -/
def RootPrioLE [LE P] (p : P) : CMTree K P H → Prop
  | .nil => True
  | .node n _ _ => n.priority ≤ p

/-- An empty subtree satisfies `RootPrioLE`. -/
@[simp] theorem rootPrioLE_nil [LE P] (p : P) : RootPrioLE p (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `RootPrioLE`. -/
@[simp] theorem rootPrioLE_node [LE P] (p : P) (n : CMTNode K P H) (l r : CMTree K P H) :
    RootPrioLE p (.node n l r) ↔ n.priority ≤ p :=
  Iff.rfl

/-- Max-heap invariant: each node has priority at least that of both direct children
(`main.tex:104`, Figures 1–4, Algorithms 2–3). -/
def IsMaxHeap [LE P] : CMTree K P H → Prop
  | .nil => True
  | .node n l r =>
    IsMaxHeap l ∧ IsMaxHeap r ∧ RootPrioLE n.priority l ∧ RootPrioLE n.priority r

/-- The empty tree is a max-heap. -/
@[simp] theorem isMaxHeap_nil [LE P] : IsMaxHeap (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `IsMaxHeap`. -/
theorem isMaxHeap_node_iff [LE P] (n : CMTNode K P H) (l r : CMTree K P H) :
    IsMaxHeap (.node n l r) ↔
      IsMaxHeap l ∧ IsMaxHeap r ∧ RootPrioLE n.priority l ∧ RootPrioLE n.priority r :=
  Iff.rfl

/-- Predicate stating that a subtree's root (if nonempty) has priority at least `p`. -/
def RootPrioGE [LE P] (p : P) : CMTree K P H → Prop
  | .nil => True
  | .node n _ _ => p ≤ n.priority

/-- An empty subtree satisfies `RootPrioGE`. -/
@[simp] theorem rootPrioGE_nil [LE P] (p : P) : RootPrioGE p (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `RootPrioGE`. -/
@[simp] theorem rootPrioGE_node [LE P] (p : P) (n : CMTNode K P H) (l r : CMTree K P H) :
    RootPrioGE p (.node n l r) ↔ p ≤ n.priority :=
  Iff.rfl

/-- Min-heap invariant (defined to witness the prose terminology discrepancy at
`main.tex:107, 211, 232, 335` against the max-heap inequalities at `main.tex:104`). -/
def IsMinHeap [LE P] : CMTree K P H → Prop
  | .nil => True
  | .node n l r =>
    IsMinHeap l ∧ IsMinHeap r ∧ RootPrioGE n.priority l ∧ RootPrioGE n.priority r

/-- The empty tree is a min-heap. -/
@[simp] theorem isMinHeap_nil [LE P] : IsMinHeap (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `IsMinHeap`. -/
theorem isMinHeap_node_iff [LE P] (n : CMTNode K P H) (l r : CMTree K P H) :
    IsMinHeap (.node n l r) ↔
      IsMinHeap l ∧ IsMinHeap r ∧ RootPrioGE n.priority l ∧ RootPrioGE n.priority r :=
  Iff.rfl

end CoreDefs

section OrderedAPI

variable {K P H : Type*} [LinearOrder K]

/-- Finite set of keys stored in a CMT, reusing `Cslib.DataStructure.SearchTree.elements`. -/
def elements (t : CMTree K P H) : Finset K :=
  SearchTree.elements (keyTree t)

/-- The empty tree stores no keys. -/
@[simp] theorem elements_nil : elements (.nil : CMTree K P H) = ∅ := by
  simp [elements, SearchTree.elements]

/-- The key set of a node splits across its root key and two subtrees. -/
@[simp] theorem elements_node (n : CMTNode K P H) (l r : CMTree K P H) :
    elements (.node n l r) = Insert.insert n.key (elements l ∪ elements r) := by
  simp [elements, SearchTree.elements]

/-- Membership in a node's element set splits into the root key or either subtree. -/
theorem mem_elements_node_iff {x : K} {n : CMTNode K P H} {l r : CMTree K P H} :
    x ∈ elements (.node n l r) ↔ x = n.key ∨ x ∈ elements l ∨ x ∈ elements r := by
  simp [elements]

/-- Key membership query reusing `Cslib.DataStructure.SearchTree.contains`. -/
def contains (k : K) (t : CMTree K P H) : Bool :=
  SearchTree.contains k (keyTree t)

/-- Search visit count reusing `Cslib.DataStructure.SearchTree.searchVisits`. -/
def searchVisits (k : K) (t : CMTree K P H) : ℕ :=
  SearchTree.searchVisits k (keyTree t)

/-- Search visit count on an empty tree is `0`. -/
@[simp] theorem searchVisits_nil (k : K) : searchVisits k (.nil : CMTree K P H) = 0 := by
  simp [searchVisits, SearchTree.searchVisits]

/-- Search visit count equation on a node. -/
theorem searchVisits_node (k : K) (n : CMTNode K P H) (l r : CMTree K P H) :
    searchVisits k (.node n l r) =
      if k < n.key then 1 + searchVisits k l
      else if n.key < k then 1 + searchVisits k r
      else 1 := by
  simp only [searchVisits, keyTree_node, SearchTree.searchVisits]
  split_ifs <;> omega

/-- Strict BST ordering invariant reusing `Cslib.DataStructure.SearchTree.Ordered`. -/
def Ordered (t : CMTree K P H) : Prop :=
  SearchTree.Ordered (keyTree t)

/-- The empty tree is ordered. -/
@[simp] theorem ordered_nil : Ordered (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `Ordered`. -/
theorem ordered_node_iff (n : CMTNode K P H) (l r : CMTree K P H) :
    Ordered (.node n l r) ↔
      Ordered l ∧ Ordered r ∧
        (∀ x ∈ elements l, x < n.key) ∧ (∀ x ∈ elements r, n.key < x) :=
  Iff.rfl

/-- `mkNode` preserves `elements` with `k` adjoined to the children's keys. -/
@[simp] theorem elements_mkNode [LinearOrder H] [Zero H] (hashFn : K → H → H → H) (k : K) (p : P)
    (l r : CMTree K P H) :
    elements (mkNode hashFn k p l r) = Insert.insert k (elements l ∪ elements r) := by
  simp [mkNode]

/-- Membership query agrees with finite-set membership on ordered CMTs. -/
theorem contains_eq_true_iff {t : CMTree K P H} (ht : Ordered t) (k : K) :
    contains k t = true ↔ k ∈ elements t :=
  SearchTree.contains_eq_true ht k

/-- Search visit count is bounded by tree height. -/
theorem searchVisits_le_height (k : K) (t : CMTree K P H) :
    searchVisits k t ≤ t.height := by
  simpa [searchVisits, height_keyTree] using SearchTree.searchVisits_le_height k (keyTree t)

/-- Exact space invariant: an ordered CMT stores one key per node (`main.tex:55, 65`). -/
theorem card_elements_eq_numNodes {t : CMTree K P H} (ht : Ordered t) :
    (elements t).card = t.numNodes := by
  simpa [elements, numNodes_keyTree] using SearchTree.card_elements ht

/-- An ordered CMT has empty key set iff it is `.nil`. -/
theorem elements_eq_empty_iff {t : CMTree K P H} : elements t = ∅ ↔ t = .nil := by
  cases t with
  | nil => simp
  | node n l r =>
    simp only [elements_node, reduceCtorEq, iff_false]
    exact Finset.insert_ne_empty n.key _

/-- Left-subtree key membership characterization on an ordered node. -/
theorem mem_elements_node_of_lt {n : CMTNode K P H} {l r : CMTree K P H}
    (ht : Ordered (.node n l r)) {x : K} (hx : x < n.key) :
    x ∈ elements (.node n l r) ↔ x ∈ elements l := by
  rw [mem_elements_node_iff]
  constructor
  · intro h
    rcases h with rfl | hl | hr
    · exact (lt_irrefl _ hx).elim
    · exact hl
    · exact (lt_asymm hx (ht.2.2.2 x hr)).elim
  · intro hl
    exact Or.inr (Or.inl hl)

/-- Right-subtree key membership characterization on an ordered node. -/
theorem mem_elements_node_of_gt {n : CMTNode K P H} {l r : CMTree K P H}
    (ht : Ordered (.node n l r)) {x : K} (hx : n.key < x) :
    x ∈ elements (.node n l r) ↔ x ∈ elements r := by
  rw [mem_elements_node_iff]
  constructor
  · intro h
    rcases h with rfl | hl | hr
    · exact (lt_irrefl _ hx).elim
    · exact (lt_asymm hx (ht.2.2.1 x hl)).elim
    · exact hr
  · intro hr
    exact Or.inr (Or.inr hr)

/-- The left subtree of an ordered node stores exactly the keys strictly smaller than the root. -/
theorem elements_left_eq_filter {n : CMTNode K P H} {l r : CMTree K P H}
    (ht : Ordered (.node n l r)) :
    elements l = (elements (.node n l r)).filter (· < n.key) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    exact ⟨mem_elements_node_iff.mpr (Or.inr (Or.inl hx)), ht.2.2.1 x hx⟩
  · rintro ⟨hx, hlt⟩
    exact (mem_elements_node_of_lt ht hlt).mp hx

/-- The right subtree of an ordered node stores exactly the keys strictly greater than the root. -/
theorem elements_right_eq_filter {n : CMTNode K P H} {l r : CMTree K P H}
    (ht : Ordered (.node n l r)) :
    elements r = (elements (.node n l r)).filter (n.key < ·) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    exact ⟨mem_elements_node_iff.mpr (Or.inr (Or.inr hx)), ht.2.2.2 x hx⟩
  · rintro ⟨hx, hgt⟩
    exact (mem_elements_node_of_gt ht hgt).mp hx

/-- Search-path depth of key `k` in a CMT (`0` at the root or empty tree). -/
def depth (k : K) : CMTree K P H → ℕ
  | .nil => 0
  | .node n l r =>
    if k < n.key then depth k l + 1
    else if n.key < k then depth k r + 1
    else 0

/-- Depth in an empty tree is `0`. -/
@[simp] theorem depth_nil (k : K) : depth k (.nil : CMTree K P H) = 0 := by
  simp [depth]

/-- Depth of the root key is `0`. -/
@[simp] theorem depth_root (n : CMTNode K P H) (l r : CMTree K P H) :
    depth n.key (.node n l r) = 0 := by
  simp [depth]

/-- Depth equation when searching left (`k < n.key`). -/
theorem depth_node_of_lt {k : K} {n : CMTNode K P H} {l r : CMTree K P H} (h : k < n.key) :
    depth k (.node n l r) = depth k l + 1 := by
  simp [depth, h]

/-- Depth equation when searching right (`n.key < k`). -/
theorem depth_node_of_gt {k : K} {n : CMTNode K P H} {l r : CMTree K P H} (h : n.key < k) :
    depth k (.node n l r) = depth k r + 1 := by
  simp [depth, h, not_lt_of_gt h]

/-- For every present key, `depth k t + 1 = searchVisits k t`. -/
theorem depth_add_one_eq_searchVisits {t : CMTree K P H} (ht : Ordered t) {k : K}
    (hk : k ∈ elements t) : depth k t + 1 = searchVisits k t := by
  induction t with
  | nil => simp at hk
  | node n l r ihl ihr =>
    by_cases hlt : k < n.key
    · rw [depth_node_of_lt hlt, searchVisits_node]
      simp only [hlt, ↓reduceIte]
      have ih := ihl ht.1 ((mem_elements_node_of_lt ht hlt).mp hk)
      omega
    · by_cases hgt : n.key < k
      · rw [depth_node_of_gt hgt, searchVisits_node]
        simp only [hlt, hgt, ↓reduceIte]
        have ih := ihr ht.2.1 ((mem_elements_node_of_gt ht hgt).mp hk)
        omega
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [depth_root, searchVisits_node]
        simp

/-- Every key present in an ordered CMT has depth strictly less than the tree height. -/
theorem depth_lt_height {t : CMTree K P H} (ht : Ordered t) {k : K} (hk : k ∈ elements t) :
    depth k t < t.height := by
  have h1 := depth_add_one_eq_searchVisits ht hk
  have h2 := searchVisits_le_height k t
  omega

end OrderedAPI

section HeapDescendantAPI

variable {K P H : Type*} [LinearOrder K] [LinearOrder P]

/-- In a priority-consistent max-heap, every stored key has priority at most any upper bound on
the root's priority. -/
theorem prioFn_le_of_rootPrioLE {prioFn : K → P} {t : CMTree K P H} {p : P}
    (hh : IsMaxHeap t) (hp : PriorityConsistent prioFn t) (hroot : RootPrioLE p t) :
    ∀ x ∈ elements t, prioFn x ≤ p := by
  induction t generalizing p with
  | nil => intro x hx; simp at hx
  | node n l r ihl ihr =>
    intro x hx
    have hnp : n.priority ≤ p := hroot
    have hneq : n.priority = prioFn n.key := hp.1
    rcases mem_elements_node_iff.mp hx with rfl | hl | hr
    · exact hneq ▸ hnp
    · exact (ihl hh.1 hp.2.1 hh.2.2.1 x hl).trans hnp
    · exact (ihr hh.2.1 hp.2.2 hh.2.2.2 x hr).trans hnp

/-- Equivalence between the local direct-child max-heap condition (`main.tex:104`) and the global
descendant-priority bound across all subtrees. -/
theorem isMaxHeap_node_iff_descendants {prioFn : K → P} {n : CMTNode K P H} {l r : CMTree K P H}
    (hp : PriorityConsistent prioFn (.node n l r)) :
    IsMaxHeap (.node n l r) ↔
      IsMaxHeap l ∧ IsMaxHeap r ∧
        (∀ x ∈ elements l, prioFn x ≤ n.priority) ∧
        (∀ x ∈ elements r, prioFn x ≤ n.priority) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      prioFn_le_of_rootPrioLE h.1 hp.2.1 h.2.2.1,
      prioFn_le_of_rootPrioLE h.2.1 hp.2.2 h.2.2.2⟩
  · rintro ⟨hl, hr, hdl, hdr⟩
    refine ⟨hl, hr, ?_, ?_⟩
    · cases l with
      | nil => trivial
      | node nl ll rl =>
        have hmem : nl.key ∈ elements (.node nl ll rl) := mem_elements_node_iff.mpr (Or.inl rfl)
        simpa [hp.2.1.1] using hdl nl.key hmem
    · cases r with
      | nil => trivial
      | node nr lr rr =>
        have hmem : nr.key ∈ elements (.node nr lr rr) := mem_elements_node_iff.mpr (Or.inl rfl)
        simpa [hp.2.2.1] using hdr nr.key hmem

end HeapDescendantAPI

section ValidityAndDeterminism

variable {K P H : Type*} [LinearOrder K] [LinearOrder P] [LinearOrder H] [Zero H]

/-- Full CMT validity combining BST ordering, max-heap priorities, deterministic priority
assignment, and consistent sorted-child Merkle hashes (`main.tex:89-107`). -/
structure Valid (prioFn : K → P) (hashFn : K → H → H → H) (t : CMTree K P H) : Prop where
  /-- Strict BST key ordering. -/
  ordered : Ordered t
  /-- Max-heap priority invariant (`main.tex:104`). -/
  isMaxHeap : IsMaxHeap t
  /-- Deterministic priority assignment `p = P_H(k)` (`main.tex:91`). -/
  priorityConsistent : PriorityConsistent prioFn t
  /-- Sorted-child Merkle hash consistency (`main.tex:94-97`). -/
  merkleConsistent : MerkleConsistent hashFn t

/-- The empty tree is a valid CMT. -/
@[simp] theorem valid_nil (prioFn : K → P) (hashFn : K → H → H → H) :
    Valid prioFn hashFn (.nil : CMTree K P H) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- The left subtree of a valid CMT is valid. -/
theorem Valid.left {prioFn : K → P} {hashFn : K → H → H → H}
    {n : CMTNode K P H} {l r : CMTree K P H} (h : Valid prioFn hashFn (.node n l r)) :
    Valid prioFn hashFn l :=
  ⟨h.ordered.1, h.isMaxHeap.1, h.priorityConsistent.2.1, h.merkleConsistent.2.1⟩

/-- The right subtree of a valid CMT is valid. -/
theorem Valid.right {prioFn : K → P} {hashFn : K → H → H → H}
    {n : CMTNode K P H} {l r : CMTree K P H} (h : Valid prioFn hashFn (.node n l r)) :
    Valid prioFn hashFn r :=
  ⟨h.ordered.2.1, h.isMaxHeap.2.1, h.priorityConsistent.2.2, h.merkleConsistent.2.2⟩

/-- In a valid nonempty CMT, the root key has maximum priority among all stored keys. -/
theorem Valid.prioFn_le_root {prioFn : K → P} {hashFn : K → H → H → H}
    {n : CMTNode K P H} {l r : CMTree K P H} (h : Valid prioFn hashFn (.node n l r)) :
    ∀ x ∈ elements (.node n l r), prioFn x ≤ prioFn n.key := by
  have hdesc := (isMaxHeap_node_iff_descendants h.priorityConsistent).mp h.isMaxHeap
  intro x hx
  rcases mem_elements_node_iff.mp hx with rfl | hl | hr
  · exact le_rfl
  · exact h.priorityConsistent.1 ▸ hdesc.2.2.1 x hl
  · exact h.priorityConsistent.1 ▸ hdesc.2.2.2 x hr

/-- Determinism / canonicality theorem (`main.tex:63, 89`): two valid CMTs storing the same finite
set of keys are identical whenever `prioFn` is injective on that key set. -/
theorem Valid.eq_of_elements_eq {prioFn : K → P} {hashFn : K → H → H → H}
    {t₁ t₂ : CMTree K P H} (h₁ : Valid prioFn hashFn t₁) (h₂ : Valid prioFn hashFn t₂)
    (helem : elements t₁ = elements t₂) (hinj : Set.InjOn prioFn (elements t₁ : Set K)) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    have h2nil : t₂ = .nil := elements_eq_empty_iff.mp helem.symm
    exact h2nil.symm
  | node n₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | nil =>
      have hne : elements (.node n₁ l₁ r₁) ≠ ∅ := by
        rw [elements_node]
        exact Finset.insert_ne_empty _ _
      exact (hne helem).elim
    | node n₂ l₂ r₂ =>
      have h1_in_2 : n₁.key ∈ elements (.node n₂ l₂ r₂) :=
        helem ▸ mem_elements_node_iff.mpr (Or.inl rfl)
      have h2_in_1 : n₂.key ∈ elements (.node n₁ l₁ r₁) :=
        helem.symm ▸ mem_elements_node_iff.mpr (Or.inl rfl)
      have hle1 : prioFn n₁.key ≤ prioFn n₂.key := h₂.prioFn_le_root n₁.key h1_in_2
      have hle2 : prioFn n₂.key ≤ prioFn n₁.key := h₁.prioFn_le_root n₂.key h2_in_1
      have hprio_eq : prioFn n₁.key = prioFn n₂.key := le_antisymm hle1 hle2
      have hkey_eq : n₁.key = n₂.key :=
        hinj (mem_elements_node_iff.mpr (Or.inl rfl)) h2_in_1 hprio_eq
      have hl_elem : elements l₁ = elements l₂ := by
        rw [elements_left_eq_filter h₁.ordered, elements_left_eq_filter h₂.ordered,
          helem, hkey_eq]
      have hr_elem : elements r₁ = elements r₂ := by
        rw [elements_right_eq_filter h₁.ordered, elements_right_eq_filter h₂.ordered,
          helem, hkey_eq]
      have hsub_l : (elements l₁ : Set K) ⊆ (elements (.node n₁ l₁ r₁) : Set K) := by
        intro x hx
        exact mem_elements_node_iff.mpr (Or.inr (Or.inl hx))
      have hsub_r : (elements r₁ : Set K) ⊆ (elements (.node n₁ l₁ r₁) : Set K) := by
        intro x hx
        exact mem_elements_node_iff.mpr (Or.inr (Or.inr hx))
      have hl_eq : l₁ = l₂ := ihl h₁.left h₂.left hl_elem (hinj.mono hsub_l)
      have hr_eq : r₁ = r₂ := ihr h₁.right h₂.right hr_elem (hinj.mono hsub_r)
      have hn_eq : n₁ = n₂ := by
        ext
        · exact hkey_eq
        · rw [h₁.priorityConsistent.1, h₂.priorityConsistent.1, hkey_eq]
        · rw [h₁.merkleConsistent.1, h₂.merkleConsistent.1, hkey_eq, hl_eq, hr_eq]
      rw [hn_eq, hl_eq, hr_eq]

/-- Corollary: valid CMTs over the same key set with injective priorities have equal root hashes. -/
theorem Valid.rootMH_eq_of_elements_eq {prioFn : K → P} {hashFn : K → H → H → H}
    {t₁ t₂ : CMTree K P H} (h₁ : Valid prioFn hashFn t₁) (h₂ : Valid prioFn hashFn t₂)
    (helem : elements t₁ = elements t₂) (hinj : Set.InjOn prioFn (elements t₁ : Set K)) :
    rootMH t₁ = rootMH t₂ :=
  congrArg rootMH (h₁.eq_of_elements_eq h₂ helem hinj)

end ValidityAndDeterminism

section Rotations

variable {K P H : Type*} [LinearOrder H] [Zero H]

/-- Right rotation restoring heap order while recomputing Merkle hashes of both rotated nodes
(`RightRotate`, `alg:utils`, `main.tex:181-192`). -/
def rotateRight (hashFn : K → H → H → H) : CMTree K P H → CMTree K P H
  | .node x (.node y a b) c =>
    let newRight := mkNode hashFn x.key x.priority b c
    mkNode hashFn y.key y.priority a newRight
  | t => t

/-- Left rotation restoring heap order while recomputing Merkle hashes of both rotated nodes
(`LeftRotate`, `alg:utils`, `main.tex:194-205`). -/
def rotateLeft (hashFn : K → H → H → H) : CMTree K P H → CMTree K P H
  | .node x a (.node y b c) =>
    let newLeft := mkNode hashFn x.key x.priority a b
    mkNode hashFn y.key y.priority newLeft c
  | t => t

/-- Equation lemma for `rotateRight` on a node with a nonempty left child. -/
@[simp] theorem rotateRight_node_left (hashFn : K → H → H → H) (x y : CMTNode K P H)
    (a b c : CMTree K P H) :
    rotateRight hashFn (.node x (.node y a b) c) =
      mkNode hashFn y.key y.priority a (mkNode hashFn x.key x.priority b c) := by
  simp [rotateRight]

/-- Equation lemma for `rotateRight` when the left child is empty. -/
@[simp] theorem rotateRight_node_nil (hashFn : K → H → H → H) (x : CMTNode K P H)
    (c : CMTree K P H) :
    rotateRight hashFn (.node x .nil c) = .node x .nil c := by
  simp [rotateRight]

/-- Equation lemma for `rotateRight` on an empty tree. -/
@[simp] theorem rotateRight_nil (hashFn : K → H → H → H) :
    rotateRight hashFn (.nil : CMTree K P H) = .nil := by
  simp [rotateRight]

/-- Equation lemma for `rotateLeft` on a node with a nonempty right child. -/
@[simp] theorem rotateLeft_node_right (hashFn : K → H → H → H) (x y : CMTNode K P H)
    (a b c : CMTree K P H) :
    rotateLeft hashFn (.node x a (.node y b c)) =
      mkNode hashFn y.key y.priority (mkNode hashFn x.key x.priority a b) c := by
  simp [rotateLeft]

/-- Equation lemma for `rotateLeft` when the right child is empty. -/
@[simp] theorem rotateLeft_node_nil (hashFn : K → H → H → H) (x : CMTNode K P H)
    (a : CMTree K P H) :
    rotateLeft hashFn (.node x a .nil) = .node x a .nil := by
  simp [rotateLeft]

/-- Equation lemma for `rotateLeft` on an empty tree. -/
@[simp] theorem rotateLeft_nil (hashFn : K → H → H → H) :
    rotateLeft hashFn (.nil : CMTree K P H) = .nil := by
  simp [rotateLeft]

/-- Right rotation preserves `PriorityConsistent`. -/
theorem priorityConsistent_rotateRight {prioFn : K → P} (hashFn : K → H → H → H)
    {t : CMTree K P H} (ht : PriorityConsistent prioFn t) :
    PriorityConsistent prioFn (rotateRight hashFn t) := by
  cases t with
  | nil => exact ht
  | node x l c =>
    cases l with
    | nil => exact ht
    | node y a b =>
      obtain ⟨hx, ⟨hy, ha, hb⟩, hc⟩ := ht
      exact ⟨hy, ha, ⟨hx, hb, hc⟩⟩

/-- Left rotation preserves `PriorityConsistent`. -/
theorem priorityConsistent_rotateLeft {prioFn : K → P} (hashFn : K → H → H → H)
    {t : CMTree K P H} (ht : PriorityConsistent prioFn t) :
    PriorityConsistent prioFn (rotateLeft hashFn t) := by
  cases t with
  | nil => exact ht
  | node x a r =>
    cases r with
    | nil => exact ht
    | node y b c =>
      obtain ⟨hx, ha, ⟨hy, hb, hc⟩⟩ := ht
      exact ⟨hy, ⟨hx, ha, hb⟩, hc⟩

/-- Right rotation preserves `MerkleConsistent`. -/
theorem merkleConsistent_rotateRight (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : MerkleConsistent hashFn t) : MerkleConsistent hashFn (rotateRight hashFn t) := by
  cases t with
  | nil => exact ht
  | node x l c =>
    cases l with
    | nil => exact ht
    | node y a b =>
      obtain ⟨_, ⟨_, ha, hb⟩, hc⟩ := ht
      exact merkleConsistent_mkNode ha (merkleConsistent_mkNode hb hc)

/-- Left rotation preserves `MerkleConsistent`. -/
theorem merkleConsistent_rotateLeft (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : MerkleConsistent hashFn t) : MerkleConsistent hashFn (rotateLeft hashFn t) := by
  cases t with
  | nil => exact ht
  | node x a r =>
    cases r with
    | nil => exact ht
    | node y b c =>
      obtain ⟨_, ha, ⟨_, hb, hc⟩⟩ := ht
      exact merkleConsistent_mkNode (merkleConsistent_mkNode ha hb) hc

/-- Right rotation preserves the represented finite set of keys. -/
theorem elements_rotateRight [LinearOrder K] (hashFn : K → H → H → H) (t : CMTree K P H) :
    elements (rotateRight hashFn t) = elements t := by
  cases t with
  | nil => rfl
  | node x l c =>
    cases l with
    | nil => rfl
    | node y a b =>
      ext z
      simp only [rotateRight_node_left, elements_mkNode, elements_node, Finset.mem_insert,
        Finset.mem_union]
      tauto

/-- Left rotation preserves the represented finite set of keys. -/
theorem elements_rotateLeft [LinearOrder K] (hashFn : K → H → H → H) (t : CMTree K P H) :
    elements (rotateLeft hashFn t) = elements t := by
  cases t with
  | nil => rfl
  | node x a r =>
    cases r with
    | nil => rfl
    | node y b c =>
      ext z
      simp only [rotateLeft_node_right, elements_mkNode, elements_node, Finset.mem_insert,
        Finset.mem_union]
      tauto

/-- Right rotation preserves strict BST ordering. -/
theorem ordered_rotateRight [LinearOrder K] (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : Ordered t) : Ordered (rotateRight hashFn t) := by
  cases t with
  | nil => exact ht
  | node x l c =>
    cases l with
    | nil => exact ht
    | node y a b =>
      obtain ⟨⟨ha, hb, hya, hyb⟩, hc, hxl, hxc⟩ := ht
      have hyx : y.key < x.key := hxl y.key (mem_elements_node_iff.mpr (Or.inl rfl))
      have hxb : ∀ z ∈ elements b, z < x.key := fun z hz ↦
        hxl z (mem_elements_node_iff.mpr (Or.inr (Or.inr hz)))
      refine ⟨ha, ⟨hb, hc, hxb, hxc⟩, hya, ?_⟩
      intro z hz
      rcases mem_elements_node_iff.mp hz with rfl | hzb | hzc
      · exact hyx
      · exact hyb z hzb
      · exact lt_trans hyx (hxc z hzc)

/-- Left rotation preserves strict BST ordering. -/
theorem ordered_rotateLeft [LinearOrder K] (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : Ordered t) : Ordered (rotateLeft hashFn t) := by
  cases t with
  | nil => exact ht
  | node x a r =>
    cases r with
    | nil => exact ht
    | node y b c =>
      obtain ⟨ha, ⟨hb, hc, hyb, hyc⟩, hxa, hxr⟩ := ht
      have hxy : x.key < y.key := hxr y.key (mem_elements_node_iff.mpr (Or.inl rfl))
      have hxb : ∀ z ∈ elements b, x.key < z := fun z hz ↦
        hxr z (mem_elements_node_iff.mpr (Or.inr (Or.inl hz)))
      refine ⟨⟨ha, hb, hxa, hxb⟩, hc, ?_, hyc⟩
      intro z hz
      rcases mem_elements_node_iff.mp hz with rfl | hza | hzb
      · exact hxy
      · exact lt_trans (hxa z hza) hxy
      · exact hyb z hzb

/-- Right rotation restores `IsMaxHeap` when `y` has priority at least `x` and `b` fits
under `x`. -/
theorem isMaxHeap_rotateRight [LE P] (hashFn : K → H → H → H) {x y : CMTNode K P H}
    {a b c : CMTree K P H}
    (hl : IsMaxHeap (.node y a b)) (hc : IsMaxHeap c)
    (hxc : RootPrioLE x.priority c) (hxb : RootPrioLE x.priority b)
    (hxy : x.priority ≤ y.priority) :
    IsMaxHeap (rotateRight hashFn (.node x (.node y a b) c)) := by
  obtain ⟨ha, hb, hya, _⟩ := hl
  exact ⟨ha, ⟨hb, hc, hxb, hxc⟩, hya, hxy⟩

/-- Left rotation restores `IsMaxHeap` when `y` has priority at least `x` and `b` fits
under `x`. -/
theorem isMaxHeap_rotateLeft [LE P] (hashFn : K → H → H → H) {x y : CMTNode K P H}
    {a b c : CMTree K P H}
    (ha : IsMaxHeap a) (hr : IsMaxHeap (.node y b c))
    (hxa : RootPrioLE x.priority a) (hxb : RootPrioLE x.priority b)
    (hxy : x.priority ≤ y.priority) :
    IsMaxHeap (rotateLeft hashFn (.node x a (.node y b c))) := by
  obtain ⟨hb, hc, _, hyc⟩ := hr
  exact ⟨⟨ha, hb, hxa, hxb⟩, hc, hxy, hyc⟩

end Rotations

/-- Sharpness of determinism (`Valid.eq_of_elements_eq`): when two distinct keys share the same
priority, two distinct valid CMTs exist over the exact same key set. -/
theorem exists_distinct_trees_same_elements_of_equal_priority
    (hashFn : ℕ → ℕ → ℕ → ℕ) :
    ∃ (prioFn : ℕ → ℕ) (t₁ t₂ : CMTree ℕ ℕ ℕ),
      Valid prioFn hashFn t₁ ∧ Valid prioFn hashFn t₂ ∧
      elements t₁ = elements t₂ ∧ t₁ ≠ t₂ := by
  let prioFn : ℕ → ℕ := fun _ ↦ 1
  let t₁ : CMTree ℕ ℕ ℕ := mkNode hashFn 1 1 .nil (mkNode hashFn 2 1 .nil .nil)
  let t₂ : CMTree ℕ ℕ ℕ := mkNode hashFn 2 1 (mkNode hashFn 1 1 .nil .nil) .nil
  refine ⟨prioFn, t₁, t₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show t₁ = mkNode hashFn 1 1 .nil (mkNode hashFn 2 1 .nil .nil) from rfl,
        mkNode_eq, ordered_node_iff]
      refine ⟨ordered_nil, ?_, by simp, ?_⟩
      · rw [mkNode_eq, ordered_node_iff]
        exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
      · intro x hx
        simp only [elements_mkNode, elements_nil, Finset.union_empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx
        subst hx
        dsimp only
        omega
    · rw [show t₁ = mkNode hashFn 1 1 .nil (mkNode hashFn 2 1 .nil .nil) from rfl,
        mkNode_eq, isMaxHeap_node_iff]
      refine ⟨isMaxHeap_nil, ?_, rootPrioLE_nil _, ?_⟩
      · rw [mkNode_eq, isMaxHeap_node_iff]
        exact ⟨isMaxHeap_nil, isMaxHeap_nil, rootPrioLE_nil _, rootPrioLE_nil _⟩
      · rw [mkNode_eq, rootPrioLE_node]
    · exact priorityConsistent_mkNode (priorityConsistent_nil prioFn)
        (priorityConsistent_mkNode (priorityConsistent_nil prioFn) (priorityConsistent_nil prioFn))
    · exact merkleConsistent_mkNode (merkleConsistent_nil hashFn)
        (merkleConsistent_mkNode (merkleConsistent_nil hashFn) (merkleConsistent_nil hashFn))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show t₂ = mkNode hashFn 2 1 (mkNode hashFn 1 1 .nil .nil) .nil from rfl,
        mkNode_eq, ordered_node_iff]
      refine ⟨?_, ordered_nil, ?_, by simp⟩
      · rw [mkNode_eq, ordered_node_iff]
        exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
      · intro x hx
        simp only [elements_mkNode, elements_nil, Finset.union_empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx
        subst hx
        dsimp only
        omega
    · rw [show t₂ = mkNode hashFn 2 1 (mkNode hashFn 1 1 .nil .nil) .nil from rfl,
        mkNode_eq, isMaxHeap_node_iff]
      refine ⟨?_, isMaxHeap_nil, ?_, rootPrioLE_nil _⟩
      · rw [mkNode_eq, isMaxHeap_node_iff]
        exact ⟨isMaxHeap_nil, isMaxHeap_nil, rootPrioLE_nil _, rootPrioLE_nil _⟩
      · rw [mkNode_eq, rootPrioLE_node]
    · exact priorityConsistent_mkNode
        (priorityConsistent_mkNode (priorityConsistent_nil prioFn) (priorityConsistent_nil prioFn))
        (priorityConsistent_nil prioFn)
    · exact merkleConsistent_mkNode
        (merkleConsistent_mkNode (merkleConsistent_nil hashFn) (merkleConsistent_nil hashFn))
        (merkleConsistent_nil hashFn)
  · ext x
    simp only [t₁, t₂, elements_mkNode, elements_nil, Finset.union_empty, Finset.empty_union,
      Finset.mem_insert]
    tauto
  · intro h
    have hkey : (keyTree t₁) = (keyTree t₂) := congrArg keyTree h
    simp [t₁, t₂] at hkey

end Papers.arxiv_2504_10944

end
