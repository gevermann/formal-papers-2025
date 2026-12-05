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

public import Papers.arxiv_2504_10944.Defs

/-!
# Cartesian Merkle Tree: Insertion, Removal, Update, and Order Independence

This module formalizes the dynamic CMT operations of Sections 3.1 and 3.2 (`alg:insert`,
`main.tex:209-248`; `alg:remove`, `main.tex:310-359`) and the update operation referenced in the
abstract (`main.tex:55`) of *Cartesian Merkle Tree* (`arXiv:2504.10944`).

## Main definitions

* `insert`, `insertList`, `insertSteps`: BST-guided insertion with upward max-heap rotations
  and full root-path Merkle-hash recomputation (`alg:insert`).
* `insertWithoutAncestorUpdate`: literal model of `alg:insert` (`main.tex:234-245`) omitting
  ancestor `mh` updates when no rotation occurs at an ancestor.
* `sinkAndRemove`, `remove`, `remove?`, `removeSteps`: removal by priority demotion to `-∞`
  via downward rotations (`alg:remove`, `main.tex:316-359`) and upward `mh` recomputation.
* `updateKey`: key replacement via removal followed by insertion (`main.tex:55`).

## Main results

* `elements_insert`, `valid_insert`, `insert_eq_self_of_mem`, `insertSteps_le_height_add_one`.
* `insert_comm`, `insertList_perm_eq`, `rootMH_insertList_perm_eq`: order-independence and
  root-hash determinism under arbitrary insertion permutations with injective priorities.
* `insertWithoutAncestorUpdate_not_merkleConsistent`: concrete counterexample witnessing that
  omitting ancestor `mh` updates in `alg:insert` violates `MerkleConsistent`.
* `elements_remove`, `valid_remove`, `remove?_isSome_iff`, `removeSteps_le_two_mul_height`,
  `remove_insert_cancel`, `insert_remove_cancel`, `remove_comm`.
* `elements_updateKey`, `valid_updateKey`.
-/

public section

namespace Papers.arxiv_2504_10944

section StepCounts

variable {K P H : Type*} [LinearOrder K]

/-- Step count (nodes visited on descent plus leaf creation) for `insert`. -/
def insertSteps (k : K) : CMTree K P H → ℕ
  | .nil => 1
  | .node n l r =>
    if k < n.key then 1 + insertSteps k l
    else if n.key < k then 1 + insertSteps k r
    else 1

/-- Step count of inserting into an empty tree is `1`. -/
@[simp] theorem insertSteps_nil (k : K) : insertSteps k (.nil : CMTree K P H) = 1 := by
  simp [insertSteps]

/-- `insertSteps` is bounded by `t.height + 1`. -/
theorem insertSteps_le_height_add_one (k : K) (t : CMTree K P H) :
    insertSteps k t ≤ t.height + 1 := by
  induction t with
  | nil => simp [BinaryTree.height]
  | node n l r ihl ihr =>
    simp only [insertSteps, BinaryTree.height]
    split_ifs <;> omega

end StepCounts

section SinkSteps

variable {K P H : Type*} [LinearOrder P]

/-- Exact downward rotation count performed while sinking a removed node to a leaf. -/
def sinkAndRemoveSteps : CMTree K P H → CMTree K P H → ℕ
  | .nil, _ => 0
  | _, .nil => 0
  | .node nl ll lr, .node nr rl rr =>
    if nr.priority < nl.priority then
      1 + sinkAndRemoveSteps lr (.node nr rl rr)
    else
      1 + sinkAndRemoveSteps (.node nl ll lr) rl
termination_by l r => l.numNodes + r.numNodes
decreasing_by
  all_goals simp [BinaryTree.numNodes]; omega

/-- `sinkAndRemoveSteps` is bounded by `l.height + r.height`. -/
theorem sinkAndRemoveSteps_le_height_add (l r : CMTree K P H) :
    sinkAndRemoveSteps l r ≤ l.height + r.height := by
  fun_induction sinkAndRemoveSteps l r with
  | case1 => simp
  | case2 => simp
  | case3 nl ll lr nr rl rr hlt ih =>
    simp only [BinaryTree.height] at ih ⊢
    omega
  | case4 nl ll lr nr rl rr hge ih =>
    simp only [BinaryTree.height] at ih ⊢
    omega

end SinkSteps

section RemoveStepCounts

variable {K P H : Type*} [LinearOrder K] [LinearOrder P]

/-- Total step count (search descent + downward sink rotations) of `remove`. -/
def removeSteps (k : K) : CMTree K P H → ℕ
  | .nil => 0
  | .node n l r =>
    if k < n.key then 1 + removeSteps k l
    else if n.key < k then 1 + removeSteps k r
    else 1 + sinkAndRemoveSteps l r

/-- Step count of removing from an empty tree is `0`. -/
@[simp] theorem removeSteps_nil (k : K) : removeSteps k (.nil : CMTree K P H) = 0 := by
  simp [removeSteps]

/-- `removeSteps` is bounded by `2 * t.height`. -/
theorem removeSteps_le_two_mul_height (k : K) (t : CMTree K P H) :
    removeSteps k t ≤ 2 * t.height := by
  induction t with
  | nil => simp [BinaryTree.height]
  | node n l r ihl ihr =>
    simp only [removeSteps, BinaryTree.height]
    split_ifs
    · omega
    · omega
    · have hs := sinkAndRemoveSteps_le_height_add l r
      omega

end RemoveStepCounts

section RebalanceDefs

variable {K P H : Type*} [LinearOrder P] [LinearOrder H] [Zero H]

/-- Rebalance a node with updated left child `l'` by rotating right if `l'` outranks `n`. -/
def rebalanceLeft (hashFn : K → H → H → H) (n : CMTNode K P H)
    (l' r : CMTree K P H) : CMTree K P H :=
  let t' := mkNode hashFn n.key n.priority l' r
  match l' with
  | .node ln _ _ => if n.priority < ln.priority then rotateRight hashFn t' else t'
  | .nil => t'

/-- Rebalance a node with updated right child `r'` by rotating left if `r'` outranks `n`. -/
def rebalanceRight (hashFn : K → H → H → H) (n : CMTNode K P H)
    (l r' : CMTree K P H) : CMTree K P H :=
  let t' := mkNode hashFn n.key n.priority l r'
  match r' with
  | .node rn _ _ => if n.priority < rn.priority then rotateLeft hashFn t' else t'
  | .nil => t'

private theorem priorityConsistent_rebalanceLeft {prioFn : K → P} (hashFn : K → H → H → H)
    {n : CMTNode K P H} {l' r : CMTree K P H}
    (hn : n.priority = prioFn n.key) (hl : PriorityConsistent prioFn l')
    (hr : PriorityConsistent prioFn r) :
    PriorityConsistent prioFn (rebalanceLeft hashFn n l' r) := by
  have ht' : PriorityConsistent prioFn (mkNode hashFn n.key n.priority l' r) := by
    rw [mkNode_eq, priorityConsistent_node_iff]
    exact ⟨hn, hl, hr⟩
  unfold rebalanceLeft
  cases l' with
  | nil => exact ht'
  | node ln a b =>
    dsimp only
    split_ifs
    · exact priorityConsistent_rotateRight hashFn ht'
    · exact ht'

private theorem priorityConsistent_rebalanceRight {prioFn : K → P} (hashFn : K → H → H → H)
    {n : CMTNode K P H} {l r' : CMTree K P H}
    (hn : n.priority = prioFn n.key) (hl : PriorityConsistent prioFn l)
    (hr : PriorityConsistent prioFn r') :
    PriorityConsistent prioFn (rebalanceRight hashFn n l r') := by
  have ht' : PriorityConsistent prioFn (mkNode hashFn n.key n.priority l r') := by
    rw [mkNode_eq, priorityConsistent_node_iff]
    exact ⟨hn, hl, hr⟩
  unfold rebalanceRight
  cases r' with
  | nil => exact ht'
  | node rn a b =>
    dsimp only
    split_ifs
    · exact priorityConsistent_rotateLeft hashFn ht'
    · exact ht'

private theorem merkleConsistent_rebalanceLeft (hashFn : K → H → H → H) {n : CMTNode K P H}
    {l' r : CMTree K P H} (hl : MerkleConsistent hashFn l') (hr : MerkleConsistent hashFn r) :
    MerkleConsistent hashFn (rebalanceLeft hashFn n l' r) := by
  have ht' := merkleConsistent_mkNode (k := n.key) (p := n.priority) hl hr
  unfold rebalanceLeft
  cases l' with
  | nil => exact ht'
  | node ln a b =>
    dsimp only
    split_ifs
    · exact merkleConsistent_rotateRight hashFn ht'
    · exact ht'

private theorem merkleConsistent_rebalanceRight (hashFn : K → H → H → H) {n : CMTNode K P H}
    {l r' : CMTree K P H} (hl : MerkleConsistent hashFn l) (hr : MerkleConsistent hashFn r') :
    MerkleConsistent hashFn (rebalanceRight hashFn n l r') := by
  have ht' := merkleConsistent_mkNode (k := n.key) (p := n.priority) hl hr
  unfold rebalanceRight
  cases r' with
  | nil => exact ht'
  | node rn a b =>
    dsimp only
    split_ifs
    · exact merkleConsistent_rotateLeft hashFn ht'
    · exact ht'

end RebalanceDefs

section InsertDefs

variable {K P H : Type*} [LinearOrder K] [LinearOrder P] [LinearOrder H] [Zero H]

private theorem elements_rebalanceLeft (hashFn : K → H → H → H) (n : CMTNode K P H)
    (l' r : CMTree K P H) :
    elements (rebalanceLeft hashFn n l' r) = Insert.insert n.key (elements l' ∪ elements r) := by
  unfold rebalanceLeft
  cases l' with
  | nil => simp
  | node ln a b =>
    dsimp only
    split_ifs
    · rw [elements_rotateRight, elements_mkNode]
    · rw [elements_mkNode]

private theorem elements_rebalanceRight (hashFn : K → H → H → H) (n : CMTNode K P H)
    (l r' : CMTree K P H) :
    elements (rebalanceRight hashFn n l r') = Insert.insert n.key (elements l ∪ elements r') := by
  unfold rebalanceRight
  cases r' with
  | nil => simp
  | node rn a b =>
    dsimp only
    split_ifs
    · rw [elements_rotateLeft, elements_mkNode]
    · rw [elements_mkNode]

private theorem ordered_rebalanceLeft (hashFn : K → H → H → H) {n : CMTNode K P H}
    {l' r : CMTree K P H} (ht' : Ordered (mkNode hashFn n.key n.priority l' r)) :
    Ordered (rebalanceLeft hashFn n l' r) := by
  unfold rebalanceLeft
  cases l' with
  | nil => exact ht'
  | node ln a b =>
    dsimp only
    split_ifs
    · exact ordered_rotateRight hashFn ht'
    · exact ht'

private theorem ordered_rebalanceRight (hashFn : K → H → H → H) {n : CMTNode K P H}
    {l r' : CMTree K P H} (ht' : Ordered (mkNode hashFn n.key n.priority l r')) :
    Ordered (rebalanceRight hashFn n l r') := by
  unfold rebalanceRight
  cases r' with
  | nil => exact ht'
  | node rn a b =>
    dsimp only
    split_ifs
    · exact ordered_rotateLeft hashFn ht'
    · exact ht'

/-- Insert key `k` into a CMT, restoring the max-heap invariant via rotations and recomputing
Merkle hashes along the entire search path up to the root (repaired `alg:insert`,
`main.tex:215-248`). Re-inserting an existing key leaves the tree unchanged. -/
def insert (prioFn : K → P) (hashFn : K → H → H → H) (k : K) : CMTree K P H → CMTree K P H
  | .nil => mkNode hashFn k (prioFn k) .nil .nil
  | .node n l r =>
    if k < n.key then rebalanceLeft hashFn n (insert prioFn hashFn k l) r
    else if n.key < k then rebalanceRight hashFn n l (insert prioFn hashFn k r)
    else .node n l r

/-- Inserting into an empty tree creates a single-node CMT. -/
@[simp] theorem insert_nil (prioFn : K → P) (hashFn : K → H → H → H) (k : K) :
    insert prioFn hashFn k .nil = mkNode hashFn k (prioFn k) .nil .nil := by
  simp [insert]

/-- Equation lemma for `insert` descending into the left subtree (`k < n.key`). -/
theorem insert_node_of_lt (prioFn : K → P) (hashFn : K → H → H → H) {k : K}
    {n : CMTNode K P H} {l r : CMTree K P H} (h : k < n.key) :
    insert prioFn hashFn k (.node n l r) =
      rebalanceLeft hashFn n (insert prioFn hashFn k l) r := by
  rw [insert]
  simp [h]

/-- Equation lemma for `insert` descending into the right subtree (`n.key < k`). -/
theorem insert_node_of_gt (prioFn : K → P) (hashFn : K → H → H → H) {k : K}
    {n : CMTNode K P H} {l r : CMTree K P H} (h : n.key < k) :
    insert prioFn hashFn k (.node n l r) =
      rebalanceRight hashFn n l (insert prioFn hashFn k r) := by
  rw [insert]
  simp [h, not_lt_of_gt h]

/-- Equation lemma for `insert` when `k = n.key`. -/
@[simp] theorem insert_node_eq (prioFn : K → P) (hashFn : K → H → H → H)
    (n : CMTNode K P H) (l r : CMTree K P H) :
    insert prioFn hashFn n.key (.node n l r) = .node n l r := by
  simp [insert]

/-- Inserting a key adds exactly `k` to `elements t`. -/
theorem elements_insert (prioFn : K → P) (hashFn : K → H → H → H) (k : K) (t : CMTree K P H) :
    elements (insert prioFn hashFn k t) = Insert.insert k (elements t) := by
  induction t with
  | nil => simp [insert_nil]
  | node n l r ihl ihr =>
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt, elements_rebalanceLeft, ihl]
      ext x
      simp only [elements_node, Finset.mem_insert, Finset.mem_union]
      tauto
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt, elements_rebalanceRight, ihr]
        ext x
        simp only [elements_node, Finset.mem_insert, Finset.mem_union]
        tauto
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [insert_node_eq]
        ext x
        simp only [elements_node, Finset.mem_insert, Finset.mem_union]
        tauto

/-- `insert` preserves strict BST ordering. -/
theorem ordered_insert (prioFn : K → P) (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : Ordered t) (k : K) : Ordered (insert prioFn hashFn k t) := by
  induction t with
  | nil =>
    rw [insert_nil, mkNode_eq, ordered_node_iff]
    exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hln, hnr⟩ := (ordered_node_iff n l r).mp ht
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt]
      refine ordered_rebalanceLeft hashFn ?_
      rw [mkNode_eq, ordered_node_iff]
      refine ⟨ihl hl, hr, ?_, hnr⟩
      intro x hx
      rw [elements_insert, Finset.mem_insert] at hx
      exact hx.elim (fun h ↦ h ▸ hlt) (hln x)
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt]
        refine ordered_rebalanceRight hashFn ?_
        rw [mkNode_eq, ordered_node_iff]
        refine ⟨hl, ihr hr, hln, ?_⟩
        intro x hx
        rw [elements_insert, Finset.mem_insert] at hx
        exact hx.elim (fun h ↦ h ▸ hgt) (hnr x)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [insert_node_eq]
        exact ht

/-- `insert` preserves `PriorityConsistent`. -/
theorem priorityConsistent_insert (prioFn : K → P) (hashFn : K → H → H → H) {t : CMTree K P H}
    (hp : PriorityConsistent prioFn t) (k : K) :
    PriorityConsistent prioFn (insert prioFn hashFn k t) := by
  induction t with
  | nil =>
    rw [insert_nil]
    exact priorityConsistent_mkNode (priorityConsistent_nil prioFn) (priorityConsistent_nil prioFn)
  | node n l r ihl ihr =>
    obtain ⟨hn, hl, hr⟩ := (priorityConsistent_node_iff prioFn n l r).mp hp
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt]
      exact priorityConsistent_rebalanceLeft hashFn hn (ihl hl) hr
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt]
        exact priorityConsistent_rebalanceRight hashFn hn hl (ihr hr)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [insert_node_eq]
        exact hp

/-- `insert` preserves `MerkleConsistent`. -/
theorem merkleConsistent_insert (prioFn : K → P) (hashFn : K → H → H → H) {t : CMTree K P H}
    (hm : MerkleConsistent hashFn t) (k : K) :
    MerkleConsistent hashFn (insert prioFn hashFn k t) := by
  induction t with
  | nil =>
    rw [insert_nil]
    exact merkleConsistent_mkNode (merkleConsistent_nil hashFn) (merkleConsistent_nil hashFn)
  | node n l r ihl ihr =>
    obtain ⟨_, hl, hr⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt]
      exact merkleConsistent_rebalanceLeft hashFn (ihl hl) hr
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt]
        exact merkleConsistent_rebalanceRight hashFn hl (ihr hr)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [insert_node_eq]
        exact hm

private theorem rootPrioLE_subtrees_of_insert_gt {prioFn : K → P} {hashFn : K → H → H → H}
    {t : CMTree K P H} {k : K} {p : P} {rn : CMTNode K P H} {a b : CMTree K P H}
    (ho : Ordered t) (hh : IsMaxHeap t) (hp : PriorityConsistent prioFn t)
    (hroot : RootPrioLE p t) (heq : insert prioFn hashFn k t = .node rn a b)
    (hgt : p < rn.priority) : RootPrioLE p a ∧ RootPrioLE p b := by
  have hall : ∀ x ∈ elements t, prioFn x ≤ p := prioFn_le_of_rootPrioLE hh hp hroot
  have ho' : Ordered (.node rn a b) := heq ▸ ordered_insert prioFn hashFn ho k
  have hp' : PriorityConsistent prioFn (.node rn a b) :=
    heq ▸ priorityConsistent_insert prioFn hashFn hp k
  obtain ⟨_, _, hrna, hrnb⟩ := (ordered_node_iff rn a b).mp ho'
  obtain ⟨hrnp, hpa, hpb⟩ := (priorityConsistent_node_iff prioFn rn a b).mp hp'
  have hel : elements (.node rn a b) = Insert.insert k (elements t) :=
    heq ▸ elements_insert prioFn hashFn k t
  have hrn_mem : rn.key ∈ Insert.insert k (elements t) := by
    rw [← hel]
    exact mem_elements_node_iff.mpr (Or.inl rfl)
  have hrn_eq_k : rn.key = k := by
    rcases Finset.mem_insert.mp hrn_mem with h | htmem
    · exact h
    · have hle : prioFn rn.key ≤ p := hall rn.key htmem
      rw [← hrnp] at hle
      exact (not_lt_of_ge hle hgt).elim
  constructor
  · cases a with
    | nil => exact rootPrioLE_nil p
    | node na la ra =>
      obtain ⟨hnap, _, _⟩ := (priorityConsistent_node_iff prioFn na la ra).mp hpa
      rw [rootPrioLE_node, hnap]
      have hna_lt : na.key < rn.key := hrna na.key (mem_elements_node_iff.mpr (Or.inl rfl))
      have hna_mem : na.key ∈ Insert.insert k (elements t) := by
        rw [← hel]
        exact mem_elements_node_iff.mpr (Or.inr (Or.inl (mem_elements_node_iff.mpr (Or.inl rfl))))
      rcases Finset.mem_insert.mp hna_mem with hna_k | hna_t
      · rw [hna_k, ← hrn_eq_k] at hna_lt
        exact (lt_irrefl rn.key hna_lt).elim
      · exact hall na.key hna_t
  · cases b with
    | nil => exact rootPrioLE_nil p
    | node nb lb rb =>
      obtain ⟨hnbp, _, _⟩ := (priorityConsistent_node_iff prioFn nb lb rb).mp hpb
      rw [rootPrioLE_node, hnbp]
      have hnb_gt : rn.key < nb.key := hrnb nb.key (mem_elements_node_iff.mpr (Or.inl rfl))
      have hnb_mem : nb.key ∈ Insert.insert k (elements t) := by
        rw [← hel]
        exact mem_elements_node_iff.mpr (Or.inr (Or.inr (mem_elements_node_iff.mpr (Or.inl rfl))))
      rcases Finset.mem_insert.mp hnb_mem with hnb_k | hnb_t
      · rw [hnb_k, ← hrn_eq_k] at hnb_gt
        exact (lt_irrefl rn.key hnb_gt).elim
      · exact hall nb.key hnb_t

/-- `insert` preserves `IsMaxHeap` on ordered, priority-consistent max-heaps. -/
theorem isMaxHeap_insert (prioFn : K → P) (hashFn : K → H → H → H) {t : CMTree K P H}
    (ho : Ordered t) (hh : IsMaxHeap t) (hp : PriorityConsistent prioFn t) (k : K) :
    IsMaxHeap (insert prioFn hashFn k t) := by
  induction t with
  | nil =>
    rw [insert_nil, mkNode_eq, isMaxHeap_node_iff]
    exact ⟨isMaxHeap_nil, isMaxHeap_nil, rootPrioLE_nil _, rootPrioLE_nil _⟩
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, _, _⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hl_heap, hr_heap, hnl, hnr⟩ := (isMaxHeap_node_iff n l r).mp hh
    obtain ⟨_, hl_prio, hr_prio⟩ := (priorityConsistent_node_iff prioFn n l r).mp hp
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt]
      have hl' : IsMaxHeap (insert prioFn hashFn k l) := ihl hl_ord hl_heap hl_prio
      unfold rebalanceLeft
      cases hcase : insert prioFn hashFn k l with
      | nil =>
        rw [mkNode_eq, isMaxHeap_node_iff]
        exact ⟨isMaxHeap_nil, hr_heap, rootPrioLE_nil _, hnr⟩
      | node ln a b =>
        dsimp only
        split_ifs with hpri
        · have hsub := rootPrioLE_subtrees_of_insert_gt hl_ord hl_heap hl_prio hnl hcase hpri
          rw [mkNode_eq]
          exact isMaxHeap_rotateRight hashFn (hcase ▸ hl') hr_heap hnr hsub.2 hpri.le
        · rw [mkNode_eq, isMaxHeap_node_iff]
          exact ⟨hcase ▸ hl', hr_heap, (rootPrioLE_node _ _ _ _).mpr (le_of_not_gt hpri), hnr⟩
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt]
        have hr' : IsMaxHeap (insert prioFn hashFn k r) := ihr hr_ord hr_heap hr_prio
        unfold rebalanceRight
        cases hcase : insert prioFn hashFn k r with
        | nil =>
          rw [mkNode_eq, isMaxHeap_node_iff]
          exact ⟨hl_heap, isMaxHeap_nil, hnl, rootPrioLE_nil _⟩
        | node rn a b =>
          dsimp only
          split_ifs with hpri
          · have hsub := rootPrioLE_subtrees_of_insert_gt hr_ord hr_heap hr_prio hnr hcase hpri
            rw [mkNode_eq]
            exact isMaxHeap_rotateLeft hashFn hl_heap (hcase ▸ hr') hnl hsub.1 hpri.le
          · rw [mkNode_eq, isMaxHeap_node_iff]
            exact ⟨hl_heap, hcase ▸ hr', hnl, (rootPrioLE_node _ _ _ _).mpr (le_of_not_gt hpri)⟩
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [insert_node_eq]
        exact hh

/-- `insert` preserves full CMT validity (`alg:insert`). -/
theorem valid_insert {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) (k : K) :
    Valid prioFn hashFn (insert prioFn hashFn k t) :=
  ⟨ordered_insert prioFn hashFn ht.ordered k,
   isMaxHeap_insert prioFn hashFn ht.ordered ht.isMaxHeap ht.priorityConsistent k,
   priorityConsistent_insert prioFn hashFn ht.priorityConsistent k,
   merkleConsistent_insert prioFn hashFn ht.merkleConsistent k⟩

/-- Inserting a fresh key increases the node count by exactly `1`. -/
theorem numNodes_insert_of_notMem {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) {k : K} (hk : k ∉ elements t) :
    (insert prioFn hashFn k t).numNodes = t.numNodes + 1 := by
  have h1 := card_elements_eq_numNodes (valid_insert ht k).ordered
  have h2 := card_elements_eq_numNodes ht.ordered
  rw [elements_insert, Finset.card_insert_of_notMem hk] at h1
  omega

/-- Re-inserting an already-present key leaves a valid CMT unchanged. -/
theorem insert_eq_self_of_mem {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) {k : K} (hk : k ∈ elements t) :
    insert prioFn hashFn k t = t := by
  induction t with
  | nil => simp at hk
  | node n l r ihl ihr =>
    obtain ⟨_, _, hnl, hnr⟩ := (isMaxHeap_node_iff n l r).mp ht.isMaxHeap
    obtain ⟨hnm, _, _⟩ := (merkleConsistent_node_iff hashFn n l r).mp ht.merkleConsistent
    have hmk : mkNode hashFn n.key n.priority l r = .node n l r := by
      rw [mkNode_eq]
      congr 1
      ext
      · rfl
      · rfl
      · exact hnm.symm
    by_cases hlt : k < n.key
    · rw [insert_node_of_lt prioFn hashFn hlt]
      have hkl : k ∈ elements l := (mem_elements_node_of_lt ht.ordered hlt).mp hk
      rw [ihl ht.left hkl]
      unfold rebalanceLeft
      rw [hmk]
      cases l with
      | nil => rfl
      | node ln a b =>
        have hle : ln.priority ≤ n.priority := (rootPrioLE_node _ _ _ _).mp hnl
        simp [not_lt_of_ge hle]
    · by_cases hgt : n.key < k
      · rw [insert_node_of_gt prioFn hashFn hgt]
        have hkr : k ∈ elements r := (mem_elements_node_of_gt ht.ordered hgt).mp hk
        rw [ihr ht.right hkr]
        unfold rebalanceRight
        rw [hmk]
        cases r with
        | nil => rfl
        | node rn a b =>
          have hle : rn.priority ≤ n.priority := (rootPrioLE_node _ _ _ _).mp hnr
          simp [not_lt_of_ge hle]
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        exact insert_node_eq prioFn hashFn n l r

/-- Commutativity of `insert`: inserting `k₁` then `k₂` produces the identical CMT as inserting
`k₂` then `k₁` whenever priorities are distinct on the resulting key set (`main.tex:63, 89`). -/
theorem insert_comm {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) (k₁ k₂ : K)
    (hinj : Set.InjOn prioFn
      ((Insert.insert k₁ (Insert.insert k₂ (elements t)) : Finset K) : Set K)) :
    insert prioFn hashFn k₁ (insert prioFn hashFn k₂ t) =
      insert prioFn hashFn k₂ (insert prioFn hashFn k₁ t) := by
  have hv1 := valid_insert (valid_insert ht k₂) k₁
  have hv2 := valid_insert (valid_insert ht k₁) k₂
  have hel1 : elements (insert prioFn hashFn k₁ (insert prioFn hashFn k₂ t)) =
      Insert.insert k₁ (Insert.insert k₂ (elements t)) := by
    rw [elements_insert, elements_insert]
  have hel2 : elements (insert prioFn hashFn k₂ (insert prioFn hashFn k₁ t)) =
      Insert.insert k₁ (Insert.insert k₂ (elements t)) := by
    rw [elements_insert, elements_insert, Finset.insert_comm]
  exact hv1.eq_of_elements_eq hv2 (hel1.trans hel2.symm) (hel1.symm ▸ hinj)

/-- Build a CMT by inserting a list of keys sequentially from `.nil`. -/
def insertList (prioFn : K → P) (hashFn : K → H → H → H) (ks : List K) : CMTree K P H :=
  ks.foldl (fun t k ↦ insert prioFn hashFn k t) .nil

/-- Building a CMT from the empty list gives `.nil`. -/
@[simp] theorem insertList_nil (prioFn : K → P) (hashFn : K → H → H → H) :
    insertList prioFn hashFn [] = .nil := by
  simp [insertList]

/-- Appending one key at the end of `insertList` equals `insert`. -/
theorem insertList_append_singleton (prioFn : K → P) (hashFn : K → H → H → H)
    (ks : List K) (k : K) :
    insertList prioFn hashFn (ks ++ [k]) =
      insert prioFn hashFn k (insertList prioFn hashFn ks) := by
  simp [insertList]

private theorem elements_foldl_insert (prioFn : K → P) (hashFn : K → H → H → H)
    (t : CMTree K P H) (ks : List K) :
    elements (ks.foldl (fun acc k ↦ insert prioFn hashFn k acc) t) =
      elements t ∪ ks.toFinset := by
  induction ks generalizing t with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, elements_insert, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- The key set of `insertList` is exactly `ks.toFinset`. -/
theorem elements_insertList (prioFn : K → P) (hashFn : K → H → H → H) (ks : List K) :
    elements (insertList prioFn hashFn ks) = ks.toFinset := by
  simpa [insertList] using elements_foldl_insert prioFn hashFn .nil ks

private theorem valid_foldl_insert {prioFn : K → P} {hashFn : K → H → H → H}
    {t : CMTree K P H} (ht : Valid prioFn hashFn t) (ks : List K) :
    Valid prioFn hashFn (ks.foldl (fun acc k ↦ insert prioFn hashFn k acc) t) := by
  induction ks generalizing t with
  | nil => exact ht
  | cons k ks ih => exact ih (valid_insert ht k)

/-- `insertList` always produces a valid CMT. -/
theorem valid_insertList (prioFn : K → P) (hashFn : K → H → H → H) (ks : List K) :
    Valid prioFn hashFn (insertList prioFn hashFn ks) :=
  valid_foldl_insert (valid_nil prioFn hashFn) ks

/-- Order-independence / determinism of CMT construction (`main.tex:63, 89`): any two permutations
of a list of keys with distinct priorities produce the exact same CMT. -/
theorem insertList_perm_eq (prioFn : K → P) (hashFn : K → H → H → H)
    {l₁ l₂ : List K} (hperm : l₁.Perm l₂)
    (hinj : Set.InjOn prioFn (l₁.toFinset : Set K)) :
    insertList prioFn hashFn l₁ = insertList prioFn hashFn l₂ := by
  have hv1 := valid_insertList prioFn hashFn l₁
  have hv2 := valid_insertList prioFn hashFn l₂
  have hel : elements (insertList prioFn hashFn l₁) = elements (insertList prioFn hashFn l₂) := by
    rw [elements_insertList, elements_insertList]
    ext x
    simp [List.mem_toFinset, hperm.mem_iff]
  exact hv1.eq_of_elements_eq hv2 hel (by simpa [elements_insertList] using hinj)

/-- Corollary: the root Merkle hash of a CMT depends only on the set of inserted keys, not on
insertion order. -/
theorem rootMH_insertList_perm_eq (prioFn : K → P) (hashFn : K → H → H → H)
    {l₁ l₂ : List K} (hperm : l₁.Perm l₂)
    (hinj : Set.InjOn prioFn (l₁.toFinset : Set K)) :
    rootMH (insertList prioFn hashFn l₁) = rootMH (insertList prioFn hashFn l₂) :=
  congrArg rootMH (insertList_perm_eq prioFn hashFn hperm hinj)

/-- Literal model of `alg:insert` (`main.tex:215-248`) omitting ancestor Merkle-hash updates when
no rotation occurs (`Parent.Priority ≥ Node.Priority`). Used to witness the missing upward
re-hashing step in `alg:insert`. -/
def insertWithoutAncestorUpdate (prioFn : K → P) (hashFn : K → H → H → H) (k : K) :
    CMTree K P H → CMTree K P H
  | .nil => mkNode hashFn k (prioFn k) .nil .nil
  | .node n l r =>
    if k < n.key then
      let l' := insertWithoutAncestorUpdate prioFn hashFn k l
      match l' with
      | .node ln _ _ =>
        if n.priority < ln.priority then rotateRight hashFn (.node n l' r) else .node n l' r
      | .nil => .node n l' r
    else if n.key < k then
      let r' := insertWithoutAncestorUpdate prioFn hashFn k r
      match r' with
      | .node rn _ _ =>
        if n.priority < rn.priority then rotateLeft hashFn (.node n l r') else .node n l r'
      | .nil => .node n l r'
    else
      .node n l r

end InsertDefs

/-- Discrepancy witness for `alg:insert` (`main.tex:234-245`): when a newly inserted key has lower
priority than its parent, the rotation `while` loop executes zero times, leaving the parent's
cached `merkleHash` stale and violating `MerkleConsistent`. -/
theorem insertWithoutAncestorUpdate_not_merkleConsistent :
    ∃ (prioFn : ℕ → ℕ) (hashFn : ℕ → ℕ → ℕ → ℕ) (t : CMTree ℕ ℕ ℕ) (k : ℕ),
      Valid prioFn hashFn t ∧
      ¬ MerkleConsistent hashFn (insertWithoutAncestorUpdate prioFn hashFn k t) := by
  let prioFn : ℕ → ℕ := fun x ↦ x * 10
  let hashFn : ℕ → ℕ → ℕ → ℕ := fun k a b ↦ k + a + b + 1
  let t : CMTree ℕ ℕ ℕ := mkNode hashFn 10 (prioFn 10) .nil .nil
  refine ⟨prioFn, hashFn, t, 5, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show t = mkNode hashFn 10 (prioFn 10) .nil .nil from rfl, mkNode_eq, ordered_node_iff]
      exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
    · rw [show t = mkNode hashFn 10 (prioFn 10) .nil .nil from rfl, mkNode_eq, isMaxHeap_node_iff]
      exact ⟨isMaxHeap_nil, isMaxHeap_nil, rootPrioLE_nil _, rootPrioLE_nil _⟩
    · exact priorityConsistent_mkNode (priorityConsistent_nil prioFn)
        (priorityConsistent_nil prioFn)
    · exact merkleConsistent_mkNode (merkleConsistent_nil hashFn) (merkleConsistent_nil hashFn)
  · intro hm
    have hcalc : insertWithoutAncestorUpdate prioFn hashFn 5 t =
        .node ⟨10, 100, 11⟩ (.node ⟨5, 50, 6⟩ .nil .nil) .nil := by
      have h5 : calculateMH hashFn 5 0 0 = 6 := by
        rw [calculateMH_of_le _ _ le_rfl]
      have h10 : calculateMH hashFn 10 0 0 = 11 := by
        rw [calculateMH_of_le _ _ le_rfl]
      simp [t, mkNode_eq, prioFn, hashFn, insertWithoutAncestorUpdate, h5, h10]
    rw [hcalc, merkleConsistent_node_iff] at hm
    have hneq : (11 : ℕ) = calculateMH hashFn 10 6 0 := by
      simpa [rootMH_node, rootMH_nil] using hm.1
    rw [calculateMH_comm, calculateMH_of_le _ _ (Nat.zero_le 6)] at hneq
    dsimp only [hashFn] at hneq
    omega

section SinkDefs

variable {K P H : Type*} [LinearOrder P] [LinearOrder H] [Zero H]

/-- Demote a removed node (`n.p ← -∞`) by repeatedly rotating up the higher-priority child until
the target becomes a leaf and is dropped, recomputing Merkle hashes on the way back up
(`alg:remove`, `main.tex:333-356`). -/
def sinkAndRemove (hashFn : K → H → H → H) : CMTree K P H → CMTree K P H → CMTree K P H
  | .nil, r => r
  | l, .nil => l
  | .node nl ll lr, .node nr rl rr =>
    if nr.priority < nl.priority then
      mkNode hashFn nl.key nl.priority ll (sinkAndRemove hashFn lr (.node nr rl rr))
    else
      mkNode hashFn nr.key nr.priority (sinkAndRemove hashFn (.node nl ll lr) rl) rr
termination_by l r => l.numNodes + r.numNodes
decreasing_by
  all_goals simp [BinaryTree.numNodes]; omega

/-- Equation lemma for `sinkAndRemove` with empty left child. -/
@[simp] theorem sinkAndRemove_nil_left (hashFn : K → H → H → H) (r : CMTree K P H) :
    sinkAndRemove hashFn .nil r = r := by
  rw [sinkAndRemove]

/-- Equation lemma for `sinkAndRemove` with empty right child. -/
@[simp] theorem sinkAndRemove_nil_right (hashFn : K → H → H → H) (l : CMTree K P H) :
    sinkAndRemove hashFn l .nil = l := by
  cases l <;> simp [sinkAndRemove]

/-- Equation lemma for `sinkAndRemove` with two nonempty children. -/
theorem sinkAndRemove_node_node (hashFn : K → H → H → H)
    (nl nr : CMTNode K P H) (ll lr rl rr : CMTree K P H) :
    sinkAndRemove hashFn (.node nl ll lr) (.node nr rl rr) =
      if nr.priority < nl.priority then
        mkNode hashFn nl.key nl.priority ll (sinkAndRemove hashFn lr (.node nr rl rr))
      else
        mkNode hashFn nr.key nr.priority (sinkAndRemove hashFn (.node nl ll lr) rl) rr := by
  rw [sinkAndRemove]

/-- `sinkAndRemove` preserves `PriorityConsistent`. -/
theorem priorityConsistent_sinkAndRemove {prioFn : K → P} (hashFn : K → H → H → H)
    {l r : CMTree K P H} (hl : PriorityConsistent prioFn l) (hr : PriorityConsistent prioFn r) :
    PriorityConsistent prioFn (sinkAndRemove hashFn l r) := by
  fun_induction sinkAndRemove hashFn l r with
  | case1 r => exact hr
  | case2 l => exact hl
  | case3 nl ll lr nr rl rr hlt ih =>
    obtain ⟨hnl, hll, hlr⟩ := (priorityConsistent_node_iff prioFn nl ll lr).mp hl
    rw [mkNode_eq, priorityConsistent_node_iff]
    exact ⟨hnl, hll, ih hlr hr⟩
  | case4 nl ll lr nr rl rr hge ih =>
    obtain ⟨hnr, hrl, hrr⟩ := (priorityConsistent_node_iff prioFn nr rl rr).mp hr
    rw [mkNode_eq, priorityConsistent_node_iff]
    exact ⟨hnr, ih hl hrl, hrr⟩

/-- `sinkAndRemove` preserves `MerkleConsistent`. -/
theorem merkleConsistent_sinkAndRemove (hashFn : K → H → H → H)
    {l r : CMTree K P H} (hl : MerkleConsistent hashFn l) (hr : MerkleConsistent hashFn r) :
    MerkleConsistent hashFn (sinkAndRemove hashFn l r) := by
  fun_induction sinkAndRemove hashFn l r with
  | case1 r => exact hr
  | case2 l => exact hl
  | case3 nl ll lr nr rl rr hlt ih =>
    obtain ⟨_, hll, hlr⟩ := (merkleConsistent_node_iff hashFn nl ll lr).mp hl
    exact merkleConsistent_mkNode hll (ih hlr hr)
  | case4 nl ll lr nr rl rr hge ih =>
    obtain ⟨_, hrl, hrr⟩ := (merkleConsistent_node_iff hashFn nr rl rr).mp hr
    exact merkleConsistent_mkNode (ih hl hrl) hrr

/-- `sinkAndRemove` preserves an upper bound on root priorities. -/
theorem rootPrioLE_sinkAndRemove (hashFn : K → H → H → H) {p : P} {l r : CMTree K P H}
    (hl : RootPrioLE p l) (hr : RootPrioLE p r) :
    RootPrioLE p (sinkAndRemove hashFn l r) := by
  cases l with
  | nil => simpa using hr
  | node nl ll lr =>
    cases r with
    | nil => simpa using hl
    | node nr rl rr =>
      rw [sinkAndRemove_node_node]
      split_ifs
      · rw [mkNode_eq, rootPrioLE_node]
        exact (rootPrioLE_node p nl ll lr).mp hl
      · rw [mkNode_eq, rootPrioLE_node]
        exact (rootPrioLE_node p nr rl rr).mp hr

/-- `sinkAndRemove` preserves `IsMaxHeap`. -/
theorem isMaxHeap_sinkAndRemove (hashFn : K → H → H → H) {l r : CMTree K P H}
    (hl : IsMaxHeap l) (hr : IsMaxHeap r) : IsMaxHeap (sinkAndRemove hashFn l r) := by
  fun_induction sinkAndRemove hashFn l r with
  | case1 r => exact hr
  | case2 l => exact hl
  | case3 nl ll lr nr rl rr hlt ih =>
    obtain ⟨hll, hlr, hnll, hnlr⟩ := (isMaxHeap_node_iff nl ll lr).mp hl
    rw [mkNode_eq, isMaxHeap_node_iff]
    refine ⟨hll, ih hlr hr, hnll, ?_⟩
    exact rootPrioLE_sinkAndRemove hashFn hnlr ((rootPrioLE_node _ _ _ _).mpr hlt.le)
  | case4 nl ll lr nr rl rr hge ih =>
    obtain ⟨hrl, hrr, hnrl, hnrr⟩ := (isMaxHeap_node_iff nr rl rr).mp hr
    rw [mkNode_eq, isMaxHeap_node_iff]
    refine ⟨ih hl hrl, hrr, ?_, hnrr⟩
    exact rootPrioLE_sinkAndRemove hashFn ((rootPrioLE_node _ _ _ _).mpr (le_of_not_gt hge)) hnrl

end SinkDefs

section RemoveDefs

variable {K P H : Type*} [LinearOrder K] [LinearOrder P] [LinearOrder H] [Zero H]

/-- `sinkAndRemove` preserves the union of stored keys. -/
theorem elements_sinkAndRemove (hashFn : K → H → H → H) (l r : CMTree K P H) :
    elements (sinkAndRemove hashFn l r) = elements l ∪ elements r := by
  fun_induction sinkAndRemove hashFn l r with
  | case1 r => simp
  | case2 l => simp
  | case3 nl ll lr nr rl rr hlt ih =>
    rw [elements_mkNode, ih]
    ext x
    simp only [elements_node, Finset.mem_insert, Finset.mem_union]
    tauto
  | case4 nl ll lr nr rl rr hge ih =>
    rw [elements_mkNode, ih]
    ext x
    simp only [elements_node, Finset.mem_insert, Finset.mem_union]
    tauto

/-- `sinkAndRemove` preserves strict BST ordering when all keys of `l` precede all keys of `r`. -/
theorem ordered_sinkAndRemove (hashFn : K → H → H → H) {l r : CMTree K P H}
    (hl : Ordered l) (hr : Ordered r) (hsep : ∀ x ∈ elements l, ∀ y ∈ elements r, x < y) :
    Ordered (sinkAndRemove hashFn l r) := by
  fun_induction sinkAndRemove hashFn l r with
  | case1 r => exact hr
  | case2 l => exact hl
  | case3 nl ll lr nr rl rr hlt ih =>
    obtain ⟨hll, hlr, hnll, hnlr⟩ := (ordered_node_iff nl ll lr).mp hl
    have hsep' : ∀ x ∈ elements lr, ∀ y ∈ elements (.node nr rl rr), x < y := fun x hx y hy ↦
      hsep x (mem_elements_node_iff.mpr (Or.inr (Or.inr hx))) y hy
    rw [mkNode_eq, ordered_node_iff]
    refine ⟨hll, ih hlr hr hsep', hnll, ?_⟩
    intro y hy
    rw [elements_sinkAndRemove, Finset.mem_union] at hy
    rcases hy with hylr | hyr
    · exact hnlr y hylr
    · exact hsep nl.key (mem_elements_node_iff.mpr (Or.inl rfl)) y hyr
  | case4 nl ll lr nr rl rr hge ih =>
    obtain ⟨hrl, hrr, hnrl, hnrr⟩ := (ordered_node_iff nr rl rr).mp hr
    have hsep' : ∀ x ∈ elements (.node nl ll lr), ∀ y ∈ elements rl, x < y := fun x hx y hy ↦
      hsep x hx y (mem_elements_node_iff.mpr (Or.inr (Or.inl hy)))
    rw [mkNode_eq, ordered_node_iff]
    refine ⟨ih hl hrl hsep', hrr, ?_, hnrr⟩
    intro x hx
    rw [elements_sinkAndRemove, Finset.mem_union] at hx
    rcases hx with hxl | hxrl
    · exact hsep x hxl nr.key (mem_elements_node_iff.mpr (Or.inl rfl))
    · exact hnrl x hxrl

/-- Remove key `k` from a CMT (`alg:remove`, `main.tex:316-359`), returning the tree unchanged if
`k` is absent. -/
def remove (hashFn : K → H → H → H) (k : K) : CMTree K P H → CMTree K P H
  | .nil => .nil
  | .node n l r =>
    if k < n.key then mkNode hashFn n.key n.priority (remove hashFn k l) r
    else if n.key < k then mkNode hashFn n.key n.priority l (remove hashFn k r)
    else sinkAndRemove hashFn l r

/-- Checked removal returning `none` when `k` is not present (`main.tex:328-330`: "Element not
found") and `some (remove hashFn k t)` otherwise. -/
def remove? (hashFn : K → H → H → H) (k : K) (t : CMTree K P H) : Option (CMTree K P H) :=
  if contains k t then some (remove hashFn k t) else none

/-- Removing from an empty tree returns `.nil`. -/
@[simp] theorem remove_nil (hashFn : K → H → H → H) (k : K) :
    remove hashFn k (.nil : CMTree K P H) = .nil := by
  simp [remove]

/-- Equation lemma for `remove` descending left (`k < n.key`). -/
theorem remove_node_of_lt (hashFn : K → H → H → H) {k : K} {n : CMTNode K P H}
    {l r : CMTree K P H} (h : k < n.key) :
    remove hashFn k (.node n l r) = mkNode hashFn n.key n.priority (remove hashFn k l) r := by
  rw [remove]
  simp [h]

/-- Equation lemma for `remove` descending right (`n.key < k`). -/
theorem remove_node_of_gt (hashFn : K → H → H → H) {k : K} {n : CMTNode K P H}
    {l r : CMTree K P H} (h : n.key < k) :
    remove hashFn k (.node n l r) = mkNode hashFn n.key n.priority l (remove hashFn k r) := by
  rw [remove]
  simp [h, not_lt_of_gt h]

/-- Equation lemma for `remove` at the matching node (`k = n.key`). -/
@[simp] theorem remove_node_eq (hashFn : K → H → H → H) (n : CMTNode K P H)
    (l r : CMTree K P H) :
    remove hashFn n.key (.node n l r) = sinkAndRemove hashFn l r := by
  simp [remove]

/-- Checked removal succeeds iff `k ∈ elements t` (`main.tex:328-330`). -/
theorem remove?_isSome_iff (hashFn : K → H → H → H) {t : CMTree K P H} (ht : Ordered t) (k : K) :
    (remove? hashFn k t).isSome ↔ k ∈ elements t := by
  unfold remove?
  rw [← contains_eq_true_iff ht k]
  cases contains k t <;> simp

/-- Removing `k` from an ordered CMT erases `k` from `elements t`. -/
theorem elements_remove (hashFn : K → H → H → H) {t : CMTree K P H} (ht : Ordered t) (k : K) :
    elements (remove hashFn k t) = (elements t).erase k := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hln, hnr⟩ := (ordered_node_iff n l r).mp ht
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt, elements_mkNode, ihl hl]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, elements_node]
      constructor
      · rintro (rfl | ⟨hxk, hxl⟩ | hxr)
        · exact ⟨ne_of_gt hlt, Or.inl rfl⟩
        · exact ⟨hxk, Or.inr (Or.inl hxl)⟩
        · exact ⟨ne_of_gt (lt_trans hlt (hnr x hxr)), Or.inr (Or.inr hxr)⟩
      · rintro ⟨hxk, rfl | hxl | hxr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxk, hxl⟩)
        · exact Or.inr (Or.inr hxr)
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt, elements_mkNode, ihr hr]
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, elements_node]
        constructor
        · rintro (rfl | hxl | ⟨hxk, hxr⟩)
          · exact ⟨ne_of_lt hgt, Or.inl rfl⟩
          · exact ⟨ne_of_lt (lt_trans (hln x hxl) hgt), Or.inr (Or.inl hxl)⟩
          · exact ⟨hxk, Or.inr (Or.inr hxr)⟩
        · rintro ⟨hxk, rfl | hxl | hxr⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hxl)
          · exact Or.inr (Or.inr ⟨hxk, hxr⟩)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq, elements_sinkAndRemove]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, elements_node, Finset.mem_insert]
        constructor
        · rintro (hxl | hxr)
          · exact ⟨ne_of_lt (hln x hxl), Or.inr (Or.inl hxl)⟩
          · exact ⟨ne_of_gt (hnr x hxr), Or.inr (Or.inr hxr)⟩
        · rintro ⟨hxk, rfl | hxl | hxr⟩
          · exact (hxk rfl).elim
          · exact Or.inl hxl
          · exact Or.inr hxr

/-- `remove` preserves strict BST ordering. -/
theorem ordered_remove (hashFn : K → H → H → H) {t : CMTree K P H} (ht : Ordered t) (k : K) :
    Ordered (remove hashFn k t) := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hln, hnr⟩ := (ordered_node_iff n l r).mp ht
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt, mkNode_eq, ordered_node_iff]
      refine ⟨ihl hl, hr, ?_, hnr⟩
      intro x hx
      rw [elements_remove hashFn hl k] at hx
      exact hln x (Finset.mem_of_mem_erase hx)
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt, mkNode_eq, ordered_node_iff]
        refine ⟨hl, ihr hr, hln, ?_⟩
        intro x hx
        rw [elements_remove hashFn hr k] at hx
        exact hnr x (Finset.mem_of_mem_erase hx)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq]
        exact ordered_sinkAndRemove hashFn hl hr (fun x hx y hy ↦ lt_trans (hln x hx) (hnr y hy))

/-- `remove` preserves `PriorityConsistent`. -/
theorem priorityConsistent_remove {prioFn : K → P} (hashFn : K → H → H → H) {t : CMTree K P H}
    (hp : PriorityConsistent prioFn t) (k : K) :
    PriorityConsistent prioFn (remove hashFn k t) := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨hn, hl, hr⟩ := (priorityConsistent_node_iff prioFn n l r).mp hp
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt, mkNode_eq, priorityConsistent_node_iff]
      exact ⟨hn, ihl hl, hr⟩
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt, mkNode_eq, priorityConsistent_node_iff]
        exact ⟨hn, hl, ihr hr⟩
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq]
        exact priorityConsistent_sinkAndRemove hashFn hl hr

/-- `remove` preserves `MerkleConsistent`. -/
theorem merkleConsistent_remove (hashFn : K → H → H → H) {t : CMTree K P H}
    (hm : MerkleConsistent hashFn t) (k : K) :
    MerkleConsistent hashFn (remove hashFn k t) := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨_, hl, hr⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt]
      exact merkleConsistent_mkNode (ihl hl) hr
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt]
        exact merkleConsistent_mkNode hl (ihr hr)
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq]
        exact merkleConsistent_sinkAndRemove hashFn hl hr

/-- `remove` preserves an upper bound on root priorities. -/
theorem rootPrioLE_remove (hashFn : K → H → H → H) {p : P} {t : CMTree K P H}
    (hh : IsMaxHeap t) (hroot : RootPrioLE p t) (k : K) :
    RootPrioLE p (remove hashFn k t) := by
  cases t with
  | nil => simp
  | node n l r =>
    obtain ⟨_, _, hnl, hnr⟩ := (isMaxHeap_node_iff n l r).mp hh
    have hnp : n.priority ≤ p := (rootPrioLE_node _ _ _ _).mp hroot
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt, mkNode_eq, rootPrioLE_node]
      exact hnp
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt, mkNode_eq, rootPrioLE_node]
        exact hnp
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq]
        have hle_l : RootPrioLE p l := by
          cases l with
          | nil => exact rootPrioLE_nil p
          | node nl _ _ =>
            exact (rootPrioLE_node _ _ _ _).mpr
              (le_trans ((rootPrioLE_node _ _ _ _).mp hnl) hnp)
        have hle_r : RootPrioLE p r := by
          cases r with
          | nil => exact rootPrioLE_nil p
          | node nr _ _ =>
            exact (rootPrioLE_node _ _ _ _).mpr
              (le_trans ((rootPrioLE_node _ _ _ _).mp hnr) hnp)
        exact rootPrioLE_sinkAndRemove hashFn hle_l hle_r

/-- `remove` preserves `IsMaxHeap`. -/
theorem isMaxHeap_remove (hashFn : K → H → H → H) {t : CMTree K P H}
    (hh : IsMaxHeap t) (k : K) : IsMaxHeap (remove hashFn k t) := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr⟩ := (isMaxHeap_node_iff n l r).mp hh
    by_cases hlt : k < n.key
    · rw [remove_node_of_lt hashFn hlt, mkNode_eq, isMaxHeap_node_iff]
      exact ⟨ihl hl, hr, rootPrioLE_remove hashFn hl hnl k, hnr⟩
    · by_cases hgt : n.key < k
      · rw [remove_node_of_gt hashFn hgt, mkNode_eq, isMaxHeap_node_iff]
        exact ⟨hl, ihr hr, hnl, rootPrioLE_remove hashFn hr hnr k⟩
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [remove_node_eq]
        exact isMaxHeap_sinkAndRemove hashFn hl hr

/-- `remove` preserves full CMT validity (`alg:remove`). -/
theorem valid_remove {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) (k : K) :
    Valid prioFn hashFn (remove hashFn k t) :=
  ⟨ordered_remove hashFn ht.ordered k,
   isMaxHeap_remove hashFn ht.isMaxHeap k,
   priorityConsistent_remove hashFn ht.priorityConsistent k,
   merkleConsistent_remove hashFn ht.merkleConsistent k⟩

/-- Removing a present key decreases the node count by exactly `1`. -/
theorem numNodes_remove_of_mem {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) {k : K} (hk : k ∈ elements t) :
    (remove hashFn k t).numNodes + 1 = t.numNodes := by
  have h1 := card_elements_eq_numNodes (valid_remove ht k).ordered
  have h2 := card_elements_eq_numNodes ht.ordered
  rw [elements_remove hashFn ht.ordered k, Finset.card_erase_of_mem hk] at h1
  have hpos : 0 < (elements t).card := Finset.card_pos.mpr ⟨k, hk⟩
  omega

/-- Round-trip cancellation: inserting a fresh key and removing it recovers the exact original CMT
(and root Merkle hash) whenever priorities are injective on `elements t`. -/
theorem remove_insert_cancel {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) {k : K} (hk : k ∉ elements t)
    (hinj : Set.InjOn prioFn (elements t : Set K)) :
    remove hashFn k (insert prioFn hashFn k t) = t := by
  have hv := valid_remove (valid_insert ht k) k
  have hel : elements (remove hashFn k (insert prioFn hashFn k t)) = elements t := by
    rw [elements_remove hashFn (valid_insert ht k).ordered k, elements_insert,
      Finset.erase_insert hk]
  exact hv.eq_of_elements_eq ht hel (hel.symm ▸ hinj)

/-- Round-trip cancellation: removing a present key and re-inserting it recovers the exact
original CMT whenever priorities are injective on `elements t`. -/
theorem insert_remove_cancel {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) {k : K} (hk : k ∈ elements t)
    (hinj : Set.InjOn prioFn (elements t : Set K)) :
    insert prioFn hashFn k (remove hashFn k t) = t := by
  have hv := valid_insert (valid_remove ht k) k
  have hel : elements (insert prioFn hashFn k (remove hashFn k t)) = elements t := by
    rw [elements_insert, elements_remove hashFn ht.ordered k, Finset.insert_erase hk]
  exact hv.eq_of_elements_eq ht hel (hel.symm ▸ hinj)

/-- Commutativity of `remove`: removing `k₁` then `k₂` equals removing `k₂` then `k₁` whenever
priorities are injective on `elements t`. -/
theorem remove_comm {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) (k₁ k₂ : K)
    (hinj : Set.InjOn prioFn (elements t : Set K)) :
    remove hashFn k₁ (remove hashFn k₂ t) = remove hashFn k₂ (remove hashFn k₁ t) := by
  have hv1 := valid_remove (valid_remove ht k₂) k₁
  have hv2 := valid_remove (valid_remove ht k₁) k₂
  have hel1 : elements (remove hashFn k₁ (remove hashFn k₂ t)) =
      ((elements t).erase k₂).erase k₁ := by
    rw [elements_remove hashFn (valid_remove ht k₂).ordered k₁,
      elements_remove hashFn ht.ordered k₂]
  have hel2 : elements (remove hashFn k₂ (remove hashFn k₁ t)) =
      ((elements t).erase k₂).erase k₁ := by
    rw [elements_remove hashFn (valid_remove ht k₁).ordered k₂,
      elements_remove hashFn ht.ordered k₁, Finset.erase_right_comm]
  have hsub :
      (elements (remove hashFn k₁ (remove hashFn k₂ t)) : Set K) ⊆ (elements t : Set K) := by
    intro x hx
    rw [hel1] at hx
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  exact hv1.eq_of_elements_eq hv2 (hel1.trans hel2.symm) (hinj.mono hsub)

/-- Update operation replacing `kOld` with `kNew` (`main.tex:55`). -/
def updateKey (prioFn : K → P) (hashFn : K → H → H → H) (kOld kNew : K)
    (t : CMTree K P H) : CMTree K P H :=
  insert prioFn hashFn kNew (remove hashFn kOld t)

/-- `updateKey` preserves full CMT validity. -/
theorem valid_updateKey {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) (kOld kNew : K) :
    Valid prioFn hashFn (updateKey prioFn hashFn kOld kNew t) :=
  valid_insert (valid_remove ht kOld) kNew

/-- Key-set semantics of `updateKey`. -/
theorem elements_updateKey (prioFn : K → P) (hashFn : K → H → H → H) {t : CMTree K P H}
    (ht : Ordered t) (kOld kNew : K) :
    elements (updateKey prioFn hashFn kOld kNew t) =
      Insert.insert kNew ((elements t).erase kOld) := by
  rw [updateKey, elements_insert, elements_remove hashFn ht kOld]

end RemoveDefs

end Papers.arxiv_2504_10944

end
