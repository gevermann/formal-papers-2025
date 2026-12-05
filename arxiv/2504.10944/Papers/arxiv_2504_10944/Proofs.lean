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
# Cartesian Merkle Tree: Membership and Non-Membership Proofs, Soundness, and Repairs

This module formalizes Section 3.3 (`alg:cmt_proof_generation`, `main.tex:441-476`;
`alg:verify_cmt_proof`, `main.tex:480-505`) of *Cartesian Merkle Tree* (`arXiv:2504.10944`),
including:

1. **Inclusion proofs (`existence = true`)**: repaired generation using `(parent.k, sibling.mh)`
   (matching Examples 1–2, `main.tex:573, 607`), exact proof-size bounds, completeness,
   constructive collision / zero-preimage extraction, and cryptographic soundness under sorted-hash
   collision resistance and zero-preimage resistance, alongside a counterexample witnessing the
   literal `(parent.k, parent.mh)` typo at `main.tex:470`.
2. **Exclusion proof unsoundness (`existence = false`)**:
   * Formal disproof of literal `alg:verify_cmt_proof` (`verifyProof_exclusion_unsound`): for any
     nonempty `MerkleConsistent` CMT and any key `k` (even `k ∈ elements t`), literal `verifyProof`
     accepts a forged exclusion proof.
   * Structural impossibility for sorted-child hashing
     (`symmetric_hash_half_leaf_exclusion_unsound`): even after adding `k ≠ nonExistenceKey`, full
     BST routing checks along `prefix`, and directional zero checks on `suffix`, any tree with a
     half-leaf admits a forged exclusion proof for the existing child by swapping
     `(suffix.1, suffix.2)`.
3. **Complete and cryptographically sound sorted-hash exclusion repair (`SortedExclusionProof`)**:
   * Preserves sorted `calculateMH` by adding an opposite-child key witness `(childKey, childL,
     childR)` at half-leaves plus BST path checks (and an explicit empty-tree flag).
   * See `Papers.arxiv_2504_10944.OrderedRepair` for Repair 2 (`OrderedCMTProof`), which uses
     ordered `H(k || leftMH || rightMH)` and directional path tags.
-/

public section

namespace Papers.arxiv_2504_10944

/-- A Cartesian Merkle Tree proof `[prefix, suffix, existence, nonExistenceKey]`
(`main.tex:417-423, 445, 483`). -/
@[ext]
structure CMTProof (K H : Type*) where
  /-- Bottom-up list of `(parentKey, siblingMH)` pairs along the Merkle path to the root. -/
  prefixPath : List (K × H)
  /-- Child Merkle hashes `(leftChildMH, rightChildMH)` of the target or witness node. -/
  suffix : H × H
  /-- Boolean flag: `true` for membership proof, `false` for non-membership proof. -/
  existence : Bool
  /-- Key of the witnessing node when `existence = false`. -/
  nonExistenceKey : K
  deriving DecidableEq, Repr

/-- Number of scalar values `(k, mh)` in `prefixPath` plus the two `suffix` hashes
(`2 * depth + 2`, reflecting the `≤ 2×` SMT proof-size comparison at `main.tex:65`). -/
def proofSize {K H : Type*} (pf : CMTProof K H) : ℕ :=
  2 * pf.prefixPath.length + 2

/-- Scalar proof size equals `2 * prefixPath.length + 2`. -/
@[simp] theorem proofSize_eq {K H : Type*} (pf : CMTProof K H) :
    proofSize pf = 2 * pf.prefixPath.length + 2 := by
  simp [proofSize]

section SortedProofDefs

variable {K H : Type*} [LinearOrder H]

/-- Iteratively fold `prefixPath` upward using `calculateMH` (`main.tex:431-437, 498-500`). -/
def evalPrefix (hashFn : K → H → H → H) (init : H) (prefixPath : List (K × H)) : H :=
  prefixPath.foldl (fun acc step ↦ calculateMH hashFn step.1 acc step.2) init

/-- `evalPrefix` on the empty path returns the initial hash. -/
@[simp] theorem evalPrefix_nil (hashFn : K → H → H → H) (init : H) :
    evalPrefix hashFn init [] = init := by
  simp [evalPrefix]

/-- `evalPrefix` on a cons step applies `calculateMH` to the head step first. -/
@[simp] theorem evalPrefix_cons (hashFn : K → H → H → H) (init : H)
    (step : K × H) (rest : List (K × H)) :
    evalPrefix hashFn init (step :: rest) =
      evalPrefix hashFn (calculateMH hashFn step.1 init step.2) rest := by
  simp [evalPrefix]

/-- `evalPrefix` after appending one ancestor step applies `calculateMH` at the top. -/
@[simp] theorem evalPrefix_append_singleton (hashFn : K → H → H → H) (init : H)
    (path : List (K × H)) (step : K × H) :
    evalPrefix hashFn init (path ++ [step]) =
      calculateMH hashFn step.1 (evalPrefix hashFn init path) step.2 := by
  simp [evalPrefix]

/-- Literal translation of `VerifyProof` (`alg:verify_cmt_proof`, `main.tex:480-505`). -/
def verifyProof (hashFn : K → H → H → H) (proof : CMTProof K H) (k : K) (root : H) : Bool :=
  let key := if proof.existence then k else proof.nonExistenceKey
  let acc := calculateMH hashFn key proof.suffix.1 proof.suffix.2
  decide (evalPrefix hashFn acc proof.prefixPath = root)

/-- Boolean characterization of `verifyProof`. -/
theorem verifyProof_eq_true_iff (hashFn : K → H → H → H) (proof : CMTProof K H) (k : K)
    (root : H) :
    verifyProof hashFn proof k root = true ↔
      evalPrefix hashFn
        (calculateMH hashFn (if proof.existence then k else proof.nonExistenceKey)
          proof.suffix.1 proof.suffix.2)
        proof.prefixPath = root := by
  unfold verifyProof
  simp

/-- A collision of `hashFn` on canonical sorted child-hash triples `(k, a, b)` with `a ≤ b`. -/
def IsSortedHashCollision (hashFn : K → H → H → H) (a b : K × H × H) : Prop :=
  a.2.1 ≤ a.2.2 ∧ b.2.1 ≤ b.2.2 ∧ a ≠ b ∧ hashFn a.1 a.2.1 a.2.2 = hashFn b.1 b.2.1 b.2.2

/-- A sorted triple hashing to the empty-child sentinel `0`. -/
def IsZeroPreimage [Zero H] (hashFn : K → H → H → H) (a : K × H × H) : Prop :=
  a.2.1 ≤ a.2.2 ∧ hashFn a.1 a.2.1 a.2.2 = 0

/-- Collision-freeness of `hashFn` on sorted child-hash triples `(k, a, b)` with `a ≤ b`. -/
def SortedHashCollisionFree (hashFn : K → H → H → H) : Prop :=
  ∀ a b, ¬ IsSortedHashCollision hashFn a b

/-- Characterization of `SortedHashCollisionFree`. -/
theorem sortedHashCollisionFree_iff (hashFn : K → H → H → H) :
    SortedHashCollisionFree hashFn ↔
      ∀ a b : K × H × H, a.2.1 ≤ a.2.2 → b.2.1 ≤ b.2.2 →
        hashFn a.1 a.2.1 a.2.2 = hashFn b.1 b.2.1 b.2.2 → a = b := by
  unfold SortedHashCollisionFree IsSortedHashCollision
  constructor
  · intro h a b ha hb heq
    by_contra hne
    exact h a b ⟨ha, hb, hne, heq⟩
  · intro h a b ⟨ha, hb, hne, heq⟩
    exact hne (h a b ha hb heq)

/-- Absence of any sorted triple hashing to the empty-child sentinel `0`. -/
def ZeroPreimageFree [Zero H] (hashFn : K → H → H → H) : Prop :=
  ∀ a, ¬ IsZeroPreimage hashFn a

/-- Characterization of `ZeroPreimageFree`. -/
theorem zeroPreimageFree_iff [Zero H] (hashFn : K → H → H → H) :
    ZeroPreimageFree hashFn ↔ ∀ k a b, a ≤ b → hashFn k a b ≠ 0 := by
  unfold ZeroPreimageFree IsZeroPreimage
  constructor
  · intro h k a b hab h0
    exact h (k, a, b) ⟨hab, h0⟩
  · intro h ⟨k, a, b⟩ ⟨hab, h0⟩
    exact h k a b hab h0

end SortedProofDefs

section InclusionProofDefs

variable {K P H : Type*} [LinearOrder K] [Zero H]

/-- Repaired inclusion proof generation storing `(parent.key, sibling.merkleHash)` bottom-up
(fixing the `parent.mh` typo in `alg:cmt_proof_generation`, `main.tex:470`, to match the sibling
hashes in Examples 1–2 at `main.tex:573, 607`). -/
def generateInclusionProof (k : K) : CMTree K P H → Option (CMTProof K H)
  | .nil => none
  | .node n l r =>
    if k < n.key then
      (generateInclusionProof k l).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH r)] }
    else if n.key < k then
      (generateInclusionProof k r).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH l)] }
    else
      some ⟨[], (rootMH l, rootMH r), true, n.key⟩

/-- Inclusion proof generation on `.nil` returns `none`. -/
@[simp] theorem generateInclusionProof_nil (k : K) :
    generateInclusionProof k (.nil : CMTree K P H) = none := by
  simp [generateInclusionProof]

/-- Equation lemma for `generateInclusionProof` when `k < n.key`. -/
theorem generateInclusionProof_node_of_lt {k : K} {n : CMTNode K P H} {l r : CMTree K P H}
    (h : k < n.key) :
    generateInclusionProof k (.node n l r) =
      (generateInclusionProof k l).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH r)] } := by
  rw [generateInclusionProof]
  simp [h]

/-- Equation lemma for `generateInclusionProof` when `n.key < k`. -/
theorem generateInclusionProof_node_of_gt {k : K} {n : CMTNode K P H} {l r : CMTree K P H}
    (h : n.key < k) :
    generateInclusionProof k (.node n l r) =
      (generateInclusionProof k r).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH l)] } := by
  rw [generateInclusionProof]
  simp [h, not_lt_of_gt h]

/-- Equation lemma for `generateInclusionProof` at the matching root node (`k = n.key`). -/
@[simp] theorem generateInclusionProof_node_eq (n : CMTNode K P H) (l r : CMTree K P H) :
    generateInclusionProof n.key (.node n l r) =
      some ⟨[], (rootMH l, rootMH r), true, n.key⟩ := by
  simp [generateInclusionProof]

/-- Inclusion proof generation succeeds iff `k ∈ elements t` on an ordered CMT. -/
theorem generateInclusionProof_isSome_iff {t : CMTree K P H} (ht : Ordered t) (k : K) :
    (generateInclusionProof k t).isSome ↔ k ∈ elements t := by
  induction t with
  | nil => simp
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, _, _⟩ := (ordered_node_iff n l r).mp ht
    by_cases hlt : k < n.key
    · rw [generateInclusionProof_node_of_lt hlt, Option.isSome_map, ihl hl,
        mem_elements_node_of_lt ht hlt]
    · by_cases hgt : n.key < k
      · rw [generateInclusionProof_node_of_gt hgt, Option.isSome_map, ihr hr,
          mem_elements_node_of_gt ht hgt]
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        simp

/-- Literal model of `alg:cmt_proof_generation` (`main.tex:470`) appending `(parent.k, parent.mh)`
instead of `(parent.k, sibling.mh)`. -/
def generateInclusionProofPaperLiteral (k : K) : CMTree K P H → Option (CMTProof K H)
  | .nil => none
  | .node n l r =>
    if k < n.key then
      (generateInclusionProofPaperLiteral k l).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, n.merkleHash)] }
    else if n.key < k then
      (generateInclusionProofPaperLiteral k r).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [(n.key, n.merkleHash)] }
    else
      some ⟨[], (rootMH l, rootMH r), true, n.key⟩

end InclusionProofDefs

section InclusionProofs

variable {K P H : Type*} [LinearOrder K] [LinearOrder H] [Zero H]

/-- Completeness and size bound of CMT inclusion proofs (`alg:cmt_proof_generation`,
`alg:verify_cmt_proof`, `main.tex:65, 441-505`): for any ordered, Merkle-consistent CMT `t` and
any `k ∈ elements t`, `generateInclusionProof k t` returns a proof with `existence = true`,
`prefixPath.length = depth k t`, `proofSize pf ≤ 2 * t.height`, and `verifyProof = true`. -/
theorem verifyProof_generateInclusionProof {hashFn : K → H → H → H} {t : CMTree K P H}
    (ho : Ordered t) (hm : MerkleConsistent hashFn t) {k : K} (hk : k ∈ elements t) :
    ∃ pf : CMTProof K H,
      generateInclusionProof k t = some pf ∧
      pf.existence = true ∧
      pf.prefixPath.length = depth k t ∧
      proofSize pf ≤ 2 * t.height ∧
      verifyProof hashFn pf k (rootMH t) = true := by
  induction t with
  | nil => simp at hk
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, _, _⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hnm, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    by_cases hlt : k < n.key
    · have hkl : k ∈ elements l := (mem_elements_node_of_lt ho hlt).mp hk
      obtain ⟨pf, hgen, hex, hlen, _, hver⟩ := ihl hl_ord hl_m hkl
      refine ⟨{ pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH r)] }, ?_, hex, ?_, ?_, ?_⟩
      · rw [generateInclusionProof_node_of_lt hlt, hgen]
        rfl
      · simp [hlen, depth_node_of_lt hlt]
      · have hd : depth k (.node n l r) < (BinaryTree.node n l r).height :=
          depth_lt_height ho hk
        simp only [proofSize, List.length_append, List.length_singleton, hlen]
        rw [depth_node_of_lt hlt] at hd
        omega
      · rw [verifyProof_eq_true_iff] at hver ⊢
        simp only [hex, ↓reduceIte, evalPrefix_append_singleton, rootMH_node] at hver ⊢
        rw [hver, hnm]
    · by_cases hgt : n.key < k
      · have hkr : k ∈ elements r := (mem_elements_node_of_gt ho hgt).mp hk
        obtain ⟨pf, hgen, hex, hlen, _, hver⟩ := ihr hr_ord hr_m hkr
        refine ⟨{ pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH l)] }, ?_, hex, ?_, ?_, ?_⟩
        · rw [generateInclusionProof_node_of_gt hgt, hgen]
          rfl
        · simp [hlen, depth_node_of_gt hgt]
        · have hd : depth k (.node n l r) < (BinaryTree.node n l r).height :=
            depth_lt_height ho hk
          simp only [proofSize, List.length_append, List.length_singleton, hlen]
          rw [depth_node_of_gt hgt] at hd
          omega
        · rw [verifyProof_eq_true_iff] at hver ⊢
          simp only [hex, ↓reduceIte, evalPrefix_append_singleton, rootMH_node] at hver ⊢
          rw [hver, calculateMH_comm, hnm]
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        refine ⟨⟨[], (rootMH l, rootMH r), true, n.key⟩,
          generateInclusionProof_node_eq n l r, rfl, ?_, ?_, ?_⟩
        · simp
        · simp only [proofSize, List.length_nil, BinaryTree.height]
          omega
        · rw [verifyProof_eq_true_iff]
          simp [hnm]

end InclusionProofs

/-- Discrepancy witness for `alg:cmt_proof_generation` (`main.tex:470`): appending
`(parent.e.k, parent.mh)` instead of `(parent.e.k, sibling.mh)` causes `verifyProof` to reject
valid members even under a collision-free, zero-preimage-free hash function. -/
theorem generateInclusionProofPaperLiteral_fails_verify :
    ∃ (prioFn : ℕ → ℕ) (hashFn : ℕ → ℕ → ℕ → ℕ) (t : CMTree ℕ ℕ ℕ)
      (pf : CMTProof ℕ ℕ),
      Valid prioFn hashFn t ∧
      5 ∈ elements t ∧
      generateInclusionProofPaperLiteral 5 t = some pf ∧
      verifyProof hashFn pf 5 (rootMH t) = false := by
  let prioFn : ℕ → ℕ := fun x ↦ x * 10
  let hashFn : ℕ → ℕ → ℕ → ℕ := fun k a b ↦ k + a + b + 1
  let l : CMTree ℕ ℕ ℕ := mkNode hashFn 5 50 .nil .nil
  let t : CMTree ℕ ℕ ℕ := mkNode hashFn 10 100 l .nil
  have hl_mh : rootMH l = 6 := by
    simp only [l, rootMH_mkNode, rootMH_nil]
    rw [calculateMH_of_le _ _ le_rfl]
    rfl
  have ht_mh : rootMH t = 17 := by
    simp only [t, rootMH_mkNode, rootMH_nil, hl_mh]
    rw [calculateMH_comm, calculateMH_of_le _ _ (Nat.zero_le 6)]
  refine ⟨prioFn, hashFn, t, ⟨[(10, 17)], (0, 0), true, 5⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show t = mkNode hashFn 10 100 l .nil from rfl, mkNode_eq, ordered_node_iff]
      refine ⟨?_, ordered_nil, ?_, by simp⟩
      · rw [show l = mkNode hashFn 5 50 .nil .nil from rfl, mkNode_eq, ordered_node_iff]
        exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
      · intro x hx
        simp only [l, elements_mkNode, elements_nil, Finset.union_empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx
        subst hx
        dsimp only
        omega
    · rw [show t = mkNode hashFn 10 100 l .nil from rfl, mkNode_eq, isMaxHeap_node_iff]
      refine ⟨?_, isMaxHeap_nil, ?_, rootPrioLE_nil _⟩
      · rw [show l = mkNode hashFn 5 50 .nil .nil from rfl, mkNode_eq, isMaxHeap_node_iff]
        exact ⟨isMaxHeap_nil, isMaxHeap_nil, rootPrioLE_nil _, rootPrioLE_nil _⟩
      · rw [show l = mkNode hashFn 5 50 .nil .nil from rfl, mkNode_eq, rootPrioLE_node]
        dsimp only
        omega
    · exact priorityConsistent_mkNode
        (priorityConsistent_mkNode (priorityConsistent_nil prioFn) (priorityConsistent_nil prioFn))
        (priorityConsistent_nil prioFn)
    · exact merkleConsistent_mkNode
        (merkleConsistent_mkNode (merkleConsistent_nil hashFn) (merkleConsistent_nil hashFn))
        (merkleConsistent_nil hashFn)
  · simp [t, l]
  · have hstep : generateInclusionProofPaperLiteral 5 l = some ⟨[], (0, 0), true, 5⟩ := by
      simp [l, mkNode_eq, generateInclusionProofPaperLiteral]
    have ht_eq : t = .node ⟨10, 100, 17⟩ l .nil := by
      rw [show t = mkNode hashFn 10 100 l .nil from rfl, mkNode_eq]
      congr 1
      ext
      · rfl
      · rfl
      · simpa [t] using ht_mh
    rw [ht_eq, generateInclusionProofPaperLiteral]
    simp [hstep]
  · rw [ht_mh]
    unfold verifyProof
    simp only [↓reduceIte, evalPrefix, List.foldl_cons, List.foldl_nil, decide_eq_false_iff_not]
    rw [calculateMH_of_le _ _ le_rfl]
    dsimp only [hashFn]
    rw [calculateMH_of_le _ _ (by omega : (5 + 0 + 0 + 1 : ℕ) ≤ 17)]
    omega

private theorem pair_eq_of_min_max_eq {H : Type*} [LinearOrder H] {a b c d : H}
    (hmin : min a b = min c d) (hmax : max a b = max c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [min_eq_left hab, min_eq_left hcd] at hmin
    rw [max_eq_right hab, max_eq_right hcd] at hmax
    exact Or.inl ⟨hmin, hmax⟩
  · rw [min_eq_left hab, min_eq_right hdc] at hmin
    rw [max_eq_right hab, max_eq_left hdc] at hmax
    exact Or.inr ⟨hmin, hmax⟩
  · rw [min_eq_right hba, min_eq_left hcd] at hmin
    rw [max_eq_left hba, max_eq_right hcd] at hmax
    exact Or.inr ⟨hmax, hmin⟩
  · rw [min_eq_right hba, min_eq_right hdc] at hmin
    rw [max_eq_left hba, max_eq_left hdc] at hmax
    exact Or.inl ⟨hmax, hmin⟩

section SortedTreeBinding

variable {K P H : Type*} [LinearOrder H] [Zero H]

/-- Top-down structural witness that a node `(k, {s₀, s₁})` lies in `t` along a root-to-node path
of `(parentKey, siblingMH)` pairs. -/
def MatchesTopDown (k : K) (s₀ s₁ : H) : List (K × H) → CMTree K P H → Prop
  | [], .nil => False
  | [], .node n l r =>
    n.key = k ∧ min s₀ s₁ = min (rootMH l) (rootMH r) ∧ max s₀ s₁ = max (rootMH l) (rootMH r)
  | _ :: _, .nil => False
  | (pk, pm) :: rest, .node n l r =>
    n.key = pk ∧
      ((pm = rootMH r ∧ MatchesTopDown k s₀ s₁ rest l) ∨
       (pm = rootMH l ∧ MatchesTopDown k s₀ s₁ rest r))

/-- Master cryptographic binding lemma for sorted-child Merkle paths: if `evalPrefix` matches
`rootMH t` on a `MerkleConsistent` tree `t`, then either `hashFn` exhibits a zero-preimage or
sorted-hash collision, or the reversed path genuinely matches a node in `t`. -/
theorem evalPrefix_eq_rootMH_implies_matchesTopDown_or_break
    {hashFn : K → H → H → H} {t : CMTree K P H} (hm : MerkleConsistent hashFn t)
    {k : K} {s₀ s₁ : H} {path : List (K × H)}
    (heq : evalPrefix hashFn (calculateMH hashFn k s₀ s₁) path = rootMH t) :
    (∃ a, IsZeroPreimage hashFn a) ∨
      (∃ a b, IsSortedHashCollision hashFn a b) ∨
      MatchesTopDown k s₀ s₁ path.reverse t := by
  classical
  induction path using List.reverseRecOn generalizing t with
  | nil =>
    simp only [evalPrefix_nil, List.reverse_nil] at heq ⊢
    cases t with
    | nil =>
      left
      refine ⟨(k, min s₀ s₁, max s₀ s₁), min_le_max, ?_⟩
      simpa [calculateMH_eq_min_max] using heq
    | node n l r =>
      obtain ⟨hnm, _, _⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
      rw [rootMH_node, hnm, calculateMH_eq_min_max, calculateMH_eq_min_max] at heq
      by_cases htrip :
          (k, min s₀ s₁, max s₀ s₁) =
            (n.key, min (rootMH l) (rootMH r), max (rootMH l) (rootMH r))
      · right; right
        simp only [Prod.mk.injEq] at htrip
        exact ⟨htrip.1.symm, htrip.2.1, htrip.2.2⟩
      · right; left
        exact ⟨(k, min s₀ s₁, max s₀ s₁),
          (n.key, min (rootMH l) (rootMH r), max (rootMH l) (rootMH r)),
          min_le_max, min_le_max, htrip, heq⟩
  | append_singleton init step ih =>
    rcases step with ⟨pk, pm⟩
    rw [evalPrefix_append_singleton] at heq
    set acc := evalPrefix hashFn (calculateMH hashFn k s₀ s₁) init
    cases t with
    | nil =>
      left
      refine ⟨(pk, min acc pm, max acc pm), min_le_max, ?_⟩
      simpa [calculateMH_eq_min_max] using heq
    | node n l r =>
      obtain ⟨hnm, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
      rw [rootMH_node, hnm, calculateMH_eq_min_max, calculateMH_eq_min_max] at heq
      by_cases htrip :
          (pk, min acc pm, max acc pm) =
            (n.key, min (rootMH l) (rootMH r), max (rootMH l) (rootMH r))
      · simp only [Prod.mk.injEq] at htrip
        obtain ⟨hkey, hmin, hmax⟩ := htrip
        rcases pair_eq_of_min_max_eq hmin hmax with ⟨hacc, hpm⟩ | ⟨hacc, hpm⟩
        · rcases ih hl_m hacc with hz | hc | hmatch
          · exact Or.inl hz
          · exact Or.inr (Or.inl hc)
          · right; right
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact ⟨hkey.symm, Or.inl ⟨hpm, hmatch⟩⟩
        · rcases ih hr_m hacc with hz | hc | hmatch
          · exact Or.inl hz
          · exact Or.inr (Or.inl hc)
          · right; right
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact ⟨hkey.symm, Or.inr ⟨hpm, hmatch⟩⟩
      · right; left
        exact ⟨(pk, min acc pm, max acc pm),
          (n.key, min (rootMH l) (rootMH r), max (rootMH l) (rootMH r)),
          min_le_max, min_le_max, htrip, heq⟩

/-- Any key witnessed by `MatchesTopDown` belongs to `elements t`. -/
theorem mem_elements_of_matchesTopDown [LinearOrder K] {k : K} {s₀ s₁ : H}
    {revPath : List (K × H)} {t : CMTree K P H} (h : MatchesTopDown k s₀ s₁ revPath t) :
    k ∈ elements t := by
  induction revPath generalizing t with
  | nil =>
    cases t with
    | nil => exact False.elim h
    | node n l r =>
      exact mem_elements_node_iff.mpr (Or.inl h.1.symm)
  | cons step rest ih =>
    cases t with
    | nil => exact False.elim h
    | node n l r =>
      rcases h.2 with ⟨_, hl⟩ | ⟨_, hr⟩
      · exact mem_elements_node_iff.mpr (Or.inr (Or.inl (ih hl)))
      · exact mem_elements_node_iff.mpr (Or.inr (Or.inr (ih hr)))

/-- Under zero-preimage resistance, a Merkle-consistent tree has `rootMH t = 0` iff `t = .nil`. -/
theorem eq_nil_of_rootMH_eq_zero {hashFn : K → H → H → H} (hzf : ZeroPreimageFree hashFn)
    {t : CMTree K P H} (hm : MerkleConsistent hashFn t) (h0 : rootMH t = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node n l r =>
    obtain ⟨hnm, _, _⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    rw [rootMH_node, hnm, calculateMH_eq_min_max] at h0
    exact (hzf (n.key, min (rootMH l) (rootMH r), max (rootMH l) (rootMH r))
      ⟨min_le_max, h0⟩).elim

/-- Cryptographic inclusion reduction: any accepted inclusion proof for `k ∉ elements t`
yields either a zero-preimage or a sorted-hash collision of `hashFn`. -/
theorem inclusion_forged_yields_collision_or_zeroPreimage [LinearOrder K]
    {hashFn : K → H → H → H} {t : CMTree K P H} (hm : MerkleConsistent hashFn t)
    {pf : CMTProof K H} (hex : pf.existence = true) {k : K}
    (hver : verifyProof hashFn pf k (rootMH t) = true) (hnot : k ∉ elements t) :
    (∃ a, IsZeroPreimage hashFn a) ∨ (∃ a b, IsSortedHashCollision hashFn a b) := by
  rw [verifyProof_eq_true_iff] at hver
  simp only [hex, ↓reduceIte] at hver
  rcases evalPrefix_eq_rootMH_implies_matchesTopDown_or_break hm hver with hz | hc | hmatch
  · exact Or.inl hz
  · exact Or.inr hc
  · exact (hnot (mem_elements_of_matchesTopDown hmatch)).elim

/-- Inclusion soundness (`alg:verify_cmt_proof` for `existence = true`): under sorted-hash
collision resistance and zero-preimage resistance, any accepted inclusion proof certifies
`k ∈ elements t`. -/
theorem inclusion_soundness [LinearOrder K] {hashFn : K → H → H → H}
    (hcf : SortedHashCollisionFree hashFn) (hzf : ZeroPreimageFree hashFn)
    {t : CMTree K P H} (hm : MerkleConsistent hashFn t) {pf : CMTProof K H}
    (hex : pf.existence = true) {k : K}
    (hver : verifyProof hashFn pf k (rootMH t) = true) : k ∈ elements t := by
  by_contra hnot
  rcases inclusion_forged_yields_collision_or_zeroPreimage hm hex hver hnot with
    ⟨a, hz⟩ | ⟨a, b, hc⟩
  · exact hzf a hz
  · exact hcf a b hc

end SortedTreeBinding

/-- Formal disproof of exclusion soundness for literal `alg:verify_cmt_proof` (`main.tex:480-505`):
for EVERY nonempty `MerkleConsistent` CMT `t` and EVERY key `k` (including `k ∈ elements t`),
there exists an exclusion proof (`existence = false`) accepted by `verifyProof`. -/
theorem verifyProof_exclusion_unsound {K P H : Type*} [LinearOrder H] [Zero H]
    {hashFn : K → H → H → H} {t : CMTree K P H}
    (hm : MerkleConsistent hashFn t) (hne : t ≠ .nil) (k : K) :
    ∃ pf : CMTProof K H, pf.existence = false ∧ verifyProof hashFn pf k (rootMH t) = true := by
  cases t with
  | nil => exact (hne rfl).elim
  | node n l r =>
    obtain ⟨hnm, _, _⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    refine ⟨⟨[], (rootMH l, rootMH r), false, n.key⟩, rfl, ?_⟩
    rw [verifyProof_eq_true_iff]
    simp [hnm]

/-- BST path agreement predicate: every ancestor `(pk, _)` on `prefixPath` routes both `k` and
`uKey` to the same side (`(uKey < pk ∧ k < pk) ∨ (pk < uKey ∧ pk < k)`). -/
def bstPathConsistent {K H : Type*} [LinearOrder K] (k uKey : K) (path : List (K × H)) : Bool :=
  path.all fun step ↦ decide ((uKey < step.1 ∧ k < step.1) ∨ (step.1 < uKey ∧ step.1 < k))

/-- Characterization of `bstPathConsistent` as a universal statement over path steps. -/
theorem bstPathConsistent_eq_true_iff {K H : Type*} [LinearOrder K] (k uKey : K)
    (path : List (K × H)) :
    bstPathConsistent k uKey path = true ↔
      ∀ step ∈ path, (uKey < step.1 ∧ k < step.1) ∨ (step.1 < uKey ∧ step.1 < k) := by
  unfold bstPathConsistent
  simp

section ExclusionUnsoundness

variable {K P H : Type*} [LinearOrder K] [LinearOrder H] [Zero H]

/-- Strengthened exclusion verifier that keeps sorted `calculateMH` while adding `k ≠ uKey`,
full BST routing checks along `prefixPath`, and directional zero checks on `suffix`. -/
def verifyExclusionSymmetric (hashFn : K → H → H → H) (pf : CMTProof K H) (k : K)
    (root : H) : Bool :=
  !pf.existence &&
    decide (k ≠ pf.nonExistenceKey) &&
    bstPathConsistent k pf.nonExistenceKey pf.prefixPath &&
    (if k < pf.nonExistenceKey then decide (pf.suffix.1 = 0) else decide (pf.suffix.2 = 0)) &&
    verifyProof hashFn pf k root

/-- Characterization of `verifyExclusionSymmetric`. -/
theorem verifyExclusionSymmetric_eq_true_iff (hashFn : K → H → H → H) (pf : CMTProof K H)
    (k : K) (root : H) :
    verifyExclusionSymmetric hashFn pf k root = true ↔
      pf.existence = false ∧
        k ≠ pf.nonExistenceKey ∧
        bstPathConsistent k pf.nonExistenceKey pf.prefixPath = true ∧
        (if k < pf.nonExistenceKey then pf.suffix.1 = 0 else pf.suffix.2 = 0) ∧
        verifyProof hashFn pf k root = true := by
  unfold verifyExclusionSymmetric
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, ?_, h5⟩
    split_ifs at h4 ⊢ <;> simpa using h4
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩
    split_ifs at h4 ⊢ <;> simpa using h4

/-- Predicate asserting that `t` contains a half-leaf (a node with one nonempty child `c` and one
empty child), together with the existing child's key `cKey`. -/
def HasHalfLeaf (cKey : K) : CMTree K P H → Prop
  | .nil => False
  | .node _ l r =>
    (∃ c cl cr, l = .node c cl cr ∧ r = .nil ∧ c.key = cKey) ∨
    (∃ c cl cr, l = .nil ∧ r = .node c cl cr ∧ c.key = cKey) ∨
    HasHalfLeaf cKey l ∨ HasHalfLeaf cKey r

private theorem symmetric_hash_half_leaf_exclusion_unsound_aux {hashFn : K → H → H → H}
    {t : CMTree K P H} (ho : Ordered t) (hm : MerkleConsistent hashFn t) {cKey : K}
    (hh : HasHalfLeaf cKey t) :
    cKey ∈ elements t ∧
      ∃ pf : CMTProof K H,
        pf.nonExistenceKey ∈ elements t ∧
        verifyExclusionSymmetric hashFn pf cKey (rootMH t) = true := by
  induction t with
  | nil => exact False.elim hh
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, hln, hnr⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hnm, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    rcases hh with ⟨c, cl, cr, hl_eq, hr_eq, hck⟩ | ⟨c, cl, cr, hl_eq, hr_eq, hck⟩ | hhl | hhr
    · subst hl_eq; subst hr_eq; subst hck
      have hc_mem : c.key ∈ elements (.node c cl cr) := mem_elements_node_iff.mpr (Or.inl rfl)
      have hlt : c.key < n.key := hln c.key hc_mem
      refine ⟨mem_elements_node_iff.mpr (Or.inr (Or.inl hc_mem)),
        ⟨[], (0, rootMH (.node c cl cr)), false, n.key⟩,
        mem_elements_node_iff.mpr (Or.inl rfl), ?_⟩
      unfold verifyExclusionSymmetric bstPathConsistent
      simp only [Bool.not_false, List.all_nil, Bool.and_true, Bool.true_and, hlt, ↓reduceIte,
        decide_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
        Bool.false_eq_true, evalPrefix_nil, rootMH_node]
      refine ⟨ne_of_lt hlt, ?_⟩
      rw [calculateMH_comm, hnm, rootMH_nil, rootMH_node]
    · subst hl_eq; subst hr_eq; subst hck
      have hc_mem : c.key ∈ elements (.node c cl cr) := mem_elements_node_iff.mpr (Or.inl rfl)
      have hgt : n.key < c.key := hnr c.key hc_mem
      refine ⟨mem_elements_node_iff.mpr (Or.inr (Or.inr hc_mem)),
        ⟨[], (rootMH (.node c cl cr), 0), false, n.key⟩,
        mem_elements_node_iff.mpr (Or.inl rfl), ?_⟩
      unfold verifyExclusionSymmetric bstPathConsistent
      simp only [Bool.not_false, List.all_nil, Bool.and_true, Bool.true_and, not_lt_of_gt hgt,
        ↓reduceIte, decide_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
        Bool.false_eq_true, evalPrefix_nil, rootMH_node]
      refine ⟨ne_of_gt hgt, ?_⟩
      rw [calculateMH_comm, hnm, rootMH_nil, rootMH_node]
    · obtain ⟨hcmem, pf, humem, hpf⟩ := ihl hl_ord hl_m hhl
      unfold verifyExclusionSymmetric at hpf
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpf
      obtain ⟨⟨⟨⟨hex, hne⟩, hbst⟩, hdir⟩, hver⟩ := hpf
      refine ⟨mem_elements_node_iff.mpr (Or.inr (Or.inl hcmem)),
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH r)] },
        mem_elements_node_iff.mpr (Or.inr (Or.inl humem)), ?_⟩
      unfold verifyExclusionSymmetric
      simp only [hex, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hne, ?_⟩, hdir⟩, ?_⟩
      · rw [bstPathConsistent_eq_true_iff] at hbst ⊢
        intro step hstep
        rcases List.mem_append.mp hstep with h1 | h2
        · exact hbst step h1
        · simp only [List.mem_singleton] at h2
          subst h2
          exact Or.inl ⟨hln pf.nonExistenceKey humem, hln cKey hcmem⟩
      · rw [verifyProof_eq_true_iff] at hver ⊢
        simp only [hex, Bool.false_eq_true, ↓reduceIte, evalPrefix_append_singleton,
          rootMH_node] at hver ⊢
        rw [hver, hnm]
    · obtain ⟨hcmem, pf, humem, hpf⟩ := ihr hr_ord hr_m hhr
      unfold verifyExclusionSymmetric at hpf
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpf
      obtain ⟨⟨⟨⟨hex, hne⟩, hbst⟩, hdir⟩, hver⟩ := hpf
      refine ⟨mem_elements_node_iff.mpr (Or.inr (Or.inr hcmem)),
        { pf with prefixPath := pf.prefixPath ++ [(n.key, rootMH l)] },
        mem_elements_node_iff.mpr (Or.inr (Or.inr humem)), ?_⟩
      unfold verifyExclusionSymmetric
      simp only [hex, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hne, ?_⟩, hdir⟩, ?_⟩
      · rw [bstPathConsistent_eq_true_iff] at hbst ⊢
        intro step hstep
        rcases List.mem_append.mp hstep with h1 | h2
        · exact hbst step h1
        · simp only [List.mem_singleton] at h2
          subst h2
          exact Or.inr ⟨hnr pf.nonExistenceKey humem, hnr cKey hcmem⟩
      · rw [verifyProof_eq_true_iff] at hver ⊢
        simp only [hex, Bool.false_eq_true, ↓reduceIte, evalPrefix_append_singleton,
          rootMH_node] at hver ⊢
        rw [hver, calculateMH_comm, hnm]

/-- Structural impossibility theorem for sorted-child hashing (`main.tex:171-179, 599-626`):
for ANY ordered, Merkle-consistent CMT `t` containing a half-leaf with child key `cKey`,
even the BST-bounded, direction-checked verifier `verifyExclusionSymmetric` accepts a forged
exclusion proof for the EXISTING member `cKey ∈ elements t` by swapping `suffix.1` and `suffix.2`.
This holds for EVERY hash function `hashFn`, even collision-free ones. -/
theorem symmetric_hash_half_leaf_exclusion_unsound {hashFn : K → H → H → H} {t : CMTree K P H}
    (ho : Ordered t) (hm : MerkleConsistent hashFn t) {cKey : K} (hh : HasHalfLeaf cKey t) :
    cKey ∈ elements t ∧
      ∃ pf : CMTProof K H, verifyExclusionSymmetric hashFn pf cKey (rootMH t) = true := by
  obtain ⟨hmem, pf, _, hpf⟩ := symmetric_hash_half_leaf_exclusion_unsound_aux ho hm hh
  exact ⟨hmem, pf, hpf⟩

end ExclusionUnsoundness

section Repair1SortedExclusion

variable {K P H : Type*} [LinearOrder K] [LinearOrder H] [Zero H]

/-- **Repair 1** for sorted-hash CMT non-membership proofs: keeps `calculateMH` unchanged and adds
an explicit empty-tree flag plus an optional opposite-child preimage `(cKey, cLeftMH, cRightMH)`
breaking left/right hash symmetry at half-leaves. -/
@[ext]
structure SortedExclusionProof (K H : Type*) where
  /-- `true` iff the proof certifies exclusion from the empty tree (`root = 0`). -/
  isEmptyTree : Bool
  /-- Underlying `CMTProof` authenticating the leaf or half-leaf witness node. -/
  proof : CMTProof K H
  /-- For a half-leaf witness node, `(cKey, cLeftMH, cRightMH)` reveals the non-empty opposite
  child's key and child hashes so BST ordering pins down which child slot is empty. -/
  childWitness : Option (K × H × H)
  deriving DecidableEq, Repr

/-- Generate a complete sorted-hash exclusion proof for `k ∉ elements t`. Returns `none` iff
`k ∈ elements t` on an ordered tree. -/
def generateSortedExclusionProof (k : K) : CMTree K P H → Option (SortedExclusionProof K H)
  | .nil => some ⟨true, ⟨[], (0, 0), false, k⟩, none⟩
  | .node n l r =>
    if k < n.key then
      match l with
      | .nil =>
        let wit := match r with
          | .nil => none
          | .node rc rl rr => some (rc.key, rootMH rl, rootMH rr)
        some ⟨false, ⟨[], (0, rootMH r), false, n.key⟩, wit⟩
      | .node _ _ _ =>
        (generateSortedExclusionProof k l).map fun ep ↦
          { ep with
            proof := { ep.proof with prefixPath := ep.proof.prefixPath ++ [(n.key, rootMH r)] } }
    else if n.key < k then
      match r with
      | .nil =>
        let wit := match l with
          | .nil => none
          | .node lc ll lr => some (lc.key, rootMH ll, rootMH lr)
        some ⟨false, ⟨[], (rootMH l, 0), false, n.key⟩, wit⟩
      | .node _ _ _ =>
        (generateSortedExclusionProof k r).map fun ep ↦
          { ep with
            proof := { ep.proof with prefixPath := ep.proof.prefixPath ++ [(n.key, rootMH l)] } }
    else
      none

/-- Verifier for **Repair 1** (`SortedExclusionProof`): checks empty-tree case or verifies
non-equality, BST path routing, Merkle path under `calculateMH`, and either leaf emptiness or
opposite-child key witness. -/
def verifySortedExclusionProof (hashFn : K → H → H → H)
    (ep : SortedExclusionProof K H) (k : K) (root : H) : Bool :=
  if ep.isEmptyTree then
    decide (root = 0)
  else
    let pf := ep.proof
    let slotCheck := match ep.childWitness with
      | none => decide (pf.suffix.1 = 0 ∧ pf.suffix.2 = 0)
      | some (cKey, cL, cR) =>
        decide ((pf.suffix.1 = 0 ∧ calculateMH hashFn cKey cL cR = pf.suffix.2) ∨
          (pf.suffix.2 = 0 ∧ calculateMH hashFn cKey cL cR = pf.suffix.1)) &&
        decide ((k < pf.nonExistenceKey ∧ pf.nonExistenceKey < cKey) ∨
          (pf.nonExistenceKey < k ∧ cKey < pf.nonExistenceKey))
    !pf.existence &&
      decide (k ≠ pf.nonExistenceKey) &&
      bstPathConsistent k pf.nonExistenceKey pf.prefixPath &&
      slotCheck &&
      verifyProof hashFn pf k root

/-- Empty-tree characterization of `verifySortedExclusionProof`. -/
theorem verifySortedExclusionProof_of_isEmptyTree (hashFn : K → H → H → H)
    {ep : SortedExclusionProof K H} (hemp : ep.isEmptyTree = true) (k : K) (root : H) :
    verifySortedExclusionProof hashFn ep k root = true ↔ root = 0 := by
  simp [verifySortedExclusionProof, hemp]

/-- Non-empty-tree characterization of `verifySortedExclusionProof`. -/
theorem verifySortedExclusionProof_of_not_isEmptyTree (hashFn : K → H → H → H)
    {ep : SortedExclusionProof K H} (hemp : ep.isEmptyTree = false) (k : K) (root : H) :
    verifySortedExclusionProof hashFn ep k root = true ↔
      ep.proof.existence = false ∧
      k ≠ ep.proof.nonExistenceKey ∧
      bstPathConsistent k ep.proof.nonExistenceKey ep.proof.prefixPath = true ∧
      (match ep.childWitness with
        | none => ep.proof.suffix.1 = 0 ∧ ep.proof.suffix.2 = 0
        | some (cKey, cL, cR) =>
          ((ep.proof.suffix.1 = 0 ∧ calculateMH hashFn cKey cL cR = ep.proof.suffix.2) ∨
            (ep.proof.suffix.2 = 0 ∧ calculateMH hashFn cKey cL cR = ep.proof.suffix.1)) ∧
          ((k < ep.proof.nonExistenceKey ∧ ep.proof.nonExistenceKey < cKey) ∨
            (ep.proof.nonExistenceKey < k ∧ cKey < ep.proof.nonExistenceKey))) ∧
      verifyProof hashFn ep.proof k root = true := by
  unfold verifySortedExclusionProof
  cases hcw : ep.childWitness with
  | none =>
    simp [hemp, Bool.and_eq_true, and_assoc]
  | some w =>
    rcases w with ⟨cKey, cL, cR⟩
    simp [hemp, Bool.and_eq_true, and_assoc]

private theorem generateSortedExclusionProof_complete_aux {hashFn : K → H → H → H}
    {t : CMTree K P H} (ho : Ordered t) (hm : MerkleConsistent hashFn t)
    {k : K} (hnot : k ∉ elements t) :
    ∃ ep : SortedExclusionProof K H,
      generateSortedExclusionProof k t = some ep ∧
      (ep.isEmptyTree = false → ep.proof.nonExistenceKey ∈ elements t) ∧
      (t ≠ .nil → ep.isEmptyTree = false) ∧
      verifySortedExclusionProof hashFn ep k (rootMH t) = true := by
  induction t with
  | nil =>
    refine ⟨⟨true, ⟨[], (0, 0), false, k⟩, none⟩, ?_, ?_, ?_, ?_⟩
    · simp [generateSortedExclusionProof]
    · intro h; simp at h
    · intro h; exact (h rfl).elim
    · simp [verifySortedExclusionProof]
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, hln, hnr⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hnm, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
    have hkn : k ≠ n.key := fun h ↦ hnot (mem_elements_node_iff.mpr (Or.inl h))
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · cases hl_eq : l with
      | nil =>
        cases hr_eq : r with
        | nil =>
          refine ⟨⟨false, ⟨[], (0, 0), false, n.key⟩, none⟩, ?_, ?_, ?_, ?_⟩
          · rw [generateSortedExclusionProof.eq_def]
            simp [hlt]
          · intro _; exact mem_elements_node_iff.mpr (Or.inl rfl)
          · intro _; rfl
          · unfold verifySortedExclusionProof bstPathConsistent
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, List.all_nil,
              Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
              evalPrefix_nil, rootMH_node]
            exact ⟨⟨hkn, trivial, trivial⟩, by simpa [hl_eq, hr_eq] using hnm.symm⟩
        | node rc rl rr =>
          obtain ⟨hrcm, _, _⟩ := (merkleConsistent_node_iff hashFn rc rl rr).mp (hr_eq ▸ hr_m)
          have hrc_gt : n.key < rc.key :=
            hnr rc.key (hr_eq ▸ mem_elements_node_iff.mpr (Or.inl rfl))
          refine ⟨⟨false, ⟨[], (0, rootMH (.node rc rl rr)), false, n.key⟩,
              some (rc.key, rootMH rl, rootMH rr)⟩, ?_, ?_, ?_, ?_⟩
          · rw [generateSortedExclusionProof.eq_def]
            simp [hlt]
          · intro _; exact mem_elements_node_iff.mpr (Or.inl rfl)
          · intro _; rfl
          · unfold verifySortedExclusionProof bstPathConsistent
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, List.all_nil,
              Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
              evalPrefix_nil, rootMH_node]
            refine ⟨⟨hkn, Or.inl ⟨trivial, hrcm.symm⟩, Or.inl ⟨hlt, hrc_gt⟩⟩, ?_⟩
            simpa [hl_eq, hr_eq] using hnm.symm
      | node ln ll lr =>
        have hnotl : k ∉ elements l := fun h ↦
          hnot (mem_elements_node_iff.mpr (Or.inr (Or.inl h)))
        obtain ⟨ep, hgen, humem, hnonempty, hver⟩ := ihl hl_ord hl_m hnotl
        have hemp : ep.isEmptyTree = false := hnonempty (by simp [hl_eq])
        have humem' : ep.proof.nonExistenceKey ∈ elements l := humem hemp
        unfold verifySortedExclusionProof at hver
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hver
        obtain ⟨⟨⟨⟨hex, hne⟩, hbst⟩, hslot⟩, hvp⟩ := hver
        let ep' : SortedExclusionProof K H :=
          { ep with
            proof := { ep.proof with prefixPath := ep.proof.prefixPath ++ [(n.key, rootMH r)] } }
        refine ⟨ep', ?_, ?_, ?_, ?_⟩
        · rw [generateSortedExclusionProof.eq_def]
          simp only [hlt, ↓reduceIte, ← hl_eq, hgen, Option.map_some]
          rfl
        · intro _
          exact mem_elements_node_iff.mpr (Or.inr (Or.inl (hl_eq ▸ humem')))
        · intro _; exact hemp
        · unfold verifySortedExclusionProof
          simp only [ep', hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.not_false, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨hne, ?_⟩, hslot⟩, ?_⟩
          · rw [bstPathConsistent_eq_true_iff] at hbst ⊢
            intro step hstep
            rcases List.mem_append.mp hstep with h1 | h2
            · exact hbst step h1
            · simp only [List.mem_singleton] at h2
              subst h2
              exact Or.inl ⟨hln ep.proof.nonExistenceKey humem', hlt⟩
          · rw [verifyProof_eq_true_iff] at hvp ⊢
            simp only [hex, Bool.false_eq_true, ↓reduceIte, evalPrefix_append_singleton,
              rootMH_node] at hvp ⊢
            rw [hvp, hnm]
    · cases hr_eq : r with
      | nil =>
        cases hl_eq : l with
        | nil =>
          refine ⟨⟨false, ⟨[], (0, 0), false, n.key⟩, none⟩, ?_, ?_, ?_, ?_⟩
          · rw [generateSortedExclusionProof.eq_def]
            simp [hgt, not_lt_of_gt hgt]
          · intro _; exact mem_elements_node_iff.mpr (Or.inl rfl)
          · intro _; rfl
          · unfold verifySortedExclusionProof bstPathConsistent
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, List.all_nil,
              Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
              evalPrefix_nil, rootMH_node]
            exact ⟨⟨hkn, trivial, trivial⟩, by simpa [hl_eq, hr_eq] using hnm.symm⟩
        | node lc ll lr =>
          obtain ⟨hlcm, _, _⟩ := (merkleConsistent_node_iff hashFn lc ll lr).mp (hl_eq ▸ hl_m)
          have hlc_lt : lc.key < n.key :=
            hln lc.key (hl_eq ▸ mem_elements_node_iff.mpr (Or.inl rfl))
          refine ⟨⟨false, ⟨[], (rootMH (.node lc ll lr), 0), false, n.key⟩,
              some (lc.key, rootMH ll, rootMH lr)⟩, ?_, ?_, ?_, ?_⟩
          · rw [generateSortedExclusionProof.eq_def]
            simp [hgt, not_lt_of_gt hgt]
          · intro _; exact mem_elements_node_iff.mpr (Or.inl rfl)
          · intro _; rfl
          · unfold verifySortedExclusionProof bstPathConsistent
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, List.all_nil,
              Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, verifyProof_eq_true_iff,
              evalPrefix_nil, rootMH_node]
            refine ⟨⟨hkn, Or.inr ⟨trivial, hlcm.symm⟩, Or.inr ⟨hgt, hlc_lt⟩⟩, ?_⟩
            simpa [hl_eq, hr_eq] using hnm.symm
      | node rn rl rr =>
        have hnotr : k ∉ elements r := fun h ↦
          hnot (mem_elements_node_iff.mpr (Or.inr (Or.inr h)))
        obtain ⟨ep, hgen, humem, hnonempty, hver⟩ := ihr hr_ord hr_m hnotr
        have hemp : ep.isEmptyTree = false := hnonempty (by simp [hr_eq])
        have humem' : ep.proof.nonExistenceKey ∈ elements r := humem hemp
        unfold verifySortedExclusionProof at hver
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hver
        obtain ⟨⟨⟨⟨hex, hne⟩, hbst⟩, hslot⟩, hvp⟩ := hver
        let ep' : SortedExclusionProof K H :=
          { ep with
            proof := { ep.proof with prefixPath := ep.proof.prefixPath ++ [(n.key, rootMH l)] } }
        refine ⟨ep', ?_, ?_, ?_, ?_⟩
        · rw [generateSortedExclusionProof.eq_def]
          simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, ← hr_eq, hgen, Option.map_some]
          rfl
        · intro _
          exact mem_elements_node_iff.mpr (Or.inr (Or.inr (hr_eq ▸ humem')))
        · intro _; exact hemp
        · unfold verifySortedExclusionProof
          simp only [ep', hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.not_false, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨hne, ?_⟩, hslot⟩, ?_⟩
          · rw [bstPathConsistent_eq_true_iff] at hbst ⊢
            intro step hstep
            rcases List.mem_append.mp hstep with h1 | h2
            · exact hbst step h1
            · simp only [List.mem_singleton] at h2
              subst h2
              exact Or.inr ⟨hnr ep.proof.nonExistenceKey humem', hgt⟩
          · rw [verifyProof_eq_true_iff] at hvp ⊢
            simp only [hex, Bool.false_eq_true, ↓reduceIte, evalPrefix_append_singleton,
              rootMH_node] at hvp ⊢
            rw [hvp, calculateMH_comm, hnm]

/-- **Completeness of Repair 1 (`SortedExclusionProof`)**: for any ordered, Merkle-consistent CMT
`t` and any absent key `k ∉ elements t`, `generateSortedExclusionProof k t` produces a proof
accepted by `verifySortedExclusionProof`. -/
theorem verifySortedExclusionProof_complete {hashFn : K → H → H → H} {t : CMTree K P H}
    (ho : Ordered t) (hm : MerkleConsistent hashFn t) {k : K} (hnot : k ∉ elements t) :
    ∃ ep : SortedExclusionProof K H,
      generateSortedExclusionProof k t = some ep ∧
      verifySortedExclusionProof hashFn ep k (rootMH t) = true := by
  obtain ⟨ep, hgen, _, _, hver⟩ := generateSortedExclusionProof_complete_aux ho hm hnot
  exact ⟨ep, hgen, hver⟩

private theorem notMem_of_matchesTopDown_bst {hashFn : K → H → H → H}
    (hcf : SortedHashCollisionFree hashFn) (hzf : ZeroPreimageFree hashFn)
    {k uKey : K} {s₀ s₁ : H} {wit : Option (K × H × H)} {revPath : List (K × H)}
    {t : CMTree K P H} (ho : Ordered t) (hm : MerkleConsistent hashFn t)
    (hmatch : MatchesTopDown uKey s₀ s₁ revPath t) (hne : k ≠ uKey)
    (hbst : ∀ step ∈ revPath, (uKey < step.1 ∧ k < step.1) ∨ (step.1 < uKey ∧ step.1 < k))
    (hslot : match wit with
      | none => s₀ = 0 ∧ s₁ = 0
      | some (cKey, cL, cR) =>
        ((s₀ = 0 ∧ calculateMH hashFn cKey cL cR = s₁) ∨
          (s₁ = 0 ∧ calculateMH hashFn cKey cL cR = s₀)) ∧
        ((k < uKey ∧ uKey < cKey) ∨ (uKey < k ∧ cKey < uKey))) :
    k ∉ elements t := by
  induction revPath generalizing t with
  | nil =>
    cases t with
    | nil => exact False.elim hmatch
    | node n l r =>
      obtain ⟨hl_ord, hr_ord, hln, hnr⟩ := (ordered_node_iff n l r).mp ho
      obtain ⟨_, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
      obtain ⟨hnk, hmin, hmax⟩ := hmatch
      subst hnk
      have hpair := pair_eq_of_min_max_eq hmin hmax
      cases wit with
      | none =>
        obtain ⟨hs0, hs1⟩ := hslot
        have hlr0 : rootMH l = 0 ∧ rootMH r = 0 := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm.trans hs0, h2.symm.trans hs1⟩
          · exact ⟨h2.symm.trans hs1, h1.symm.trans hs0⟩
        have hl_nil : l = .nil := eq_nil_of_rootMH_eq_zero hzf hl_m hlr0.1
        have hr_nil : r = .nil := eq_nil_of_rootMH_eq_zero hzf hr_m hlr0.2
        subst hl_nil; subst hr_nil
        intro hmem
        simp only [elements_node, elements_nil, Finset.union_empty, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hmem
        exact hne hmem
      | some cw =>
        rcases cw with ⟨cKey, cL, cR⟩
        obtain ⟨hzero_eq, hside⟩ := hslot
        have hlr_cases :
            (rootMH l = 0 ∧ calculateMH hashFn cKey cL cR = rootMH r) ∨
            (rootMH r = 0 ∧ calculateMH hashFn cKey cL cR = rootMH l) := by
          rcases hzero_eq with ⟨hs0, hcs⟩ | ⟨hs1, hcs⟩ <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm.trans hs0, hcs.trans h2⟩
          · exact Or.inr ⟨h1.symm.trans hs0, hcs.trans h2⟩
          · exact Or.inr ⟨h2.symm.trans hs1, hcs.trans h1⟩
          · exact Or.inl ⟨h2.symm.trans hs1, hcs.trans h1⟩
        rcases hlr_cases with ⟨hl0, hcr⟩ | ⟨hr0, hcl⟩
        · have hl_nil : l = .nil := eq_nil_of_rootMH_eq_zero hzf hl_m hl0
          have hr_ne : r ≠ .nil := by
            intro hrn
            subst hrn
            rw [rootMH_nil, calculateMH_eq_min_max] at hcr
            exact hzf (cKey, min cL cR, max cL cR) ⟨min_le_max, hcr⟩
          cases hr_eq : r with
          | nil => exact (hr_ne hr_eq).elim
          | node rc rl rr =>
            subst hl_nil
            obtain ⟨hrcm, _, _⟩ := (merkleConsistent_node_iff hashFn rc rl rr).mp (hr_eq ▸ hr_m)
            rw [hr_eq, rootMH_node, hrcm, calculateMH_eq_min_max, calculateMH_eq_min_max] at hcr
            have hck_eq : cKey = rc.key := by
              by_contra hne_ck
              have htrip_ne :
                  (cKey, min cL cR, max cL cR) ≠
                    (rc.key, min (rootMH rl) (rootMH rr), max (rootMH rl) (rootMH rr)) := by
                intro h
                exact hne_ck (congrArg Prod.fst h)
              exact hcf _ _ ⟨min_le_max, min_le_max, htrip_ne, hcr⟩
            have hnc : n.key < cKey := by
              rw [hck_eq]
              exact hnr rc.key (hr_eq ▸ mem_elements_node_iff.mpr (Or.inl rfl))
            have hkn_lt : k < n.key := by
              rcases hside with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h1
              · exact (lt_asymm hnc h2).elim
            intro hmem
            rw [← hr_eq] at hmem
            have := (mem_elements_node_of_lt ho hkn_lt).mp hmem
            simp at this
        · have hr_nil : r = .nil := eq_nil_of_rootMH_eq_zero hzf hr_m hr0
          have hl_ne : l ≠ .nil := by
            intro hln'
            subst hln'
            rw [rootMH_nil, calculateMH_eq_min_max] at hcl
            exact hzf (cKey, min cL cR, max cL cR) ⟨min_le_max, hcl⟩
          cases hl_eq : l with
          | nil => exact (hl_ne hl_eq).elim
          | node lc ll lr =>
            subst hr_nil
            obtain ⟨hlcm, _, _⟩ := (merkleConsistent_node_iff hashFn lc ll lr).mp (hl_eq ▸ hl_m)
            rw [hl_eq, rootMH_node, hlcm, calculateMH_eq_min_max, calculateMH_eq_min_max] at hcl
            have hck_eq : cKey = lc.key := by
              by_contra hne_ck
              have htrip_ne :
                  (cKey, min cL cR, max cL cR) ≠
                    (lc.key, min (rootMH ll) (rootMH lr), max (rootMH ll) (rootMH lr)) := by
                intro h
                exact hne_ck (congrArg Prod.fst h)
              exact hcf _ _ ⟨min_le_max, min_le_max, htrip_ne, hcl⟩
            have hcn : cKey < n.key := by
              rw [hck_eq]
              exact hln lc.key (hl_eq ▸ mem_elements_node_iff.mpr (Or.inl rfl))
            have hnk_lt : n.key < k := by
              rcases hside with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact (lt_asymm hcn h2).elim
              · exact h1
            intro hmem
            rw [← hl_eq] at hmem
            have := (mem_elements_node_of_gt ho hnk_lt).mp hmem
            simp at this
  | cons step rest ih =>
    cases t with
    | nil => exact False.elim hmatch
    | node n l r =>
      obtain ⟨hl_ord, hr_ord, hln, hnr⟩ := (ordered_node_iff n l r).mp ho
      obtain ⟨_, hl_m, hr_m⟩ := (merkleConsistent_node_iff hashFn n l r).mp hm
      obtain ⟨hnk, hbranch⟩ := hmatch
      have hstep_bst := hbst step (List.mem_cons_self)
      have hrest_bst : ∀ s ∈ rest, (uKey < s.1 ∧ k < s.1) ∨ (s.1 < uKey ∧ s.1 < k) :=
        fun s hs ↦ hbst s (List.mem_cons_of_mem _ hs)
      rw [← hnk] at hstep_bst
      rcases hbranch with ⟨_, hl_match⟩ | ⟨_, hr_match⟩
      · have hu_lt : uKey < n.key := hln uKey (mem_elements_of_matchesTopDown hl_match)
        have hk_lt : k < n.key := by
          rcases hstep_bst with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (lt_asymm hu_lt h1).elim
        intro hmem
        exact ih hl_ord hl_m hl_match hrest_bst ((mem_elements_node_of_lt ho hk_lt).mp hmem)
      · have hu_gt : n.key < uKey := hnr uKey (mem_elements_of_matchesTopDown hr_match)
        have hk_gt : n.key < k := by
          rcases hstep_bst with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (lt_asymm hu_gt h1).elim
          · exact h2
        intro hmem
        exact ih hr_ord hr_m hr_match hrest_bst ((mem_elements_node_of_gt ho hk_gt).mp hmem)

/-- **Soundness of Repair 1 (`SortedExclusionProof`)**: under sorted-hash collision resistance and
zero-preimage resistance, any proof accepted by `verifySortedExclusionProof` certifies
`k ∉ elements t` on every ordered, Merkle-consistent CMT `t`. -/
theorem verifySortedExclusionProof_sound {hashFn : K → H → H → H}
    (hcf : SortedHashCollisionFree hashFn) (hzf : ZeroPreimageFree hashFn)
    {t : CMTree K P H} (ho : Ordered t) (hm : MerkleConsistent hashFn t)
    {ep : SortedExclusionProof K H} {k : K}
    (hver : verifySortedExclusionProof hashFn ep k (rootMH t) = true) :
    k ∉ elements t := by
  unfold verifySortedExclusionProof at hver
  cases hemp : ep.isEmptyTree with
  | true =>
    simp only [hemp, ↓reduceIte, decide_eq_true_eq] at hver
    have hnil : t = .nil := eq_nil_of_rootMH_eq_zero hzf hm hver
    subst hnil
    simp
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hver
    obtain ⟨⟨⟨⟨hex, hne⟩, hbst⟩, hslot⟩, hvp⟩ := hver
    rw [verifyProof_eq_true_iff] at hvp
    simp only [hex, Bool.false_eq_true, ↓reduceIte] at hvp
    rcases evalPrefix_eq_rootMH_implies_matchesTopDown_or_break hm hvp with
      ⟨a, hz⟩ | ⟨a, b, hc⟩ | hmatch
    · exact (hzf a hz).elim
    · exact (hcf a b hc).elim
    · have hbst' :
          ∀ step ∈ ep.proof.prefixPath.reverse,
            (ep.proof.nonExistenceKey < step.1 ∧ k < step.1) ∨
              (step.1 < ep.proof.nonExistenceKey ∧ step.1 < k) := by
        intro step hstep
        exact (bstPathConsistent_eq_true_iff k ep.proof.nonExistenceKey ep.proof.prefixPath).mp
          hbst step (List.mem_reverse.mp hstep)
      have hslot' :
          match ep.childWitness with
          | none => ep.proof.suffix.1 = 0 ∧ ep.proof.suffix.2 = 0
          | some (cKey, cL, cR) =>
            ((ep.proof.suffix.1 = 0 ∧ calculateMH hashFn cKey cL cR = ep.proof.suffix.2) ∨
              (ep.proof.suffix.2 = 0 ∧ calculateMH hashFn cKey cL cR = ep.proof.suffix.1)) ∧
            ((k < ep.proof.nonExistenceKey ∧ ep.proof.nonExistenceKey < cKey) ∨
              (ep.proof.nonExistenceKey < k ∧ cKey < ep.proof.nonExistenceKey)) := by
        cases hcw : ep.childWitness with
        | none =>
          simpa [hcw] using hslot
        | some cw =>
          rcases cw with ⟨cKey, cL, cR⟩
          simpa [hcw, Bool.and_eq_true, decide_eq_true_eq] using hslot
      exact notMem_of_matchesTopDown_bst hcf hzf ho hm hmatch hne hbst' hslot'

omit [LinearOrder H] in
/-- Equation lemma for `generateSortedExclusionProof` descending into a nonempty right subtree. -/
theorem generateSortedExclusionProof_node_gt_node {k : K} {n rn : CMTNode K P H}
    {l rl rr : CMTree K P H} (h : n.key < k) :
    generateSortedExclusionProof k (.node n l (.node rn rl rr)) =
      (generateSortedExclusionProof k (.node rn rl rr)).map fun ep ↦
        { ep with
          proof :=
            { ep.proof with prefixPath := ep.proof.prefixPath ++ [(n.key, rootMH l)] } } := by
  rw [generateSortedExclusionProof.eq_def]
  simp [h, not_lt_of_gt h]

omit [LinearOrder H] in
/-- Equation lemma for `generateSortedExclusionProof` terminating at an empty right child with a
nonempty left opposite child. -/
theorem generateSortedExclusionProof_node_gt_nil_node {k : K} {n lc : CMTNode K P H}
    {ll lr : CMTree K P H} (h : n.key < k) :
    generateSortedExclusionProof k (.node n (.node lc ll lr) .nil) =
      some ⟨false, ⟨[], (rootMH (.node lc ll lr), 0), false, n.key⟩,
        some (lc.key, rootMH ll, rootMH lr)⟩ := by
  rw [generateSortedExclusionProof.eq_def]
  simp [h, not_lt_of_gt h]

end Repair1SortedExclusion

end Papers.arxiv_2504_10944

end
