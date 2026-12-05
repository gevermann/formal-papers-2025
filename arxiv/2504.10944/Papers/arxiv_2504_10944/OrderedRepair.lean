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
# Cartesian Merkle Tree: Ordered-Hash Exclusion Repair (Repair 2)

This module formalizes **Repair 2** for the sorted-child exclusion ambiguity documented in
`Papers.arxiv_2504_10944.Proofs` (`main.tex:171-179, 480-505, 599-626`) of
*Cartesian Merkle Tree* (`arXiv:2504.10944`).

By hashing children in fixed left-right order `H(k || leftChildMH || rightChildMH)` without
sorting and recording one branch direction bit (`ChildSide`) per ancestor step along `prefixPath`,
both inclusion and exclusion proofs are complete and cryptographically sound under triple
injectivity (`HashInjective`) and zero-preimage resistance (`OrderedZeroPreimageFree`), without
requiring half-leaf opposite-child witnesses.

## Main definitions

* `OrderedMerkleConsistent`: ordered-hash Merkle consistency `H(k || leftChildMH || rightChildMH)`.
* `ChildSide`, `OrderedProofStep`, `OrderedCMTProof`: directional Merkle path and proof object.
* `HashInjective`, `OrderedZeroPreimageFree`: collision- and zero-preimage-resistance predicates.
* `generateOrderedInclusionProof`, `generateOrderedExclusionProof`, `verifyOrderedProof`.

## Main results

* `verifyOrderedProof_inclusion_complete`, `verifyOrderedProof_inclusion_sound`.
* `verifyOrderedProof_exclusion_complete`, `verifyOrderedProof_exclusion_sound`.
-/

public section

namespace Papers.arxiv_2504_10944

section Repair2OrderedHashDefs

variable {K P H : Type*}

/-- Ordered-hash Merkle consistency (`mh = H(k || leftChildMH || rightChildMH)` without sorting),
eliminating child-order ambiguity for exclusion proofs (**Repair 2**). -/
def OrderedMerkleConsistent [Zero H] (hashFn : K → H → H → H) : CMTree K P H → Prop
  | .nil => True
  | .node n l r =>
    n.merkleHash = hashFn n.key (rootMH l) (rootMH r) ∧
      OrderedMerkleConsistent hashFn l ∧ OrderedMerkleConsistent hashFn r

/-- The empty tree is vacuously ordered-Merkle-consistent. -/
@[simp] theorem orderedMerkleConsistent_nil [Zero H] (hashFn : K → H → H → H) :
    OrderedMerkleConsistent hashFn (.nil : CMTree K P H) := by
  trivial

/-- Node characterization of `OrderedMerkleConsistent`. -/
theorem orderedMerkleConsistent_node_iff [Zero H] (hashFn : K → H → H → H)
    (n : CMTNode K P H) (l r : CMTree K P H) :
    OrderedMerkleConsistent hashFn (.node n l r) ↔
      n.merkleHash = hashFn n.key (rootMH l) (rootMH r) ∧
        OrderedMerkleConsistent hashFn l ∧ OrderedMerkleConsistent hashFn r :=
  Iff.rfl

/-- Child branch direction along an ordered-hash Merkle path. -/
inductive ChildSide
  /-- The authenticated node lies in the parent's left subtree. -/
  | left
  /-- The authenticated node lies in the parent's right subtree. -/
  | right
  deriving DecidableEq, Repr

/-- One bottom-up step on an ordered-hash Merkle path. -/
@[ext]
structure OrderedProofStep (K H : Type*) where
  /-- Parent node key `parent.k`. -/
  parentKey : K
  /-- Sibling subtree's Merkle hash. -/
  siblingMH : H
  /-- Which child of `parent` the running accumulator represents. -/
  side : ChildSide
  deriving DecidableEq, Repr

/-- **Repair 2** proof object for an ordered-hash CMT (`H(k || leftMH || rightMH)`). -/
@[ext]
structure OrderedCMTProof (K H : Type*) where
  /-- `true` iff certifying non-membership in the empty tree (`root = 0`). -/
  isEmptyTree : Bool
  /-- Bottom-up directional Merkle path. -/
  prefixPath : List (OrderedProofStep K H)
  /-- Ordered `(leftChildMH, rightChildMH)` pair of the target or witness node. -/
  suffix : H × H
  /-- `true` for membership, `false` for non-membership. -/
  existence : Bool
  /-- Witnessing node key when `existence = false`. -/
  nonExistenceKey : K
  deriving DecidableEq, Repr

/-- Full triple injectivity (collision-freeness) of an ordered hash function `H(k, l, r)`. -/
def HashInjective (hashFn : K → H → H → H) : Prop :=
  ∀ k₁ l₁ r₁ k₂ l₂ r₂, hashFn k₁ l₁ r₁ = hashFn k₂ l₂ r₂ → k₁ = k₂ ∧ l₁ = l₂ ∧ r₁ = r₂

/-- Characterization of `HashInjective`. -/
theorem hashInjective_iff (hashFn : K → H → H → H) :
    HashInjective hashFn ↔
      ∀ k₁ l₁ r₁ k₂ l₂ r₂, hashFn k₁ l₁ r₁ = hashFn k₂ l₂ r₂ → k₁ = k₂ ∧ l₁ = l₂ ∧ r₁ = r₂ :=
  Iff.rfl

/-- Absence of any ordered triple `(k, l, r)` hashing to the empty-child sentinel `0`. -/
def OrderedZeroPreimageFree [Zero H] (hashFn : K → H → H → H) : Prop :=
  ∀ k l r, hashFn k l r ≠ 0

/-- Characterization of `OrderedZeroPreimageFree`. -/
theorem orderedZeroPreimageFree_iff [Zero H] (hashFn : K → H → H → H) :
    OrderedZeroPreimageFree hashFn ↔ ∀ k l r, hashFn k l r ≠ 0 :=
  Iff.rfl

/-- Evaluate an ordered-hash bottom-up path. -/
def evalOrderedPrefix (hashFn : K → H → H → H) (init : H)
    (path : List (OrderedProofStep K H)) : H :=
  path.foldl (fun acc step ↦
    match step.side with
    | .left => hashFn step.parentKey acc step.siblingMH
    | .right => hashFn step.parentKey step.siblingMH acc) init

/-- `evalOrderedPrefix` on the empty path returns `init`. -/
@[simp] theorem evalOrderedPrefix_nil (hashFn : K → H → H → H) (init : H) :
    evalOrderedPrefix hashFn init [] = init := by
  simp [evalOrderedPrefix]

/-- `evalOrderedPrefix` after appending one step hashes in the indicated left/right order. -/
@[simp] theorem evalOrderedPrefix_append_singleton (hashFn : K → H → H → H) (init : H)
    (path : List (OrderedProofStep K H)) (step : OrderedProofStep K H) :
    evalOrderedPrefix hashFn init (path ++ [step]) =
      match step.side with
      | .left => hashFn step.parentKey (evalOrderedPrefix hashFn init path) step.siblingMH
      | .right => hashFn step.parentKey step.siblingMH (evalOrderedPrefix hashFn init path) := by
  cases h : step.side <;> simp [evalOrderedPrefix, h]

private theorem eq_nil_of_ordered_rootMH_eq_zero [Zero H] {hashFn : K → H → H → H}
    (hzf : OrderedZeroPreimageFree hashFn) {t : CMTree K P H}
    (hm : OrderedMerkleConsistent hashFn t) (h0 : rootMH t = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node n l r =>
    rw [rootMH_node, hm.1] at h0
    exact (hzf n.key (rootMH l) (rootMH r) h0).elim

end Repair2OrderedHashDefs

section Repair2OrderedHash

variable {K P H : Type*} [LinearOrder K] [DecidableEq H] [Zero H]

/-- Generate an ordered-hash inclusion proof for `k`. -/
def generateOrderedInclusionProof (k : K) : CMTree K P H → Option (OrderedCMTProof K H)
  | .nil => none
  | .node n l r =>
    if k < n.key then
      (generateOrderedInclusionProof k l).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH r, .left⟩] }
    else if n.key < k then
      (generateOrderedInclusionProof k r).map fun pf ↦
        { pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH l, .right⟩] }
    else
      some ⟨false, [], (rootMH l, rootMH r), true, n.key⟩

/-- Generate an ordered-hash exclusion proof for `k ∉ elements t`. -/
def generateOrderedExclusionProof (k : K) : CMTree K P H → Option (OrderedCMTProof K H)
  | .nil => some ⟨true, [], (0, 0), false, k⟩
  | .node n l r =>
    if k < n.key then
      match l with
      | .nil => some ⟨false, [], (0, rootMH r), false, n.key⟩
      | .node _ _ _ =>
        (generateOrderedExclusionProof k l).map fun pf ↦
          { pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH r, .left⟩] }
    else if n.key < k then
      match r with
      | .nil => some ⟨false, [], (rootMH l, 0), false, n.key⟩
      | .node _ _ _ =>
        (generateOrderedExclusionProof k r).map fun pf ↦
          { pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH l, .right⟩] }
    else
      none

/-- Check that every directional step on `prefixPath` routes `k` strictly in the recorded
direction (`left` implies `k < parentKey`, `right` implies `parentKey < k`). -/
def orderedPathMatchesKey (k : K) (path : List (OrderedProofStep K H)) : Bool :=
  path.all fun step ↦
    match step.side with
    | .left => decide (k < step.parentKey)
    | .right => decide (step.parentKey < k)

omit [DecidableEq H] [Zero H] in
/-- Characterization of `orderedPathMatchesKey`. -/
theorem orderedPathMatchesKey_eq_true_iff (k : K) (path : List (OrderedProofStep K H)) :
    orderedPathMatchesKey k path = true ↔
      ∀ step ∈ path, match step.side with
        | .left => k < step.parentKey
        | .right => step.parentKey < k := by
  unfold orderedPathMatchesKey
  simp only [List.all_eq_true]
  constructor
  · intro h step hs
    have h1 := h step hs
    cases hside : step.side <;> simpa [hside] using h1
  · intro h step hs
    have h1 := h step hs
    cases hside : step.side <;> simpa [hside] using h1

/-- Unified verifier for **Repair 2** (`OrderedCMTProof`), verifying both inclusion
(`existence = true`) and exclusion (`existence = false`) without extra child-key witnesses. -/
def verifyOrderedProof (hashFn : K → H → H → H) (pf : OrderedCMTProof K H) (k : K)
    (root : H) : Bool :=
  if pf.isEmptyTree then
    !pf.existence && decide (root = 0)
  else if pf.existence then
    let acc := hashFn k pf.suffix.1 pf.suffix.2
    decide (evalOrderedPrefix hashFn acc pf.prefixPath = root)
  else
    let acc := hashFn pf.nonExistenceKey pf.suffix.1 pf.suffix.2
    decide (k ≠ pf.nonExistenceKey) &&
      orderedPathMatchesKey k pf.prefixPath &&
      (if k < pf.nonExistenceKey then decide (pf.suffix.1 = 0) else decide (pf.suffix.2 = 0)) &&
      decide (evalOrderedPrefix hashFn acc pf.prefixPath = root)

/-- Empty-tree characterization of `verifyOrderedProof`. -/
theorem verifyOrderedProof_of_isEmptyTree (hashFn : K → H → H → H)
    {pf : OrderedCMTProof K H} (hemp : pf.isEmptyTree = true) (k : K) (root : H) :
    verifyOrderedProof hashFn pf k root = true ↔ pf.existence = false ∧ root = 0 := by
  simp [verifyOrderedProof, hemp]

/-- Non-empty inclusion characterization of `verifyOrderedProof`. -/
theorem verifyOrderedProof_of_inclusion (hashFn : K → H → H → H)
    {pf : OrderedCMTProof K H} (hemp : pf.isEmptyTree = false) (hex : pf.existence = true)
    (k : K) (root : H) :
    verifyOrderedProof hashFn pf k root = true ↔
      evalOrderedPrefix hashFn (hashFn k pf.suffix.1 pf.suffix.2) pf.prefixPath = root := by
  simp [verifyOrderedProof, hemp, hex]

/-- Non-empty exclusion characterization of `verifyOrderedProof`. -/
theorem verifyOrderedProof_of_exclusion (hashFn : K → H → H → H)
    {pf : OrderedCMTProof K H} (hemp : pf.isEmptyTree = false) (hex : pf.existence = false)
    (k : K) (root : H) :
    verifyOrderedProof hashFn pf k root = true ↔
      k ≠ pf.nonExistenceKey ∧
      orderedPathMatchesKey k pf.prefixPath = true ∧
      (if k < pf.nonExistenceKey then pf.suffix.1 = 0 else pf.suffix.2 = 0) ∧
      evalOrderedPrefix hashFn (hashFn pf.nonExistenceKey pf.suffix.1 pf.suffix.2)
        pf.prefixPath = root := by
  unfold verifyOrderedProof
  by_cases hlt : k < pf.nonExistenceKey <;>
    simp [hemp, hex, hlt, Bool.and_eq_true, and_assoc]

/-- **Completeness of Repair 2 (Inclusion)**: every member `k ∈ elements t` yields an ordered-hash
inclusion proof accepted by `verifyOrderedProof`. -/
theorem verifyOrderedProof_inclusion_complete {hashFn : K → H → H → H} {t : CMTree K P H}
    (ho : Ordered t) (hm : OrderedMerkleConsistent hashFn t) {k : K} (hk : k ∈ elements t) :
    ∃ pf : OrderedCMTProof K H,
      generateOrderedInclusionProof k t = some pf ∧
      pf.existence = true ∧
      verifyOrderedProof hashFn pf k (rootMH t) = true := by
  induction t with
  | nil => simp at hk
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, _, _⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hnm, hl_m, hr_m⟩ := hm
    by_cases hlt : k < n.key
    · obtain ⟨pf, hgen, hex, hver⟩ := ihl hl_ord hl_m ((mem_elements_node_of_lt ho hlt).mp hk)
      unfold verifyOrderedProof at hver
      cases hemp : pf.isEmptyTree with
      | true => simp [hemp, hex] at hver
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, decide_eq_true_eq] at hver
        refine ⟨{ pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH r, .left⟩] }, ?_, hex, ?_⟩
        · rw [generateOrderedInclusionProof.eq_def]
          simp [hlt, hgen]
        · unfold verifyOrderedProof
          simp [hemp, hex, hver, hnm]
    · by_cases hgt : n.key < k
      · obtain ⟨pf, hgen, hex, hver⟩ := ihr hr_ord hr_m ((mem_elements_node_of_gt ho hgt).mp hk)
        unfold verifyOrderedProof at hver
        cases hemp : pf.isEmptyTree with
        | true => simp [hemp, hex] at hver
        | false =>
          simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, decide_eq_true_eq] at hver
          refine ⟨{ pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH l, .right⟩] },
            ?_, hex, ?_⟩
          · rw [generateOrderedInclusionProof.eq_def]
            simp [hlt, hgt, hgen]
          · unfold verifyOrderedProof
            simp [hemp, hex, hver, hnm]
      · have heq : k = n.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        refine ⟨⟨false, [], (rootMH l, rootMH r), true, n.key⟩, ?_, rfl, ?_⟩
        · rw [generateOrderedInclusionProof.eq_def]
          simp
        · unfold verifyOrderedProof
          simp [hnm]

private theorem generateOrderedExclusionProof_complete_aux {hashFn : K → H → H → H}
    {t : CMTree K P H} (ho : Ordered t) (hm : OrderedMerkleConsistent hashFn t)
    {k : K} (hnot : k ∉ elements t) :
    ∃ pf : OrderedCMTProof K H,
      generateOrderedExclusionProof k t = some pf ∧
      pf.existence = false ∧
      (t ≠ .nil → pf.isEmptyTree = false) ∧
      verifyOrderedProof hashFn pf k (rootMH t) = true := by
  induction t with
  | nil =>
    refine ⟨⟨true, [], (0, 0), false, k⟩, ?_, rfl, ?_, ?_⟩
    · simp [generateOrderedExclusionProof]
    · intro h; exact (h rfl).elim
    · simp [verifyOrderedProof]
  | node n l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, _, _⟩ := (ordered_node_iff n l r).mp ho
    obtain ⟨hnm, hl_m, hr_m⟩ := hm
    have hkn : k ≠ n.key := fun h ↦ hnot (mem_elements_node_iff.mpr (Or.inl h))
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · cases hl_eq : l with
      | nil =>
        refine ⟨⟨false, [], (0, rootMH r), false, n.key⟩, ?_, rfl, fun _ ↦ rfl, ?_⟩
        · rw [generateOrderedExclusionProof.eq_def]
          simp [hlt]
        · unfold verifyOrderedProof orderedPathMatchesKey
          simp [hlt, hkn, hnm, hl_eq]
      | node ln ll lr =>
        have hnotl : k ∉ elements l := fun h ↦
          hnot (mem_elements_node_iff.mpr (Or.inr (Or.inl h)))
        obtain ⟨pf, hgen, hex, hne_emp, hver⟩ := ihl hl_ord hl_m hnotl
        have hemp : pf.isEmptyTree = false := hne_emp (by simp [hl_eq])
        unfold verifyOrderedProof at hver
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.and_eq_true,
          decide_eq_true_eq] at hver
        obtain ⟨⟨⟨hne, hpath⟩, hdir⟩, hhash⟩ := hver
        refine ⟨{ pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH r, .left⟩] },
          ?_, hex, fun _ ↦ hemp, ?_⟩
        · rw [generateOrderedExclusionProof.eq_def]
          simp only [hlt, ↓reduceIte, ← hl_eq, hgen, Option.map_some]
        · unfold verifyOrderedProof
          simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.and_eq_true,
            decide_eq_true_eq, evalOrderedPrefix_append_singleton, rootMH_node]
          refine ⟨⟨⟨hne, ?_⟩, hdir⟩, ?_⟩
          · unfold orderedPathMatchesKey at hpath ⊢
            simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hpath, hlt⟩
          · rw [hhash, hnm]
    · cases hr_eq : r with
      | nil =>
        refine ⟨⟨false, [], (rootMH l, 0), false, n.key⟩, ?_, rfl, fun _ ↦ rfl, ?_⟩
        · rw [generateOrderedExclusionProof.eq_def]
          simp [hgt, not_lt_of_gt hgt]
        · unfold verifyOrderedProof orderedPathMatchesKey
          simp [not_lt_of_gt hgt, hkn, hnm, hr_eq]
      | node rn rl rr =>
        have hnotr : k ∉ elements r := fun h ↦
          hnot (mem_elements_node_iff.mpr (Or.inr (Or.inr h)))
        obtain ⟨pf, hgen, hex, hne_emp, hver⟩ := ihr hr_ord hr_m hnotr
        have hemp : pf.isEmptyTree = false := hne_emp (by simp [hr_eq])
        unfold verifyOrderedProof at hver
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.and_eq_true,
          decide_eq_true_eq] at hver
        obtain ⟨⟨⟨hne, hpath⟩, hdir⟩, hhash⟩ := hver
        refine ⟨{ pf with prefixPath := pf.prefixPath ++ [⟨n.key, rootMH l, .right⟩] },
          ?_, hex, fun _ ↦ hemp, ?_⟩
        · rw [generateOrderedExclusionProof.eq_def]
          simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, ← hr_eq, hgen, Option.map_some]
        · unfold verifyOrderedProof
          simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.and_eq_true,
            decide_eq_true_eq, evalOrderedPrefix_append_singleton, rootMH_node]
          refine ⟨⟨⟨hne, ?_⟩, hdir⟩, ?_⟩
          · unfold orderedPathMatchesKey at hpath ⊢
            simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hpath, hgt⟩
          · rw [hhash, hnm]

/-- **Completeness of Repair 2 (Exclusion)**: every absent key `k ∉ elements t` yields an
ordered-hash exclusion proof accepted by `verifyOrderedProof`. -/
theorem verifyOrderedProof_exclusion_complete {hashFn : K → H → H → H} {t : CMTree K P H}
    (ho : Ordered t) (hm : OrderedMerkleConsistent hashFn t) {k : K} (hnot : k ∉ elements t) :
    ∃ pf : OrderedCMTProof K H,
      generateOrderedExclusionProof k t = some pf ∧
      pf.existence = false ∧
      verifyOrderedProof hashFn pf k (rootMH t) = true := by
  obtain ⟨pf, hgen, hex, _, hver⟩ := generateOrderedExclusionProof_complete_aux ho hm hnot
  exact ⟨pf, hgen, hex, hver⟩

/-- **Soundness of Repair 2 (Inclusion)**: under `HashInjective` and `OrderedZeroPreimageFree`,
any accepted ordered-hash inclusion proof certifies `k ∈ elements t`. -/
theorem verifyOrderedProof_inclusion_sound {hashFn : K → H → H → H}
    (hinj : HashInjective hashFn) (hzf : OrderedZeroPreimageFree hashFn)
    {t : CMTree K P H} (hm : OrderedMerkleConsistent hashFn t) {pf : OrderedCMTProof K H}
    (hex : pf.existence = true) {k : K}
    (hver : verifyOrderedProof hashFn pf k (rootMH t) = true) :
    k ∈ elements t := by
  unfold verifyOrderedProof at hver
  cases hemp : pf.isEmptyTree with
  | true => simp [hemp, hex] at hver
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, decide_eq_true_eq] at hver
    rcases pf with ⟨_, path, ⟨s0, s1⟩, _, _⟩
    dsimp only at hver
    clear hex hemp
    induction path using List.reverseRecOn generalizing t with
    | nil =>
      simp only [evalOrderedPrefix_nil] at hver
      cases t with
      | nil =>
        rw [rootMH_nil] at hver
        exact (hzf k s0 s1 hver).elim
      | node n l r =>
        rw [rootMH_node, hm.1] at hver
        obtain ⟨hk, _, _⟩ := hinj _ _ _ _ _ _ hver
        exact mem_elements_node_iff.mpr (Or.inl hk)
    | append_singleton init step ih =>
      rw [evalOrderedPrefix_append_singleton] at hver
      cases t with
      | nil =>
        cases hside : step.side <;> simp only [hside, rootMH_nil] at hver
        · exact (hzf _ _ _ hver).elim
        · exact (hzf _ _ _ hver).elim
      | node n l r =>
        rw [rootMH_node, hm.1] at hver
        cases hside : step.side <;> simp only [hside] at hver
        · obtain ⟨_, hl, _⟩ := hinj _ _ _ _ _ _ hver
          exact mem_elements_node_iff.mpr (Or.inr (Or.inl (ih hm.2.1 hl)))
        · obtain ⟨_, _, hr⟩ := hinj _ _ _ _ _ _ hver
          exact mem_elements_node_iff.mpr (Or.inr (Or.inr (ih hm.2.2 hr)))

/-- **Soundness of Repair 2 (Exclusion)**: under `HashInjective` and `OrderedZeroPreimageFree`,
any accepted ordered-hash exclusion proof certifies `k ∉ elements t`. -/
theorem verifyOrderedProof_exclusion_sound {hashFn : K → H → H → H}
    (hinj : HashInjective hashFn) (hzf : OrderedZeroPreimageFree hashFn)
    {t : CMTree K P H} (ho : Ordered t) (hm : OrderedMerkleConsistent hashFn t)
    {pf : OrderedCMTProof K H} (hex : pf.existence = false) {k : K}
    (hver : verifyOrderedProof hashFn pf k (rootMH t) = true) :
    k ∉ elements t := by
  unfold verifyOrderedProof at hver
  cases hemp : pf.isEmptyTree with
  | true =>
    simp only [hemp, ↓reduceIte, hex, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hver
    have hnil := eq_nil_of_ordered_rootMH_eq_zero hzf hm hver
    subst hnil
    simp
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, hex, Bool.and_eq_true,
      decide_eq_true_eq] at hver
    obtain ⟨⟨⟨hne, hpath⟩, hdir⟩, hhash⟩ := hver
    rcases pf with ⟨_, path, ⟨s0, s1⟩, _, uKey⟩
    dsimp only at hne hpath hdir hhash
    clear hex hemp
    induction path using List.reverseRecOn generalizing t with
    | nil =>
      simp only [evalOrderedPrefix_nil] at hhash
      cases t with
      | nil =>
        rw [rootMH_nil] at hhash
        exact (hzf uKey s0 s1 hhash).elim
      | node n l r =>
        rw [rootMH_node, hm.1] at hhash
        obtain ⟨huk, hs0, hs1⟩ := hinj _ _ _ _ _ _ hhash
        rw [huk] at hne hdir
        split_ifs at hdir with hlt
        · simp only [decide_eq_true_eq] at hdir
          have hl_nil := eq_nil_of_ordered_rootMH_eq_zero hzf hm.2.1 (hs0.symm.trans hdir)
          intro hmem
          have hkl := (mem_elements_node_of_lt ho hlt).mp hmem
          rw [hl_nil] at hkl
          simp at hkl
        · simp only [decide_eq_true_eq] at hdir
          have hgt : n.key < k := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          have hr_nil := eq_nil_of_ordered_rootMH_eq_zero hzf hm.2.2 (hs1.symm.trans hdir)
          intro hmem
          have hkr := (mem_elements_node_of_gt ho hgt).mp hmem
          rw [hr_nil] at hkr
          simp at hkr
    | append_singleton init step ih =>
      rw [evalOrderedPrefix_append_singleton] at hhash
      unfold orderedPathMatchesKey at hpath
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hpath
      obtain ⟨hinit_path, hstep_path⟩ := hpath
      cases t with
      | nil =>
        cases hside : step.side <;> simp only [hside, rootMH_nil] at hhash
        · exact (hzf _ _ _ hhash).elim
        · exact (hzf _ _ _ hhash).elim
      | node n l r =>
        obtain ⟨hl_ord, hr_ord, _, _⟩ := (ordered_node_iff n l r).mp ho
        rw [rootMH_node, hm.1] at hhash
        cases hside : step.side <;> simp only [hside] at hhash hstep_path
        · simp only [decide_eq_true_eq] at hstep_path
          obtain ⟨hp, hl, _⟩ := hinj _ _ _ _ _ _ hhash
          rw [hp] at hstep_path
          intro hmem
          exact ih hl_ord hm.2.1 hl hdir hinit_path
            ((mem_elements_node_of_lt ho hstep_path).mp hmem)
        · simp only [decide_eq_true_eq] at hstep_path
          obtain ⟨hp, _, hr⟩ := hinj _ _ _ _ _ _ hhash
          rw [hp] at hstep_path
          intro hmem
          exact ih hr_ord hm.2.2 hr hdir hinit_path
            ((mem_elements_node_of_gt ho hstep_path).mp hmem)

end Repair2OrderedHash

end Papers.arxiv_2504_10944

end
