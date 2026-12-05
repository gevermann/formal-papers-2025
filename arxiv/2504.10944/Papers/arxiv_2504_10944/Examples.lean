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

public import Papers.arxiv_2504_10944.Complexity
public import Papers.arxiv_2504_10944.Defs
public import Papers.arxiv_2504_10944.Operations
public import Papers.arxiv_2504_10944.OrderedRepair
public import Papers.arxiv_2504_10944.Proofs
import Mathlib.Data.Nat.Pairing

/-!
# Cartesian Merkle Tree: Worked Examples and Joint Non-Vacuity Witnesses

This module formalizes every concrete worked example from Section 3 of *Cartesian Merkle Tree*
(`arXiv:2504.10944`) and provides unconditional, non-degenerate joint-hypothesis non-vacuity
witnesses for all headline theorems:

* **Figure 1 (`fig:example-cmt`, `main.tex:109-160`)**: `fig1Tree` is valid, satisfies `IsMaxHeap`,
  and violates `IsMinHeap` (witnessing the prose terminology typo at `main.tex:107`).
* **Figure 2 (`fig:insert-cmt`, `main.tex:257-308`)**: inserting key `13` (priority `250`) into
  `fig1Tree` produces `fig2Tree` identically.
* **Figure 3 (`fig:remove-cmt`, `main.tex:368-413`)**: removing key `15` from `fig2Tree` produces
  `fig3Tree` identically.
* **Figure 4 (`fig:proof-cmt`, `main.tex:516-565`) & Examples 1–2 (`alg:cmt_proof_example1`,
  `alg:cmt_proof_example2`, `main.tex:567-626`)**:
  * Inclusion proof generation for `k = 18` produces `[(20, 0), (15, 0), (13, 180)]` and verifies
    against `rootMH = 333`.
  * Exclusion proof `example2Proof` (`nonExistenceKey = 20`, `suffix = (100, 0)`) is accepted by
    literal `verifyProof` both for `k = 25 ∉ fig2Tree` and falsely for `k = 18 ∈ fig2Tree`;
    swapping `suffix` to `(0, 100)` even fools `verifyExclusionSymmetric` on `k = 18 ∈ fig2Tree`;
    meanwhile Repair 1 (`verifySortedExclusionProof`) accepts `25 ∉ fig2Tree` with opposite-child
    witness `(18, 0, 0)`.
* **Cantor-pairing non-vacuity witnesses**: `cantorHash` satisfies `HashInjective`,
  `OrderedZeroPreimageFree`, `SortedHashCollisionFree`, and `ZeroPreimageFree`, jointly inhabiting
  all soundness, determinism, and complexity theorems on 6-node CMTs.
-/

public section

namespace Papers.arxiv_2504_10944

section CantorWitness

/-- Collision-free, zero-preimage-free hash function on `ℕ` built from Cantor pairing. -/
def cantorHash (k a b : ℕ) : ℕ :=
  Nat.pair k (Nat.pair a b) + 1

/-- `cantorHash` is injective on all triples `(k, a, b)`. -/
theorem cantorHash_hashInjective : HashInjective cantorHash := by
  rw [hashInjective_iff]
  intro k₁ l₁ r₁ k₂ l₂ r₂ h
  unfold cantorHash at h
  have h1 : Nat.pair k₁ (Nat.pair l₁ r₁) = Nat.pair k₂ (Nat.pair l₂ r₂) := Nat.succ.inj h
  obtain ⟨hk, hlr⟩ := Nat.pair_eq_pair.mp h1
  obtain ⟨hl, hr⟩ := Nat.pair_eq_pair.mp hlr
  exact ⟨hk, hl, hr⟩

/-- `cantorHash` never produces the absent-child sentinel `0`. -/
theorem cantorHash_orderedZeroPreimageFree : OrderedZeroPreimageFree cantorHash := by
  rw [orderedZeroPreimageFree_iff]
  intro k l r
  unfold cantorHash
  exact Nat.succ_ne_zero _

/-- `cantorHash` is collision-free on sorted triples. -/
theorem cantorHash_sortedHashCollisionFree : SortedHashCollisionFree cantorHash := by
  rw [sortedHashCollisionFree_iff]
  intro a b _ _ heq
  obtain ⟨h1, h2, h3⟩ :=
    (hashInjective_iff cantorHash).mp cantorHash_hashInjective a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 heq
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2; subst h3
  rfl

/-- `cantorHash` has no sorted zero-preimage. -/
theorem cantorHash_zeroPreimageFree : ZeroPreimageFree cantorHash := by
  rw [zeroPreimageFree_iff]
  intro k a b _
  exact (orderedZeroPreimageFree_iff cantorHash).mp cantorHash_orderedZeroPreimageFree k a b

end CantorWitness

section PaperExamples

/-- Priority map matching Figures 1–4 (`main.tex:115-125, 257, 522-536`). -/
def examplePrio : ℕ → ℕ
  | 5 => 50
  | 10 => 100
  | 13 => 250
  | 15 => 200
  | 18 => 70
  | 20 => 90
  | _ => 0

/-- Concrete hash function matching the numerical hashes of Figure 4 (`fig:proof-cmt`,
`main.tex:522-536`) and Examples 1–2 (`main.tex:583-622`), falling back to `cantorHash + 1000`. -/
def exampleHash (k a b : ℕ) : ℕ :=
  match k, a, b with
  | 18, 0, 0 => 100
  | 20, 0, 100 => 130
  | 15, 0, 130 => 160
  | 5, 0, 0 => 145
  | 10, 0, 145 => 180
  | 13, 160, 180 => 333
  | _, _, _ => cantorHash k a b + 1000

/-- Figure 1 CMT (`fig:example-cmt`, `main.tex:109-160`). -/
def fig1Tree : CMTree ℕ ℕ ℕ :=
  let n5 := mkNode exampleHash 5 50 .nil .nil
  let n10 := mkNode exampleHash 10 100 n5 .nil
  let n18 := mkNode exampleHash 18 70 .nil .nil
  let n20 := mkNode exampleHash 20 90 n18 .nil
  mkNode exampleHash 15 200 n10 n20

/-- Figure 2 / Figure 4 CMT (`fig:insert-cmt`, `main.tex:259-308`; `fig:proof-cmt`,
`main.tex:516-565`). -/
def fig2Tree : CMTree ℕ ℕ ℕ :=
  let n5 := mkNode exampleHash 5 50 .nil .nil
  let n10 := mkNode exampleHash 10 100 n5 .nil
  let n18 := mkNode exampleHash 18 70 .nil .nil
  let n20 := mkNode exampleHash 20 90 n18 .nil
  let n15 := mkNode exampleHash 15 200 .nil n20
  mkNode exampleHash 13 250 n10 n15

/-- Figure 3 CMT (`fig:remove-cmt`, `main.tex:370-413`). -/
def fig3Tree : CMTree ℕ ℕ ℕ :=
  let n5 := mkNode exampleHash 5 50 .nil .nil
  let n10 := mkNode exampleHash 10 100 n5 .nil
  let n18 := mkNode exampleHash 18 70 .nil .nil
  let n20 := mkNode exampleHash 20 90 n18 .nil
  mkNode exampleHash 13 250 n10 n20

private theorem calcMH_18 : calculateMH exampleHash 18 0 0 = 100 := by
  rw [calculateMH_of_le _ _ le_rfl]; rfl

private theorem calcMH_20 : calculateMH exampleHash 20 100 0 = 130 := by
  rw [calculateMH_comm, calculateMH_of_le _ _ (Nat.zero_le 100)]; rfl

private theorem calcMH_15 : calculateMH exampleHash 15 0 130 = 160 := by
  rw [calculateMH_of_le _ _ (Nat.zero_le 130)]; rfl

private theorem calcMH_5 : calculateMH exampleHash 5 0 0 = 145 := by
  rw [calculateMH_of_le _ _ le_rfl]; rfl

private theorem calcMH_10 : calculateMH exampleHash 10 145 0 = 180 := by
  rw [calculateMH_comm, calculateMH_of_le _ _ (Nat.zero_le 145)]; rfl

private theorem calcMH_13 : calculateMH exampleHash 13 180 160 = 333 := by
  rw [calculateMH_comm, calculateMH_of_le _ _ (by omega : (160 : ℕ) ≤ 180)]; rfl

private theorem calcMH_20' : calculateMH exampleHash 20 0 100 = 130 := by
  rw [calculateMH_comm, calcMH_20]

private theorem calcMH_15' : calculateMH exampleHash 15 130 0 = 160 := by
  rw [calculateMH_comm, calcMH_15]

private theorem calcMH_13' : calculateMH exampleHash 13 160 180 = 333 := by
  rw [calculateMH_comm, calcMH_13]

private theorem rootPrioLE_mkNode {q k p : ℕ} {l r : CMTree ℕ ℕ ℕ} (h : p ≤ q) :
    RootPrioLE q (mkNode exampleHash k p l r) := by
  rw [mkNode_eq, rootPrioLE_node]
  exact h

private theorem valid_mkNode {k p : ℕ} {l r : CMTree ℕ ℕ ℕ}
    (hl : Valid examplePrio exampleHash l) (hr : Valid examplePrio exampleHash r)
    (hp : p = examplePrio k)
    (hkl : ∀ x ∈ elements l, x < k) (hkr : ∀ x ∈ elements r, k < x)
    (hpl : RootPrioLE p l) (hpr : RootPrioLE p r) :
    Valid examplePrio exampleHash (mkNode exampleHash k p l r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mkNode_eq, ordered_node_iff]
    exact ⟨hl.ordered, hr.ordered, hkl, hkr⟩
  · rw [mkNode_eq, isMaxHeap_node_iff]
    exact ⟨hl.isMaxHeap, hr.isMaxHeap, hpl, hpr⟩
  · subst hp
    exact priorityConsistent_mkNode hl.priorityConsistent hr.priorityConsistent
  · exact merkleConsistent_mkNode hl.merkleConsistent hr.merkleConsistent

private theorem valid_mkNode_leaf {k p : ℕ} (hp : p = examplePrio k) :
    Valid examplePrio exampleHash (mkNode exampleHash k p .nil .nil) :=
  valid_mkNode (valid_nil _ _) (valid_nil _ _) hp (by simp) (by simp)
    (rootPrioLE_nil _) (rootPrioLE_nil _)

private theorem valid_n10 :
    Valid examplePrio exampleHash
      (mkNode exampleHash 10 100 (mkNode exampleHash 5 50 .nil .nil) .nil) :=
  valid_mkNode (valid_mkNode_leaf rfl) (valid_nil _ _) rfl
    (by intro x hx; simp at hx; omega) (by simp)
    (rootPrioLE_mkNode (by omega)) (rootPrioLE_nil _)

private theorem valid_n20 :
    Valid examplePrio exampleHash
      (mkNode exampleHash 20 90 (mkNode exampleHash 18 70 .nil .nil) .nil) :=
  valid_mkNode (valid_mkNode_leaf rfl) (valid_nil _ _) rfl
    (by intro x hx; simp at hx; omega) (by simp)
    (rootPrioLE_mkNode (by omega)) (rootPrioLE_nil _)

/-- Figure 1 (`fig:example-cmt`) is a valid CMT. -/
theorem fig1Tree_valid : Valid examplePrio exampleHash fig1Tree :=
  valid_mkNode valid_n10 valid_n20 rfl
    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega)
    (rootPrioLE_mkNode (by omega)) (rootPrioLE_mkNode (by omega))

/-- Figure 1 satisfies the max-heap invariant (`main.tex:104`). -/
theorem fig1Tree_isMaxHeap : IsMaxHeap fig1Tree :=
  fig1Tree_valid.isMaxHeap

/-- Discrepancy witness for `main.tex:107, 211, 232, 335`: Figure 1 violates `IsMinHeap` (root
priority `200 > 100`), confirming that the CMT is a max-heap, not a min-heap. -/
theorem fig1Tree_not_isMinHeap : ¬ IsMinHeap fig1Tree := by
  intro h
  unfold fig1Tree at h
  rw [mkNode_eq, isMinHeap_node_iff] at h
  have hge := h.2.2.1
  simp only [mkNode_eq, rootPrioGE_node] at hge
  omega

/-- Figure 2 (`fig:insert-cmt`, `main.tex:259-308`) is a valid CMT. -/
theorem fig2Tree_valid : Valid examplePrio exampleHash fig2Tree := by
  have hn15 :
      Valid examplePrio exampleHash
        (mkNode exampleHash 15 200 .nil
          (mkNode exampleHash 20 90 (mkNode exampleHash 18 70 .nil .nil) .nil)) :=
    valid_mkNode (valid_nil _ _) valid_n20 rfl
      (by simp) (by intro x hx; simp at hx; omega)
      (rootPrioLE_nil _) (rootPrioLE_mkNode (by omega))
  exact valid_mkNode valid_n10 hn15 rfl
    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega)
    (rootPrioLE_mkNode (by omega)) (rootPrioLE_mkNode (by omega))

/-- Figure 3 (`fig:remove-cmt`, `main.tex:370-413`) is a valid CMT. -/
theorem fig3Tree_valid : Valid examplePrio exampleHash fig3Tree :=
  valid_mkNode valid_n10 valid_n20 rfl
    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega)
    (rootPrioLE_mkNode (by omega)) (rootPrioLE_mkNode (by omega))

/-- Insertion example (`main.tex:257`, `fig:example-cmt` → `fig:insert-cmt`): inserting key `13`
with priority `250` into Figure 1 yields Figure 2 identically. -/
theorem insert_13_fig1Tree_eq_fig2Tree :
    insert examplePrio exampleHash 13 fig1Tree = fig2Tree := by
  have hv1 := valid_insert fig1Tree_valid 13
  have hel : elements (insert examplePrio exampleHash 13 fig1Tree) = elements fig2Tree := by
    rw [elements_insert]
    ext x
    simp only [fig1Tree, fig2Tree, elements_mkNode, elements_nil, Finset.union_empty,
      Finset.empty_union, Finset.mem_insert, Finset.mem_union]
    tauto
  exact hv1.eq_of_elements_eq fig2Tree_valid hel (by
    rw [hel]
    intro a ha b hb hab
    simp only [fig2Tree, Finset.mem_coe, elements_mkNode, elements_nil, Finset.union_empty,
      Finset.empty_union, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
      or_false] at ha hb
    rcases ha with rfl | (rfl | rfl) | (rfl | rfl | rfl) <;>
      rcases hb with rfl | (rfl | rfl) | (rfl | rfl | rfl) <;>
      simp_all [examplePrio])

/-- Removal example (`main.tex:368`, `fig:insert-cmt` → `fig:remove-cmt`): removing key `15` from
Figure 2 yields Figure 3 identically. -/
theorem remove_15_fig2Tree_eq_fig3Tree :
    remove exampleHash 15 fig2Tree = fig3Tree := by
  have hv1 := valid_remove fig2Tree_valid 15
  have hel : elements (remove exampleHash 15 fig2Tree) = elements fig3Tree := by
    rw [elements_remove exampleHash fig2Tree_valid.ordered 15]
    ext x
    simp only [fig2Tree, fig3Tree, elements_mkNode, elements_nil, Finset.union_empty,
      Finset.empty_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
      Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨hne, rfl | (rfl | rfl) | (rfl | rfl | rfl)⟩ <;> simp_all
    · rintro (rfl | (rfl | rfl) | (rfl | rfl)) <;> simp
  exact hv1.eq_of_elements_eq fig3Tree_valid hel (by
    rw [hel]
    intro a ha b hb hab
    simp only [fig3Tree, Finset.mem_coe, elements_mkNode, elements_nil, Finset.union_empty,
      Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at ha hb
    rcases ha with rfl | (rfl | rfl) | (rfl | rfl) <;>
      rcases hb with rfl | (rfl | rfl) | (rfl | rfl) <;>
      simp_all [examplePrio])

/-- Root hash of Figure 4 (`fig:proof-cmt`, `main.tex:522`): `rootMH fig2Tree = 333`. -/
theorem fig2Tree_rootMH : rootMH fig2Tree = 333 := by
  simp only [fig2Tree, rootMH_mkNode, rootMH_nil, calcMH_5, calcMH_10, calcMH_18, calcMH_20,
    calcMH_15, calcMH_13]

/-- Example 1 inclusion proof (`alg:cmt_proof_example1`, `main.tex:567-595`) in bottom-up order. -/
def example1Proof : CMTProof ℕ ℕ :=
  ⟨[(20, 0), (15, 0), (13, 180)], (0, 0), true, 18⟩

/-- Example 1 (`alg:cmt_proof_example1`, `main.tex:567-595`): `generateInclusionProof 18 fig2Tree`
produces `example1Proof` and `verifyProof` returns `true` against `rootMH = 333`. -/
theorem example1_inclusion_verified :
    generateInclusionProof 18 fig2Tree = some example1Proof ∧
    verifyProof exampleHash example1Proof 18 333 = true := by
  constructor
  · simp only [fig2Tree, example1Proof, mkNode_eq]
    rw [generateInclusionProof_node_of_gt (by decide : (13 : ℕ) < 18)]
    rw [generateInclusionProof_node_of_gt (by decide : (15 : ℕ) < 18)]
    rw [generateInclusionProof_node_of_lt (by decide : (18 : ℕ) < 20)]
    have h18 : generateInclusionProof 18
        (.node ⟨18, 70, calculateMH exampleHash 18 (rootMH (.nil : CMTree ℕ ℕ ℕ))
          (rootMH (.nil : CMTree ℕ ℕ ℕ))⟩ .nil .nil) =
        some ⟨[], (0, 0), true, 18⟩ := by
      simpa using generateInclusionProof_node_eq
        ⟨18, 70, calculateMH exampleHash 18 (rootMH (.nil : CMTree ℕ ℕ ℕ))
          (rootMH (.nil : CMTree ℕ ℕ ℕ))⟩ .nil .nil
    rw [h18]
    simp only [Option.map_some, List.nil_append, List.cons_append, rootMH_nil, rootMH_node,
      calcMH_5, calcMH_10]
  · rw [verifyProof_eq_true_iff]
    simp only [example1Proof, ↓reduceIte, evalPrefix_cons, evalPrefix_nil,
      calcMH_18, calcMH_20, calcMH_15', calcMH_13']

/-- Example 2 exclusion proof (`alg:cmt_proof_example2`, `main.tex:599-626`) in bottom-up order. -/
def example2Proof : CMTProof ℕ ℕ :=
  ⟨[(15, 0), (13, 180)], (100, 0), false, 20⟩

/-- Example 2 (`alg:cmt_proof_example2`, `main.tex:599-626`): literal `verifyProof` returns `true`
for `k = 25 ∉ fig2Tree`, but ALSO falsely returns `true` for the existing member
`k = 18 ∈ fig2Tree`; moreover, swapping `suffix` to `(0, 100)` even fools the BST-bounded
symmetric verifier `verifyExclusionSymmetric` on `k = 18 ∈ fig2Tree`. -/
theorem example2_exclusion_and_forgeries :
    25 ∉ elements fig2Tree ∧
    verifyProof exampleHash example2Proof 25 333 = true ∧
    18 ∈ elements fig2Tree ∧
    verifyProof exampleHash example2Proof 18 333 = true ∧
    verifyExclusionSymmetric exampleHash ⟨[(15, 0), (13, 180)], (0, 100), false, 20⟩ 18 333 =
      true := by
  have h25 : (25 : ℕ) ∉ elements fig2Tree := by
    simp [fig2Tree]
  have h18 : (18 : ℕ) ∈ elements fig2Tree := by
    simp [fig2Tree]
  have hv25 : verifyProof exampleHash example2Proof 25 333 = true := by
    rw [verifyProof_eq_true_iff]
    simp only [example2Proof, Bool.false_eq_true, ↓reduceIte, evalPrefix_cons, evalPrefix_nil,
      calcMH_20, calcMH_15', calcMH_13']
  have hv18 : verifyProof exampleHash example2Proof 18 333 = true := by
    rw [verifyProof_eq_true_iff]
    simp only [example2Proof, Bool.false_eq_true, ↓reduceIte, evalPrefix_cons, evalPrefix_nil,
      calcMH_20, calcMH_15', calcMH_13']
  have hsym18 :
      verifyExclusionSymmetric exampleHash ⟨[(15, 0), (13, 180)], (0, 100), false, 20⟩ 18 333 =
        true := by
    rw [verifyExclusionSymmetric_eq_true_iff]
    refine ⟨rfl, by dsimp only; omega, ?_, ?_, ?_⟩
    · rw [bstPathConsistent_eq_true_iff]
      intro step hstep
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hstep
      rcases hstep with rfl | rfl <;> (right; dsimp only; omega)
    · simp
    · rw [verifyProof_eq_true_iff]
      simp only [Bool.false_eq_true, ↓reduceIte, evalPrefix_cons, evalPrefix_nil]
      rw [calcMH_20', calcMH_15', calcMH_13']
  exact ⟨h25, hv25, h18, hv18, hsym18⟩

/-- Repair 1 verified on Figure 4 / Example 2: `generateSortedExclusionProof 25 fig2Tree` yields
a `SortedExclusionProof` (with opposite-child witness `(18, 0, 0)`) accepted by
`verifySortedExclusionProof` against `rootMH = 333`. -/
theorem example2_repair1_verified :
    ∃ ep : SortedExclusionProof ℕ ℕ,
      generateSortedExclusionProof 25 fig2Tree = some ep ∧
      ep.childWitness = some (18, 0, 0) ∧
      verifySortedExclusionProof exampleHash ep 25 333 = true := by
  have h25 : (25 : ℕ) ∉ elements fig2Tree := by simp [fig2Tree]
  obtain ⟨ep, hgen, hver⟩ :=
    verifySortedExclusionProof_complete fig2Tree_valid.ordered fig2Tree_valid.merkleConsistent h25
  rw [fig2Tree_rootMH] at hver
  have hgen_exact : generateSortedExclusionProof 25 fig2Tree =
      some ⟨false, ⟨[(15, 0), (13, 180)], (100, 0), false, 20⟩, some (18, 0, 0)⟩ := by
    simp only [fig2Tree, mkNode_eq]
    rw [generateSortedExclusionProof_node_gt_node (by decide : (13 : ℕ) < 25)]
    rw [generateSortedExclusionProof_node_gt_node (by decide : (15 : ℕ) < 25)]
    rw [generateSortedExclusionProof_node_gt_nil_node (by decide : (20 : ℕ) < 25)]
    simp only [Option.map_some, List.nil_append, List.cons_append, rootMH_nil, rootMH_node,
      calcMH_18, calcMH_5, calcMH_10]
  rw [hgen_exact] at hgen
  have hep : ep = ⟨false, ⟨[(15, 0), (13, 180)], (100, 0), false, 20⟩, some (18, 0, 0)⟩ :=
    Option.some.inj hgen.symm
  exact ⟨ep, hgen_exact.symm ▸ (hep ▸ rfl), hep ▸ rfl, hver⟩

end PaperExamples

section NonVacuity

/-- Unconditional non-degenerate joint-hypothesis witness for sorted-hash CMT theorems
(determinism, space, inclusion completeness & soundness, Repair 1 exclusion completeness &
soundness, and half-leaf symmetry impossibility) on a 6-node CMT with `cantorHash`. -/
theorem nonvacuity_sorted_cmt :
    ∃ (prioFn : ℕ → ℕ) (hashFn : ℕ → ℕ → ℕ → ℕ) (t : CMTree ℕ ℕ ℕ)
      (pfIncl : CMTProof ℕ ℕ) (pfExcl : SortedExclusionProof ℕ ℕ),
      Valid prioFn hashFn t ∧
      SortedHashCollisionFree hashFn ∧
      ZeroPreimageFree hashFn ∧
      Set.InjOn prioFn (elements t : Set ℕ) ∧
      t.numNodes = 6 ∧
      (18 : ℕ) ∈ elements t ∧
      verifyProof hashFn pfIncl 18 (rootMH t) = true ∧
      (25 : ℕ) ∉ elements t ∧
      verifySortedExclusionProof hashFn pfExcl 25 (rootMH t) = true := by
  let t := insertList examplePrio cantorHash [15, 10, 20, 5, 18, 13]
  have hv : Valid examplePrio cantorHash t := valid_insertList _ _ _
  have hel : elements t = ({15, 10, 20, 5, 18, 13} : Finset ℕ) := by
    rw [elements_insertList]
    ext x
    simp
  have h18 : (18 : ℕ) ∈ elements t := by rw [hel]; decide
  have h25 : (25 : ℕ) ∉ elements t := by rw [hel]; decide
  obtain ⟨pfIncl, _, _, _, _, hvi⟩ :=
    verifyProof_generateInclusionProof hv.ordered hv.merkleConsistent h18
  obtain ⟨pfExcl, _, hve⟩ :=
    verifySortedExclusionProof_complete hv.ordered hv.merkleConsistent h25
  refine ⟨examplePrio, cantorHash, t, pfIncl, pfExcl, hv, cantorHash_sortedHashCollisionFree,
    cantorHash_zeroPreimageFree, ?_, ?_, h18, hvi, h25, hve⟩
  · rw [hel]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [examplePrio]
  · rw [cmt_space_exact hv, hel]
    decide

/-- Construct an ordered-hash node `H(k || leftMH || rightMH)` for Repair 2 non-vacuity. -/
private def mkOrderedNode (hashFn : ℕ → ℕ → ℕ → ℕ) (k p : ℕ)
    (l r : CMTree ℕ ℕ ℕ) : CMTree ℕ ℕ ℕ :=
  .node ⟨k, p, hashFn k (rootMH l) (rootMH r)⟩ l r

/-- Unconditional non-degenerate joint-hypothesis witness for **Repair 2** (`OrderedCMTProof`)
inclusion and exclusion completeness and soundness on a 3-node CMT with `cantorHash`. -/
theorem nonvacuity_ordered_cmt :
    ∃ (hashFn : ℕ → ℕ → ℕ → ℕ) (t : CMTree ℕ ℕ ℕ)
      (pfIncl pfExcl : OrderedCMTProof ℕ ℕ),
      Ordered t ∧
      OrderedMerkleConsistent hashFn t ∧
      HashInjective hashFn ∧
      OrderedZeroPreimageFree hashFn ∧
      t.numNodes = 3 ∧
      (10 : ℕ) ∈ elements t ∧
      pfIncl.existence = true ∧
      verifyOrderedProof hashFn pfIncl 10 (rootMH t) = true ∧
      (12 : ℕ) ∉ elements t ∧
      pfExcl.existence = false ∧
      verifyOrderedProof hashFn pfExcl 12 (rootMH t) = true := by
  let n10 := mkOrderedNode cantorHash 10 100 .nil .nil
  let n20 := mkOrderedNode cantorHash 20 90 .nil .nil
  let t := mkOrderedNode cantorHash 15 200 n10 n20
  have ho : Ordered t := by
    rw [show t = mkOrderedNode cantorHash 15 200 n10 n20 from rfl, mkOrderedNode, ordered_node_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show n10 = mkOrderedNode cantorHash 10 100 .nil .nil from rfl, mkOrderedNode,
        ordered_node_iff]
      exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
    · rw [show n20 = mkOrderedNode cantorHash 20 90 .nil .nil from rfl, mkOrderedNode,
        ordered_node_iff]
      exact ⟨ordered_nil, ordered_nil, by simp, by simp⟩
    · intro x hx
      simp only [n10, mkOrderedNode, elements_node, elements_nil, Finset.union_empty,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      subst hx; dsimp only; omega
    · intro x hx
      simp only [n20, mkOrderedNode, elements_node, elements_nil, Finset.union_empty,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      subst hx; dsimp only; omega
  have hm : OrderedMerkleConsistent cantorHash t := by
    rw [show t = mkOrderedNode cantorHash 15 200 n10 n20 from rfl, mkOrderedNode,
      orderedMerkleConsistent_node_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rw [show n10 = mkOrderedNode cantorHash 10 100 .nil .nil from rfl, mkOrderedNode,
        orderedMerkleConsistent_node_iff]
      exact ⟨rfl, orderedMerkleConsistent_nil _, orderedMerkleConsistent_nil _⟩
    · rw [show n20 = mkOrderedNode cantorHash 20 90 .nil .nil from rfl, mkOrderedNode,
        orderedMerkleConsistent_node_iff]
      exact ⟨rfl, orderedMerkleConsistent_nil _, orderedMerkleConsistent_nil _⟩
  have h10 : (10 : ℕ) ∈ elements t := by simp [t, n10, mkOrderedNode]
  have h12 : (12 : ℕ) ∉ elements t := by simp [t, n10, n20, mkOrderedNode]
  obtain ⟨pfIncl, _, hexI, hvi⟩ := verifyOrderedProof_inclusion_complete ho hm h10
  obtain ⟨pfExcl, _, hexE, hve⟩ := verifyOrderedProof_exclusion_complete ho hm h12
  refine ⟨cantorHash, t, pfIncl, pfExcl, ho, hm, cantorHash_hashInjective,
    cantorHash_orderedZeroPreimageFree, rfl, h10, hexI, hvi, h12, hexE, hve⟩

/-- Concrete evaluation of the Seidel–Aragon harmonic expected-depth theorem on `n = 3` keys:
the middle key `1 : Fin 3` has exact expected depth `1`, and the endpoint `0 : Fin 3` has exact
expected depth `5 / 6`. -/
theorem expectedDepth_fin3_witness :
    let h : Fin 3 → ℕ → ℕ → ℕ := fun k a b ↦ cantorHash k.val a b
    expectedDepth h (0 : Fin 3) = 5 / 6 ∧ expectedDepth h (1 : Fin 3) = 1 := by
  intro h
  constructor
  · rw [expectedDepth_eq_harmonic]
    simp only [Fin.val_zero, zero_add, Nat.sub_zero, harmonic_succ, harmonic_zero]
    norm_num
  · rw [expectedDepth_eq_harmonic]
    simp only [Fin.val_one, harmonic_succ, harmonic_zero]
    norm_num

end NonVacuity

end Papers.arxiv_2504_10944

end
