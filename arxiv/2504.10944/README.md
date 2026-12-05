# Cartesian Merkle Tree (`arXiv:2504.10944`)

## Source & Attribution

- **Title**: *Cartesian Merkle Tree*
- **Author(s)**: Artem Chystiakov, Oleh Komendant, Kyrylo Riabov
- **Copyright**: Copyright © 2025 Artem Chystiakov, Oleh Komendant, Kyrylo Riabov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10944 (`arXiv:2504.10944`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the **Cartesian Merkle Tree (CMT)** data structure, its algorithms, its
worked examples, and its structural, cryptographic, and complexity properties from
*Cartesian Merkle Tree* (`arXiv:2504.10944`) in Lean 4 under standard Lean axioms. All
declarations live inside `namespace Papers.arxiv_2504_10944` and build directly on upstream
`Mathlib` (`BinaryTree`, `harmonic`, `Nat.pair`) and `CslibFrontier`
(`Cslib.DataStructure.SearchTree.Ordered`, `elements`, `contains`, `searchVisits`,
`card_elements`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2504_10944/Defs.lean) | `CMTNode`, `CMTree`, `calculateMH`, `rootMH`, `mkNode`, `Ordered`, `IsMaxHeap`, `IsMinHeap`, `PriorityConsistent`, `MerkleConsistent`, `Valid`, `rotateRight`, `rotateLeft`, `depth`, exact space (`card_elements_eq_numNodes`), and determinism (`Valid.eq_of_elements_eq`). |
| [Operations.lean](Papers/arxiv_2504_10944/Operations.lean) | `insert`, `insertList`, `remove`, `remove?`, `sinkAndRemove`, `updateKey`, operation step bounds (`insertSteps_le_height_add_one`, `removeSteps_le_two_mul_height`), permutation independence (`insertList_perm_eq`), round-trip cancellations (`remove_insert_cancel`, `insert_remove_cancel`), and the Algorithm 2 ancestor-update witness (`insertWithoutAncestorUpdate_not_merkleConsistent`). |
| [Proofs.lean](Papers/arxiv_2504_10944/Proofs.lean) | `CMTProof`, `verifyProof`, `proofSize`, inclusion completeness (`verifyProof_generateInclusionProof`) & cryptographic soundness via collision/zero-preimage extraction (`inclusion_forged_yields_collision_or_zeroPreimage`, `inclusion_soundness`), Algorithm 4 parent-hash witness (`generateInclusionProofPaperLiteral_fails_verify`), Algorithm 5 exclusion disproof (`verifyProof_exclusion_unsound`), sorted-hash half-leaf impossibility (`symmetric_hash_half_leaf_exclusion_unsound`), and Repair 1 (`SortedExclusionProof`). |
| [OrderedRepair.lean](Papers/arxiv_2504_10944/OrderedRepair.lean) | Repair 2 (`OrderedMerkleConsistent`, `OrderedCMTProof`, `verifyOrderedProof`): ordered left-right hashing `H(k \|\| leftChildMH \|\| rightChildMH)` with directional path tags, plus inclusion and exclusion completeness and soundness (`verifyOrderedProof_inclusion_complete`, `verifyOrderedProof_inclusion_sound`, `verifyOrderedProof_exclusion_complete`, `verifyOrderedProof_exclusion_sound`). |
| [Complexity.lean](Papers/arxiv_2504_10944/Complexity.lean) | Exact `n`-node space (`cmt_space_exact`), worst-case linear-height counterexample (`exists_linear_height_cmt`), and the exact Seidel–Aragon harmonic expected-depth identity (`expectedDepth_eq_harmonic`) with `O(log n)` bounds (`expectedDepth_le_two_mul_log`, `expectedSearchVisits_le_two_mul_log_add_one`, `expectedInclusionProofSize_le_four_mul_log_add_two`). |
| [Examples.lean](Papers/arxiv_2504_10944/Examples.lean) | Machine-checked verification of Figures 1–4 and Examples 1–2 (`fig1Tree_valid`, `insert_13_fig1Tree_eq_fig2Tree`, `remove_15_fig2Tree_eq_fig3Tree`, `example1_inclusion_verified`, `example2_exclusion_and_forgeries`, `example2_repair1_verified`) and unconditional joint non-vacuity witnesses (`nonvacuity_sorted_cmt`, `nonvacuity_ordered_cmt`, `expectedDepth_fin3_witness`). |

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) |
| :--- | :--- |
| §3 Node, BST, Heap, Merkle Hash (`main.tex:87-107`) | `CMTNode`, `CMTree`, `Ordered`, `IsMaxHeap`, `PriorityConsistent`, `MerkleConsistent`, `Valid` |
| §1 & §3 Determinism (`main.tex:63, 89`) | `Valid.eq_of_elements_eq`, `Valid.rootMH_eq_of_elements_eq`, `insertList_perm_eq`, `rootMH_insertList_perm_eq` |
| Algorithm 1 `alg:utils` (`main.tex:162-207`) | `calculateMH`, `calculateMH_comm`, `rotateRight`, `rotateLeft` |
| Algorithm 2 `alg:insert` (`main.tex:215-248`) | `insert`, `elements_insert`, `valid_insert`, `insert_comm`, `insertWithoutAncestorUpdate_not_merkleConsistent` |
| Algorithm 3 `alg:remove` (`main.tex:316-359`) | `sinkAndRemove`, `remove`, `remove?`, `elements_remove`, `valid_remove`, `remove_insert_cancel`, `insert_remove_cancel` |
| Abstract Update (`main.tex:55`) | `updateKey`, `valid_updateKey`, `elements_updateKey` |
| Algorithm 4 `alg:cmt_proof_generation` (`main.tex:441-476`) | `CMTProof`, `generateInclusionProof`, `generateInclusionProof_isSome_iff`, `generateInclusionProofPaperLiteral_fails_verify` |
| Algorithm 5 `alg:verify_cmt_proof` (`main.tex:480-505`) | `verifyProof`, `verifyProof_generateInclusionProof`, `inclusion_soundness`, `verifyProof_exclusion_unsound`, `symmetric_hash_half_leaf_exclusion_unsound`, `SortedExclusionProof`, `OrderedCMTProof` |
| Abstract & §1 Complexity (`main.tex:55, 65`) | `cmt_space_exact`, `exists_linear_height_cmt`, `expectedDepth_eq_harmonic`, `expectedDepth_le_two_mul_log`, `expectedSearchVisits_le_two_mul_log_add_one`, `expectedInclusionProofSize_le_four_mul_log_add_two` |
| Figures 1–4 & Examples 1–2 (`main.tex:109-160, 257-308, 368-413, 514-626`) | `fig1Tree_valid`, `fig1Tree_not_isMinHeap`, `insert_13_fig1Tree_eq_fig2Tree`, `remove_15_fig2Tree_eq_fig3Tree`, `fig2Tree_rootMH`, `example1_inclusion_verified`, `example2_exclusion_and_forgeries`, `example2_repair1_verified` |

## Formalization Notes

The following formalization notes record clarifications and verified discrepancies found while
translating the compiled source (`main.tex`, `arXiv:2504.10944`)
into Lean 4. Every discrepancy is paired with a compiling witness theorem and a verified repair
proved strictly under standard Lean axioms.

1. **Heap-orientation terminology (`main.tex:104, 107, 211, 232, 335`)**: The defining inequalities
   `leftChild.p ≤ e.p` and `rightChild.p ≤ e.p` (`main.tex:104`), the upward-rotation condition
   `Parent.Priority < Node.Priority` in Algorithm 2 (`main.tex:234`), the priority demotion to
   `−∞` in Algorithm 3 (`main.tex:333-339`), and Figures 1–4 all specify a **max-heap**, whereas
   the surrounding prose at `main.tex:107, 211, 232, 335` refers to it as a "min-heap". The
   formalization uses `IsMaxHeap`, matching `main.tex:104` and the algorithms/figures;
   `Papers.arxiv_2504_10944.fig1Tree_isMaxHeap` and
   `Papers.arxiv_2504_10944.fig1Tree_not_isMinHeap` witness this on Figure 1.
2. **Ancestor Merkle-hash recomputation in `alg:insert` (`main.tex:215-248`)**: In the literal
   pseudocode of Algorithm 2, Merkle hashes are updated only inside the rotation `while` loop
   (`Parent.Priority < Node.Priority`), so ancestors above the final rotated position (or the
   immediate parent when no rotation occurs) retain stale `mh` values.
   `Papers.arxiv_2504_10944.insertWithoutAncestorUpdate_not_merkleConsistent` provides a concrete
   witness on a valid single-node CMT, while `Papers.arxiv_2504_10944.insert` recomputes `mh`
   along the full root path and is proved to preserve `Valid` (`valid_insert`).
3. **Sibling hash vs. parent hash in `alg:cmt_proof_generation` (`main.tex:419, 468-472`) and
   example presentation (`main.tex:115-116, 573, 607, 620`)**: Line 470 of Algorithm 4 appends
   `(parent.e.k, parent.mh)` rather than `(parent.e.k, sibling.mh)`, which fails verification
   (`Papers.arxiv_2504_10944.generateInclusionProofPaperLiteral_fails_verify`). Examples 1 and 2
   (`main.tex:573, 607`) instead store sibling hashes `(parent.k, sibling.mh)`, which is what
   `Papers.arxiv_2504_10944.generateInclusionProof` implements and proves complete and
   cryptographically sound (`verifyProof_generateInclusionProof`, `inclusion_soundness`). In
   addition, Algorithm 4 appends bottom-up and Algorithm 5 folds bottom-up, whereas Examples 1–2
   write `prefix` top-down and index it in reverse order; Figure 1 (`main.tex:115-116`) and
   Example 2 (`main.tex:620`) also contain minor typographic indices in node labels/comments.
4. **Non-membership verification in `alg:verify_cmt_proof` (`main.tex:480-505`) and half-leaf
   child-order symmetry under sorted `CalculateMH` (`main.tex:171-179, 599-626`)**:
   - When `proof.existence = false`, literal Algorithm 5 never inspects the queried key `e` and
     accepts an exclusion proof for *every* key (including members of the tree) on any nonempty
     Merkle-consistent CMT (`Papers.arxiv_2504_10944.verifyProof_exclusion_unsound`, and
     concretely on Figure 4 in `Papers.arxiv_2504_10944.example2_exclusion_and_forgeries`).
   - Even after adding `k ≠ nonExistenceKey`, full BST routing checks along `prefixPath`, and
     directional zero checks on `suffix` (`verifyExclusionSymmetric`), sorting `(leftChildMH,
     rightChildMH)` inside `CalculateMH` prevents the hash from distinguishing `(0, h)` from
     `(h, 0)`. Consequently, every ordered, Merkle-consistent CMT containing a half-leaf admits a
     forged exclusion proof for its existing child under *any* hash function
     (`Papers.arxiv_2504_10944.symmetric_hash_half_leaf_exclusion_unsound`).
   - Two complete and cryptographically sound repairs are formalized and proved:
     - **Repair 1 (`SortedExclusionProof`)** retains sorted `calculateMH` and adds an empty-tree
       flag plus an opposite-child preimage witness `(cKey, cLeftMH, cRightMH)` for half-leaves
       (`verifySortedExclusionProof_complete`, `verifySortedExclusionProof_sound`, and
       `example2_repair1_verified` on Figure 4).
     - **Repair 2 (`OrderedCMTProof`)** hashes children in fixed left-right order
       `H(k || leftChildMH || rightChildMH)` with directional path tags, achieving both inclusion
       and exclusion completeness and soundness without half-leaf child witnesses
       (`verifyOrderedProof_inclusion_complete`, `verifyOrderedProof_inclusion_sound`,
       `verifyOrderedProof_exclusion_complete`, `verifyOrderedProof_exclusion_sound`).
5. **Determinism and `O(log n)` complexity hypotheses (`main.tex:55, 63, 65, 89`)**:
   - Insertion-order determinism holds under strict key distinctness and injectivity of `prioFn`
     on the stored key set (`Valid.eq_of_elements_eq`, `insertList_perm_eq`); equal priorities on
     distinct keys break structural uniqueness
     (`exists_distinct_trees_same_elements_of_equal_priority`).
   - Deterministic worst-case height over arbitrary priority functions is `n`
     (`exists_linear_height_cmt`), whereas expected depth, search visits, and inclusion proof size
     under uniformly random priority rankings satisfy the exact Seidel–Aragon harmonic formula and
     logarithmic upper bounds (`expectedDepth_eq_harmonic`, `expectedDepth_le_two_mul_log`,
     `expectedSearchVisits_le_two_mul_log_add_one`,
     `expectedInclusionProofSize_le_four_mul_log_add_two`).
6. **Empirical benchmarks (`main.tex:628-792`)**: Sections 4–5 describe external Solidity/Circom
   implementations and empirical EVM gas tables rather than mathematical theorems; the structural
   complexity properties compared there (`n`-node space, `O(log n)` expected depth, and `2 * depth
   + 2` scalar proof size) are formalized in `Complexity.lean`.
