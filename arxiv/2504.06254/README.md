# Formalization of *Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation Schemes* (`arXiv:2504.06254`)

## Source & Attribution

- **Title**: *Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation Schemes*
- **Author(s)**: Md Amit Hasan Arovi, Ruslan Nikolaev
- **Copyright**: Copyright © 2025 Md Amit Hasan Arovi, Ruslan Nikolaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06254 (`arXiv:2504.06254`); DOI: https://doi.org/10.1145/3774934.3786455
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Safe Concurrent Optimistic Traversals (SCOT) from `arXiv:2504.06254` in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2504_06254`, exported via `Papers/arxiv_2504_06254.lean`. Every theorem is proved unconditionally under standard Lean axioms with zero `sorry`s, zero `admit`s, and zero custom axioms, on top of `Cslib`'s labeled transition systems (`Cslib.Foundations.Semantics.LTS`) and `CslibFrontier`'s concurrent-object frameworks (`Cslib.Distributed.ConcurrentObjects`: Herlihy–Wing linearizability, Herlihy–Wing Theorem 1 Locality, sequential consistency, lock-freedom, obstruction-freedom, and wait-freedom).

Specifically, the formalization proves:

1. **Hazard Pointer Robustness & `hp.duplicate` Scan Ordering (§1, §2.2, §4.2):** bounded unreclaimed limbo (`≤ K * |P|`), safety of strictly ascending `hp.duplicate` (`src.val < dst.val`) against concurrent reclaimer scans, and a concrete race counterexample when duplicating in descending order.
2. **SCOT for Harris' Linked List (§2.4, §4.1–4.2, Fig. 2 & Fig. 4):** fine-grained concurrent LTS with adversarial SMR reclamation and ABA address recycling, memory safety (no use-after-free), single-retire uniqueness (no double-retire), 4-HP bounded limbo (`≤ 4 * |P|`), full Herlihy–Wing linearizability and sequential consistency against the ordered-set specification `setSeqSpec`, lock-freedom, obstruction-freedom, and an explicit proof that SCOT is **not** wait-free (§5.3).
3. **Harris–Michael Baseline & Incompatibility Counterexamples (§2.4, Fig. 1, §4.2):** memory safety and 3-HP bounded limbo (`≤ 3 * |P|`) of the Harris–Michael linked list, together with concrete reachable use-after-free traces showing (a) naive HP protects the first logically deleted node in Harris' list yet suffers a use-after-free on the second consecutive logically deleted node, and (b) omitting SCOT's 4th hazard pointer (`Hp3`) admits an ABA recycling use-after-free.
4. **SCOT for the Natarajan–Mittal External BST (§3, Fig. 3, §4.3):** 5-HP SCOT tree LTS with dual `flagged`/`tagged` edge marks and atomic multi-edge tagged-chain unlinking, full memory safety, 5-HP bounded limbo (`≤ 5 * |P|`, no 6th HP required), and concrete reachable use-after-free counterexamples both for naive HP along a tagged chain and for validating only `tagged` edges while omitting validation on `flagged` leaf edges.
5. **SCOT Extensions: Lock-Free Hash Map & Multi-Level Skip List (§4.4, §5.2):** bucket-indexed SCOT hash map sharing 4 HPs per thread globally with memory safety, bucket-independent bounded limbo (`≤ 4 * |P|`), and full multi-bucket linearizability via **Herlihy–Wing Theorem 1 (Locality)**; and an `L`-level SCOT skip list with top-down level descent sharing 4 HPs per thread globally with memory safety, height-independent bounded limbo (`≤ 4 * |P|`), and per-level linearizability.

## Module Map & Paper Correspondence

| Source section / figure (`main.tex`) | Lean module(s) | Main declarations (`Papers.arxiv_2504_06254.*`) |
| :--- | :--- | :--- |
| §1, §2.2 (`main.tex:126, 135, 153-156`) — HP tables & Robustness Property (A) | `HazardPointers.lean` | `HpTable`, `IsProtected`, `protectedFinset`, `card_protectedFinset_le`, `card_pinned_retired_le` |
| §4.2 (`main.tex:334-337, 361-362, 368, 395-398`) — 4-HP layout & ascending `hp.duplicate` scan safety vs. descending race | `HazardPointers.lean` | `ScotHpIdx`, `hp0`–`hp3`, `scot_duplicate_indices_strictly_ascending`, `dupScanLTS`, `ascending_duplicate_scan_safe`, `descending_duplicate_scan_race` |
| §2.4, §4.1–4.2, Fig. 2 & Fig. 4 (`main.tex:210-299, 324-410`) — SCOT Harris' linked list operational semantics | `ScotHarrisDefs.lean` | `SetOp`, `setStep`, `setSeqSpec`, `MarkedPtr`, `ListNode`, `HeapSlot`, `ScotPhase`, `ScotState`, `scotLTS`, `DerefAddrs`, `ValidSpine`, `SortedSpine`, `MarkedPath`, `spineKeys` |
| §4.1–4.2 (`main.tex:324-410`) — SCOT Harris' list inductive invariants, memory safety, single-retire uniqueness, 4-HP limbo bound & non-vacuity | `ScotHarrisInv.lean`, `ScotHarrisStep.lean`, `ScotHarrisMutate.lean`, `ScotHarrisSafety.lean` | `ScotInv`, `scotHarris_inv_reachable`, `scotHarris_no_middle_unlink`, `scotHarris_memory_safe`, `scotHarris_no_double_retire`, `scotHarris_bounded_limbo`, `scotHarris_nonvacuity` |
| §2.4, §4.1–4.2 (`main.tex:210-299, 324-410`) — Linearizability & sequential consistency of SCOT Harris' list | `ScotHarrisLinAux.lean`, `ScotHarrisLinearizability.lean` | `ScotLinInv`, `scotHarris_isLinearizable`, `scotHarris_isSequentiallyConsistent` |
| §1, §4.2, §5.3 (`main.tex:123, 453-458`) — Lock-freedom, obstruction-freedom & non-wait-freedom of SCOT Harris' list | `ScotHarrisProgDef.lean`, `ScotHarrisProgress.lean`, `ScotHarrisNonWaitFree.lean` | `scotHarrisProgressSystem`, `scotHarrisProgressSystem_isLockFree`, `scotHarrisProgressSystem_isObstructionFree`, `scotHarrisProgressSystem_not_isWaitFree` |
| §2.4, §5.2 (`main.tex:197-201, 334, 444`) — 3-HP Harris–Michael linked list safety & bounded limbo | `HarrisMichael.lean` | `ThreeHpIdx`, `harrisMichaelLTS`, `harrisMichael_memory_safe`, `harrisMichael_bounded_limbo`, `harrisMichael_nonvacuity` |
| §2.4, Fig. 1 (`main.tex:195-207, 304`) — Unmodified Harris' list + naive HP: 1st deleted node safe, 2nd deleted node UAF | `UnsafeCounterexamples.lean` | `naiveHarrisLTS`, `naiveHP_first_deleted_node_safe`, `naiveHP_second_deleted_node_use_after_free` |
| §4.2 (`main.tex:334-335`) — Necessity of `Hp3` in SCOT: ABA recycling UAF without `Hp3` | `UnsafeCounterexamples.lean` | `scotNoHp3LTS`, `scot_without_hp3_aba_use_after_free` |
| §3, Fig. 3, §4.3 (`main.tex:186-188, 306-318, 412-420, 451`) — 5-HP SCOT Natarajan–Mittal external BST safety, 5-HP limbo bound & counterexamples | `NatarajanMittalDefs.lean`, `NatarajanMittal.lean`, `NatarajanMittalExamples.lean` | `NmHpIdx`, `nm_duplicate_indices_strictly_ascending`, `NmTaggedChain`, `nmLTS`, `nmTree_scot_memory_safe`, `nmTree_scot_bounded_limbo`, `nmTree_naive_hp_use_after_free`, `nmTree_tagged_only_flagged_leaf_use_after_free`, `nmTree_scot_nonvacuity` |
| §4.4, §5.2 (`main.tex:422-423, 448-449`) — SCOT lock-free hash map (4 shared HPs, safety, bounded limbo, linearizability via Locality) | `ScotHashMap.lean` | `indexedProtectedFinset`, `card_indexedProtectedFinset_le`, `scotHashMapLTS`, `bucketSeqSpec`, `scotHashMap_memory_safe`, `scotHashMap_bounded_limbo`, `scotHashMap_isLinearizable`, `scotHashMap_isSequentiallyConsistent`, `scotHashMap_nonvacuity` |
| §4.4, §5.2 (`main.tex:422-423, 446`) — `L`-level SCOT lock-free skip list with top-down descent (4 shared HPs, safety, bounded limbo, per-level linearizability) | `ScotSkipList.lean` | `scotSkipListLTS`, `scotSkipList_level_canReach`, `scotSkipList_memory_safe`, `scotSkipList_bounded_limbo`, `scotSkipList_level_linearizable`, `scotSkipList_nonvacuity` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Foundations.Semantics.LTS.Basic` (`LTS`, `LTS.MTr`, `LTS.CanReach`, `LTS.mtrInv_of_trInv`).
- **`CslibFrontier`**:
  - `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic` (`Event`, `History`, `OpCall`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`, `IsSequentiallyConsistent`, `IsLinearizable.isSequentiallyConsistent`).
  - `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Locality` (**Herlihy–Wing Theorem 1 (Locality)**, `isLinearizable_iff_forall_obj`, used directly in `scotHashMap_isLinearizable`).
  - `CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic` & `Progress.Hierarchy` (`ConcurrentSystem`, `IsLockFree`, `IsObstructionFree`, `IsWaitFree`, `IsLockFree.isObstructionFree`).
- **`Mathlib`**: finite sets, cardinalities, linear orders, and big-operator inequalities.

## Modeling & Scope

- **Memory model and ABA recycling:** All heaps map natural-number addresses to explicit SMR cells with lifecycle states `unallocated`, `live`, `retired` (limbo), and `freed`, plus a monotonic version counter incremented on reuse. An adversarial SMR environment can asynchronously reclaim any unprotected `retired` cell to `freed`, and fresh allocations can nondeterministically recycle `freed` cells, faithfully exercising ABA scenarios (including `scot_without_hp3_aba_use_after_free`).
- **Pseudocode conventions in Fig. 2 & Fig. 4:** As initialized in `Init()` (`main.tex:220-224`), `Head` is modeled as a permanent live sentinel node at address `headAddr = 0` (`key = none`), and hazard pointer slots store unmarked node addresses (`getUnmarked`). The C-style `&prev` argument in Fig. 2 / Fig. 4 denotes the predecessor link cell `prev->Next`, modeled directly as updates on `(heap prev).next`.
- **Natarajan–Mittal tree (§4.3):** As noted at `main.tex:420`, the paper omits full pseudocode for the Natarajan–Mittal tree and specifies the exact 5-HP SCOT protocol (`current`, `leaf`, `parent`, `successor`, `ancestor`) validating `ancestor → successor` whenever a traversed edge is either `tagged` or `flagged`. `nmLTS` parameterizes the validation rule (`NmValidationMode`: `.scot`, `.taggedOnly`, `.naive`) over a single shared concurrent tree semantics supporting insertion, flagging, sibling tagging, atomic multi-edge tagged-chain excision, and adversarial reclamation.
- **Progress model (§5.3):** `scotHarrisProgressSystem` pairs `scotLTS` with a monotonic fresh-address allocator (`nextAddr`) matching the `ConcurrentSystem` interface of `CslibFrontier`, proving lock-freedom (`IsLockFree`), obstruction-freedom (`IsObstructionFree`), and non-wait-freedom (`¬ IsWaitFree`) while preserving both `scotHarris_memory_safe` and `scotHarris_isLinearizable`.
