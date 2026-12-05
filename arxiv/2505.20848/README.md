# Thread and Memory-Safe Programming with CLASS

Lean 4 formalization of Luís Caires, *"Thread and Memory-Safe Programming with CLASS"* (`arXiv:2505.20848v1`, PLACES 2025), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Thread and Memory-Safe Programming with CLASS*
- **Author(s)**: Luís Caires
- **Copyright**: Copyright © 2025 Luís Caires (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20848 (`arXiv:2505.20848v1`); DOI: https://doi.org/10.4204/EPTCS.420.3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0 (matching `formalization.yaml`; the Lean 4 formalization is released under Apache-2.0, while the adapted source paper remains under CC BY 4.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper presents the **CLASS** concurrent session-typed language (building on Classical Linear Logic with affine resources, shared mutable reference cells with `take`/`put`/`share`/`drop` move semantics, and inductive/co-inductive session types) and demonstrates its thread-safety (deadlock freedom, livelock freedom / strong normalization) and memory-safety (absence of leaks, use-after-free, and data races) across a progression of examples in Sections 1.1–1.10.

This formalization establishes both:

1. **Core CLASS Metatheory** (`Types`, `CoreSyntax`, `CoreTyping`, `CoreContexts`, `CoreSemantics`, `CoreEquiv`, `CoreProgress`): full session type grammar with involutive duality and erasure into `Cslib.Logic.CLL.Proposition` / `Cslib.Logic.CLL.Proof`, operational reduction semantics as a `Cslib.LTS` for the non-recursive, monomorphic core calculus, subject reduction, strong normalization under `Process.FirstOrderExp` (`Relation.SN` and `Cslib.LTS.Terminating`), deadlock freedom, and memory-safe termination (`closed_firstOrder_reaches_zero` reaching `Process.zero` with zero residual cells or dangling channels).
2. **All Paper Programs and Concurrency Abstractions (§§1.1–1.10)** (`BasicExamples`, `InductiveAndStreams`, `Barrier`, `MutableListAndWallet`, `SharedQueueInv`, `SharedQueue`): kernel-verified typing (for §§1.1–1.3 and §1.6), `SessTy` unfoldings and dedicated `Cslib.LTS` / functional models (for §§1.4–1.5 and §§1.7–1.10), operational traces, strong normalization, synchronization, linear token conservation, FIFO linearizability, $O(1)$ step bounds, and complete memory safety on disposal.

## Upstream Libraries Reused

- **`Cslib.Logic.CLL.Basic`**: `Cslib.Logic.CLL.Proposition` and `Cslib.Logic.CLL.Proof` (targets of `SessTy.toCLL`, `SessTy.toCLL_dual`, `typing_to_cll_proof`, and `linear_session_cll_proof_witness`).
- **`Cslib.Foundations.Semantics.LTS.Basic`**: `Cslib.LTS`, `LTS.MTr`, `LTS.TrInv`, `LTS.MTrInv`, `LTS.Terminating`, and `Relation.SN` (used across `classLTS`, `firstOrderClassLTS`, `listConcatLTS`, `print2kLTS`, `barrierLTS`, `llistConcatLTS`, `llistConcatPaperLTS`, `listLenLTS`, `walletLTS`, and `queueLTS`).
- **`Mathlib`**: `Multiset` (`LCtx`, token conservation ledgers), `Equiv.Perm` (nominal channel permutations), `Nat.Prime` (sieve correctness), and `Finset`/`Fintype` (concurrent barrier accounting).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_20848.lean` | Umbrella re-export of all 13 submodules |
| `Papers/arxiv_2505_20848/Types.lean` | `SessTy`, involutive `dual`, `IsDisposable`, `toCLL`, concrete types (§§1.2–1.10) |
| `Papers/arxiv_2505_20848/CoreSyntax.lean` | `Process`, expressions, `LCtx`, `Typing` |
| `Papers/arxiv_2505_20848/CoreTyping.lean` | Admissibility, `typing_to_cll_proof`, `cell_protocol_sound` |
| `Papers/arxiv_2505_20848/CoreContexts.lean` | `LinearCtx`, `PureShareCtx`, extraction and splitting |
| `Papers/arxiv_2505_20848/CoreSemantics.lean` | `Step`, `classLTS`, `subject_reduction`, `strong_normalization`, `firstOrderClassLTS_terminating` |
| `Papers/arxiv_2505_20848/CoreEquiv.lean` | Nominal equivariance (`step_perm`) and context freshening |
| `Papers/arxiv_2505_20848/CoreProgress.lean` | `deadlock_freedom`, `memory_safety_termination`, `closed_firstOrder_reaches_zero` |
| `Papers/arxiv_2505_20848/BasicExamples.lean` | §§1.1, 1.2, 1.3, 1.6 programs (`helloWorld`, `menu`, `rserver`, `main0m`, `main1m`, `pass`) |
| `Papers/arxiv_2505_20848/InductiveAndStreams.lean` | §1.4 `List(A)` `concat` and §1.5 Turner's lazy affine prime sieve |
| `Papers/arxiv_2505_20848/Barrier.lean` | §1.7 concurrent `N`-thread barrier (`mainb`) |
| `Papers/arxiv_2505_20848/MutableListAndWallet.lean` | §1.8 mutable `LList(A)` `concat` and §1.9 digital-asset wallet `IWallet(X)` + `listLen` |
| `Papers/arxiv_2505_20848/SharedQueueInv.lean` | §1.10 `lqueue` fine-grained concurrent LTS, `liveRefs`, `QueueInv`, `queue_inv_mtr` |
| `Papers/arxiv_2505_20848/SharedQueue.lean` | §1.10 `queue_fifo_linearizable`, `queue_deadlock_free`, $O(1)$ bounds, `queue_memory_safe_on_drop`, `lqueue_not_lifo` |

## Formalized Results (Sections 1.1–1.10)

All declarations live in `namespace Papers.arxiv_2505_20848`.

| Paper section (`main.tex`) | Key Lean declarations |
| :--- | :--- |
| Core CLASS metatheory (§1, §§1.1–1.6) | `SessTy.dual_involutive`, `SessTy.toCLL_dual`, `typing_to_cll_proof`, `cell_protocol_sound`, `subject_reduction`, `strong_normalization`, `firstOrderClassLTS_terminating`, `deadlock_freedom`, `memory_safety_termination`, `closed_firstOrder_reaches_zero` |
| §1.1 Hello World (`main.tex:460–468`) | `helloWorldProc_typing`, `helloWorldProc_trace`, `helloWorldProc_unique_complete_trace` |
| §1.2 Linear Sessions (`main.tex:472–556`) | `tmenuTy_dual`, `dtmenuTy_toCLL`, `menuProc_typing`, `main0Proc_terminating`, `main0Proc_trace`, `main1Proc_terminating`, `main1Proc_trace`, `linear_session_cll_proof_witness` |
| §1.3 Replicated Servers (`main.tex:557–606`) | `rserverProc_typing`, `mainRepProc_typing`, `mainRepProc_terminating`, `mainRepProc_trace_alice_bob`, `mainRepProc_trace_bob_alice` |
| §1.4 Pure Inductive Lists (`main.tex:607–649`) | `listTy_unfold`, `listConcat_deadlock_free`, `listConcatLTS_terminating`, `listConcat_correct` |
| §1.5 Lazy Prime Sieve (`main.tex:650–760`) | `aIntStreamTy_unfold`, `sieve_primesN_nth`, `main_sa_primes_correct`, `print2k_diverges_nonpos` |
| §1.6 Mutable Shared State (`main.tex:761–838`) | `main0mProc_typing`, `main0mProc_trace`, `main1mProc_typing`, `main1mProc_trace_2_3`, `main1mProc_trace_2_1`, `passProc_typing`, `passProc_terminating`, `passProc_trace_2`, `passProc_trace_3` |
| §1.7 Concurrent Barrier (`main.tex:840–967`) | `barrier_inv_mtr`, `barrier_sync_property`, `barrier_deadlock_free`, `barrierLTS_terminating`, `barrier_memory_safe`, `barrier_witness_two_threads` |
| §1.8 Mutable Linked Lists (`main.tex:970–1032`) | `llistTy_unfold`, `llist_concat_correct`, `llist_concat_lazy_head_step`, `llist_concat_without_drop_leaks`, `llist_concat_witness` |
| §1.9 Digital Asset Wallet (`main.tex:1033–1114`) | `iWalletTy_unfold`, `listLen_correct`, `listLenLTS_correct`, `wallet_token_conservation`, `wallet_action_ledger`, `wallet_count_exact`, `wallet_get_none_iff_empty`, `wallet_no_double_spend`, `wallet_test_behavior` |
| §1.10 Shared Mutable Queue (`main.tex:1115–1294`) | `enqITy_unfold`, `deqITy_unfold`, `queue_inv_mtr`, `queue_fifo_linearizable`, `queue_deadlock_free`, `queue_enq_const_steps`, `queue_deq_const_steps`, `queue_memory_safe_on_drop`, `lqueue_not_lifo` |

## Formalization Notes

### Modeling Scope and Calculus Boundaries

- **Core calculus fragment (`CoreSyntax` / `CoreTyping`)**: While `SessTy` in `Papers/arxiv_2505_20848/Types.lean` represents the full session type grammar (including inductive `mu`, co-inductive `nu`, and polymorphic `forallT`/`existsT` constructors), the process syntax and typing judgment in `CoreSyntax` and `CoreTyping` cover the **non-recursive, monomorphic core CLASS calculus** (linear sessions, base values, affine resources, shared mutable reference cells, and `!`/`?` exponentials, without `mu`/`nu`/`forallT`/`existsT` process constructors). Within this calculus, `typing_to_cll_proof` maps the pure linear fragment (`PureCLLTyping`) to `Cslib.Logic.CLL.Proof`.
- **Strong normalization hypothesis (`FirstOrderExp`)**: `strong_normalization` (together with `firstOrderClassLTS_terminating` and `closed_firstOrder_reaches_zero`) is proved via a lexicographic measure `(expUses, weight)` under the explicit `Process.FirstOrderExp` assumption (`expUses = 0` inside `!` replicated server bodies).
- **Verification methodology across §§1.1–1.10**: The programs in §§1.1–1.3 and §1.6 (`BasicExamples.lean`) are encoded directly as `Process` terms with full `CoreSyntax.Typing` derivations and `classLTS` traces. The recursive, co-recursive, polymorphic, and fine-grained concurrent examples in §§1.4–1.5 (`InductiveAndStreams.lean`) and §§1.7–1.10 (`Barrier.lean`, `MutableListAndWallet.lean`, `SharedQueueInv.lean`, `SharedQueue.lean`) are verified via `SessTy` type unfoldings (`listTy_unfold`, `aIntStreamTy_unfold`, `llistTy_unfold`, `iWalletTy_unfold`, `enqITy_unfold`, `deqITy_unfold`) and dedicated `Cslib.LTS` / functional models (`listConcatLTS`, `print2kLTS`, `barrierLTS`, `llistConcatLTS`, `llistConcatPaperLTS`, `listLenLTS`, `walletLTS`, `queueLTS`) rather than `CoreSyntax.Typing` derivations.

### Source-Level Notes

During formalization of `arXiv:2505.20848v1`, four minor source-level discrepancies were observed in the arXiv LaTeX source (`main.tex`) and addressed explicitly with verified witnesses:

1. **§1.10 (`main.tex:1118`): FIFO vs. LIFO description of `lqueue`.** The prose describes `lqueue` as a "shared concurrent LIFO queue", whereas `enq` appends new items at the tail sentinel `tl` (`main.tex:1222–1235`) and `deq` pops items from the head `hd` (`main.tex:1205–1218`), implementing a Michael–Scott-style **FIFO** queue. `Papers.arxiv_2505_20848.lqueue_not_lifo` exhibits a concrete execution enqueueing `1` then `2` whose first dequeue returns `some 1` (`some 1 ≠ some 2`) and proves that no concurrent schedule after enqueueing `[1, 2]` can dequeue `2` first; `Papers.arxiv_2505_20848.queue_fifo_linearizable` proves full concurrent FIFO linearizability across all interleavings.
2. **§1.8 (`main.tex:1015`): Missing `drop a` (and `wait node`) in `#Nil` branch of `LList.concat`.** The listing writes `| #Nil: put a(n.nil<A>(n)); fwd b ab`, leaving the replaced sentinel cell `a` with positive reference count and unreachable from the returned list `ab`. `Papers.arxiv_2505_20848.llist_concat_without_drop_leaks` formally witnesses that omitting `drop a` leaves the old sentinel allocated (`refCount = 1`) and unreachable; `Papers.arxiv_2505_20848.llist_concat_correct` proves that adding `wait node; ... drop a` restores complete memory safety (`refCount = 0` on the replaced sentinel).
3. **§1.10 (`main.tex:1129, 1137` vs. `main.tex:1271, 1285`): Interface disposal label `#Drop` vs. `#End`.** The session type declarations for `EnqI` and `DeqI` name the disposal branch `#Drop : wait`, while the process bodies of `deqop` and `enqop` match `#End : wait`. In the formalization, `enqITy` and `deqITy` preserve the `#Drop` declaration from `main.tex:1129, 1137` and `QueueAction.enqDrop` / `QueueAction.deqDrop` unify the disposal transition.
4. **§1.7 (`main.tex:903`): `release b` vs. `drop b` in `bwait`.** The `then` branch of `bwait` writes `release b` where the rest of the paper (`main.tex:909, 948`) writes `drop b` for releasing a shared cell handle. `BarrierStep.lastPutAndDrop` models this uniformly as decrementing the cell's reference count (`drop b`).

In addition, as already noted by the author at `main.tex:760` (§1.5), `print2k` uses general recursion (`gen_rec`) and therefore diverges for non-positive counts; `Papers.arxiv_2505_20848.print2k_diverges_nonpos` formally verifies non-termination (`¬ Relation.SN`) for all `k ≤ 0`, complementing `main_sa_primes_correct` for all `n ≥ 1`.
