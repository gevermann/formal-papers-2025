# Formal Modeling and Verification of the Algorand Consensus Protocol in CADP (`arXiv:2508.19452`)

Lean 4 (`v4.36.0`) formalization of the probabilistic process-algebraic model, parameter derivations, protocol safety and reachability properties, boycott invariants, and Weak/Branching BSNNI noninterference analysis from Andrea Esposito, Francesco P. Rossi, Marco Bernardo, Francesco Fabris, and Hubert Garavel, *"Formal Modeling and Verification of the Algorand Consensus Protocol in CADP"* (`arXiv:2508.19452`).

## Scope & Verification Summary

All definitions, parameter calculations, mutual-exclusion safety theorems, honest and post-boycott reachability witnesses, the zero-malicious (`n = 4, m = 0, V = 2`) Weak and Branching BSNNI pass theorems, the two-malicious (`n = 2, m = 2, V = 2`) Weak and Branching BSNNI failure theorems, and the sharp `V < n` block-commitment resilience threshold are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition, the formalization refutes under standard Lean axioms the literal Section 4.4 (`main.tex:2193-2205`) claim that `WEAK_BSNNI` and `BRANCHING_BSNNI` pass for `n = 3, m = 1, V = 2` when `BOYCOTT` is the sole cut/hidden action and `PROPAGATE` remains observable (proved identically for both the flat-synchronization LNT `MAIN` model and the nested-synchronization Section 3.4 model; see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Formal Modeling and Verification of the Algorand Consensus Protocol in CADP*
- **Author(s)**: Andrea Esposito, Francesco P. Rossi, Marco Bernardo, Francesco Fabris, Hubert Garavel
- **Copyright**: Copyright © 2025 Andrea Esposito, Francesco P. Rossi, Marco Bernardo, Francesco Fabris, Hubert Garavel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19452 (`arXiv:2508.19452`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Refutation of the literal `n = 3, m = 1, V = 2` BSNNI pass claim & sharp commit-resilience threshold (`main.tex:2193-2205`, `arXiv:2508.19452`)**:
   In Section 4.4, `ALGORAND.svl` (`main.tex:2161-2175`) cuts and hides only `BOYCOTT` while leaving all other actions—including node-indexed `PROPAGATE(id, bit)`—observable, and reports `PASS` for `property WEAK_BSNNI` (`main.tex:2200`) and `property BRANCHING_BSNNI` (`main.tex:2203`) when one malicious node is present (`n = 3, m = 1, V = 2`). Under both the process-algebraic semantics of Section 3.4 and the LNT semantics of Section 4.3, however, Weak and Branching BSNNI fail whenever `n ≥ 1` and `m ≥ 1`:
   - **Public disproof theorems (under standard Lean axioms):** `Papers.arxiv_2508_19452.paper_one_malicious_not_weakBSNNI`, `Papers.arxiv_2508_19452.paper_one_malicious_not_branchingBSNNI`, `Papers.arxiv_2508_19452.paper_one_malicious_not_procWeakBSNNI`, and `Papers.arxiv_2508_19452.paper_one_malicious_not_procBranchingBSNNI` on the flat-synchronization LNT `MAIN` model (`malgorandProc`, instantiating `Papers.arxiv_2508_19452.malgorand_pos_malicious_not_weakBSNNI`), and identically `Papers.arxiv_2508_19452.paper_one_malicious_sec34_not_weakBSNNI`, `Papers.arxiv_2508_19452.paper_one_malicious_sec34_not_branchingBSNNI`, `Papers.arxiv_2508_19452.paper_one_malicious_sec34_not_procWeakBSNNI`, and `Papers.arxiv_2508_19452.paper_one_malicious_sec34_not_procBranchingBSNNI` on the literal Section 3.4 nested-synchronization model (`malgorandSec34Proc`, instantiating `Papers.arxiv_2508_19452.malgorandSec34_pos_malicious_not_weakBSNNI`).
   - **Standing-hypothesis non-vacuity witness:** `Papers.arxiv_2508_19452.paper_params_nonvacuous`.
   - **Downstream impact:** No downstream claims in the paper depend on this literal BSNNI pass claim; all other results in the paper are formalized in full.
   - **Mechanism:** In `MAlgorand / {boycott}`, executing `receiveBlockProposal` followed by the hidden `boycott` action enters `malgorandBoycottState` (respectively `malgorandSec34BoycottState`), where every malicious node `j ∈ {n + 1, …, n + m}` is permanently in boycotting mode `MN'_j` until a block commit and therefore can never emit `propagate j 0` (`malgorand_boycott_no_mal_propZero`, `malgorandSec34_boycott_no_mal_propZero`). In `MAlgorand \ {boycott}`, every state reachable via a saturated `receiveBlockProposal` transition has all malicious nodes in `malDecide` or `HN'_j`, from which malicious node `n + 1` can always take its `τ` branch (if needed) and emit `propagate (n + 1) 0` without any intervening commit. By `not_weakBSNNI_of_avoiding_reach`, no weak (hence no branching) bisimulation can relate `MAlgorand \ {boycott}` and `MAlgorand / {boycott}` for any `n ≥ 1, m ≥ 1`.

   What does exhibit the exact threshold between `m = 1` and `m = 2` for `N = 4, V = 2` is **proposed-block commitment resilience under boycott**: we prove in `Papers.arxiv_2508_19452.malgorand_boycott_commit_proposed_iff` that `commitProposedBlock` remains reachable from `malgorandBoycottState` prior to `commitEmptyBlock` if and only if `V < n` (specialized to `m ≤ 1` for `N = 4, V = 2` in `Papers.arxiv_2508_19452.paper_four_node_boycott_dichotomy`). When `n = 2, m = 2, V = 2`, boycott completely disables `commitProposedBlock` before `commitEmptyBlock` (`paper_two_malicious_boycott_blocks_proposed_block`), yielding a commit-level BSNNI counterexample (`paper_two_malicious_not_weakBSNNI`); when `n = 3, m = 1, V = 2`, the three honest nodes still exchange `n - 1 = 2 ≥ V` votes for bit `0` (`paper_one_malicious_boycott_can_commit_proposed`).

2. **Flat LNT `MAIN` synchronization vs. Section 3.4 nested subgroup synchronization (`main.tex:1557-1565` vs. `main.tex:2102-2111`)**:
   Section 3.4 writes `MAlgorand` with subgroup synchronization sets `S_{1..n}` on the honest nodes and `S_{n+1..n+m} ∪ {boycott}` on the malicious nodes inside a top-level `S_{1..n+m}` composition, whereas the LNT `MAIN` process in Section 4.3 synchronizes all `N = n + m` nodes uniformly on `S_{1..n+m}` (with `BOYCOTT` additionally synchronizing the malicious nodes). Both process terms are formalized (`malgorandProc` and `malgorandSec34Proc`), and the `n ≥ 1, m ≥ 1` BSNNI refutation holds identically on both.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2508_19452.ProcessCalculus` | Probabilistic process calculus (`ExtAct`, `Label`, `UnitProb`, `Proc`), `bigChoice`, `bigPar`, SOS `Proc.Tr`, `Proc.lts : Cslib.LTS`, and exact inversion lemmas |
| `Papers.arxiv_2508_19452.Noninterference` | `restrictLTS`, `hideLTS`, strong bisimulation bridges, van Glabbeek–Weijland `BranchingBisimilarity`, Weak/Branching BSNNI, and `not_weakBSNNI_of_avoiding_reach` |
| `Papers.arxiv_2508_19452.AlgorandModel` | GC (`Grade`, `Bit`, `initialBit`), BBA* step cycle (`stepTypeOf`), parameter formulas (`committeeProb`, `honestLeaderProb`, `voteThresholdRat`), `algorandProc`, `malgorandProc`, `malgorandSec34Proc` |
| `Papers.arxiv_2508_19452.NodeSemantics` | Finite symbolic state enumeration (`RoundPhase`, `BehState`, `CtrState`, `NodeState`) and lockstep phase invariants (`HonestListInv`, `MalListInv`) |
| `Papers.arxiv_2508_19452.HonestProperties` | Mutual-exclusion safety (`algorand_no_conflicting_commit`, `malgorand_no_conflicting_commit`), honest commit reachability, and zero-malicious BSNNI pass |
| `Papers.arxiv_2508_19452.BoycottInvariant` | Post-boycott invariants ruling out malicious `propagate j 0` (`malgorand_boycott_no_mal_propZero`) and blocking `commitProposedBlock` for `1 ≤ n ≤ V` (`malgorand_boycott_blocks_proposed_block`) |
| `Papers.arxiv_2508_19452.BoycottReachability` | Post-boycott reachability of `commitProposedBlock` (`V < n`) and `commitEmptyBlock` (`0 < V < N`), and sharp threshold (`malgorand_boycott_commit_proposed_iff`, `paper_four_node_boycott_dichotomy`) |
| `Papers.arxiv_2508_19452.NoninterferenceAnalysis` | Two-malicious BSNNI failure, general `m ≥ 1` & one-malicious BSNNI refutations on `malgorandProc` and `malgorandSec34Proc`, and joint non-vacuity (`paper_params_nonvacuous`) |
| `Papers.arxiv_2508_19452` | Public umbrella module re-exporting all submodules |

## Source-to-Lean Correspondence

| Paper Section (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2508_19452.*`) |
| :--- | :--- |
| §2.1 GC initial bit (`main.tex:1110-1116`) | `Grade`, `Bit`, `initialBit`, `initialBit_eq_b0_iff` |
| §2.2 BBA* 3-step cycle (`main.tex:1136-1166`) | `BBAStepType`, `stepTypeOf`, `stepTypeOf_add_three`, `stepTypeOf_eq_zero_iff` |
| §3.2 Process calculus & SOS (`main.tex:1346-1392`) | `ExtAct`, `Label`, `UnitProb`, `Proc`, `Proc.Tr`, `Proc.lts` |
| §3.3 Honest BBA* model (`main.tex:1394-1528`) | `AlgAct`, `globalSyncSet`, `fullSyncSet`, `localSyncSet`, `algDefs`, `algLTS`, `nodeProc`, `algorandProc` |
| §3.3 Honest safety & reachability (`main.tex:1277-1279`) | `algorand_no_conflicting_commit`, `algorand_can_commit_proposed`, `algorand_can_commit_empty`, `paper_honest_can_commit_proposed`, `paper_honest_can_commit_empty` |
| §3.4 Malicious BBA* model (`main.tex:1530-1591`) | `boycottSet`, `NodeMode`, `mnodeProc`, `malgorandSec34Proc`, `malgorand_no_conflicting_commit` |
| §4.1 Parameter values (`main.tex:1622-1671`) | `committeeProb_paper` (`3/4`), `honestLeaderProb_paper` (`464/625`), `voteThresholdRat_paper` (`2`), `paperHonestParams`, `paperOneMaliciousParams`, `paperTwoMaliciousParams`, `paper_params_nonvacuous` |
| §4.2–4.3 LNT `MAIN` model (`main.tex:2095-2114`) | `malgorandProc` |
| §4.4 Weak & Branching BSNNI (`main.tex:2142-2176`) | `restrictLTS`, `hideLTS`, `BranchingBisimilarity`, `WeakBSNNI`, `BranchingBSNNI`, `procWeakBSNNI_iff_weakBSNNI`, `procBranchingBSNNI_iff_branchingBSNNI` |
| §4.4 Zero-malicious BSNNI pass (`main.tex:2193-2205`) | `malgorand_zero_malicious_branchingBSNNI`, `malgorand_zero_malicious_weakBSNNI`, `paper_zero_malicious_branchingBSNNI`, `paper_zero_malicious_weakBSNNI` |
| §4.4 Two-malicious boycott & BSNNI fail (`main.tex:2178-2191`) | `paper_two_malicious_boycott_blocks_proposed_block`, `paper_two_malicious_boycott_can_commit_empty`, `paper_two_malicious_not_weakBSNNI`, `paper_two_malicious_not_branchingBSNNI`, `paper_two_malicious_not_procWeakBSNNI`, `paper_two_malicious_not_procBranchingBSNNI` |
| §4.4 One-malicious BSNNI claim (refuted) & sharp threshold (`main.tex:2193-2205`) | `paper_one_malicious_not_weakBSNNI`, `paper_one_malicious_not_branchingBSNNI`, `paper_one_malicious_sec34_not_weakBSNNI`, `paper_one_malicious_sec34_not_branchingBSNNI`, `malgorand_boycott_commit_proposed_iff`, `paper_four_node_boycott_dichotomy` |

## Upstream Libraries Used

Built directly on canonical `Cslib` labeled transition system and bisimulation definitions:
- `Cslib.LTS`, `Cslib.LTS.MTr` (`Cslib.Foundations.Semantics.LTS.Basic`)
- `Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`, `Cslib.LTS.saturate` (`Cslib.Foundations.Semantics.LTS.HasTau`)
- `Cslib.LTS.IsBisimulation`, `Cslib.LTS.Bisimilarity`, `Cslib.LTS.IsWeakBisimulation`, `Cslib.LTS.WeakBisimilarity`, `Cslib.LTS.HomWeakBisimilarity`, `Cslib.LTS.IsSWBisimulation` (`Cslib.Foundations.Semantics.LTS.Bisimulation`)
