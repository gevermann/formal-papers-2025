module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Esposito, Francesco P. Rossi, Marco
   Bernardo, Francesco Fabris, Hubert Garavel, "Formal Modeling and Verification of the Algorand
   Consensus Protocol in CADP", arXiv:2508.19452, https://arxiv.org/abs/2508.19452. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19452.ProcessCalculus
public import Papers.arxiv_2508_19452.Noninterference
public import Papers.arxiv_2508_19452.AlgorandModel
public import Papers.arxiv_2508_19452.NodeSemantics
public import Papers.arxiv_2508_19452.HonestProperties
public import Papers.arxiv_2508_19452.BoycottInvariant
public import Papers.arxiv_2508_19452.BoycottReachability
public import Papers.arxiv_2508_19452.NoninterferenceAnalysis

/-!
# Formal Modeling and Verification of the Algorand Consensus Protocol in CADP (`arXiv:2508.19452`)

Lean 4 (`v4.36.0`) formalization of Andrea Esposito, Francesco P. Rossi, Marco Bernardo,
Francesco Fabris, and Hubert Garavel, *"Formal Modeling and Verification of the Algorand Consensus
Protocol in CADP"* (`arXiv:2508.19452`), built on canonical `Cslib.LTS` labeled transition systems
and bisimulation relations (`Cslib.Foundations.Semantics.LTS.*`) under standard Lean axioms.

## Modules

- `Papers.arxiv_2508_19452.ProcessCalculus`: probabilistic process calculus syntax, CSP-style
  parallel composition, restriction, hiding, and structural operational semantics (`Proc.lts`).
- `Papers.arxiv_2508_19452.Noninterference`: `restrictLTS`, `hideLTS`, van Glabbeek–Weijland
  branching bisimilarity (`BranchingBisimilarity`), Weak and Branching BSNNI (`WeakBSNNI`,
  `BranchingBSNNI`, `ProcWeakBSNNI`, `ProcBranchingBSNNI`), and the BSNNI refutation criterion.
- `Papers.arxiv_2508_19452.AlgorandModel`: Graded Consensus, BBA* step-type cycle, parameter
  formulas (`committeeProb`, `honestLeaderProb`, `voteThresholdRat`), honest `algorandProc`,
  malicious LNT flat-sync `malgorandProc`, and Section 3.4 nested-sync `malgorandSec34Proc`.
- `Papers.arxiv_2508_19452.NodeSemantics`: finite symbolic state classification and global
  lockstep phase invariants (`HonestListInv`, `MalListInv`).
- `Papers.arxiv_2508_19452.HonestProperties`: protocol mutual-exclusion safety
  (`algorand_no_conflicting_commit`, `malgorand_no_conflicting_commit`), honest commit
  reachability (`algorand_can_commit_proposed`, `algorand_can_commit_empty`), and zero-malicious
  BSNNI (`paper_zero_malicious_branchingBSNNI`, `paper_zero_malicious_weakBSNNI`).
- `Papers.arxiv_2508_19452.BoycottInvariant`: post-boycott invariants proving malicious nodes
  never emit `propagate j .b0` (`malgorand_boycott_no_mal_propZero`) and that `1 ≤ n ≤ V` blocks
  proposed-block commitment (`malgorand_boycott_blocks_proposed_block`).
- `Papers.arxiv_2508_19452.BoycottReachability`: post-boycott reachability witnesses and the
  sharp block-commitment resilience threshold (`malgorand_boycott_commit_proposed_iff`,
  `paper_four_node_boycott_dichotomy`).
- `Papers.arxiv_2508_19452.NoninterferenceAnalysis`: two-malicious BSNNI failure
  (`paper_two_malicious_not_weakBSNNI`), refutation of the literal one-malicious BSNNI pass claim
  (`paper_one_malicious_not_weakBSNNI`, `paper_one_malicious_sec34_not_weakBSNNI`), and joint
  non-vacuity (`paper_params_nonvacuous`).
-/

public section

namespace Papers.arxiv_2508_19452

end Papers.arxiv_2508_19452
