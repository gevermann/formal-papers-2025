module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Fidalgo, Puyuan Ye, "Simulating
   Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity,
   Robustness, and Constraint Tradeoffs", arXiv:2507.18666, https://arxiv.org/abs/2507.18666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18666.ConstraintsAndDistributions
public import Papers.arxiv_2507_18666.Defs
public import Papers.arxiv_2507_18666.MonotoneEvolvability
public import Papers.arxiv_2507_18666.ParityLowerBound

/-!
# Simulating Evolvability as a Learning Algorithm (`arXiv:2507.18666`)

Top-level umbrella module for the Lean 4 formalization of Nicholas Fidalgo and Puyuan Ye,
*"Simulating Evolvability as a Learning Algorithm: Empirical Investigations on Distribution
Sensitivity, Robustness, and Constraint Tradeoffs"* (`arXiv:2507.18666`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module structure

* `Papers.arxiv_2507_18666.Defs`: Valiant's performance metric `Perf_f(r, D_n)` (bridged to
  `Cslib.MachineLearning.StatisticalQuery.corr`), empirical performance `Perf_f(r, D_n, s)` and its
  Hoeffding concentration bound, beneficial/neutral mutation sets `Bene` and `Neut`, standard and
  strictly beneficial (`no-neutral`) Markov mutators, arbitrary-initialization and fixed-
  initialization evolvability predicates, the six Boolean function classes (monotone conjunctions,
  monotone disjunctions, general conjunctions, general disjunctions, parity via `Cslib.parityOn`,
  and majority via `Cslib.majority` and `k`-subset `majorityOn`), and uniform/Bernoulli input
  distributions.
* `Papers.arxiv_2507_18666.MonotoneEvolvability`: closed-form uniform correlation, plateau-free
  local mutation gains, and `O(1 / ε^2)`-generation strictly beneficial evolvability of monotone
  conjunctions and monotone disjunctions from arbitrary bounded-size initial hypotheses.
* `Papers.arxiv_2507_18666.ParityLowerBound`: exact zero-gradient parity orthogonality plateau,
  immediate strictly beneficial halt on parity, statistical-query and PAC simulation of bounded-
  neighborhood evolution, and the representation-independent `2^n ≤ (g * (p + 1)) / τ^2 +
  1 / (1 - ε)^2` lower bound for evolving parities.
* `Papers.arxiv_2507_18666.ConstraintsAndDistributions`: `⌊2 / t⌋` step bound for strictly
  beneficial evolution, inactive-polarity and conflicting-literal neutral plateaus in general
  conjunctions with probability-`1` separation between neutral-permitting and strictly beneficial
  evolution (general `n ≥ 2` and `n = 10`), comparison of arbitrary and fixed initialization, and
  permutation invariance plus distributional sensitivity of `k`-subset majority on `BitString 5`.
-/

public section

namespace Papers.arxiv_2507_18666

end Papers.arxiv_2507_18666
