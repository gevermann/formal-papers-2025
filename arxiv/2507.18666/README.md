# Simulating Evolvability as a Learning Algorithm (`arXiv:2507.18666`)

Lean 4 (`v4.36.0`) formalization of the mathematical framework and foundational learning-theoretic results underlying Nicholas Fidalgo and Puyuan Ye, *"Simulating Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity, Robustness, and Constraint Tradeoffs"* (`arXiv:2507.18666`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Simulating Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity, Robustness, and Constraint Tradeoffs*
- **Author(s)**: Nicholas Fidalgo, Puyuan Ye
- **Copyright**: Copyright © 2025 Nicholas Fidalgo, Puyuan Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18666 (`arXiv:2507.18666`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

`arXiv:2507.18666` implements and empirically evaluates Valiant's (2009) evolvability model via genetic-algorithm simulations across six Boolean function classes (monotone conjunctions, monotone disjunctions, general conjunctions, general disjunctions, majority, and parity), comparing uniform and skewed input distributions, arbitrary versus fixed/smart initialization, and neutral-permitting versus strictly beneficial (`no-neutral`) selection. Sections 5–6 of the preprint report stochastic empirical convergence curves and summary plots over finite simulation runs rather than numbered formal theorem environments.

Accordingly, this package formalizes under standard Lean axioms:

1. **Complete mathematical definitions of Sections 3–4 (`Defs.lean`)**:
   - True performance $\mathrm{Perf}_f(r, D_n) = \sum_{x \in X_n} f(x) r(x) D_n(x)$ (`perf`), bridged directly to `Cslib.MachineLearning.StatisticalQuery.corr`, together with range bounds $\mathrm{Perf}_f(r, D_n) \in [-1, 1]$ (`perf_mem_Icc`) and the characterization $\mathrm{Perf}_f(r, D_n) = 1 \iff \forall x \in \mathrm{supp}(D_n),\, r(x) = f(x)$ (`perf_eq_one_iff`).
   - Empirical performance $\mathrm{Perf}_f(r, D_n, s)$ (`empiricalPerf`), its realization as an empirical statistical query (`perfQuery`), and its two-sided Hoeffding sample-concentration bound (`empiricalPerf_concentration`).
   - Beneficial and neutral mutation neighborhoods `beneficialSet` ($\mathrm{Bene}$) and `neutralSet` ($\mathrm{Neut}$), Valiant's neutral-permitting Markov mutator (`mutatorStepPMF`), the strictly beneficial (`no-neutral`) mutator (`strictMutatorStepPMF`), iterated Markov evolution (`evolveMarkov`), and the evolvability predicates `IsEvolvableAt`, `IsFixedInitEvolvableAt`, and `IsStrictlyBeneficialEvolvableAt`.
   - All six Boolean function classes (`monotoneConjunction`, `monotoneDisjunction`, `generalConjunction`, `generalDisjunction`, `parityOn` / `parity` recalling `Cslib.parityOn` / `Cslib.parity`, and `majority` / `k`-subset `majorityOn` recalling `Cslib.majority`) and the uniform and product `Bernoulli(p)` / `Bernoulli(0.75)` distributions (`uniformDist`, `productBernoulliDist`, `biasedBernoulli075Dist` built on `Cslib.Probability.PMF.coin`).

2. **Positive evolvability baselines for monotone conjunctions and disjunctions (`MonotoneEvolvability.lean`)**:
   - Exact closed-form correlation under `uniformDist n`: $\mathrm{Perf}_{c_T}(c_S, U_n) = 1 - 2 \cdot 2^{-|T|} - 2 \cdot 2^{-|S|} + 4 \cdot 2^{-|T \cup S|}$ (`perf_uniformDist_monotoneConjunction`), and exact single-step performance gains for adding a missing variable, deleting an extraneous variable, and swapping variables.
   - Plateau-free local improvement (`exists_beneficial_neighbor_monotoneConjunction`) on bounded-size representations `BoundedConjunction n q` with polynomial neighborhood size $\le (n + 1)^2$ (`card_monotoneNeighborhood_le`), proving probability-$1$ convergence in $\lfloor 2 / t \rfloor + 1 = O(1 / \varepsilon^2)$ generations from every initial hypothesis even in the strictly beneficial regime (`monotoneConjunction_strictlyBeneficialEvolvable`), plus De Morgan transfer to monotone disjunctions (`monotoneDisjunction_strictlyBeneficialEvolvable`).

3. **Statistical-query simulation and non-evolvability of parity (`ParityLowerBound.lean`)**:
   - Exact zero-correlation plateau $\mathrm{Perf}_{\chi_S}(\chi_T, U_n) = \mathbf{1}_{S = T}$ (`perf_uniformDist_parityOn`) and immediate generation-$0$ halting of strictly beneficial evolution whenever $S \notin \{T\} \cup N(T)$ (`strictMutator_parityOn_halts`).
   - Compilation of any $g$-generation evolutionary trajectory with neighborhood size $\le p$ into a `Cslib.MachineLearning.StatisticalQuery.Algorithm` making at most $g(p + 1)$ queries (`evolveSQ`, `isQueryBounded_evolveSQ`), establishing learnability transfers to SQ and PAC learning (`evolveSQ_learnsStateless`, `evolveSQ_isPACLearnerFor`) and the universal representation-independent exponential lower bound $2^n \le \frac{g(p + 1)}{\tau^2} + \frac{1}{(1 - \varepsilon)^2}$ for evolving `parityClass n` (`parity_evolvability_sq_lower_bound`).

4. **Constraint tradeoffs, neutral plateaus, and majority distribution sensitivity (`ConstraintsAndDistributions.lean`)**:
   - Universal $\lfloor 2 / t \rfloor$ step bound for any strictly beneficial trajectory (`strictlyBeneficial_chain_bound`), and implication plus strict separation on `BitString 5` between arbitrary-initialization and fixed-initialization evolvability (`isFixedInitEvolvableAt_of_isEvolvableAt`, `exists_fixedInitEvolvable_not_arbitraryEvolvable`).
   - Exact fitness invariance of inactive polarity flips (`perf_generalConjunction_flipPolarity_of_notMem`) and conflicting-literal correlation collapse (`perf_uniformDist_generalConjunction_of_conflict`) in `generalConjunction`, yielding a strict probability-$1$ separation between neutral-permitting evolution (converging to $\mathrm{Perf} = 1$ in $2$ steps) and strictly beneficial evolution (halting at $\mathrm{Perf} = 0$ for all $g$) for every $n \ge 2$ and specifically at $n = 10$ (`generalConjunction_neutral_vs_strict_separation`, `generalConjunction_plateau_separation_n10`).
   - Coordinate-permutation invariance of equal-size $k$-subset majority hypotheses under exchangeable distributions (`perf_majority_majorityOn_eq_of_card_eq`) and concrete distributional sensitivity of $3$-subset majority on `BitString 5` across full-support product Bernoulli distributions relative to the $0.95$ validation threshold (`majority_distribution_sensitivity_n5`).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_18666/Defs.lean` | `boolSign`, `perf`, `empiricalPerf`, `perfQuery`, `beneficialSet`, `neutralSet`, `mutatorStepPMF`, `strictMutatorStepPMF`, `evolveMarkov`, `EvolutionarySystem`, six Boolean function classes, and input distributions |
| `Papers/arxiv_2507_18666/MonotoneEvolvability.lean` | Closed-form correlation, plateau-free local neighborhood gains, and strictly beneficial evolvability of monotone conjunctions and monotone disjunctions |
| `Papers/arxiv_2507_18666/ParityLowerBound.lean` | Parity orthogonality plateau, SQ and PAC simulation of bounded-neighborhood evolution, and exponential lower bound for parity evolvability |
| `Papers/arxiv_2507_18666/ConstraintsAndDistributions.lean` | Strictly beneficial step bound, fixed vs. arbitrary initialization, general-conjunction neutral plateau separation, and `k`-subset majority symmetry and distribution sensitivity |
| `Papers/arxiv_2507_18666.lean` | Top-level re-export umbrella `Papers.arxiv_2507_18666` |
