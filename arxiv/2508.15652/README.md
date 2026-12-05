# Understanding Action Effects through Instrumental Empowerment in Multi-Agent Reinforcement Learning

Lean 4 formalization of the mathematical models, action-attribution definitions, and theoretical propositions in *Understanding Action Effects through Instrumental Empowerment in Multi-Agent Reinforcement Learning* (`arXiv:2508.15652v1`).

## Formalization Notes

The notes below record minor mathematical discrepancies identified in the compiled LaTeX source of Ardian Selmonaj, Miroslav Štrupl, Oleg Szehr, and Alessandro Antonucci, *Understanding Action Effects through Instrumental Empowerment in Multi-Agent Reinforcement Learning*, `arXiv:2508.15652v1` (`main.tex`), together with the corresponding Lean 4 counterexamples and amended formulations.

### 1. Truncated Upper Limit in the SVMG Transition Decomposition (Section 4.1, Assumption 4 / Eq. (3))

- **Source statement**: Equation (3) (`main.tex`, line 389) writes the marginalization of the single-agent sub-step kernels $P^{\sigma(k)}$ over intermediate states $\mathbf{s} = (s_{t,(1)}, \dots, s_{t,(n-1)})$ with boundary conditions $s_{t,(0)} = s_t$ and $s_{t,(n)} = s_{t+1}$ as
  $$P(s_{t+1} \mid s_t, \boldsymbol{a}_t) = \mathbb{E}_{\sigma} \sum_{\mathbf{s}} \prod_{k=1}^{n-1} P^{\sigma(k)}\left(s_{t,(k)} \mid s_{t,(k-1)}, a_t^{\sigma(k)}\right).$$
- **Note**: The upper limit of the product is written as $n - 1$ instead of $n$, omitting the $k = n$ transition factor $P^{\sigma(n)}(s_{t,(n)} \mid s_{t,(n-1)}, a_t^{\sigma(n)})$ that governs the final player's action $a_t^{\sigma(n)}$ and connects $s_{t,(n-1)}$ to $s_{t,(n)} = s_{t+1}$. Without the $k = n$ factor, the right-hand side is independent of $s_{t+1}$ and $a_t^{\sigma(n)}$.
- **Counterexample and formalization**: In [`CharacteristicAndEmpowerment.lean`](Papers/arxiv_2508_15652/CharacteristicAndEmpowerment.lean), `errata_mg_decomposition_truncated_product_ne` exhibits a two-player deterministic Markov game on Boolean local states where each player flips its bit: the truncated product up to $n - 1 = 1$ evaluates to $1$ on an unreachable target state, whereas the full $n$-factor product evaluates to $0$. In [`GameModel.lean`](Papers/arxiv_2508_15652/GameModel.lean), `orderedStepChain` and `orderedStepChain_apply_eq_prod` take the full $n$-step product over all $k \in \{0, \dots, n-1\}$.

### 2. Realization-Level vs. Policy-Averaged Mutual Information in Proposition 2 (Section 4.4 & Appendix B.2, Eqs. (17)–(19))

- **Source statement**: Proposition 2 (`main.tex`, lines 580–584 and lines 1554–1564) evaluates the entropy-based marginal contribution $\Delta \nu_p$ at a realized intermediate state transition $s_{t,(k-1)} \to s_{t,(k)}$ induced by a fixed action $a_t^i$ and equates it to the conditional mutual information $\sum_{j \in \mathcal{C}_\sigma^i} \mathrm{I}(A_{t,(k)}^j ; a_t^i \mid s_{t,(k-1)})$.
- **Note**: Conditional mutual information $\mathrm{I}(A_{t,(k)}^j ; A_t^i \mid S_{t,(k-1)} = s_{t,(k-1)}) = H(A_{t,(k)}^j \mid s_{t,(k-1)}) - \mathbb{E}_{a^i \sim \pi^i(\cdot \mid s_{t,(k-1)})}[H(A_{t,(k)}^j \mid s_{t,(k-1)}, A_t^i = a^i)]$ is an expectation over the acting player's action distribution $\pi^i(\cdot \mid s_{t,(k-1)})$, whereas for a single fixed action realization $a_t^i$, the sample-level difference $H(A_{t,(k)}^j \mid s_{t,(k-1)}) - H(A_{t,(k)}^j \mid s_{t,(k-1)}, A_t^i = a_t^i)$ depends on $a_t^i$ and can even be negative when $a_t^i$ increases co-player entropy.
- **Counterexample and formalization**: In [`CharacteristicAndEmpowerment.lean`](Papers/arxiv_2508_15652/CharacteristicAndEmpowerment.lean), `errata_pointwise_entropy_diff_ne_mutual_info` constructs a two-player Boolean channel where $a_0 = \mathrm{false}$ leaves player $1$ uniform while $a_0 = \mathrm{true}$ makes player $1$ deterministic, showing that the fixed-action entropy difference at $a_0 = \mathrm{false}$ differs from the conditional mutual information. Both levels are formalized in [`CharacteristicAndEmpowerment.lean`](Papers/arxiv_2508_15652/CharacteristicAndEmpowerment.lean): `marginal_charPeak_eq_sum_pointwise_entropy_diff` proves the exact realization-level entropy reduction formula, and `expected_marginal_charPeak_eq_sum_mutualInfo` together with `expected_marginal_charPeak_eq_sum_instrumentalEmpowerment` prove the conditional mutual information and instrumental empowerment identities upon averaging over $a_t^i \sim \pi^i(\cdot \mid s_{t,(k-1)})$.

## Source & Attribution

- **Title**: *Understanding Action Effects through Instrumental Empowerment in Multi-Agent Reinforcement Learning*
- **Author(s)**: Ardian Selmonaj, Miroslav Strupl, Oleg Szehr, Alessandro Antonucci
- **Copyright**: Copyright © 2025 Ardian Selmonaj, Miroslav Strupl, Oleg Szehr, Alessandro Antonucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15652 (`arXiv:2508.15652v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, Shapley value axioms, and Propositions 1–3 from Sections 3–4 and Appendices A–B of `arXiv:2508.15652v1` (along with a concrete domain witness for the two-player lock-and-key environment of Figure 1) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and `PaperLib` carriers for probability mass functions, Shannon entropy, Jensen–Shannon divergence, channel mutual information, and coalitional Shapley values. Section 5 consists of empirical multi-agent reinforcement learning simulation benchmarks (Level-Based Foraging, Multi-Particle Environment Tag, and Google Research Football) rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2508_15652.lean`](Papers/arxiv_2508_15652/): Root export module importing all paper components.
- [`Papers/arxiv_2508_15652/GameModel.lean`](Papers/arxiv_2508_15652/GameModel.lean): Simultaneous-move Markov Games (`MarkovGame`), joint product policies (`jointPolicy`), discounted state value functions (`valueFunction`), game categories (`IsCooperativeGame`, `IsCompetitiveGame`, `IsMixedMotiveGame`), Sequential Value Markov Games (`SequentialValueMarkovGame`), intermediate state updates (`intermediateState`), and kernel decompositions (`IsSVMGDecomposition`).
- [`Papers/arxiv_2508_15652/ActionAttribution.lean`](Papers/arxiv_2508_15652/ActionAttribution.lean): Partial feature observations (`partialObservation`), coalitional Shapley values (`paperShapleyValue`) and the four Shapley axioms (efficiency, symmetry, additivity, dummy player), succeeding-agent coalitions (`succeedingCoalition`), active permutation sets (`activeOrders`, with exact cardinality $|\Sigma^i_+| = n! - (n-1)!$), sub-step marginal contributions (`marginalContribution`), Intended Cooperation Values (`intendedCooperationValue`), and unbiasedness of the Monte Carlo estimator (`mcIntendedCooperationValue`).
- [`Papers/arxiv_2508_15652/CharacteristicAndEmpowerment.lean`](Papers/arxiv_2508_15652/CharacteristicAndEmpowerment.lean): Value-based ($\nu_v$), peak-based ($\nu_p$), and consensus/dissimilarity ($\nu_{co}, \nu_{cs}, \nu_c, \nu_{do}, \nu_{ds}, \nu_d$) characteristic functions, advantage and sampled advantage functions ($\boldsymbol{\Lambda}^j, \hat{\boldsymbol{\Lambda}}^j$), instrumental empowerment ($\mathcal{E}^j$), Propositions 1–3, the two-player lock-and-key domain witness, and formalization notes counterexamples.
- `## Formalization Notes`: Formalization notes on minor formula discrepancies in `arXiv:2508.15652v1`.
