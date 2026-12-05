# Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition

Lean 4 formalization of the information-theoretic definitions, loss functions, re-balancing
derivations, and representation compactness metrics from Yifan Lan, Xin Cai, Jun Cheng, and
Shan Tan, *Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
(`arXiv:2509.01804v1`).

## Formalization Notes

1. **Intermediate equivalence in the proof of Theorem 3.2** (`main.tex`,
   Section 3.2, Proof of Theorem 3.2, line 170):
   - *Source statement*: After writing the chain-rule decomposition
     $I(v; z) = I(z; y) + I(v; z \mid y)$ (`Eq. (16)`), the proof states that minimizing
     $I(v; z \mid y)$ is equivalent to minimizing $|I(v; y) - I(z; y)|$.
   - *Mathematical analysis*: Under the Markov chain $Y \leftrightarrow V \leftrightarrow Z$
     ($I(Y; Z \mid V) = 0$), the chain rule of mutual information gives two distinct exact
     identities:
     $$I(V; Z \mid Y) = I(V; Z) - I(Z; Y), \qquad |I(V; Y) - I(Z; Y)| = I(V; Y) - I(Z; Y) = I(V; Y \mid Z) = H(Y \mid Z) - H(Y \mid V).$$
     Thus $|I(V; Y) - I(Z; Y)|$ equals $I(V; Y \mid Z) = H(Y \mid Z) - H(Y \mid V)$ (which matches
     line 234 of `main.tex`), whereas $I(V; Z \mid Y)$ differs from $|I(V; Y) - I(Z; Y)|$ by
     $I(V; Z) - I(V; Y)$ whenever $I(V; Z) \ne I(V; Y)$.
   - *Counterexample & formalization*: On `Bool × Bool` equipped with the uniform product
     measure, taking $Y = V = b_1$ and $Z = b_2$ satisfies the Markov chain
     $Y \leftrightarrow V \leftrightarrow Z$ with $I(V; Z \mid Y) = 0$ while
     $|I(V; Y) - I(Z; Y)| = \log 2 \ne 0$
     (`Papers.arxiv_2509_01804.exists_markov_chain_condMutualInfo_ne_abs_diff` in
     `Papers/arxiv_2509_01804/InformationBottleneck.lean`). In `Theorem 3.2`
     (`Papers.arxiv_2509_01804.ib_objective_decomposition`), we formalize both the exact
     chain-rule identity $I(V; Z) = I(Z; Y) + I(V; Z \mid Y)$ and the exact sufficiency-gap
     identity $|I(V; Y) - I(Z; Y)| = I(X; Y) - I(Z; Y) = H(Y \mid Z) - H(Y \mid V)$.

## Source & Attribution

- **Title**: *Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
- **Author(s)**: Yifan Lan, Xin Cai, Jun Cheng, Shan Tan
- **Copyright**: Copyright © 2025 Yifan Lan, Xin Cai, Jun Cheng, Shan Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01804 (`arXiv:2509.01804v1`); arXiv cs.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Information Bottleneck objective (`Eq. (1)`), Variational Information Bottleneck upper bounds
    (`Eqs. (14)–(15)`), encoder sufficiency (`Assumption 3.1`), chain-rule decomposition and
    three sub-optimization objectives (`Theorem 3.2`, `Eq. (16)`), and the Data Processing
    Inequality across multi-stage representations (`Theorem 3.3`).
  - Long-tailed training class priors, uniform test class priors, dataset imbalance factor
    (`Section 3.1`, `Section 4.1`), the Bayes re-balancing derivation (`Appendix A`,
    `Eqs. (17)–(22)`), balanced softmax distribution and logit-adjustment equivalence
    (`Appendix J`), and inverse-frequency class re-balancing weights (`Eq. (20)`).
  - Balanced Softmax Cross-Entropy Loss (`BSCLoss`, `Eqs. (23)–(24)`), temperature-scaled
    Variational Self-Distillation Loss (`VSDLoss`, `Eq. (8)`), Balanced Information Bottleneck
    (`BIB`, `Eq. (25)`), Mixture of Balanced Information Bottlenecks (`MBIB`, `Eqs. (26)–(27)`),
    its degeneration to `BIB` at $a = b = 0$, and alternative multi-BIB architectures (`SE-MBIB`,
    `ALL-MBIB`, `Section 5`, `Figure 8`).
  - Per-class mean positive posterior probability (`Section 4.5`, `Eq. (10)`) and Euclidean
    intra-class / inter-class compactness metrics $D_{\mathrm{Intra}}$, $D_{\mathrm{Inter}}$, and
    $\rho$ (`Section 4.6`, `Eqs. (11)–(13)`).
- **Out of scope**: Empirical benchmark tables, training hyperparameters, and t-SNE plots in
  `Section 4` and `Appendices B–J` report experimental results rather than mathematical theorems
  and are not formalized.

## Module Map

- `Papers/arxiv_2509_01804.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2509_01804/InformationBottleneck.lean`: Information Bottleneck objective,
  variational upper bounds, `Assumption 3.1`, `Theorem 3.2`, `Theorem 3.3` (Data Processing
  Inequality), and finite probability space witnesses.
- `Papers/arxiv_2509_01804/Rebalancing.lean`: long-tailed and uniform class priors, imbalance
  factor, `Appendix A` Bayes re-balancing proof, balanced softmax, and inverse-frequency
  class weights.
- `Papers/arxiv_2509_01804/Objectives.lean`: `BSCLoss`, temperature-scaled `VSDLoss`, `BIB`,
  `MBIB`, and alternative multi-BIB objectives (`SE-MBIB` and `ALL-MBIB`).
- `Papers/arxiv_2509_01804/RepresentationMetrics.lean`: mean positive posterior calibration
  metric and Euclidean representation compactness ratio $\rho = D_{\mathrm{Intra}} /
  D_{\mathrm{Inter}}$ with translation and orthogonal-isometry invariance.
