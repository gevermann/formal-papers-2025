# Batch Normalization Does Not Improve Initialization

Formalization in Lean 4 of Joris Dannemann and Gero Junike, *Batch normalization does not improve initialization* (`arXiv:2502.17913v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies and typographical notes were identified while formalizing Joris Dannemann and Gero Junike, *Batch normalization does not improve initialization* (`arXiv:2502.17913v1`, `NN_BA_v6.tex`):

1. **Identity-recovery shift parameter in Remark 2.7 (`NN_BA_v6.tex:213`)**:
   - **Source statement**: Remark 2.7 states that in the batch normalization transform $\widehat{z}_{jm} = \gamma_j \frac{z_{jm} - \mu_j}{\sigma_j} + \beta_j$, *"If $\gamma_j = \sigma_j$ and $\beta_j = \frac{\mu_j}{\sigma_j}$ then $\widehat{\mathbb{Z}}_l = \mathbb{Z}_l$"*, citing Ioffe and Szegedy (2015, Section 3, p. 3).
   - **Note**: Substituting $\gamma_j = \sigma_j$ and $\beta_j = \frac{\mu_j}{\sigma_j}$ (when $\sigma_j \neq 0$) gives $\widehat{z}_{jm} = z_{jm} - \mu_j + \frac{\mu_j}{\sigma_j}$, which differs from $z_{jm}$ whenever $\mu_j \neq 0$ and $\sigma_j \neq 1$. For instance, on the $1 \times 2$ matrix $Z = \begin{pmatrix} 1 & 5 \end{pmatrix}$ (`errataWitnessMatrix` in `Papers/arxiv-2502.17913/Errata.lean`), $\mu_1 = 3$ and $\sigma_1 = 2$, yielding $\widehat{z}_{11} = -\frac{1}{2} \neq 1$ (`remark_identity_recovery_literal_fails`).
   - **Formalization**: As stated in Ioffe and Szegedy (2015, Section 3), the identity-recovery choice when $\sigma_j \neq 0$ for every channel $j$ is $\gamma_j = \sigma_j$ and $\beta_j = \mu_j$, which satisfies $\widehat{\mathbb{Z}}_l = \mathbb{Z}_l$ (`batchNormTransform_eq_self_of_std_mean`).

2. **Minor typographical and numerical-display notes in Example 3.2 (`NN_BA_v6.tex:266, 309`)**:
   - On line 266, the three target values are printed as $\bar{y}^{(1)} = 2$, $\bar{y}^{(1)} = 5$, $\bar{y}^{(1)} = 13$, where the second and third superscripts are typographical slips for $\bar{y}^{(2)} = 5$ and $\bar{y}^{(3)} = 13$, as confirmed immediately on line 268 by $\bar{y}^{(i)} = (\bar{x}_1^{(i)})^2 + (\bar{x}_2^{(i)})^2$.
   - On line 309, the gradient of $\widehat{\mathcal{C}}$ at $W^* = (1, 3)$ is written as $(-0.34, 0.11)$, which is a two-decimal rounding of the exact gradient $\left(-\frac{108}{37\sqrt{74}}, \frac{36}{37\sqrt{74}}\right) \approx (-0.339317, 0.113106)$ (`hasGradientAt_bnCost_w0` and `bnCost_grad_w0_ne_zero_and_approx` in `Papers/arxiv-2502.17913/Counterexample.lean`).

## Source & Attribution

- **Title**: *Batch normalization does not improve initialization*
- **Author(s)**: Joris Dannemann, Gero Junike
- **Copyright**: Copyright © 2025 Joris Dannemann, Gero Junike (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17913 (`arXiv:2502.17913v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, constructions, examples, remarks, and counterexample arguments in `arXiv:2502.17913v1` (`NN_BA_v6.tex`) under standard Lean axioms:

1. **Neural networks and batch normalization (`Papers/arxiv-2502.17913/NeuralNetBatchNorm.lean`)**:
   - Activation functions (`ActivationFunction`) and the standard examples (`identityActivation`, `sigmoidActivation`, `tanhActivation`, `reluActivation`).
   - Neurons (`Neuron`), layers (`Layer`), the linear matrix layer special case (`Layer.ofWeightMatrix`) bridging to `NeuralNetwork.AffineLayer`, multi-layer feedforward neural networks (`FeedforwardNN`), and empirical mean squared error loss (`empiricalMSELoss`).
   - Per-channel batch mean (`batchRowMean`), batch standard deviation (`batchRowStd`), and the batch normalization transform (`batchNormTransform`), together with its output moment identities and invariance under positive scalar multiplication (`batchNormTransform_smul_of_pos`).

2. **Counterexample to Santurkar et al. (2018, Lemma 4.5) (`Papers/arxiv-2502.17913/Counterexample.lean`)**:
   - Column-wise Euclidean matrix inner product (`matrixColInner`) and squared norm (`matrixColNormSq`), and the formal statement of the initialization inequality from Santurkar et al. (2018, Lemma 4.5) (`SanturkarInitBound`, `SanturkarLemma45Statement`).
   - Construction of the three-sample dataset `((1, 1), 2)`, `((1, 2), 5)`, `((2, 3), 13)` (`exampleSamples`) and the single-neuron linear and batch-normalized networks (`stdPred`, `bnPred`) initialized at `W_0 = (1, 3)` (`w0`).
   - Proof that `W^* = (1, 3)` is the unique global and local minimizer of the standard squared-error cost `stdCost` (`isLocalMin_stdCost_w0`, `eq_w0_of_isLocalMin_stdCost`, with minimum value `12`), whereas the gradient of the batch-normalized cost `bnCost` at `(1, 3)` is `(-108 / (37 √74), 36 / (37 √74)) ≠ (0, 0)` (approximated numerically by `(-0.34, 0.11)`), so `(1, 3)` is not a local minimum of `bnCost` (`hasGradientAt_bnCost_w0`, `not_isLocalMin_bnCost_w0`).
   - Proof that every `(w_1, w_2)` with `w_1 > 0` and `3 w_1 = 5 w_2` attains the global minimum `201 - 2 √194` of `bnCost` on `ℝ^2 \ {0}` and is a local minimum (`isLocalMin_bnCost_of_ray`), establishing nonemptiness of the batch-normalized local-minima set (`bnCost_has_local_min`) and providing counterexamples to Santurkar et al. (2018, Lemma 4.5) (`not_santurkarInitBound_at_example`, `not_santurkarLemma45`) as well as the local-optimum preservation step in its proof (`santurkar_proof_claim_false`).

3. **Source discrepancies and repairs (`Papers/arxiv-2502.17913/Errata.lean` and `## Formalization Notes`)**:
   - Verification of the identity-recovery parameter discrepancy in Remark 2.7 (`remark_identity_recovery_literal_fails`) and proof of the corrected identity-recovery formula (`batchNormTransform_eq_self_of_std_mean`).
