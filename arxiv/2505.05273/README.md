# A Connection Between Learning to Reject and Bhattacharyya Divergences (`arXiv:2505.05273v1`)

Lean 4 formalization of Alexander Soen, *"A Connection Between Learning to Reject and Bhattacharyya Divergences"* (`arXiv:2505.05273v1`).

## Formalization Notes

1. **Sign discrepancy in Remark 1, Eq. (15) (`sections/bhatta.tex`, lines 39–55)**:
   The preprint states that evaluating the post-hoc rejection risk (Eq. 2) at the modified log-loss $\tilde{\ell}_{\log}(y, h(x)) = -\log \eta_y(x) + \log \eta^\star_y(x)$ yields
   $$\mathbb{E}_{(X, Y) \sim P}\big[(1 - r(X))\,\ell_{\log}(Y, h(X)) + r(X)\,\ell_{\log}(Y, h^\star(X))\big] + c\,P[r(X) = 1] + \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))].$$
   Because $\mathbb{E}_{Y \sim \eta^\star(x)}[\tilde{\ell}_{\log}(Y, h(x))] = \mathbb{E}_{Y \sim \eta^\star(x)}[\ell_{\log}(Y, h(x))] - H(\eta^\star(x))$ and $\mathbb{E}_{Y \sim \eta^\star(x)}[\ell_{\log}(Y, h^\star(x))] = H(\eta^\star(x))$, expanding $(1 - r(x))\,\mathbb{E}[\tilde{\ell}_{\log}] + c\,r(x)$ produces **$- \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$** rather than $+ \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$.
   - **Counterexample**: `Papers.arxiv_2505_05273.modifiedLogLoss_plus_entropy_counterexample` (`Papers/arxiv_2505_05273/Bhattacharyya.lean`) instantiates $\mathcal{X} = \mathrm{Unit}$, $\mathcal{Y} = \mathrm{Fin}\,2$, $P_{\mathrm{x}} = \delta_{()}$, $\eta^\star(()) = (1/2, 1/2)$, $h(()) = 0$, $c = 0$, and $r(()) = \mathrm{true}$, where the true rejection risk under $\tilde{\ell}_{\log}$ is $0$ whereas the printed expression with $+ \mathbb{E}[H(\eta^\star(X))]$ equals $2\log 2 > 0$.
   - **Formalization**: `Papers.arxiv_2505_05273.rejectionRisk_modifiedLogLoss_eq` proves the exact identity with $- \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$.

2. **Inequality direction typo in Section 2 prose (`sections/classical.tex`, line 76)**:
   The prose summary writes $r^{\mathrm{(dr)}}(x; \tau) \coloneqq \llbracket \rho(x) \ge \tau \rrbracket$ with $\ge$, whereas Eq. (4) (`sections/intro.tex`, line 67) defines $r^{\mathrm{(dr)}}(x; \tau) = \llbracket \rho(x) \le \tau \rrbracket$ and Theorem 3 uses $\le$ because $z \mapsto \exp(-z / \lambda)$ is antitone for $\lambda > 0$.
   - **Formalization**: `Papers.arxiv_2505_05273.marginalDRRejector` uses `thresholdRejector` ($\le \tau$), matching Eq. (4) and Theorem 3 (`marginalDRRejector_eq_chowsRule_of_threshold`).

3. **Missing minus sign in intermediate step of Corollary 1 proof (`appendix/proof-connect-kl.tex`, line 49)**:
   When multiplying $-\lambda^{-1}\mathrm{KL}(\eta^\star(x) \Vert \eta(x)) \le \log(Z\,\tau)$ by $-\lambda < 0$, line 49 writes $\mathrm{KL}(\eta^\star(x) \Vert \eta(x)) \ge \lambda \cdot \log(Z\,\tau)$, omitting the minus sign on the right-hand side, whereas the statement of Corollary 1 (`sections/bhatta.tex`, line 99) correctly specifies $\kappa = -\lambda \cdot \log(Z\,\tau)$.
   - **Formalization**: `Papers.arxiv_2505_05273.marginalDRRejector_modifiedLogLoss_eq_klDiv` proves the exact equivalence with threshold $-\lambda \log(Z\,\tau)$.

## Source & Attribution

- **Title**: *A Connection Between Learning to Reject and Bhattacharyya Divergences*
- **Author(s)**: Alexander Soen
- **Copyright**: Copyright © 2025 Alexander Soen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05273 (`arXiv:2505.05273v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib.InformationTheory.Renyi.SkewedBhattacharyya`** (`PaperLib/InformationTheory/Renyi/SkewedBhattacharyya.lean`): paper-independent definitions and properties of the skewed Bhattacharyya coefficient $C_\beta(\mu \Vert \nu)$ and divergence $\mathcal{B}_\beta(\mu \Vert \nu) = -\log C_\beta(\mu \Vert \nu)$ for $\beta \in (0, 1)$, PMF specialization on finite alphabets, symmetry $C_{1-\beta}(p \Vert q) = C_\beta(q \Vert p)$, Jensen–Rényi upper bound $\mathcal{B}_\beta(p \Vert q) \le (1 - \beta)\,D_{\mathrm{KL}}(p \Vert q)$, and strict-inequality witness on `Bool`.
- **`Papers.arxiv_2505_05273.Basic`** (`Papers/arxiv_2505_05273/Basic.lean`): combined abstaining classifiers `combinedModel`, Iverson brackets and threshold rejectors (`thresholdRejector`, `upperThresholdRejector`), `softmax`, `modelPosterior`, `argmaxPredictor`, `logLoss`, `shannonEntropy`, `pmfKLDiv`, disintegrated joint measure `jointMeasure`, `condRisk`, and `rejectionRisk`.
- **`Papers.arxiv_2505_05273.Classical`** (`Papers/arxiv_2505_05273/Classical.lean`): Chow's optimal post-hoc rejection rule (`chowsRule`, `chowsRule_optimal`, Theorem 1), log-loss KL-threshold specialization (`chowsRule_logLoss_eq`, Example 1), marginal KL-regularized ideal distribution and density ratio via exponential tilting (`marginalIdealDist`, `marginalDensityRatio`, `rnDeriv_marginalIdealDist`, `marginalKLObj_min_le`, `marginalKLObj_eq_iff`, Theorem 2), and exact equivalence with Chow's rule (`exists_threshold_marginalDRRejector_eq_chowsRule`, Theorem 3).
- **`Papers.arxiv_2505_05273.Joint`** (`Papers/arxiv_2505_05273/Joint.lean`): joint KL-regularized ideal distribution and marginalized density ratio (`jointIdealDist`, `jointIdealMarginal`, `jointDensityRatio`, `rnDeriv_jointIdealMarginal`, `jointKLObj_min_le`, `jointKLObj_eq_iff`, Theorem 4) and Jensen comparison proving $Z\,\rho(x) \le Z_{\mathrm{j}}\,\rho_{\mathrm{j}}(x)$, $Z / Z_{\mathrm{j}} \le 1$, and $r_{\mathrm{j}}^{\mathrm{(dr)}}(x; (Z/Z_{\mathrm{j}})\tau) \le r^{\mathrm{(dr)}}(x; \tau)$ (`mul_marginalDensityRatio_le_mul_jointDensityRatio`, `div_jointPartition_le_one`, `jointDRRejector_le_marginalDRRejector`, Lemma 1).
- **`Papers.arxiv_2505_05273.Bhattacharyya`** (`Papers/arxiv_2505_05273/Bhattacharyya.lean`): modified log-loss (`modifiedLogLoss`, Eq. 14), repaired model-cascade risk decomposition (`rejectionRisk_modifiedLogLoss_eq`, Remark 1 / Eq. 15) with concrete counterexample disproving the sign discrepancy in the preprint (`modifiedLogLoss_plus_entropy_counterexample`), skewed Bhattacharyya representation of the joint ideal density-ratio rejector (`jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff`, `jointDRRejector_modifiedLogLoss_eq_bhattaDiv`, Theorem 5), constant-threshold KL representation of the marginal rejector (`marginalDRRejector_modifiedLogLoss_eq_klDiv`, Corollary 1), normalization-free Bhattacharyya–KL rejector ordering (`bhattaDiv_le_inv_mul_klDiv`, `jointDRRejector_le_marginalDRRejector_bhatta_kl`, Lemma 2), and concrete non-vacuity witness on `Bool × Fin 2` (`exists_nontrivial_rejection_bhatta_strict_lt_kl`).
- **`Papers.arxiv_2505_05273`** (`Papers/arxiv_2505_05273.lean`): root umbrella module re-exporting `Basic`, `Classical`, `Joint`, and `Bhattacharyya`.

## Scope

- Every numbered definition, lemma, proposition, theorem, and corollary in the compiled source (Sections 1–4 and Appendices A–E of `arXiv:2505.05273v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Three minor sign/inequality errors in the preprint source are documented with counterexamples and repairs in `## Formalization Notes`.
