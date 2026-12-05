# Decentralized Fairness-Aware Multi-Task Federated Learning for VR Network (`arXiv:2512.02513v1`)

Lean 4 formalization of the mathematical definitions, PAC generalization theorem, and DMTFL optimization algorithm from Krishnendu S. Tharakan and Carlo Fischione, *Decentralized Fairness Aware Multi Task Federated Learning for VR Network* (`arXiv:2512.02513v1`). All declarations live inside `namespace Papers.arxiv_2512_02513` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical, notational, and formalization details identified while formalizing Krishnendu S. Tharakan and Carlo Fischione, *Decentralized Fairness Aware Multi Task Federated Learning for VR Network* (`arXiv:2512.02513v1`, `main.tex`).

### 1. Cross-BS Loss and Sample Indexing Orientation

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section II Eq. (3) (line 191) and Section III Definition 1 (lines 222–223) vs. Appendix A (lines 420–485).
- **Observation**: In Eq. (3), the empirical neighbor-weighted objective is written as
  $$\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(\bm{\mathcal{D}}) = \sum_{b=1}^B w_b \sum_{i=1}^B \alpha_{b,i} \widehat{\mathcal{L}}_b(\bm{\phi}_i, \mathcal{D}_b)$$
  (evaluating neighbor $i$'s model $\bm{\phi}_i$ on base station $b$'s sample $\mathcal{D}_b$), and Definition 1 writes sample indices $m_b, (x_{b,j}, y_{b,j})$ and Rademacher signs $\sigma_{bi,j}$. In Appendix A (lines 420–485), the decomposition adds and subtracts $\theta_{\Phi, \mathbf{w}, \bm{\alpha}} = \sum_{b=1}^B \sum_{i=1}^B w_b \alpha_{b,i} \mathcal{L}_i(\bm{\phi}_b)$ (evaluating base station $b$'s model $\bm{\phi}_b$ on neighbor $i$'s distribution $\mathcal{D}_i$ and sample $S_i$ of size $m_i$, with one Rademacher sign $\sigma_{i,j}$ per sample $(i, j)$) so that $\mathcal{L}_b(\bm{\phi}_b) - \mathcal{L}_i(\bm{\phi}_b)$ compares the same strategy $\bm{\phi}_b$ across two distributions and is bounded by $v_{b,i} = \sup_{\bm{\phi}} |\mathcal{L}_b(\bm{\phi}) - \mathcal{L}_i(\bm{\phi})|$.
- **Formalization**: Both empirical forms are defined in `Papers/arxiv_2512_02513/Defs.lean` (`empWeightedCrossLoss` and `empLocalWeightedLoss`), and the generalization analysis uses `weightedCrossLoss` and `empWeightedCrossLoss` aligned with Appendix A.

### 2. McDiarmid Bounded-Differences Variance Sum in Theorem 1 and Appendix A

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section III Theorem 1 Eq. (4) (lines 264–268) and Appendix A (lines 449, 455, 499).
- **Observation**: Across the $B$ independent local datasets $S_1, \ldots, S_B$ with $|S_i| = m_i$, there are $\sum_{i=1}^B m_i$ independent sample points. Replacing a single sample $(x_{i,j}, y_{i,j}) \in S_i$ changes $\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) = \sum_{b=1}^B \sum_{i=1}^B w_b \alpha_{b,i} \widehat{\mathcal{L}}(\bm{\phi}_b, S_i)$ by at most $\frac{H}{m_i} \sum_{b=1}^B w_b \alpha_{b,i}$. Summing the squared bounded differences over all $i \in \{1, \ldots, B\}$ and $j \in \{1, \ldots, m_i\}$ yields
  $$\sum_{i=1}^B \sum_{j=1}^{m_i} \left(\frac{H}{m_i} \sum_{b=1}^B w_b \alpha_{b,i}\right)^2 = H^2 \sum_{i=1}^B \frac{1}{m_i} \left(\sum_{b=1}^B w_b \alpha_{b,i}\right)^2.$$
  By contrast, Eq. (4) writes $\sum_{b=1}^B \sum_{i=1}^B (w_b \alpha_{b,i} / m_b)^2$ and Appendix A (lines 455, 499) writes $\sum_{i=1}^B (\sum_{b=1}^B w_b \alpha_{b,i} / m_i)^2$, omitting the factor $m_i$ from summing over the $m_i$ samples at base station $i$ (and in Eq. (4) indexing sample size by $m_b$ rather than $m_i$).
- **Counterexample & Formalization**: `Papers/arxiv_2512_02513/Defs.lean` defines both the corrected penalty `pacPenalty` and the literal Eq. (4) penalty `pacPenaltyLiteral`. In `Papers/arxiv_2512_02513/PacBound.lean`, `exists_pacPenaltyLiteral_lt_pacPenalty` constructs an explicit concrete instance ($B = 2$, $m_1 = m_2 = 10$, $H = 1$, $\epsilon = \delta = 1/2$, $\mathbf{w} = (1/2, 1/2)$, $\alpha_{b,i} = 1/2$, $v = 0$) where `pacPenaltyLiteral` is strictly smaller than `pacPenalty`.

### 3. Cover-Center vs. Arbitrary $\mathbf{w} \in \Lambda$ Variance Evaluation in the $\ell_1$-Cover Union Bound

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section III Theorem 1 (lines 261–270) and Appendix A (lines 457–462).
- **Observation**: In Appendix A (line 457), the union bound over the minimum $\ell_1$ $\epsilon$-cover $\Lambda_\epsilon$ applies McDiarmid's concentration inequality at each cover center $\mathbf{w}' \in \Lambda_\epsilon$, producing the variance factor $\sum_{i=1}^B m_i^{-1} (\sum_b w'_b \alpha_{b,i})^2$, and then transfers the empirical-minus-population loss from $\mathbf{w}'$ to any $\mathbf{w} \in \Lambda$ with $\|\mathbf{w} - \mathbf{w}'\|_1 < \epsilon$ via
  $$\big|(\theta_{\Phi, \mathbf{w}, \bm{\alpha}} - \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}) - (\theta_{\Phi, \mathbf{w}', \bm{\alpha}} - \widehat{\theta}_{\Phi, \mathbf{w}', \bm{\alpha}})\big| \le H \|\mathbf{w} - \mathbf{w}'\|_1 < H\epsilon \le H B \epsilon \quad (B \ge 1).$$
  Evaluating the McDiarmid variance factor at $\mathbf{w}$ rather than at the cover center $\mathbf{w}'$ requires bounding the square-root perturbation between $\mathbf{w}'$ and $\mathbf{w}$, which is absorbed into the $+ H B \epsilon$ slack whenever `hvar` holds: $\sqrt{(\sum_{i=1}^B m_i^{-1}) \epsilon \log(|\Lambda_\epsilon| / \delta)} + 3\epsilon \le B \epsilon$.
- **Feasibility & Formalization**: `Papers/arxiv_2512_02513/PacBound.lean` proves both the unconditional cover-center PAC bound (`dmtfl_pac_bound_cover`, which holds for all $B \ge 1$ with $+ 2 H \epsilon$ cover slack) and the $\mathbf{w}$-evaluated PAC bounds (`dmtfl_pac_bound` and `dmtfl_minimax_pac_bound`) under the explicit variance-stability condition `hvar`. Note that `hvar` is infeasible for $B \le 2$, and is also infeasible for $B = 3$ whenever $\delta < 1$ (since $|\Lambda_\epsilon| \ge 1$ forces $\log(|\Lambda_\epsilon| / \delta) > 0$, making $\sqrt{(\sum_{i=1}^B m_i^{-1}) \epsilon \log(|\Lambda_\epsilon| / \delta)} + 3\epsilon > 3\epsilon$). Accordingly, the concrete multi-BS VR FOV witness `exists_vrFov_dmtfl_pac_witness_three_bs` in `PacBound.lean` is instantiated with $B = 4$ (`Fin 4`) base stations.

### 4. Range and Zero-MSE Boundary of the Base-10 Logarithmic VR FOV Loss

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section II Eq. (1) (line 171) vs. Section III Definition 3 (line 241) and Theorem 1 (line 251).
- **Observation**: Eq. (1) defines $\mathcal{L}_b(\bm{\phi}_b) = \mathbb{E}_{(x,y) \in \mathcal{D}_b} \sum_{f \in \mathcal{F}} \phi_{b,f} \log_{10}(e_{b,f})$ with per-tile MSE $e_{b,f} = (c_{b,f} - y_{b,f})^2$. When $c_{b,f} = y_{b,f}$ ($e_{b,f} = 0$), $\log_{10}(0)$ is undefined in real analysis (totalizing to `0` in Lean's `Real.logb`), and for $0 < e_{b,f} < 1$, $\log_{10}(e_{b,f}) < 0$, whereas Definition 3 and Theorem 1 assume a nonnegative bounded loss $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, H]$.
- **Formalization**: `Defs.lean` defines `vrFovSampleLoss` directly for Eq. (1) and states the general PAC analysis for any loss satisfying `IsBoundedLoss ℓ H`; `PacBound.lean` also defines a shifted nonnegative bounded VR FOV loss `vrFovBoundedLoss` to construct concrete VR FOV witnesses (`exists_vrFov_dmtfl_pac_witness` and `exists_vrFov_dmtfl_pac_witness_three_bs`).

### 5. Countability Hypothesis for Supremum Measurability

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section III Theorem 1 and Appendix A (lines 435–494).
- **Observation**: The empirical process supremum $\Upsilon(S) = \sup_{\Phi \in \mathcal{H}} (\theta_{\Phi, \mathbf{w}, \bm{\alpha}} - \widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S))$ and the Rademacher supremum over $\mathcal{H}$ require measurability of the supremum over $\mathcal{H}$ on the product sample space.
- **Formalization**: `dmtfl_pac_bound_cover`, `dmtfl_pac_bound`, and `dmtfl_minimax_pac_bound` (as well as the supporting lemmas in `Symmetrization.lean`) include `hcount : ℋ.Countable` so that countable suprema of measurable functions are measurable without imposing additional topological or separability assumptions on the parameter space `C`.

### 6. Sweep-Before-Outer-Update Abstraction in `Algorithm.lean`

- **Source location**: `main.tex` (`arXiv:2512.02513v1`), Section III-A Algorithm 1 (lines 300–341).
- **Observation**: In Algorithm 1 of `main.tex`, the inner discrepancy-estimation loop over `i = 1, ..., B` and the outer primal-dual updates for $\bm{\phi}_b^{t+1}$ and $\alpha_b^{t+1}$ are nested inside the loop over `b = 1, ..., B`.
- **Formalization**: In `Papers/arxiv_2512_02513/Algorithm.lean`, `dmtflRound` abstracts one outer iteration by executing the full inner sweep `dmtflInnerSweep` across all pairs `(b, i)` before applying the synchronous outer update `dmtflOuterStep` across all base stations `b`, and leaves the outer objective gradients `gradPhi` and `gradAlpha` abstract.

## Source & Attribution

- **Title**: *Decentralized Fairness Aware Multi Task Federated Learning for VR Network*
- **Author(s)**: Krishnendu S. Tharakan, Carlo Fischione
- **Copyright**: Copyright © 2025 Krishnendu S. Tharakan, Carlo Fischione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02513 (`arXiv:2512.02513v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalized Contents

The formalization covers every mathematical definition, theorem, remark, algorithm, and proof step in Sections II–III and Appendix A of `main.tex` (`arXiv:2512.02513v1`). Section IV presents numerical simulations on a head-tracking dataset rather than mathematical theorems and is therefore outside the scope of formal proof.

| Module | Source Reference (`main.tex`, `arXiv:2512.02513v1`) | Main Formalized Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2512_02513/Defs.lean) | Section II (Eqs. (1)–(3)), Section III (Definitions 1–3), Section III-A (Theorem 1, Eq. (4), Eq. (6), Algorithm 1) | `simplexSet`, `IsSimplexWeight`, `IsMixingMatrix`, `l1Dist`, `l1Ball`, `IsL1Cover`, `minL1CoverCard`, `vrTileMse`, `vrFovSampleLoss`, `IsBoundedLoss`, `expectedBsLoss`, `empiricalBsLoss`, `agnosticLoss`, `weightedCrossLoss`, `empWeightedCrossLoss`, `empLocalWeightedLoss`, `bsDiscrepancy`, `empBsDiscrepancy`, `weightedRademacherSum`, `weightedRademacherComplexity`, `minimaxWeightedRademacherComplexity`, `supAlphaWeightedRademacherComplexity`, `pacPenalty`, `pacPenaltyLiteral` |
| [`Symmetrization.lean`](Papers/arxiv_2512_02513/Symmetrization.lean) | Appendix A (Eqs. (435)–(494)), Definition 1 | `hasSubgaussianMGF_pi_of_bounded_differences`, `multiSourceSupExcess`, `abs_multiSourceSupExcess_sub_le`, `sum_multiSource_variance_proxy_eq`, `hasSubgaussianMGF_multiSourceSupExcess`, `measureReal_multiSourceSupExcess_sub_ge_le`, `integral_empWeightedCrossLoss_pi`, `integral_multiSourceSupExcess_finset_le`, `integral_multiSourceSupExcess_le_two_mul`, `integral_multiSourceSupExcess_le_two_mul_minimax`, `minimaxWeightedRademacherComplexity_le_supAlpha` |
| [`PacBound.lean`](Papers/arxiv_2512_02513/PacBound.lean) | Section III (Definition 2), Section III-A (Theorem 1, Eq. (4), Remark 1), Appendix A (Eqs. (415)–(502)) | `agnosticLoss_le_weightedCrossLoss_add_discrepancy`, `exists_isL1Cover_of_subset_simplexSet`, `one_le_minL1CoverCard`, `minL1CoverCard_le_pow`, `l1Cover_approximation_weightedCrossLoss`, `dmtfl_pac_bound_cover`, `dmtfl_pac_bound`, `dmtfl_minimax_pac_bound`, `exists_pacPenaltyLiteral_lt_pacPenalty`, `exists_vrFov_dmtfl_pac_witness`, `exists_vrFov_dmtfl_pac_witness_three_bs` |
| [`Algorithm.lean`](Papers/arxiv_2512_02513/Algorithm.lean) | Section III-A (Eq. (5), Algorithm 1, discrepancy subgradient) | `euclNorm`, `regSurrogateObjective`, `empWeightedCrossLoss_add_penalty_le_regSurrogateObjective`, `empDiscrepancySubgrad`, `hasFDerivAt_empBsDiscrepancy_of_ne`, `empDiscrepancySubgrad_subgradient_of_eq`, `simplexProj`, `simplexProj_mem`, `simplexProj_eq_self`, `DmtflState`, `dmtflInnerStep`, `dmtflInnerLoop`, `dmtflInnerSweep`, `dmtflOuterStep`, `dmtflRound`, `dmtflRun`, `isMixingMatrix_dmtflOuterStep`, `isMixingMatrix_dmtflRun`, `empBsDiscrepancy_update_mem_Icc` |
| [`../arxiv_2512_02513.lean`](Papers/arxiv_2512_02513/) | Umbrella module | Re-exports all four modules above |
