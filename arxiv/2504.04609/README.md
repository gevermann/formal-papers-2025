# Scalable Approximate Algorithms for Optimal Transport Linear Models

Formalization in Lean 4 of Kacprzak, Kamper, Heiss, Janka, Dillner, and Takahama,
*Scalable Approximate Algorithms for Optimal Transport Linear Models* (`arXiv:2504.04609v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical discrepancies in `otlm.tex`
(`arXiv:2504.04609v1`) encountered during formalization. Each mathematical discrepancy in a
formula is paired with a verified `Fin 1` counterexample in
`Papers/arxiv-2504.04609/ScalingAlgorithm.lean`, and all Lean theorems formalize the corrected
derivations and closed-form expressions.

### 1. Table 2, Row 3 (`tab:prox_nnsx`, `otlm.tex:343`): Squared-$\ell_2$ (Ridge) MM Update

- **Source statement**: Table 2 prints
  $$w_j \leftarrow \frac{\epsilon}{\alpha} \sum_i X_{ij} \mathrm{W}_0\!\left(\frac{\alpha}{\epsilon} \frac{1}{\sum_i X_{ij}} \exp\!\left(-\frac{X_{ij}}{Z_{ij} y_i}\right)\right).$$
- **Note**: In Appendix A (`otlm.tex:707–713`), the stationarity equation for the
  squared-$\ell_2$ majorizer yields $w_j = \exp(-d_j / x_j) \exp(-(\alpha / \epsilon)(w_j / x_j))$
  with $x_j = \sum_i X_{ij}$ and $d_j = \sum_i X_{ij}[\ln X_{ij} - \ln Z_{ij} - \ln y_i]$.
  Multiplying by $\frac{\alpha}{\epsilon x_j} \exp\bigl(\frac{\alpha w_j}{\epsilon x_j}\bigr)$ gives
  $$w_j = \frac{\epsilon x_j}{\alpha} \mathrm{W}_0\!\left(\frac{\alpha}{\epsilon x_j} \exp\!\left(\frac{1}{x_j} \sum_{i=1}^N X_{ij} \ln\!\left(\frac{Z_{ij} y_i}{X_{ij}}\right)\right)\right).$$
  The printed Table 2 formula omits the logarithm inside the exponential, moves the sum over $i$
  outside $\mathrm{W}_0$, and omits the $-d_j / x_j$ division by $x_j$.
- **Counterexample and formalization**: `table2_l2_formula_counterexample` (`ScalingAlgorithm.lean`)
  verifies for $N = M = 1$, $X = Z = y = \epsilon = \alpha = 1$ that the true stationary point
  $w^* = W_0(1) > 1/2$ differs from Table 2's printed value $W_0(e^{-1}) < 1/2$. The repaired
  formula `wMML2` is proved globally optimal and unique in `isMinOn_spanProxMajorizer_l2` and
  `eq_wMML2_of_le` (`SpanProjectionMM.lean`).

### 2. Table 2, Row 4 (`tab:prox_nnsx`, `otlm.tex:347`): Elastic Net MM Update

- **Source statement**: Table 2 prints
  $$w_j \leftarrow \frac{\alpha}{\beta} \mathrm{W}_0\!\left(\frac{\beta}{\alpha} \frac{1}{\sum_i X_{ij}} \exp\!\left(-\frac{1}{\sum_i X_{ij}} \left(\frac{\alpha}{\epsilon} + \sum_{i=1}^N X_{ij} \log\!\left(\frac{X_{ij}}{Z_{ij} y_j}\right)\right)\right)\right).$$
- **Note**: In Appendix A (`otlm.tex:725–739`), the stationarity equation is
  $\ln(w_j) + \gamma_j w_j = \nu_j$ with $\gamma_j = \frac{\beta}{\epsilon x_j}$ and
  $\nu_j = -\frac{1}{x_j}\bigl(\frac{\alpha}{\epsilon} + \sum_{i=1}^N X_{ij}\ln\frac{X_{ij}}{Z_{ij} y_i}\bigr)$.
  Hence $\gamma_j w_j e^{\gamma_j w_j} = \gamma_j e^{\nu_j}$ solves to
  $$w_j = \frac{\epsilon x_j}{\beta} \mathrm{W}_0\!\left(\frac{\beta}{\epsilon x_j} \exp\!\left(-\frac{1}{x_j}\left(\frac{\alpha}{\epsilon} + \sum_{i=1}^N X_{ij} \log\!\left(\frac{X_{ij}}{Z_{ij} y_i}\right)\right)\right)\right).$$
  The printed Table 2 entry has $\alpha / \beta$ and $\beta / \alpha$ instead of $\epsilon x_j / \beta$
  and $\beta / (\epsilon x_j)$ (failing to match the Ridge update as $\alpha \to 0^+$), and indexes
  $y_j$ instead of $y_i$.
- **Counterexample and formalization**: `table2_elasticNet_formula_counterexample` (`ScalingAlgorithm.lean`)
  verifies for $N = M = 1$, $X = Z = y = \epsilon = 1$, $\alpha = 2$, $\beta = 1$ that the true
  minimizer $w^* = W_0(e^{-2})$ satisfies $\ln w^* + 2 + w^* = 0$ whereas Table 2's printed
  value $2 W_0(\frac{1}{2} e^{-2})$ does not. The amended formula `wMMElasticNet` is proved
  globally optimal and unique in `isMinOn_spanProxMajorizer_elasticNet` and
  `eq_wMMElasticNet_of_le` (`SpanProjectionMM.lean`).

### 3. Table 2, Row 1 & Row 2 (`tab:prox_nnsx`, `otlm.tex:334, 339`)

- **Row 1 (Unpenalized)**: Missing $\sum_i$ in the exponent $\frac{1}{\sum_i X_{ij}} X_{ij} \log(Z_{ij} y_i / X_{ij})$,
  while the derivation requires $\sum_{i=1}^N X_{ij} \log(Z_{ij} y_i / X_{ij})$ (`wMMNone`,
  `SpanProjectionMM.lean`).
- **Row 2 ($\ell_1$ / LASSO)**: The printed exponent places $-\alpha / \epsilon$ outside the
  prefactor $1 / x_j = (\sum_i X_{ij})^{-1}$, whereas Appendix A (`otlm.tex:684–689`) gives
  $\sum_{i=1}^N X_{ij} \ln \frac{Z_{ij} y_i}{X_{ij} w_j} = \frac{\alpha}{\epsilon}$, yielding
  $w_j = \exp\bigl(\frac{1}{x_j}\bigl(\sum_{i=1}^N X_{ij} \ln\frac{Z_{ij} y_i}{X_{ij}} - \frac{\alpha}{\epsilon}\bigr)\bigr)$
  (`wMML1`, `wMML1_apply_of_colSum_eq_one` in `SpanProjectionMM.lean`, and counterexample
  `table2_l1_formula_counterexample` in `ScalingAlgorithm.lean`).

### 4. Table 1, Row 5 (`tab:prox`, `otlm.tex:306–314`) and Appendix B (`otlm.tex:775`)

- **Source notation & intermediate sign**: Appendix B (`otlm.tex:775`) writes
  $\epsilon \log(Q_{ij}/K_{ij}) - \lambda y_i / q_i - \lambda = 0$ when differentiating
  $-\lambda (y_i \log q_i - q_i)$, where the last term has sign $+\lambda$ (which the paper then
  uses correctly at line 782). In Table 1 (`otlm.tex:310`), $\mathrm{W}_0^{-1}(\cdot)$ denotes the
  multiplicative reciprocal $(\mathrm{W}_0(\cdot))^{-1}$ rather than the functional inverse
  $W_0^{-1}(z) = z e^z$, as shown in `table1_poisson_functional_inv_counterexample`
  (`ScalingAlgorithm.lean`) and proved globally optimal in `isKLProx_poissonDatafitProx`
  (`MarginalProx.lean`).

### 5. Minor Editorial Discrepancies in Equations

- **Equation `eqn:obj_nnsx_majorized` (`otlm.tex:384`)**: Prints two summations both indexed by
  $i$ ($\sum_{i=1}^N \sum_{i=1}^M$); the inner sum is over $j = 1, \dots, M$ (`spanProxMajorizer`,
  `SpanProjectionMM.lean`).
- **Equation `eq:generalized_kl` (`otlm.tex:173`) and `eqn:obj_nnsx` (`otlm.tex:284`)**: In Table 1
  row 2 (`otlm.tex:301`), the first input $\mathbf{s}$ and second input $\mathbf{y}$ swap the
  roles of the prox argument and target relative to the column header; `klDatafitProx` matches
  the exact minimization $\arg\min_q \lambda \mathrm{KL}(q \| y) + \epsilon \mathrm{KL}(q \| s)$.
- **Appendix B (`otlm.tex:772`)**: Uses $q_i = \sum_{j=1}^N Q_{ij}$ (row marginal) for the
  Poisson derivation whereas the $L_2$ derivation uses $r_j = \sum_{i=1}^N Q_{ij} - y_j$
  (column marginal). Both reduce identically via symmetry of the matrix KL divergence to the
  coordinatewise marginal proximal problem (`matrix_colMarginal_klProx_reduction`).

### 6. Majorizer Convexity (`otlm.tex:388`)

- **Source statement**: `otlm.tex:388` states that the majorizer $G(\mathbf{w}, \mathbf{w}')$
  is convex in both $\mathbf{w}$ and $\mathbf{w}'$.
- **Note**: While $G(\mathbf{w}, \mathbf{w}')$ is convex in $\mathbf{w}$ on the positive orthant
  whenever $R$ is convex (proved in `convexOn_spanProxMajorizer`, `SpanProjectionMM.lean`),
  convexity in $\mathbf{w}'$ fails in general (for example, with $N = 1$, $M = 2$, $X = [1, 1]$,
  $y = 1$, $\epsilon = 1$, $\alpha = 0$, and $\mathbf{w} = (1, 1)$, comparing $\mathbf{w}' = (1, 1)$
  and $\mathbf{w}' = (9, 1)$). Only convexity in $\mathbf{w}$ is needed for the MM step and
  is formalized here.

### 7. Transport Plan Orientation in Algorithm 1 (`alg:otlm`, `otlm.tex:357–377`)

- **Note**: For a general kernel $K$, the transposed diagonal scaling
  $(u_2)_i K_{ij} (u_1)_j$ realizes row marginals $\mathbf{X}\mathbf{w}$ after the source
  update (`otlmHalfPlan_rowSum`) and column marginals $\mathrm{prox}^{\mathrm{KL}}_L(K^\top \mathbf{u}_2 \mid \mathbf{y})$
  after the target update (`otlmStep_plan_colSum`), giving a fixed-point scaling with marginals
  $(\mathbf{X}\mathbf{w}, \mathrm{prox}^{\mathrm{KL}}_L(K^\top \mathbf{u}_2 \mid \mathbf{y}))$
  (`otlmStep_fixedPoint_isDiagonalScaling_and_hasMarginals`). By contrast, `otlmPlan`
  ($(u_1)_i K_{ij} (u_2)_j$, matching $\mathbf{Q} \leftarrow \mathbf{K} \odot \mathbf{u}_1 \mathbf{u}_2^\top$
  at `otlm.tex:372`) realizes the swapped marginals
  $(\mathrm{prox}^{\mathrm{KL}}_L(K^\top \mathbf{u}_2 \mid \mathbf{y}), \mathbf{X}\mathbf{w})$
  at a fixed point under symmetry `K.IsSymm` (`otlmStep_fixedPoint_otlmPlan_symm`,
  `ScalingAlgorithm.lean`).

## Source & Attribution

- **Title**: *Scalable Approximate Algorithms for Optimal Transport Linear Models*
- **Author(s)**: Tomasz Kacprzak, Francois Kamper, Michael W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama
- **Copyright**: Copyright © 2025 Tomasz Kacprzak, Francois Kamper, Michael W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04609 (`arXiv:2504.04609v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized declarations live strictly in `namespace Papers.arxiv_2504_04609` and compile
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes the mathematical content of `arXiv:2504.04609v1`: the generalized KL divergence,
  Gibbs kernel, infimal column-span projection penalty `P_R(s | X)`, joint-vs-marginal OTLM
  equivalence, matrix-to-marginal KL proximal reduction, all five closed-form datafit proximal
  operators (Table 1 and Appendix B), the Jensen MM majorizer `G(w, w')`, tangency, global
  majorization, monotone descent, convexity, all four closed-form MM weight updates (Table 2 and
  Appendix A), Algorithm 1 (`alg:otlm`) with positivity/marginal invariants, fixed-point
  characterization, balanced Sinkhorn specialization, and the structured cost matrices used in the
  paper's experimental setups.
- Numerical benchmark plots, MCMC sampling, HiGHS/Clarabel/skglm solver timings, and empirical
  spectroscopy dataset evaluations (Sections 5–7 and Appendices C–F) are non-theorem experimental
  evaluations; the structured cost matrices defined in Section 7.2 and Appendices D–E are
  formalized in `Basic.lean`.
- Typographical discrepancies in Table 1, Table 2, Equation `eqn:obj_nnsx_majorized`, and
  Appendix B of `arXiv:2504.04609v1` are documented with verified counterexamples and exact
  amended formulas in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2504.04609/Basic.lean` | `generalizedKL`, `matrixGeneralizedKL`, `gibbsKernel`, `spanProjPenalty`, `otlmJointObjective`, `otlm_marginal_eq_joint_inf`, `mmAuxWeights`, `truncatedL1Cost`, `relQuadCost`, `peakConnectedCost` |
| `Papers/arxiv-2504.04609/MarginalProx.lean` | `klProxObj`, `IsKLProx`, matrix-to-marginal reduction (`matrix_colMarginal_klProx_reduction`, `_le`, `_eq_iff`), closed-form Table 1 updates (`isKLProx_indicator`, `klDatafitProx`, `tvDatafitProx`, `l2DatafitProx`, `poissonDatafitProx`) with optimality & uniqueness |
| `Papers/arxiv-2504.04609/SpanProjectionMM.lean` | `spanProxObj`, `decoupledKLSurrogate`, `spanProxMajorizer`, tangency, Jensen majorization, monotone descent, convexity, closed-form Table 2 updates (`wMMNone`, `wMML1`, `wMML2`, `wMMElasticNet`) with global optimality & uniqueness |
| `Papers/arxiv-2504.04609/ScalingAlgorithm.lean` | `OTLMState`, `otlmStep`, `otlmIterate`, `otlmPlan`, positivity/marginal invariants, fixed-point diagonal-scaling characterization, balanced `Matrix.sinkhornStep` reduction, and formalization notes counterexamples |
| `Papers/arxiv-2504.04609.lean` | Public module root re-exporting all submodules |
