# Formalization of `arXiv:2505.14371v1`: *Layer-wise Quantization for Quantized Optimistic Dual Averaging*

Formalization in Lean 4 of the mathematical framework, quantization variance bounds, prefix-free coding protocols, and distributed Quantized Optimistic Dual Averaging (QODA) convergence theory from `arXiv:2505.14371v1`.

## Source & Attribution

- **Title**: *Layer-wise Quantization for Quantized Optimistic Dual Averaging*
- **Author(s)**: Anh Duc Nguyen, Ilia Markov, Frank Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher
- **Copyright**: Copyright © 2025 Anh Duc Nguyen, Ilia Markov, Frank Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14371 (`arXiv:2505.14371v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives in `namespace Papers.arxiv_2505_14371`, exported by [`Papers/arxiv_2505_14371.lean`](Papers/arxiv_2505_14371/).
- **Truthful scope and source repairs**: All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2505.14371v1` are formalized, with repairable printed constant/index/projection/schedule-averaging discrepancies paired with compiling genuine-carrier counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).
  - For coding round-trip (`decodeMainProtocol_encodeMainProtocol`, `decodeAltProtocol_encodeAltProtocol`), `encNorm` outputs `Cq` bits on all `ℝ` and `decNorm` inverts `encNorm` on exact `Cq`-bit representable norms `vecLpNorm q v` (witnessed non-vacuously at `Cq = 32` by `protocol_roundTrip_witness`). Alternative Protocol uses a single global prefix-free codebook over `(m, j)` pairs (`Ψfull : (Σ m : Fin M, Fin (S.numLevels m + 2)) → List Bool`) enabling receiver-unaware decoding and yielding `jointLevelEntropyBits` ($H(\mu) + \sum_m \mu^m H(\hat{p}^m)$).
  - For heterogeneous multi-stage quantization schedules coupled via `stage : ℕ → Σ m : Fin R, Fin (J m)`, absolute-noise theorems (`them_abs_noise_convergence_general_avgQuantVar`, `them_absolute_A_avgQuantVar`) establish sharp bounds in terms of `sqrt (avgQuantVar)` (specializing to `avgSqrtQuantVar` when stage variances are constant), while relative-noise theorems (`them_rel_noise_convergence_general_multistage`, `them_relative_A_multistage`) bound `avgQuantVar` by the active-stage supremum `εQ_sup` required for step-wise variance absorption. Multi-stage expected code-length averaging is separately modeled via `avgExpectedCodeLength`.
  - Empirical experiment sections (`experiments.tex`, FID/ablation figures `convergence_seeds_eb.pdf`, `convergence_cifar100_eb.pdf`, `abalation.png`), `conclusions.tex`, and commented-out TeX drafts are non-theorem empirical/editorial content (`schematic.png` in `algorithm.tex` illustrates the text's layer-wise vs. global partitioning without introducing separate mathematical definitions).

## Module Map

| Module | Summary |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2505_14371/Defs.lean) | VI solutions, monotonicity, Lipschitz & cocoercivity, restricted gap, noise models (`IsAbsoluteNoise`, `IsRelativeNoise`, `IsAlmostSureBounded`), RCD & random-player examples, `QuantLevelSeq`, `LayerQuantScheme`, unbiasedness & variance (`eq:var`, `eq:min_var`). |
| [`QuantizationBounds.lean`](Papers/arxiv_2505_14371/QuantizationBounds.lean) | Level ratios, $\ell^p$-$\ell^q$ comparisons, upper/lower bin envelopes, Theorem 4.1 (`layerQuantVariance_le_varianceBoundCoeff`), `layerQuantEuclidean`, `[0, 1]` coin realization (`quantSample`), compression error bounds under both noise models (Lemmas D.7–D.8). |
| [`CodingProtocols.lean`](Papers/arxiv_2505_14371/CodingProtocols.lean) | Empirical CDF weights (`eq:cdf_weight`), `binInterval`, level occurrence probabilities, nonzero counts, Cover–Thomas binary prefix-code existence, round-trip `List Bool` codecs for Main (`Qada2`) and global-alphabet Alternative (`Qada1`, `jointLevelEntropyBits`) protocols, `protocol_roundTrip_witness`, Theorem 4.2, Theorem D.4, Remark D.5, and coding counterexamples. |
| [`QodaRecursion.lean`](Papers/arxiv_2505_14371/QodaRecursion.lean) | `avgFeedback`, `odaDualY`, `odaPrimalX`, `odaMidpointX`, `ergodicMidpoint`, `generalStepsize`, `generalAvgStepsize`, Template Inequality (`prop_template_B_*` + $K=2$ counterexample), `lem_sum_of_fractions`, `lem_sum_of_noise_*`, `avgExpectedCodeLength`, `avgSqrtQuantVar`, `avgQuantVar`, deterministic cocoercive inequalities. |
| [`StochasticProcess.lean`](Papers/arxiv_2505_14371/StochasticProcess.lean) | Finite-product $K$-node batch spaces (`NodeBatch`, `nodeBatchMeasure`, `nodeSample`), pairwise orthogonality and $1 / K$ variance reduction, sequential $T$-step filtration (`RunHistory`, `runHistoryMeasure`, `runPrefix`, `runStep`), and adapted martingale/Pythagoras lemmas. |
| [`SequentialExecution.lean`](Papers/arxiv_2505_14371/SequentialExecution.lean) | Borel measurability (`StronglyMeasurableNoise`), supremum integrability, `scaledAvgStepsize`, `uncompressedBatchOracle`, `quantizedBatchOracle`, `projQoda*`, `qoda*`, `IsRegularStageOracle`, stage-moment bounds, and quantized coin-product properties. |
| [`GeneralConvergence.lean`](Papers/arxiv_2505_14371/GeneralConvergence.lean) | Localized Hilbert-projected template (`proj_oda_template_localized`), end-to-end $\mathcal{O}(1 / \sqrt{T K})$ absolute-noise convergence (Theorem 4.3, `them_abs_noise_convergence_general_avgQuantVar`), unconditional $\mathcal{O}(1 / T)$ relative-noise cocoercive convergence (Theorem 4.5, `them_rel_noise_convergence_general_multistage`), and seven counterexamples. |
| [`AlternativeSchedule.lean`](Papers/arxiv_2505_14371/AlternativeSchedule.lean) | `(Alt)` learning rates (`cumDiffSq`, `cumFeedbackSq`, `altEta`, `altGamma`), AdaGrad power sums, energy identity & quasi-descent (`cor:quasi-descent`), `(Alt)` template (`lem:template_inequality`), repaired $432 L^6 + 24 J^2$ threshold-splitting bound (`threshold_mu_bound_printed_counterexample`), and martingale vanishing. |
| [`AltBoundedExecution.lean`](Papers/arxiv_2505_14371/AltBoundedExecution.lean) | Closed-loop `(Alt)` stochastic trajectory (`altQodaFeedback`, `altQodaPrimalX`, `altQodaMidpointX`, `altQodaErgodicMidpoint`), prefix adaptation, $L^2$ stage integrability, adapted noise/cross-term orthogonality, gap reduction, and a.s. boundedness propagation. |
| [`AltAbsoluteConvergence.lean`](Papers/arxiv_2505_14371/AltAbsoluteConvergence.lean) | `(Alt)` weighted and $\mathcal{O}(T^{1 - \hat{q}})$ unweighted norm bounds, Lemma F.14 (`lem_bound_for_gap_altQoda`), Theorem F.15 (`them_absolute_A`, `them_absolute_A_avgQuantVar`), and four Appendix F counterexamples. |
| [`AltRelativeExamples.lean`](Papers/arxiv_2505_14371/AltRelativeExamples.lean) | Non-cocoercive `bilinearGameOperator`, smooth bounded non-cocoercive `boundedNonCocoerciveOp` + joint two-coordinate RCD witness (`boundedNonCocoerciveOp_rcd_joint_witness`), and three Appendix G counterexamples. |
| [`AltRelativeConvergence.lean`](Papers/arxiv_2505_14371/AltRelativeConvergence.lean) | Internal proof of Lemma G.1 (`lem_weird_alt`), Lemma G.2 (`lem_key_inequalities_relative`), Ghost Dual Averaging (`ghost_da_rel_noise_sup_le`), and Theorem 5.2 (`them_relative_A_uncompressed`, `them_relative_A`, `them_relative_A_multistage`). |

## Source Correspondence

| Source Item (`arXiv:2505.14371v1`) | Lean Declaration(s) (`Papers.arxiv_2505_14371.*`) |
| :--- | :--- |
| `(VI)`, Assumptions 2.1–2.3 (`preliminaries.tex:9–36`), Prop. B.1 (`appendix.tex:54`) | `IsVISolution`, `isVISolution_iff_eq_zero`, `IsMonotoneOperator`, `HasVISolution`, `IsLipschitzOperator`, `restrictedGap`, `isVISolution_of_restrictedGap_eq_zero` |
| `(GAP)`, Noise Models, Assumptions 2.4–2.5 (`preliminaries.tex:41–60`) | `restrictedGap`, `stochasticDualVector`, `IsAbsoluteNoise`, `IsRelativeNoise` |
| Relative Noise Examples (`appendix.tex:82`) | `rcdOracle`, `rcdOracle_unbiased`, `rcdOracle_relative_variance`, `randomPlayerOracle`, `randomPlayerOracle_unbiased`, `randomPlayerOracle_relative_variance` |
| Layer-wise Quantization & `(Var)` / `(MQV)` (`algorithm.tex:17–53`) | `QuantLevelSeq`, `LayerQuantScheme`, `layerQuantVec`, `expected_layerQuantVec`, `layerQuantVariance`, `expected_sq_dist_layerQuantVec_sub_operator`, `layerQuantVariance_inf_le_global` |
| Weighted CDF & `(Qada2)` (`algorithm.tex:64–74`) | `cdfSampleWeight`, `sum_cdfSampleWeight`, `unnormalizedCdfObjective_le_iff_weighted` |
| QODA `(ODA)` & General Learning Rates (`algorithm.tex:83–122`) | `avgFeedback`, `odaDualY`, `odaPrimalX`, `odaMidpointX`, `ergodicMidpoint`, `generalStepsize`, `generalAvgStepsize`, `scaledAvgStepsize`, `projQodaFeedback`, `qodaFeedback`, `qodaErgodicMidpoint` |
| Theorem 4.1 (`guarantees.tex:5`, `appendix.tex:94`) | `LayerQuantScheme.varianceBoundCoeff`, `layerQuantVariance_le_varianceBoundCoeff`, `expected_sq_dist_layerQuantVec_le_varianceBoundCoeff` |
| Theorem 4.2, Theorem D.4, Remark D.5 (`guarantees.tex:39`, `appendix.tex:175–277`) | `encodeMainProtocol`, `decodeMainProtocol`, `encodeAltProtocol`, `decodeAltProtocol`, `protocol_roundTrip_witness`, `jointLevelEntropyBits`, `expected_length_encodeMainProtocol`, `expected_length_encodeAltProtocol`, `exists_encodeMainProtocol_bitLength_bounds`, `exists_encodeAltProtocol_bitLength_bounds`, `mainProtocolExpectedBits_le_altProtocolExpectedBits` |
| Lemmas D.7–D.8 (`appendix.tex:283,315`) | `IsAbsoluteNoise.expected_layerQuantEuclidean_sub_operator_le`, `IsAbsoluteNoise.expected_layerQuantEuclidean_sub_le_of_lipschitz`, `IsRelativeNoise.expected_layerQuantEuclidean_sub_operator_le` |
| Proposition E.1 (`appendix.tex:348`) | `prop_template_B_avgFeedback`, `prop_template_B_nodewise`, `prop_template_B_single_node`, `prop_template_B_printed_counterexample` |
| Lemmas E.2–E.3 (`appendix.tex:435,442`) | `lem_sum_of_fractions`, `lem_sum_of_noise_fixed`, `lem_sum_of_noise_sup` |
| Theorem 4.3 (`guarantees.tex:68`, `appendix.tex:451`) | `proj_oda_template_localized`, `them_abs_noise_convergence_general_uncompressed`, `them_abs_noise_convergence_general`, `them_abs_noise_convergence_general_avgQuantVar` |
| Assumption 4.4 (`guarantees.tex:81`, `appendix.tex:65`) | `IsCocoerciveOperator`, `IsCocoerciveOperator.isLipschitzOperator` |
| Theorem 4.5 (`guarantees.tex:89`, `appendix.tex:530`) | `them_rel_noise_convergence_general_uncompressed`, `them_rel_noise_convergence_general_uncompressed_mem`, `them_rel_noise_convergence_general`, `them_rel_noise_convergence_general_multistage` |
| Assumption 5.1 & `(Alt)` Schedule (`asb_model.tex:24–33`) | `IsAlmostSureBounded`, `cumDiffSq`, `cumFeedbackSq`, `altEta`, `altGamma`, `altQodaFeedback`, `altQodaErgodicMidpoint` |
| Bilinear Game Example (`asb_model.tex:40`) | `bilinearGameOperator`, `bilinearGameOperator_not_isCocoerciveOperator`, `boundedNonCocoerciveOp_rcd_joint_witness` |
| Appendix F Lemmas F.1–F.13 (`appendix.tex:647–1133`) | `expected_cumFeedbackSq_nodeBatch_le`, `adagrad_power_sum_le`, `sum_div_cumFeedbackSq_shift_le`, `inv_altEta_sub_sum_diff_sq_le`, `quasi_descent_oda`, `alt_template_inequality`, `sum_diff_threshold_split_le`, `expected_sum_sq_norm_alt_le`, `expected_unweighted_sum_sq_norm_alt_le` |
| Lemma F.14 & Theorem F.15 (`appendix.tex:1153,1219`) | `lem_bound_for_gap_altQoda`, `them_absolute_A_uncompressed`, `them_absolute_A`, `them_absolute_A_avgQuantVar` |
| Lemma G.1 (`appendix.tex:1287`) | `lem_weird_alt` |
| Lemma G.2 (`appendix.tex:1300`) | `lem_key_inequalities_relative` |
| Theorem 5.2 (`asb_model.tex:35–39`, `appendix.tex:1346–1352`) | `ghost_da_rel_noise_sup_le`, `rel_noise_alt_master_convergence`, `them_relative_A_uncompressed`, `them_relative_A`, `them_relative_A_multistage` |

## Formalization Notes

All 19 compiling counterexamples and repaired bounds for printed constant, index, boundary-summation, zero-noise-numerator, domain-excursion, and heterogeneous schedule-averaging discrepancies in `arXiv:2505.14371v1` are documented below.

### Mathematical Discrepancy Notes (`arXiv:2505.14371v1`)

This section documents mathematical statement discrepancies discovered while formalizing `arXiv:2505.14371v1` (*Layer-wise Quantization for Quantized Optimistic Dual Averaging*, Anh Duc Nguyen et al.). Every discrepancy below is repairable; each is accompanied by a compiling genuine-carrier counterexample theorem in `namespace Papers.arxiv_2505_14371` (under standard Lean axioms) and a repaired bound verified for all downstream theorems.

---

### 1. Truncated Level-Entropy Bounds, Dropped $+2 d$, and Finite-Precision Norm Round-Trip in Coding Theorems (`guarantees.tex:43`, `appendix.tex:178,197,201–202,209–277`)

- **Source discrepancy**: In Theorem 4.2 (`\label{them:code_length_bound_2}`, `guarantees.tex:43`), the proof (`appendix.tex:197,201–202`), Theorem D.4 (`\label{them:code_length_bound_1}`, `appendix.tex:246`), and its proof (`appendix.tex:271,275`), the symbol-entropy sums stop at $j = \alpha_m$ (omitting the top level $\ell_{\alpha_m + 1}^m = 1$) and drop the additive $+ 2 \sum_{m=1}^M \mu^m d = 2 d$ / $+ (\text{entropy} + 1) d$ terms, leaving an inner expression $(-\hat{p}_0^m - \sum_{j=1}^{\alpha_m} \hat{p}_j^m \log \hat{p}_j^m)$ that equals $-1 < 0$ at a VI solution where $v = 0$. Additionally, `appendix.tex:178,209,232` encodes $\|\vv\|_q \in \mathbb{R}_{\ge 0}$ using a fixed $C_q$-bit floating-point word (which can invert `encNorm` exactly only on the finite set of $C_q$-bit representable norms, not all of $\mathbb{R}$), and Alternative Protocol (`appendix.tex:209–277`) uses a single global codebook across all $(m, j)$ so the receiver need not know coordinate types, incurring the joint entropy $H(\mu) + \sum_m \mu^m H(\hat{p}^m)$ (`jointLevelEntropyBits`).
- **Compiling counterexamples** (`Papers/arxiv_2505_14371/CodingProtocols.lean`, on `EuclideanSpace ℝ (Fin 2)` with `errataScheme`, `errataOperator`, and `errataZeroNoise`):
  - `errata_altProtocol_gt_truncated_bound`: refutes the truncated $j = 1 \ldots \alpha_m$ bound for `encodeAltProtocol`.
  - `errata_mainProtocol_gt_truncated_bound`: refutes the truncated $j = 1 \ldots \alpha_m$ bound for `encodeMainProtocol`.
  - `errata_dropped_two_d_neg_at_viSolution`: shows the printed inner expression equals $-2 < 0$ at $x = x^\star$ while both protocols require at least $C_q + 2$ bits.
- **Repair**: Exact non-asymptotic bounds over all levels $j \in \{0, \ldots, \alpha_m + 1\}$ with explicit $+ 2 d$ and $C_q$ terms, global `(Σ m, Fin (numLevels m + 2))` prefix-free codebook and `jointLevelEntropyBits` for Alternative Protocol, and exact representable-norm round-trip (`decNorm (encNorm (vecLpNorm q v)) = vecLpNorm q v`, non-vacuously witnessed at $C_q = 32$ by `protocol_roundTrip_witness`) in `expected_length_encodeMainProtocol`, `expected_length_encodeAltProtocol`, `exists_encodeMainProtocol_bitLength_bounds`, `exists_encodeAltProtocol_bitLength_bounds`, and `mainProtocolExpectedBits_le_altProtocolExpectedBits`.

### 2. Node-Count Factor $\eta_t / (2 K^2)$ vs. $\eta_t / (2 K)$ in Template Inequality (`appendix.tex:350,414–427`)

- **Source discrepancy**: Proposition E.1 (`\label{prop:template_B}`, `appendix.tex:350`) prints $\sum_{t=1}^T \frac{\eta_t}{2 K^2} \sum_{k=1}^K \|\hat{V}_{k,t+1/2} - \hat{V}_{k,t-1/2}\|_*^2$ via an inconsistent scaling of the AM-GM/Cauchy–Schwarz step in `appendix.tex:414–427`. The printed inequality holds at $K = 1$, but fails for $K \ge 2$ even in noiseless scalar instances.
- **Compiling counterexample** (`Papers/arxiv_2505_14371/QodaRecursion.lean`):
  - `prop_template_B_printed_counterexample`: on $\mathbb{R}$ with $K = 2$, $T = 1$, $X_1 = 0$, $A(x) = x - 1/2$, $x^\star = 1/2$, $p = 1/4$, and noiseless feedback, the printed right-hand side is strictly smaller than the left-hand side.
- **Repair**: Exact averaged-feedback form `prop_template_B_avgFeedback` and repaired node-wise factor $\eta_t / (2 K)$ in `prop_template_B_nodewise` (with $K = 1$ specialization `prop_template_B_single_node`).

### 3. Vanishing Zero-Noise Numerators, Unprojected Iterate Excursions, and Unscaled $\eta_1 = 1$ in General QODA (`guarantees.tex:73–75,91`, `appendix.tex:484–486,524,558–588`)

- **Source discrepancies**:
  1. Theorem 4.3 (`\label{them:abs_noise_convergence_general}`, `guarantees.tex:73–75`, `appendix.tex:524`) and Theorem 4.5 (`\label{them:rel_noise_convergence_general}`, `guarantees.tex:91`) display $\mathcal{O}(\cdots)$ numerators that vanish when $\sigma = \widehat{\varepsilon_Q} = 0$ or $\sigma_R = \overline{\varepsilon_Q} = 0$, omitting the $\mathcal{O}(1 / \sqrt{T})$ and $\mathcal{O}(1 / T)$ deterministic optimization terms.
  2. `appendix.tex:484–486` bounds $\|X_{t+1/2} - X_{t-1/2}\|_*^2 \le D^2$ without projecting iterates onto $\mathcal{X}$.
  3. `appendix.tex:575` applies $\eta_t \le 1$ (unscaled $\eta_1 = 1$) in the cocoercive absorption step instead of scaling $0 < \eta_0 \le \frac{\beta}{4 (1 + \sigma_{\mathrm{eff}} / K)}$; `appendix.tex:583–588` omits a factor of $2$ in the telescoping index shift and misstates the feedback-sum lower bound for $1 / \eta_{T+1}^2$ when feedback is zero.
- **Compiling counterexamples** (`Papers/arxiv_2505_14371/GeneralConvergence.lean`):
  - `errata_abs_noise_zero_numerator_counterexample`: $\mathbb{R}$, $A(x) = x - 1/2$, $\mathcal{X} = [-1, 1]$, $T = K = 1$, $\sigma = \widehat{\varepsilon_Q} = 0$.
  - `errata_rel_noise_zero_numerator_counterexample`: $\mathbb{R}$, $A(x) = x - 1/2$, $\mathcal{X} = [-1, 1]$, $T = K = 1$, $\sigma_R = \overline{\varepsilon_Q} = 0$.
  - `errata_lipschitz_obs_iterate_excursion_counterexample`: $\mathbb{R}$, $A(x) = 2x$, $\mathcal{X} = [-1/2, 1]$, $X_1 = 1$, $x^\star = 0$, $D = 3/2$ gives $X_{5/2} \notin \mathcal{X}$ and $\|X_{5/2} - X_{3/2}\|^2 > D^2$.
  - `errata_rel_noise_unscaled_stepsize_counterexample`: $\mathbb{R}$, $A(x) = 2x$ ($\beta = 1/2$), $X_1 = 1$, $\eta_1 = 1$, $T = K = 1$ violates the step-difference absorption inequality.
  - `errata_rel_noise_inv_stepsize_lower_counterexample`: $A = \mathrm{id}$, $X_1 = x^\star = 0$ gives zero feedback sum while $1 / \eta_{T+1}^2 = 1$.
- **Repairs**: Projected QODA (`proj_oda_template_localized`, `them_abs_noise_convergence_general*`) under absolute noise, explicit scaled $\eta_0$ (`them_rel_noise_convergence_general*`) under relative noise, and positive deterministic leading terms.

### 4. Threshold-Splitting Bound $432 L^4$ vs. $432 L^6 + 24 J^2$ (`appendix.tex:1043–1057,1079`)

- **Source discrepancy**: Lemma F.11 (`\label{lem:bound_sum_square_norm_2}`, `appendix.tex:1043,1047,1057`) writes $\mu_{\bar{t}-2} \le 114 L^2$ (intended $144 L^4$) from $\eta_{\bar{t}} \ge \frac{1}{12 L^2}$ and substitutes $3 L^2 \mu_{\bar{t}-2} \le 432 L^4$ instead of $432 L^6$ (propagating into constant $b$ in Lemma F.12, `appendix.tex:1079`).
- **Compiling counterexample** (`Papers/arxiv_2505_14371/AlternativeSchedule.lean`):
  - `threshold_mu_bound_printed_counterexample`: closed-loop `(Alt)` QODA trajectory on $\mathbb{R}$ with $L = 2, J = 30, x_1 = 15$ satisfying $\eta_3 \ge 1 / (12 L^2)$ while $\mu_1 = 900 > 144 L^2$ and $3 L^2 \mu_1 = 10800 > 432 L^4$.
- **Repair**: Repaired bound $432 L^6 + 24 J^2$ in `sum_diff_threshold_split_le`, `altNormBoundB`, and all downstream `(Alt)` proofs.

### 5. Index Shift, Squared-Coefficient Factor, Zero-Noise Numerator, and $\sqrt{\mu_{T-1}}$ in Appendix F (`appendix.tex:1095,1187,1222,1228`)

- **Source discrepancies**:
  1. `appendix.tex:1095` prints $\gamma_{t-1}^2 \le 1 / \sqrt{1 + \lambda_{t+1}}$ (reversed indices; the true inequality is $\gamma_{t+1}^2 \le 1 / \sqrt{1 + \lambda_{t-1}}$).
  2. `appendix.tex:1187` drops a factor of $2$ in $\frac{6 L^2 + 5 L}{2 K^2} \cdots \le \frac{3 L^2 + 5 L}{2 K^2} \cdots$, though line 1188 reverts to $6 L^2 + 5 L$.
  3. Theorem F.15 (`\label{them:absolute_A}`, `appendix.tex:1222`) displays a numerator vanishing when $\sigma = \widehat{\varepsilon_Q} = 0$.
  4. `appendix.tex:1228` uses $\sqrt{\mu_{T-1}} \le \mu_{T-1}$ and $\sum_{t=1}^{T-1} \|X_{t+1} - X_t\|^2 \le \sum_{t=1}^{T-1} \frac{\|X_{t+1} - X_t\|^2}{8 \eta_t}$ (requiring $\mu_{T-1} \ge 1$ and $\eta_t \le 1/8$).
- **Compiling counterexamples** (`Papers/arxiv_2505_14371/AltAbsoluteConvergence.lean`):
  - `errata_gamma_sq_index_shift_counterexample`: refutes `appendix.tex:1095` at $t = 2, T = 3$ on $A = \mathrm{id}$.
  - `errata_alt_coeff_three_vs_six_counterexample`: shows strict inequality $(3 L^2 + 5 L) < (6 L^2 + 5 L)$ on the `appendix.tex:1187` sum at $T = 2, K = 1, L = 1$.
  - `errata_them_absolute_A_zero_numerator_counterexample`: refutes the vanishing zero-noise numerator in Theorem F.15 at $T = K = 1, \sigma = \widehat{\varepsilon_Q} = 0$.
  - `errata_sqrt_mu_le_mu_counterexample`: refutes $\mu_1 \ge \sqrt{\mu_1}$ and $\eta_t \le 1/8$ at $T = 2, K = 1$ with clipped operator $A(x) = \max(-2, \min(2, x - 1/2))$.
- **Repairs**: `altGamma_sq_le_inv_sqrt_cumFeedbackSq`, exact $6 L^2 + 5 L$ in `lem_bound_for_gap_altQoda`, Jensen's inequality $\mathbb{E}[\sqrt{\mu_{T-1}}] \le \sqrt{\mathbb{E}[\mu_{T-1}]}$ and $\eta_t \le 1$ in `abs_noise_alt_master_convergence`, and positive zero-noise leading terms in `them_absolute_A`.

### 6. Exponent $q$ vs. $\hat{q}$, $V$ vs. $\hat{V}$, Missing Factor $8$, and Zero-Noise Numerator in Appendix G (`asb_model.tex:37`, `appendix.tex:1303–1305,1322–1323,1341,1350`)

- **Source discrepancies**:
  1. Lemma G.2 (`\label{lem:key_inequalities_relative}`, `appendix.tex:1300–1305`) omits the condition $\hat{q} \in (0, 1/4]$ (introduced in `asb_model.tex:27`) and prints $q$ in place of $\hat{q}$ in the exponents $1 + \frac{1}{2q}$ and $\frac{1}{2q}$ (corrected to $\hat{q}$ inside the proof at lines 1337–1341).
  2. `appendix.tex:1322–1323` prints the noise-free vector $V_{k, t+1/2}$ on both the left- and right-hand sides of $\sum_{t=1}^T \mathbb{E}[\frac{\gamma_t}{K^2}\|\sum_k V_{k,t+1/2}\|^2] \ge \frac{1}{1+\sigma_R} \sum_{t=1}^T \mathbb{E}[\frac{\gamma_t}{K^2}\|\sum_k V_{k,t+1/2}\|^2]$ and equates the resulting noise-free sum $\sum_{t=1}^T \|\sum_{k=1}^K V_{k,t+1/2}\|^2 / K^2$ to the noisy sum $\lambda_T$ (defined from $\hat{V}_{k,t+1/2}$); the true inequality has noise-free $V_{k,t+1/2}$ on the left-hand side and noisy $\hat{V}_{k,t+1/2}$ on the right-hand side.
  3. `appendix.tex:1341` drops the factor of $8$ in the intermediate proof inequality $\sum_{t=1}^T \|X_t - X_{t+1}\|^2 \le 8 \sum_{t=1}^T \frac{\|X_t - X_{t+1}\|^2}{8 \eta_t}$ (valid since $\eta_t \le 1$; the lemma statement at `appendix.tex:1305` already prints the repaired $8 a (\cdots) + 8 b$ bound).
  4. Theorem 5.2 (restatable `relnoisealt`, `asb_model.tex:37`, `appendix.tex:1350`) displays a numerator $(\sigma_R \overline{\varepsilon_Q} + \overline{\varepsilon_Q} + \sigma_R) D^4$ that vanishes when $\sigma_R = \overline{\varepsilon_Q} = 0$.
- **Compiling counterexamples** (`Papers/arxiv_2505_14371/AltRelativeExamples.lean`):
  - `errata_rel_alt_q_vs_qHat_counterexample`: separates exponent $1 / (2 q)$ from $1 / (2 \hat{q})$ at $q = 2, \hat{q} = 1/4, Y = 16$.
  - `errata_rel_alt_sum_V_vs_lambda_counterexample`: refutes equating the noise-free $\sum \|V\|^2$ numerator with $\lambda_T$ (`appendix.tex:1323`) on clipped $A(x) = \max(-2, \min(2, x))$, $X_1 = 1$, $x^\star = 0$, $K = T = 1$, $\hat{q} = 1/4$ with Rademacher relative noise $U(x, \pm) = \pm A(x)$ ($\sigma_R = 1$, $J = 4$).
  - `errata_rel_noise_alt_zero_numerator_counterexample`: refutes the vanishing zero-noise numerator in Theorem 5.2 at $T = K = 1, \sigma_R = \overline{\varepsilon_Q} = 0$.
- **Repairs**: `lem_key_inequalities_relative`, `rel_noise_alt_master_convergence`, and `them_relative_A` using $\hat{q} \in (0, 1/4]$, the explicit factor $8$, and `altRelNoiseBound` with non-vanishing deterministic leading terms.

### 7. Heterogeneous Multi-Stage Quantization Averaging ($\widehat{\varepsilon_Q}$ vs. $\sqrt{\overline{\varepsilon_Q}}$ and $\overline{\varepsilon_Q}$ vs. $\varepsilon_{Q,\sup}$) (`guarantees.tex:65–94`, `asb_model.tex:35–39`, `appendix.tex:521–525,1220–1243,1348–1352`)

- **Source discrepancies**:
  1. Theorems 4.3 and F.15 express the absolute-noise quantization variance factor via $\widehat{\varepsilon_Q} = \frac{1}{T} \sum_{m,j} T_{m,j} \sqrt{\varepsilon_{Q,m,j}}$ (`avgSqrtQuantVar`). On heterogeneous schedules, however, summing stagewise variances over $T$ iterations yields $\sqrt{\frac{1}{T} \sum_{t=1}^T \varepsilon_{Q,t}} = \sqrt{\overline{\varepsilon_Q}} \ge \widehat{\varepsilon_Q}$ (with strict inequality whenever active stage variances differ), and only constant-stage schedules give $\widehat{\varepsilon_Q} = \sqrt{\overline{\varepsilon_Q}}$.
  2. Theorems 4.5 and 5.2 express the relative-noise variance factor via $\overline{\varepsilon_Q} = \frac{1}{T} \sum_{m,j} T_{m,j} \varepsilon_{Q,m,j}$ (`avgQuantVar`). Because step-$t$ relative variance multiplies $\|A(X_{t+1/2})\|^2$ at iteration $t$, step-wise absorption $\eta_0 \le \beta / (4 (1 + \sigma_{\mathrm{eff}} / K))$ and $\mathbb{E}[\|\hat{V}\|^2] \le (1 + \sigma_{\mathrm{eff}}) \mathbb{E}[\|V\|^2]$ require the active-stage supremum $\varepsilon_{Q,\sup} = \max_{t \in [T]} \varepsilon_{Q,\mathrm{stage}(t)}$ (equal to $\overline{\varepsilon_Q}$ when stage variances are constant, and strictly larger on coarse-first heterogeneous schedules).
- **Compiling counterexamples** (`Papers/arxiv_2505_14371/GeneralConvergence.lean`, on explicit 2-stage `LayerQuantScheme 2 1` schedules `fineScheme` and `coarseScheme`):
  - `errata_avgSqrtQuantVar_lt_sqrt_avgQuantVar_counterexample`: shows `avgSqrtQuantVar < sqrt (avgQuantVar)` and `avgSqrtQuantVar / sqrt 2 < sqrt (avgQuantVar) / sqrt 2` on a 2-stage schedule.
  - `errata_rel_noise_avgQuantVar_vs_step_sup_counterexample`: shows `avgQuantVar < (S 0).varianceBoundCoeff 2` and $\beta / (4 (1 + \varepsilon_{Q,0})) < \beta / (4 (1 + \overline{\varepsilon_Q}))$ on a coarse-first 2-stage schedule with $A(x) = x - x^\star$.
- **Repairs**: Genuinely heterogeneous stage-coupled theorems `them_abs_noise_convergence_general_avgQuantVar`, `them_absolute_A_avgQuantVar` (in terms of `sqrt (avgQuantVar)`, specializing to `avgSqrtQuantVar` via `sqrt_avgQuantVar_eq_avgSqrtQuantVar_of_const`), `them_rel_noise_convergence_general_multistage`, and `them_relative_A_multistage` (proving `avgQuantVar ≤ εQ_sup` and the $\mathcal{O}(1 / T)$ bound with `εQ_sup`, specializing to `avgQuantVar` via `avgQuantVar_eq_sup'_of_const_active`).
