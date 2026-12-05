# Formalization of `arXiv:2511.18750v1`

Formalization in Lean 4 of Samya Praharaj and Koulik Khamaru, *"On Instability of Minimax Optimal
Optimism-Based Bandit Algorithms"* (`arXiv:2511.18750v1`).

All definitions, lemmas, propositions, theorems, corollaries, repairs, and erratum counterexamples
are proved without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_2511_18750`.

## Source & Attribution

- **Title**: *On Instability of Minimax Optimal Optimism-Based Bandit Algorithms*
- **Author(s)**: Samya Praharaj, Koulik Khamaru
- **Copyright**: Copyright © 2025 Samya Praharaj, Koulik Khamaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18750 (`arXiv:2511.18750v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2511_18750` depends solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled source coverage**: Formalizes every compiled mathematical definition, lemma,
  proposition, theorem, corollary, algorithm, and proof from `main.tex`,
  including all main-text instability results (Sections 2–5), Tables 1 and 2 (`cor:instab-Table-1`,
  `cor:instab-Table-2`) across general `[0, 1]`-supported distributions and canonical exponential
  families, Appendices A, C, D, and E, and the Appendix B batched-bandit instability, weak
  convergence, and non-normality results (`lemma-batched-unstable`, Proposition 1 of Zhang et al.,
  and MGF-based non-Gaussianity proofs).
- **Empirical simulations**: Section 4.1 (`sec:sim`, `1_SIMs/*.png`) consists of empirical Monte
  Carlo simulation figures (`T = 10000`, `5000` runs) illustrating Wald confidence-interval
  undercoverage and arm-pull histograms rather than mathematical theorems; it carries no theorem
  statement to formalize.
- **Discrepancies & repairs**: Verified statement discrepancies found in the source preprint—together
  with compiling counterexamples on genuine carriers and repaired downstream proofs—are documented
  in [Formalization Notes](#formalization-notes).

## Module Map

Root re-export: [`Papers/arxiv-2511.18750.lean`](Papers/arxiv_2511_18750/).

### Core Bandit Framework, Stability CLT & Optimism Policies

- [`BanditProcess.lean`](Papers/arxiv_2511_18750/BanditProcess.lean): Reward-tape multi-armed bandit environment
  (`tapeSum`, `tapeMean`, `pullCount`, `obsReward`, `empMean`, `banditRegret`), Lai–Wei stability
  (`IsStableBandit`, `defn-stability`), history filtration `histFiltration`, and unread-tape
  independence (`indep_readSigma_tape`, `indep_readSigma_futureTape`).
- [`OptimismRule.lean`](Papers/arxiv_2511_18750/OptimismRule.lean): Tail event `tailEvent` (`eqn:tail-event`), symmetric
  scaling (`lemma_stab_seq_of_identDistrib`, `lemma_stab_seq_runOptimismAct`), concrete optimism
  execution (`chooseOptimismArm`, `runOptimismState`, `runOptimismAct`), Structural Assumptions
  `(A1)`–`(A3)` (`IsMeasurableUCB`, `IsSymmetricUCB`, `IsHorizonIndepUCB`, `IsNonPulledAntitone`,
  `HasTailSandwich`), permutation equivariance under uniform tie-breaking
  (`identDistrib_pullCount_runOptimismAct`), and deterministic lock-in
  (`lockIn_pullCount_of_upperEnvelope`).
- [`StabilityCLT.lean`](Papers/arxiv_2511_18750/StabilityCLT.lean): Martingale difference decomposition
  (`banditMDS`, `eq_stab_mds_decomp`), conditional zero mean and variance stabilization
  (`condExp_banditMDS_eq_zero`, `sum_condExp_sq_banditMDS`), random-index CLT
  (`tendstoInDistribution_empMean_div_sqrt_nStar`), and `lemma_stab_norm` (`lemma-stab-norm`).

### Maximal Inequalities, Variance Proxy & Markov Coupling (Appendices A & D)

- [`GeneralizedDoob.lean`](Papers/arxiv_2511_18750/GeneralizedDoob.lean): First-passage stopping time
  (`firstPassageStop`), optional stopping decomposition with drift remainder (`lemma_M_alpha`,
  `thm_ost`), generalized Doob maximal inequality (`thm_maximal`), and folded normal expectation
  identities (`eqn_norm_mean`, `eqn_norm_mean_gam`).
- [`OptimalVarianceProxy.lean`](Papers/arxiv_2511_18750/OptimalVarianceProxy.lean): Optimal sub-Gaussian variance proxy
  (`optVarProxy`), scaling, variance domination, subadditivity under independence
  (`optVarProxy_sum_le_of_iIndepFun`), dependent counterexample
  (`counterexample_lemma_vopt_part3_dependent`), and $\psi_2$-Orlicz norm equivalence
  (`lemma_vopt_orlicz_equiv`).
- [`MaximalInequality.lean`](Papers/arxiv_2511_18750/MaximalInequality.lean): Sub-Gaussian sample-mean absolute moment
  bound (`lemma_subG`), counterexample to literal $1/\sqrt{N}$ scaling
  (`counterexample_lemma_maximal_unscaled`), repaired maximal inequality (`lemma_maximal`), and
  limsup bound for negated pseudo-UCB processes (`lemma_max2`).
- [`MarkovCoupling.lean`](Papers/arxiv_2511_18750/MarkovCoupling.lean): Deterministic Markov graph coupling
  (`coupledMarkovKernel`, `lemma_mc_couple`) and Markov property of the bandit state and extended
  pseudo-UCB process (`banditStateKernel`, `hasLaw_runOptimismState_markovChainLaw`, `lemma_MC`).
- [`MarkovDecomposition.lean`](Papers/arxiv_2511_18750/MarkovDecomposition.lean): Set-conditioned past-future
  independence counterexample (`counterexample_lemma_mc_indep_set`), repaired conditional
  independence (`lemma_mc_indep_const_future`, `lemma_mc_indep_singleton`), events `eventE1`,
  `eventD1`, `probD1`, `probD2`, `probD3`, and repaired decomposition
  (`lemma_MC_decom_of_const_future`).
- [`MarkovDecomCounterexample.lean`](Papers/arxiv_2511_18750/MarkovDecomCounterexample.lean): Genuine 2-arm symmetric
  greedy bandit counterexample (`counterexample_lemma_MC_decom`) to the unqualified Markov
  factorization `lemma-MC-decom`.

### Main Instability Theorems & Tables 1–2 (Sections 4–5, Appendix E)

- [`InstabilityCore.lean`](Papers/arxiv_2511_18750/InstabilityCore.lean): Domain-restricted `(A3)` predicate
  (`HasTailSandwichOn`), empirical-mean neighborhood concentration
  (`tendsto_prob_exists_tapeMean_notMem`), and disjoint-block lock-in core
  (`exists_const_eventually_le_prob_lockIn_core`).
- [`InstabilitySharpness.lean`](Papers/arxiv_2511_18750/InstabilitySharpness.lean): Sharpness counterexamples establishing
  necessity of $K \ge 2$ (`counterexample_instability_K_eq_one_stable`), positive variance
  (`counterexample_instability_zero_variance_stable`), and symmetry
  (`counterexample_instability_asymmetric_tie_stable`).
- [`InstabilityTheorem.lean`](Papers/arxiv_2511_18750/InstabilityTheorem.lean): Asymptotic positivity of $D_{1,T}, D_{2,T},
  D_{3,T}$ (`lemma_Deltas`), two-envelope instability theorem (`thm_instability_of_tailEvent_envelope`),
  horizon-dependent theorems (`thm_Instability`, `thm_Instability_on_interval`), and unconditional
  anytime theorem (`thm_anytime_instability`).
- [`MossTable1.lean`](Papers/arxiv_2511_18750/MossTable1.lean): Table 1 algorithms (`ucbMOSS`, `ucbAnytimeMOSS`,
  `ucbVanillaMOSS`, `ucbOCUCB`, `ucbADAUCB`), ADA-UCB negative-log witness
  (`adaUCB_log_neg_on_lockIn`), and instability corollaries (`cor_instab_MOSS`,
  `cor_instab_AnytimeMOSS`, `cor_instab_VanillaMOSS`, `cor_instab_OCUCB`, `cor_instab_ADAUCB`).
- [`MossTable2.lean`](Papers/arxiv_2511_18750/MossTable2.lean): Quadratic Pinsker condition (`HasKLMeanPinsker`,
  `klIndex`) verified for Bernoulli, general `[0, 1]`-supported (`klDiv`, `klInfEq`), and
  canonical 1-parameter exponential-family (`expFamilyKL`) rewards; Table 2 rules (`ucbKLMOSS`,
  `ucbKLUCBpp`, `ucbKLSwitch`, `ucbAnytimeKLSwitch`, `ucbAnytimeKLSwitchUpper`); and instability
  corollaries (`cor_instab_KLMOSS`, `cor_instab_KLUCBpp`, `cor_instab_KLSwitch`,
  `cor_instab_AnytimeKLSwitch`, plus `_bounded01` and `_expFamily` specializations).

### Batched Bandits: Instability, Weak Limits & Non-Normality (Appendix B)

- [`BatchedBanditDefs.lean`](Papers/arxiv_2511_18750/BatchedBanditDefs.lean): Two-epoch batched action sequence
  (`batchedAct`) and policies (`etcProb2`, `batchedUCBProb2`, `thompsonPostDiffProb`,
  `thompsonProb2`).
- [`BatchedConcentration.lean`](Papers/arxiv_2511_18750/BatchedConcentration.lean): Standard-normal probability integral
  transform (`hasLaw_cdf_gaussianReal_uniformMeasure`), Epoch-1/Epoch-2 concentration around
  $1/4 + p_2(T)/2$ (`ep1_pullCount_stable_quarter`, `batchedAct_pull_div_sub_tendsto`), two-limit
  instability criterion (`instability_of_two_asymptotic_limits`), and uniform characteristic-function
  limit (`charFun_normSum_uniform_tendsto`).
- [`BatchedJointCLT.lean`](Papers/arxiv_2511_18750/BatchedJointCLT.lean): Joint five-tuple batched CLT
  (`tendstoInDistribution_batchedFiveTuple`) without dividing by $\sqrt{p_2(T)}$, plus threshold
  continuity helpers (`tendstoInDistribution_ite_gt`, `tendsto_prob_ite_perturb_ne`).
- [`BatchedBandits.lean`](Papers/arxiv_2511_18750/BatchedBandits.lean): Epoch-1 CLT (`tendstoInDistribution_ep1_zVec`),
  Zhang et al. (2020) Proposition 1 (`thompson_postProb_tendstoInDistribution_uniform`), joint
  3-tuple weak limits, and instability theorems (`etc_batched_unstable`, `ucb_batched_unstable`,
  `thompson_batched_unstable`, `lemma_batched_unstable`).
- [`BatchedWeakLimits.lean`](Papers/arxiv_2511_18750/BatchedWeakLimits.lean): Limiting random variables (`etcLimitRV`,
  `ucbLimitRV`, `thompsonClipProb`, `thompsonLimitRV`, `thompsonLiteralRV`, `linearDiffRV`) and
  standardized arm-0 weak convergence (`tendstoInDistribution_batched_arm0`,
  `etc_arm0_tendstoInDistribution`, `ucb_arm0_tendstoInDistribution`,
  `thompson_arm0_tendstoInDistribution`).
- [`BatchedNonNormality.lean`](Papers/arxiv_2511_18750/BatchedNonNormality.lean): MGF identity and tail bounds
  (`mgf_linearDiff_eq`, `exp_neg_half_sq_mul_mgf_linearDiff_le`,
  `half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_ge`,
  `half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_le`), nonzero expectation identity
  (`integral_linearDiff_eq`), unified non-normality criterion (`not_gaussianReal_of_linearDiff`), and
  non-Gaussianity of all three batched limits (`etcLimitRV_not_gaussianReal`,
  `ucbLimitRV_not_gaussianReal`, `thompsonLimitRV_not_gaussianReal`,
  `not_tendstoInDistribution_gaussianReal_of_limit`).
- [`BatchedErrata.lean`](Papers/arxiv_2511_18750/BatchedErrata.lean): Appendix B errata theorems
  (`thompson_literal_normal_of_const_pi`, `thompson_literal_mean_zero_of_symm_clip`), degenerate
  normal cases (`etcLimitRV_one_law`, `thompsonLimitRV_diag_law`, `ucbLimitRV_half_law`), and
  Epoch-2 / literal scaling errata (`etc_literal_scaling_erratum`, `ucb_literal_scaling_erratum`,
  `batched_epoch2_half_pull_sub_tendsto`).
- [`NonVacuityWitness.lean`](Papers/arxiv_2511_18750/NonVacuityWitness.lean): Unconditional joint-hypothesis non-vacuity
  witnesses (`witness_instability_anytimeMOSS_gaussian`,
  `witness_instability_anytimeKLSwitch_bounded01`,
  `witness_instability_anytimeKLSwitch_expFamily`, `witness_batched_bandits_gaussian`)
  instantiating all standing, structural, KL-Pinsker, exponential-family, and batched-bandit
  hypotheses on concrete product probability spaces.

## Correspondence with Source (`main.tex`)

| Source item | Location (`main.tex`) | Primary Lean declaration(s) |
| :--- | :--- | :--- |
| `defn-stability` | `212–218` | `IsStableBandit` |
| `eqn:bandits` | `199–206` | `obsReward`, `banditRegret` |
| `alg:moss`, `tab:upd-rule` | `282–341` | `chooseOptimismArm`, `runOptimismAct`, `ucbMOSS`, `ucbAnytimeMOSS`, `ucbVanillaMOSS`, `ucbOCUCB`, `ucbADAUCB` |
| `tabtwo:upd-rule` | `394–442` | `ucbKLMOSS`, `ucbKLUCBpp`, `ucbKLSwitch`, `ucbAnytimeKLSwitch`, `phiAnytime` |
| `lemma-stab-norm` | `467–477` | `lemma_stab_norm`, `tendstoInDistribution_empMean_of_stable_general` |
| `assump:UCB-func`–`assump:ucb-bound`, `eqn:tail-event` | `558–583` | `IsMeasurableUCB`, `IsSymmetricUCB`, `IsNonPulledAntitone`, `HasTailSandwich`, `tailEvent` |
| `thm:Instability` | `592–595, 843–1004` | `thm_Instability`, `thm_Instability_on_interval`, `thm_instability_of_tailEvent_envelope` |
| `cor:instab-Table-1` | `625–628, 1835–1909` | `cor_instab_MOSS`, `cor_instab_AnytimeMOSS`, `cor_instab_VanillaMOSS`, `cor_instab_OCUCB`, `cor_instab_ADAUCB` |
| `eqn-pinsker`, `cor:instab-Table-2` | `631–646, 1910–1944` | `HasKLMeanPinsker`, `cor_instab_KLMOSS`, `cor_instab_KLUCBpp`, `cor_instab_KLSwitch`, `cor_instab_AnytimeKLSwitch` (plus `_bounded01`, `_expFamily`) |
| `lemma-stab-seq` | `858–860, 1946–1986` | `lemma_stab_seq_of_identDistrib`, `lemma_stab_seq_runOptimismAct` |
| `lemma-MC-decom`, `lemma-mc-indep` | `964–993, 1071–1077` | `counterexample_lemma_MC_decom`, `counterexample_lemma_mc_indep_set`, `lemma_MC_decom_of_const_future`, `lemma_mc_indep_const_future`, `lemma_mc_indep_singleton` |
| `lemma-Deltas` | `997–1002, 1130–1325` | `lemma_Deltas` |
| `lemma-MC`, `lemma-mc-couple` | `1065–1067, 1991–2189` | `lemma_MC`, `lemma_mc_couple` |
| `lemma-max2`, `lemma-maximal` | `1320–1347, 1492–1500` | `lemma_max2`, `lemma_maximal`, `counterexample_lemma_maximal_unscaled` |
| `thm-maximal`, `lemma-M-alpha`, `thm-ost` | `1398–1437` | `thm_maximal`, `lemma_M_alpha`, `thm_ost` |
| `eqn-norm-mean`, `lemma-subG`, `lemma-vopt` | `1526–1579` | `eqn_norm_mean`, `lemma_subG`, `optVarProxy`, `lemma_vopt_orlicz_equiv`, `optVarProxy_sum_le_of_iIndepFun` |
| Batched limiting distribution lemma & Proposition 1 | `1700–1714, 1803–1808` | `etc_arm0_tendstoInDistribution`, `ucb_arm0_tendstoInDistribution`, `thompson_arm0_tendstoInDistribution`, `thompson_postProb_tendstoInDistribution_uniform`, `etcLimitRV_not_gaussianReal`, `ucbLimitRV_not_gaussianReal`, `thompsonLimitRV_not_gaussianReal` |
| `lemma-batched-unstable` | `1718–1827` | `lemma_batched_unstable`, `etc_batched_unstable`, `ucb_batched_unstable`, `thompson_batched_unstable` |

## Formalization Notes

This document records verified mathematical and typographical discrepancies identified during the
Lean 4 formalization of Samya Praharaj and Koulik Khamaru, *"On Instability of Minimax Optimal
Optimism-Based Bandit Algorithms"*, `arXiv:2511.18750v1` (`main.tex`).
All counterexamples and repaired theorems are formally proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2511_18750`.

---

### 1. Set-Conditioned Markov Independence and Unqualified `lemma-MC-decom`

- **Source locations**: `lemma-mc-indep` (`main.tex:1071-1077, 2087-2108`) and `lemma-MC-decom`
  (`main.tex:964-993, 1027-1128`).
- **Discrepancy**:
  1. `lemma-mc-indep` asserts conditional past-future independence of a Markov chain $(Q_t)_{t \ge 1}$
     given a non-singleton set event $\{Q_t \in B\}$. Conditioning on a set event $\{Q_t \in B\}$
     does not factor past and future probabilities in general because different states $x \in B$
     can have distinct future transition probabilities.
  2. `lemma-MC-decom` states $\mathrm{P}(\mathcal{E}_1(T)) = (D_{1,T} / D_{2,T}) D_{3,T}$
     under Assumption `(A1)` alone. Both the literal identity (since $\mathcal{E}_1(T)$ does not
     constrain $V_{1,\gamma_1}(T/(2K)) > \lambda_T$ whereas $D_{1,T}$ does) and the variant
     intersecting $\mathcal{E}_1(T)$ with $\{V_{1,\gamma_1}(T/(2K)) > \lambda_T\}$ fail without an
     additional hypothesis ensuring constant future hit probability across the conditioning event.
- **Counterexamples**:
  - `Papers.arxiv_2511_18750.counterexample_lemma_mc_indep_set`
    (`Papers/arxiv-2511.18750/MarkovDecomposition.lean`): constructs the 2-state constant chain
    $Q_t = Q_0 \in \{0, 1\}$ with $\mathrm{P}(Q_0 = 0) = \mathrm{P}(Q_0 = 1) = 1/2$ and sets
    $A = \{1\}$, $B = \{0, 1\}$, $C = \{1\}$ at $t = 1, m = 1$, where the joint conditional
    probability is $1/2$ while the product of conditional probabilities is $1/4$.
  - `Papers.arxiv_2511_18750.counterexample_lemma_MC_decom`
    (`Papers/arxiv-2511.18750/MarkovDecomCounterexample.lean`): constructs a genuine 2-arm
    symmetric greedy bandit ($K = 2$, $T = 8$, $U_a = \widehat{\mu}_a$, $\gamma_1 = \gamma_2 = 0$,
    $\lambda = 2/5$) with i.i.d. centered $1$-sub-Gaussian rewards
    $\nu = \tfrac{1}{2}\delta_{-1/2} + \tfrac{1}{2}\delta_{1/2}$ and i.i.d. uniform tie-breaking,
    showing $0 < D_{2,T}$ while both $\mathrm{P}(\mathcal{E}_1(T)) \neq (D_{1,T}/D_{2,T}) D_{3,T}$
    and $\mathrm{P}(\mathcal{E}_1(T) \cap \{\lambda < V_{1,\gamma_1}(T/(2K))\}) \neq
    (D_{1,T}/D_{2,T}) D_{3,T}$.
- **Formalization repair & downstream proofs**:
  - `lemma_mc_indep_const_future`, `lemma_mc_indep_singleton`, and
    `lemma_MC_decom_of_const_future` (`MarkovDecomposition.lean`) prove the repaired conditional
    independence and Markov decomposition identities under singleton conditioning or constant future
    transition probabilities across the conditioning event.
  - All main instability theorems (`thm_instability_of_tailEvent_envelope`, `thm_Instability`,
    `thm_Instability_on_interval`, `thm_anytime_instability` in `InstabilityTheorem.lean`) bypass
    `lemma-MC-decom` via disjoint-block independence of future and past reward tapes
    (`exists_const_eventually_le_prob_lockIn_core` in `InstabilityCore.lean`).

---

### 2. Sub-Horizon Stability Assumption at $T / (2K)$

- **Source locations**: `defn-stability` (`main.tex:212-218`) vs. proof step (b)
  (`main.tex:853, 904-907, 1874-1876`).
- **Discrepancy**: Definition `defn-stability` defines stability of an algorithm $\mathcal{A}$ via
  convergence in probability of $n_{a,T} / n^\star_{a,T}$ at the full horizon $T$, whereas
  Section 5 (`main.tex:853, 904-907`) applies `lemma-stab-seq` at the sub-horizon $t_0 = T/(2K)$ to
  deduce $\mathrm{P}(\mathcal{E}_T) \to 1$. For horizon-independent (anytime) policies, full-horizon
  stability implies sub-horizon stability directly; for general horizon-dependent rules `ucb T`, an
  algorithm can depend explicitly on $T$ in early rounds and need not inherit stability at $T/(2K)$
  from stability at $T$ alone.
- **Formalization repair**:
  - Horizon-dependent instability theorems (`thm_Instability`, `thm_Instability_on_interval`, and
    the Table 1 / Table 2 corollaries `cor_instab_MOSS`, `cor_instab_VanillaMOSS`,
    `cor_instab_OCUCB`, `cor_instab_ADAUCB`, `cor_instab_KLMOSS`, `cor_instab_KLUCBpp`,
    `cor_instab_KLSwitch`) explicitly include stability at $T / (2K)$ as a hypothesis.
  - Anytime policies (`IsHorizonIndepUCB`) establish `P(ℰ_Tᶜ) → 0` from full-horizon stability
    alone (`tendsto_prob_compl_tailEvent_of_horizonIndep`), so `thm_anytime_instability`,
    `cor_instab_AnytimeMOSS`, and `cor_instab_AnytimeKLSwitch` are proved unconditionally.

---

### 3. Optimal Variance Proxy Subadditivity Without Independence (`lemma-vopt` Part 3)

- **Source location**: `lemma-vopt` part 3 (`main.tex:1576`).
- **Discrepancy**: `main.tex:1576` asserts $\mathrm{Var}_G\bigl(\sum_{i=1}^n X_i\bigr) \le
  \sum_{i=1}^n \mathrm{Var}_G(X_i)$ without an independence assumption (in general, $\sqrt{\mathrm{Var}_G}$
  is subadditive so $\mathrm{Var}_G(X_0 + X_1) \le 4$ when $\mathrm{Var}_G(X_i) = 1$).
- **Counterexample & repair**:
  - `Papers.arxiv_2511_18750.counterexample_lemma_vopt_part3_dependent`
    (`Papers/arxiv-2511.18750/OptimalVarianceProxy.lean`): takes $X_0 = X_1 = \mathrm{id}$ under
    $\mathcal{N}(0, 1)$, giving $\mathrm{Var}_G(X_0) = \mathrm{Var}_G(X_1) = 1$ and
    $\mathrm{Var}_G(X_0 + X_1) = 4 > 1 + 1$.
  - `Papers.arxiv_2511_18750.optVarProxy_sum_le_of_iIndepFun` (`OptimalVarianceProxy.lean`)
    proves linear subadditivity under `iIndepFun`.

---

### 4. Sample-Mean Maximal Inequality Factors (`lemma-maximal`)

- **Source locations**: `lemma-maximal` (`main.tex:1339-1347, 1492-1500`).
- **Discrepancy**: The printed statement includes an unscaled $1 / \sqrt{N}$ factor on the first
  boundary/expectation term and an unscaled sum $\sum_{k=\lceil \alpha N\rceil}^{\lfloor \beta N\rfloor}
  (k + 1)^{-1} \sqrt{2/\pi}$ (missing $\sqrt{k}$ in the denominator). With arbitrary $N$ and
  $0 < \alpha < \beta \le 1$, choosing $\alpha = 100/N$ and $\beta = 101/N$ fixes the window to
  $[100, 101]$ while driving $1/\sqrt{N} \to 0$, contradicting the upper bound with
  $\sum_{k=100}^{100} ((k+1)\sqrt{k})^{-1} \sqrt{2/\pi}$. (For fixed $\alpha, \beta > 0$ as in
  `lemma-max2`, the difference between $\sqrt{\beta N}$ and $\sqrt{N}$ is absorbed into a
  constant, and $\sum_{k=a}^{b-1} ((k+1)\sqrt{k})^{-1} = O(N^{-1/2})$.)
- **Counterexample & repair**:
  - `Papers.arxiv_2511_18750.counterexample_lemma_maximal_unscaled`
    (`Papers/arxiv-2511.18750/MaximalInequality.lean`): proves the literal $1 / \sqrt{N}$ scaling
    cannot hold uniformly over $N$ and $0 < \alpha < \beta \le 1$.
  - `Papers.arxiv_2511_18750.lemma_maximal` (`MaximalInequality.lean`) proves the repaired
    interval bound on $[a, b]$ with $(\sqrt{b})^{-1}$ and $\sum_{k=a}^{b-1} ((k+1)\sqrt{k})^{-1}$.

---

### 5. Table 1, Table 2, and Appendix E UCB Formulæ

- **ADA-UCB (`tab:upd-rule`, `main.tex:335-336`)**:
  - Printed text has a comma typo $\sqrt{n_{a,t}, n_{j,t}}$ (intended geometric mean
    $\sqrt{n_{a,t} n_{j,t}}$, formalized as `adaHarmonic`) and uses lowercase $k$ for $K$.
  - The printed logarithm omits $\log^+ = \max\{0, \log(\cdot)\}$. On valid balanced/lock-in pull
    counts ($K = 2$, $T \ge 16$, $n_0 + n_1 = T$, $n_b \ge T/(4K^2)$), one can have $T < H_0$ so
    $\log(T / H_0) < 0$, proved in `Papers.arxiv_2511_18750.adaUCB_log_neg_on_lockIn`
    (`Papers/arxiv-2511.18750/MossTable1.lean`). `ucbADAUCB` uses `max 0 (Real.log ...)`, which
    agrees on all nonnegative arguments and keeps the square root argument well-signed.
- **Anytime-KL-UCB-SWITCH upper envelope (`main.tex:1933`)**:
  - Appendix E defines $U^{(1)}_a(t) = \widehat{\mu}_a(t) + \sqrt{\phi(T/n_{a,t})/n_{a,t}}$ with
    coefficient $1$, which dominates the KL-UCB branch when the Pinsker constant $c$ in
    `eqn-pinsker` satisfies $c \ge 1$ (e.g., `[0, 1]`-supported rewards where $c = 2$), but not in
    general for canonical exponential families with larger uniform variance bound $V_{\max} > 1/2$
    (where $c = 1/(2 V_{\max}) < 1$). `ucbAnytimeKLSwitchUpper c`
    (`Papers/arxiv-2511.18750/MossTable2.lean`) uses coefficient `max (1 / c) (1 / 2)`, dominating
    both branches for all $c > 0$.
- **Minor typographical notes**: `main.tex:308` refers to `cor:instab-Table-1` (Corollary 1) instead
  of `tab:upd-rule` (Table 1); `main.tex:419` writes $U^M_a(t)$ (`\log^+`) in KL-UCB-SWITCH.

---

### 6. Appendix B Batched Bandits (`append-instab-non-norm`, `main.tex:1655-1827`)

- **Literal Thompson limiting random variable (`main.tex:1711`)**:
  - For any constant $\pi_* \in [0, 1]$, the literal difference `thompsonLiteralRV (fun _ ↦ piStar)`
    has exact distribution $\mathcal{N}(0, 1)$ (`Papers.arxiv_2511_18750.thompson_literal_normal_of_const_pi`,
    `Papers/arxiv-2511.18750/BatchedErrata.lean`).
  - Even for the random limiting clipped posterior `thompsonClipProb piMin piMax` with symmetric
    clipping $\pi_{\min} + \pi_{\max} = 1$, `thompsonLiteralRV (thompsonClipProb piMin piMax)` is odd
    under $(Z_1, Z_2, Z_3, Z_4) \mapsto (Z_2, Z_1, Z_4, Z_3)$ and has mean $0$
    (`Papers.arxiv_2511_18750.thompson_literal_mean_zero_of_symm_clip`), whereas the true clipped
    batched Thompson limit `thompsonLimitRV piMin piMax` (`thompson_arm0_tendstoInDistribution`,
    `BatchedWeakLimits.lean`) has strictly negative expectation and is non-Gaussian
    (`thompsonLimitRV_not_gaussianReal`, `BatchedNonNormality.lean`).
- **Degenerate boundary parameters (`main.tex:1657, 1685, 1707-1713`)**:
  - `etcLimitRV 1`, `thompsonLimitRV pi0 pi0` ($\pi_0 \ge 0$), and `ucbLimitRV (1/2)` each reduce to
    $\mathcal{N}(0, 1)$ (`etcLimitRV_one_law`, `thompsonLimitRV_diag_law`, `ucbLimitRV_half_law` in
    `BatchedErrata.lean`) and miss the instability hypotheses. Non-normality and instability require
    $\varepsilon \in (0, 2) \setminus \{1\}$ for ETC, $\pi_{\max} \in (1/2, 1]$ for batched UCB,
    and $0 < \pi_{\min} < \pi_{\max} < 1$ for clipped Thompson sampling.
- **Arm-pull fraction scaling in the Appendix B proofs (`main.tex:1755, 1765, 1773, 1780, 1822-1823`)**:
  - Because Epoch 2 lasts $T/2$ rounds and Epoch 1 pulls arm $0$ with probability $p_1 = 1/2$, the
    arm-0 pull fraction $n_{0,T}/T$ concentrates around $1/4 + p_2(T)/2$, and the Epoch-2
    contribution $(n_{0,T} - n_{1,0})/T$ concentrates around $p_2(T)/2$ rather than $p_2(T)$,
    $\varepsilon/2$, or $1 - \pi_{\max}$ (`etc_literal_scaling_erratum`, `ucb_literal_scaling_erratum`,
    and `batched_epoch2_half_pull_sub_tendsto` in `BatchedErrata.lean`).
- **Additional proof typos**: `main.tex:1661, 1687` write $T/4$ in subscripts where Epoch 1 ends at
  $T/2$; `main.tex:1734, 1743` repeat $\widehat{\mu}_{1,T/2}$ on both sides of the inequality; and
  `main.tex:1791-1799` contains index/constant slips ($n_{2,T}$ for $n_{2,T/2}$, missing normalization
  in $\sqrt{n_{2,T}} \widehat{\mu}_{1,T/2}$, and $\mathcal{N}(0, 2-\varepsilon)$ / $\sqrt{1+\varepsilon}$).
  All batched instability and weak-limit theorems are proved directly without these steps in
  `BatchedBandits.lean`, `BatchedWeakLimits.lean`, and `BatchedNonNormality.lean`.
