# Minimizing Age of Detection for a Markov Source over a Lossy Channel (`arXiv:2503.02285v1`)

Lean 4 formalization of Shivang Garde, Jaya Prakash Champati, and Arpan Chattopadhyay, *Minimizing Age of Detection for a Markov Source over a Lossy Channel* (`arXiv:2503.02285v1`).

All definitions, sound claims, CMDP duality and Beutler–Ross randomization theorems, renewal-reward and zero-wait rate theorems, and formal refutations of Proposition 1 (`main.tex:166-188`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms and zero `sorry` placeholders. Proposition 1 (`main.tex:166-188`) is refuted under both literal Eq. (5) (`aodCost`) and diagonal-restored `repairedAoDCost`; see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Minimizing Age of Detection for a Markov Source over a Lossy Channel*
- **Author(s)**: Shivang Garde, Jaya Prakash Champati, Arpan Chattopadhyay
- **Copyright**: Copyright © 2025 Shivang Garde, Jaya Prakash Champati, Arpan Chattopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02285 (`arXiv:2503.02285v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition 1** (`main.tex:166-188`, `arXiv:2503.02285v1`): Refuted under standard Lean axioms by `Papers.arxiv_2503_02285.prop1_disproof_avg_aod_ne_age_penalty` (and under the diagonal-restored stage cost by `Papers.arxiv_2503_02285.prop1_repaired_cost_disproof_periodic_two`) in [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean). See [Formalization Notes](#formalization-notes) for details and exact algebraic discrepancies.

Downstream results not formalized (depend on refuted Proposition 1): None

## Scope

- **Numerical plots & remarks**: The 2-state source parameters and threshold bounds in Section III (`main.tex:297`, `p01 = 0.02`, `p10 = 0.01`, `q = 0.8`, `ν = 0.1`, `M₁ = M₂ = 19`) are instantiated via `Papers.arxiv_2503_02285.numTwoStateP` and `Papers.arxiv_2503_02285.numTwoState_truncAoD_witness`. Empirical plot comparisons (Figs. 2–5) and Section IV conclusion remarks contain no additional mathematical theorems.

## Module Map

### Paper-Specific Modules (`Papers/arxiv_2503_02285/`)

- [Papers/arxiv_2503_02285.lean](Papers/arxiv_2503_02285/): Root export module importing all paper modules.
- [Defs.lean](Papers/arxiv_2503_02285/Defs.lean): Ergodic source DTMC (`IsErgodicDTMC`), countable MDP state space `AoDState X := ℕ × ℕ+ × X × X`, step transition PMF `aodStepPMF` (Eqs. (1)–(4)), Eq. (5) stage cost `aodCost` / `aodCostSimplified`, diagonal-restored `repairedAoDCost`, Lagrangian stage cost `lagrangianAoDCost` (Eq. (7)), and `MDP.trajMeasure` Cesàro finite-horizon averages (Eq. (6)).
- [CMDP.lean](Papers/arxiv_2503_02285/CMDP.lean): Infinite-horizon `liminf`/`limsup` averages and dual objective `aodDualObj` (Eq. (8)), weak duality (`aodCMDP_weak_duality`), Lagrangian optimality & complementary slackness sufficiency (`aodCMDP_optimal_of_lagrangian_eq`, `aodCMDP_optimal_of_lagrangian_eq_pos`), monotonicity of sampling frequency in `λ` (`aodCMDP_usage_antitone_of_lagrangian_optimal`), convex-combination bracketing (`exists_convex_combination_usage_eq`), and `neverSamplePolicy` degeneracy (`avgExpectedAoD_neverSamplePolicy_eq_zero`).
- [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean): Finite geometric sum identity (`sum_one_sub_diag_pow_eq`), cycle-sum discrepancy (`agePenaltyCycleExpr_sub_repairedAoDCycleSum`), symmetric ergodic 2-state witness `symmTwoStateP`, standard-Lean-axioms refutations of Proposition 1 (`prop1_disproof_avg_aod_ne_age_penalty`, `prop1_repaired_cost_disproof_periodic_two`), geometric renewal-reward rate (`geometric_renewal_reward_rate`), and zero-wait policy sampling rate (`zeroWaitPolicy_avgExpectedUsage_tendsto_q`, `main.tex:391`).
- [TruncatedAoD.lean](Papers/arxiv_2503_02285/TruncatedAoD.lean): Finite threshold-truncated AoD state space `TruncAoDState X M₁ M₂`, literal kernel `truncAoDKernel` vs. overflow-sampling kernel `truncResetSampleKernel`, unichain proofs (`isUnichainMDP_truncResetSampleKernel`, `isUnichain_mdpPolicyTransitionMatrix_truncAoDKernel`) and multichain separation (`not_isUnichainMDP_truncAoDKernel`), finite unichain CMDP strong duality (`truncAoD_unichain_cmdp_strong_duality`) and Beutler–Ross single-state / two-policy randomization (`truncAoD_beutler_ross_single_state_randomization`), and Section III numerical witness (`numTwoState_truncAoD_witness`).

### Reusable Foundations Added in `PaperLib/`

- [ConstrainedUnichain.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/MarkovDecisionProcess/ConstrainedUnichain.lean): General finite-state unichain CMDP duality and Beutler–Ross randomization theory (`cmdpWeakDuality_stationary`, `cmdpWeakDuality_markovStrategy`, `unichain_cmdp_strong_duality`, `beutler_ross_two_policy_randomization`, `beutler_ross_single_state_randomization`, `cmdp_optimal_of_greedy_feasible`, and `Fin 2 × Bool` witnesses) under standard Lean axioms.

## Formalization Notes

This section records verified mathematical discrepancies and modeling observations in `main.tex` (`arXiv:2503.02285v1`).

### 1. Proposition 1 (`main.tex:166-188`, `arXiv:2503.02285v1`) — Refuted Statement (No Downstream Dependencies)

#### Statement in Source

Proposition 1 (`main.tex:166-188`) considers the ideal lossless channel ($q = 1$) when the receiver takes $u_t = 1$ at times $t = k \tau$ for a fixed period $\tau \in \mathbb{N}_{\ge 1}$, and claims that the time-averaged expected Age of Detection satisfies

$$\lim_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[c(S_t, u_t)] = \frac{\tau - \frac{1 - p^\tau}{1 - p}}{\tau}$$

for a symmetric source chain with common self-transition probability $p = P_{ii}$.

#### Why the Claim Fails

1. **Under the literal stage cost Eq. (5) (`main.tex:149-151`)**:
   In `aodCost` (Eq. (5)), the summation $\sum_{j \ne i} P^{\tau_1}_{ij} p_{jj}^{\tau_2 - 1}$ excludes $j = i$. Whenever $\tau_1 = 0$, $P^0 = I$ has $P^0_{ij} = 0$ for every $j \ne i$, so `aodCost` evaluates identically to $0$ (`aodCost_tau1_zero` in [Defs.lean](Papers/arxiv_2503_02285/Defs.lean)). At $q = 1$, every transition starting from any $s_0$ reaches $\tau_1 = 0$ at $t = 1$ and remains at $\tau_1 = 0$ almost surely for all $t \ge 1$. Consequently, `avgExpectedAoD` converges to $0$ for **every** policy $\pi$ and initial state $s_0$ (`tendsto_avgExpectedAoD_zero_of_q_eq_one` in [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean)), and is identically $0$ at every horizon $T$ when starting from $\tau_1 = 0$.

   In particular, for the genuine ergodic 2-state symmetric DTMC `symmTwoStateP` ($P_{ij} = 1/2$, $p = 1/2$) with $\tau = 2$, $s_0 = (0, 1, 0, 0)$, and periodic policy `periodicTwoPolicy` (`u_t = true` iff $t \bmod 2 = 1$), `avgExpectedAoD` equals $0$ for all $T$, whereas the claimed formula evaluates to $(\tau - (1 - p^\tau)/(1-p)) / \tau = (2 - (1 - 1/4)/(1/2)) / 2 = 1/4 \ne 0$.

2. **Even under diagonal-restored `repairedAoDCost` (including $j = i$)**:
   Restoring the $k = i$ term gives $1 - p_{ii}^{\tau_2 - 1}$ when $\tau_1 = 0$ and $u = \mathrm{false}$, while the leading channel factor $1 - q u_t$ in Eq. (5) still multiplies the sampling slot $u_t = \mathrm{true}$ (at $\tau_2 = \tau$, where $q = 1$) by $1 - 1 = 0$. Summing over one period $\tau$ therefore yields
   $$\sum_{k=0}^{\tau - 2} (1 - p^k) = (\tau - 1) - \frac{1 - p^{\tau - 1}}{1 - p}$$
   rather than $\tau - \frac{1 - p^\tau}{1 - p}$, differing by the missing slot-$\tau$ term $1 - p^{\tau - 1}$ (`agePenaltyCycleExpr_sub_repairedAoDCycleSum` in [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean)). At $\tau = 2$ on `symmTwoStateP`, slot $k = 0$ ($\tau_2 = 1$) has $1 - p^0 = 0$ and slot $k = 1$ ($u_t = \mathrm{true}$) has $1 - q u_t = 0$, so even `repairedAoDCost` has exact finite-horizon average $0 \ne 1/4$ for all $T$.

#### Lean 4 Formal Refutations

- `Papers.arxiv_2503_02285.prop1_disproof_avg_aod_ne_age_penalty` in [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean) (proved under standard Lean axioms on `symmTwoStateP`, `q = 1`, `τ = 2`, `periodicTwoPolicy`).
- `Papers.arxiv_2503_02285.prop1_repaired_cost_disproof_periodic_two` in [RenewalErratum.lean](Papers/arxiv_2503_02285/RenewalErratum.lean) (proved under standard Lean axioms for diagonal-restored `repairedAoDCost`).

#### Downstream Impact

None: no subsequent theorem, lemma, or formulation in Sections II-C or III of `main.tex` depends on Proposition 1.

### 2. Consequence of Literal Eq. (5) for Initial States with $\tau_1 = 0$

Because the literal stage cost Eq. (5) (`aodCost`) vanishes whenever $\tau_1 = 0$, starting from any initial state with `s₀.1 = 0` allows `neverSamplePolicy` to preserve $\tau_1 = 0$ almost surely and attain zero average AoD at zero sampling cost (`Papers.arxiv_2503_02285.avgExpectedAoD_neverSamplePolicy_eq_zero` in [CMDP.lean](Papers/arxiv_2503_02285/CMDP.lean)). All CMDP weak duality, Lagrangian optimality, and monotonicity theorems in [CMDP.lean](Papers/arxiv_2503_02285/CMDP.lean) remain valid and apply cleanly to the full formulation.
