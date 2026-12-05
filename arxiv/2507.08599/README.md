# Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback

Lean 4 formalization of `arXiv:2507.08599v3` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback*
- **Author(s)**: Haricharan Balasundaram, Krishna Jagannathan
- **Copyright**: Copyright © 2026 Haricharan Balasundaram, Krishna Jagannathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08599 (`arXiv:2507.08599v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing **Haricharan
Balasundaram and Krishna Jagannathan**, *Learning to Transmit Over Unknown Erasure Channels with
Empirical Erasure Rate Feedback*, `arXiv:2507.08599v3`, along with their compiling counterexamples
(proved under standard Lean axioms) and sharp amended statements in `Papers/arxiv_2507_08599/`.

---

### 1. Euler–Maclaurin and Berry–Esseen Remainder Order in Theorem 3.2

- **Source location (`arXiv:2507.08599v3`)**: Section III-A, Theorem 3.2
  (`3.1_exploration_exploitation.tex`, lines 70–76) and Appendix B (`appendix_proof_of_theorems.tex`, lines 20–52).
- **Source statement**: With $\epsilon_{\mathrm{block}}(b) \equiv
  Q\left(b\sqrt{\frac{T_e}{\delta(1 - \delta)}}\right)$ (as set on line 65 of
  `3.1_exploration_exploitation.tex` and line 49 of `appendix_proof_of_theorems.tex`), Theorem 3.2
  writes
  $$\mathcal{N}(b, \delta, T, T_e) = T_t \left((1 - \delta - b)(1 - \epsilon_{\mathrm{block}}(b)) -
    \sqrt{\frac{\delta(1 - \delta)}{2\pi T_e}}
    e^{-\frac{(Q^{-1}(\epsilon_{\mathrm{block}}(b)))^2}{2}}\right) +
    O\left(\frac{T_t}{T_e^{3/2}}\right).$$
- **Explanation**: The continuous Gaussian integral in Appendix B (lines 42–46) indeed evaluates to
  the displayed leading term up to an exponentially small tail of order $O(T_t / T_e^{3/2})$.
  However, passing from the discrete binomial sum $F_s(b, \delta, T_e)$ in Equation (25) to the continuous integral in Step (b) and substituting the
  Gaussian approximation $\epsilon_{\mathrm{block}}(b) = Q(b\sqrt{T_e / (\delta(1 - \delta))}) +
  O(T_e^{-1/2})$ from Theorem 3.1 on line 49 of `appendix_proof_of_theorems.tex` introduces an
  Euler–Maclaurin endpoint correction of order $\Theta(T_e^{-1/2})$ on $F_s$ (and hence
  $\Theta(T_t / \sqrt{T_e})$ on $\mathcal{N}$). Concretely, at $\delta = 1 / 2$ and $b = 0$
  ($\epsilon_{\mathrm{block}} = 1 / 2$) with even $T_e = 2m$ ($m \ge 1$), the exact telescoping
  identity and binomial symmetry yield $F_s(0, 1 / 2, 2m) = 1 / 4$, whereas the displayed Gaussian
  leading term is $1 / 4 - \frac{1}{2\sqrt{2\pi T_e}}$, differing by
  $+\frac{1}{2\sqrt{2\pi T_e}} = \Theta(T_e^{-1/2})$. Since downstream Theorems 3.3–3.5 use only
  the leading-order formula (omitting the remainder term), all downstream results remain unaffected.
- **Counterexamples and amended statements in Lean**:
  - Exact evaluation at $\delta = 1 / 2$, $b = 0$, $T_e = 2m$ ($m \ge 1$) and disproofs (both
    uniform and asymptotic in $T_e$ and $T > T_e$) of an $O(T_t / T_e^{3/2})$ bound between the
    discrete throughput and the Gaussian-plug-in leading expression:
    `Papers.arxiv_2507_08599.normThroughputFs_half_even_zero`,
    `Papers.arxiv_2507_08599.leadingThroughputFs_half_even_zero`,
    `Papers.arxiv_2507_08599.not_exists_normThroughputFs_sub_leadingThroughputFs_le_inv_rpow_three_halves`,
    and `Papers.arxiv_2507_08599.not_exists_eventually_stepSuccessBits_sub_inv_rpow_three_halves`
    in `Papers/arxiv_2507_08599/EstimateThenTransmit.lean`.
  - Exact binomial telescoping closed form for $F_s$, Appendix B Lemma lower bound, exact
    $O((T - T_e) / T_e^{3/2})$ bound for the continuous Gaussian integral, and non-asymptotic
    $O((T - T_e) / \sqrt{T_e})$ bound for the discrete binomial sum:
    `Papers.arxiv_2507_08599.sum_rate_mul_binomialPMF_eq`,
    `Papers.arxiv_2507_08599.leadingThroughputFs_le_gaussianThroughputIntegral`,
    `Papers.arxiv_2507_08599.gaussianThroughputIntegral_eq`,
    `Papers.arxiv_2507_08599.abs_mul_gaussianThroughputIntegral_sub_leadingSuccessBitsOfBackoff_le`,
    and `Papers.arxiv_2507_08599.abs_stepSuccessBits_sub_leadingSuccessBitsOfBackoff_le` in
    `Papers/arxiv_2507_08599/EstimateThenTransmit.lean`.

---

### 2. Pilot-Block Deduction and Boundary Offset in Theorem 3.5

- **Source location (`arXiv:2507.08599v3`)**: Section III-B, Theorem 3.5 (`3.2_windowing.tex`,
  lines 5 & 9–20) and Appendix E
  (`appendix_proof_of_theorems.tex`, lines 100–118).
- **Source statement**: With blocklengths $T_i = 2^{i - 1}$ ($1 \le i \le M$, $T = 2^M - 1$),
  Section 3.2 (line 5) defines transmission only on blocks $i > 1$ (since block 1 of length
  $T_1 = 1$ is a pure estimation pilot block with no prior empirical estimate), whereas Appendix E
  (lines 102 and 112) indexes the sum from $i = 1$ to $M$ with $\sqrt{2^{i-1} - 1}$ in the
  denominator (which vanishes at $i = 1$) and Theorem 3.5 displays
  $$T(1 - \delta)(1 - \epsilon_{\mathrm{block}}) -
    \frac{\sqrt{2(T + 1)\delta(1 - \delta)}}{\sqrt{2} - 1}\,
    \mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{block}}) \le
    \mathcal{N}(\epsilon_{\mathrm{block}}, \delta, M, \vec{T}) \le
    T(1 - \delta)(1 - \epsilon_{\mathrm{block}}) -
    \frac{\sqrt{(T + 1)\delta(1 - \delta)}}{\sqrt{2} - 1}\,
    \mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{block}}).$$
- **Explanation**: Summing strictly over the $M - 1$ transmission blocks $i = 2, \dots, M$ gives
  total transmission blocklength $\sum_{i=2}^M 2^{i-1} = 2^M - 2 = T - 1$ and exact throughput
  $$\mathcal{N}(\epsilon_{\mathrm{block}}, \delta, M, \vec{T}) =
    (T - 1)(1 - \delta)(1 - \epsilon_{\mathrm{block}}) -
    \sqrt{\delta(1 - \delta)}\,\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{block}})
    \sum_{i=2}^M \frac{2^{i-1}}{\sqrt{2^{i-1} - 1}}.$$
  Two minor omissions affect the displayed inequalities:
  1. In the upper bound (`3.2_windowing.tex`, line 11), replacing $\sum_{i=2}^M (\sqrt{2})^{i-1} =
     \frac{\sqrt{T + 1} - \sqrt{2}}{\sqrt{2} - 1}$ by $\frac{\sqrt{T + 1}}{\sqrt{2} - 1}$
     increases the subtracted penalty term; at $\delta = 1/2, \epsilon_{\mathrm{block}} = 1/2$, this
     overshoot exceeds the 1-bit pilot deduction $(1 - \delta)(1 - \epsilon_{\mathrm{block}}) = 1/4$,
     reversing the displayed upper bound for every $M \ge 1$.
  2. In the lower bound (`3.2_windowing.tex`, line 14), writing $T$ instead of $T - 1$ omits the
     1-bit pilot deduction $(1 - \delta)(1 - \epsilon_{\mathrm{block}})$; for small $\delta$ (e.g.,
     $\delta = 1/100, \epsilon_{\mathrm{block}} = 1/2, M = 2$), the pilot deduction outweighs the
     slack in the $\sqrt{2}$ penalty bound, reversing the displayed lower bound.
  Retaining $T - 1$ and the exact geometric-sum numerators $\sqrt{T + 1} - \sqrt{2}$ and
  $\sqrt{2(T + 1)} - 2$ repairs both inequalities and preserves the $\Theta(\sqrt{T})$ regret
  conclusion against both the capacity oracle and the actual finite-blocklength oracle.
- **Counterexamples and amended statements in Lean**:
  - Counterexample reversing the displayed upper bound for all $M \ge 1$ at $\delta = 1/2,
    \epsilon_{\mathrm{block}} = 1/2$, and counterexample reversing the displayed lower bound at
    $\delta = 1/100, \epsilon_{\mathrm{block}} = 1/2, M = 2$:
    `Papers.arxiv_2507_08599.paperGeomWindowUpperBound_lt_geomWindowSuccessBits_half` and
    `Papers.arxiv_2507_08599.geomWindowSuccessBits_lt_paperLowerBound_witness` in
    `Papers/arxiv_2507_08599/Windowing.lean`.
  - Sharp amended lower and upper bounds, exact pilot-excluded sum expansion, and resulting
    two-sided $\Theta(\sqrt{T})$ regret bounds against both `capacityOracleBits` and
    `oracleSuccessBits`:
    `Papers.arxiv_2507_08599.geomWindowSuccessBits_eq_sum_range`,
    `Papers.arxiv_2507_08599.geomWindowSuccessBits_ge_repairedLowerBound`,
    `Papers.arxiv_2507_08599.geomWindowSuccessBits_ge_lowerBound`,
    `Papers.arxiv_2507_08599.geomWindowSuccessBits_le_repairedUpperBound`,
    `Papers.arxiv_2507_08599.geomWindowRegret_two_sided_sqrt_bounds`, and
    `Papers.arxiv_2507_08599.exists_geomWindowRegret_oracle_two_sided_sqrt_bounds` in
    `Papers/arxiv_2507_08599/Windowing.lean`.

## Mathematical Overview and Scope

This directory formalizes the mathematical definitions, theorems, lemmas, and appendix proofs of
`arXiv:2507.08599v3` under standard Lean axioms. The paper studies finite-horizon reliable
transmission over a Binary Erasure Channel (BEC) with unknown erasure probability $\delta \in (0, 1)$
when the transmitter can infrequently query the receiver for the empirical erasure rate experienced
so far:

1. **Finite-Blocklength Binary Erasure Channel Coding (Section 2)**:
   - Single-letter BEC defined directly via `InformationTheory.erasureChannel` applied to
     `PMF.pure` (with capacity $1 - \delta$), its $n$-fold memoryless extension
     $W_\delta^n : \{0, 1\}^n \to \mathrm{PMF}(\{0, 1, ?\}^n)$, input-output compatibility, erasure
     patterns, average and maximum block decoding error probabilities $\epsilon_{\mathrm{av}}$ and
     $\epsilon_{\max}$, and $(n, |\mathcal{C}|, \epsilon)$-codes.
   - Proofs under standard Lean axioms of the Polyanskiy–Poor–Verdú random-coding achievability
     bound (Theorem 2.1, for average error over general rates and for maximum error over
     $\mathbb{F}_2$-linear block codes at dyadic rates), the converse lower bound (Theorem 2.2, via
     erasure-fiber counting), and the second-order normal approximation
     $r^*(n, \epsilon) = (1 - \delta) - \sqrt{\frac{\delta(1 - \delta)}{n}} Q^{-1}(\epsilon) +
     O(1 / n)$ (Theorem 2.3, proved for both maximum-error `optimalRate` matching Section 2.1 and
     average-error `optimalAvgRate`).
   - Maximum-error oracle throughput $\mathcal{N}^o(\epsilon_{\mathrm{block}}) = T \cdot r^*(T,
     \epsilon_{\mathrm{block}}) \cdot (1 - \epsilon_{\mathrm{block}})$, strategy regret
     $\mathcal{R}(\epsilon_{\mathrm{block}}) = \mathcal{N}^o(\epsilon_{\mathrm{block}}) -
     \mathcal{N}(\epsilon_{\mathrm{block}})$, and the rate-one blocklength-weighted block-error
     interpretation in Section 2.4 (`rate_one_weighted_block_error_throughput`).

2. **Estimate-then-Transmit Strategy (Section 3.1 & Appendices A–D)**:
   - Two-phase protocol with an estimation phase of length $T_e$ (observing $K \sim
     \mathrm{Bin}(T_e, \delta)$ erasures and empirical erasure rate $\hat{\delta} = K / T_e$) and
     a transmission phase of length $T_t = T - T_e$ at rate $\rho = \max(0, 1 - \hat{\delta} - b)$
     with backoff $b \ge 0$.
   - Exact expectation formulas for $\epsilon_{\mathrm{block}}(b)$ and
     $\mathcal{N}(\epsilon_{\mathrm{block}}, \delta, T, T_e)$, together with the exact
     $s_k = \min(1, k / T_e + b)$ Equations (14)–(15) identities and finite-blocklength bounds
     instantiated on `becOptAvgErrProb` and `becOptMaxErrProb` (`EttStepError.lean`).
   - Under the step function approximation $\epsilon_{\mathrm{step}}(\delta, n, r) =
     \mathbf{1}\{r > 1 - \delta\}$, quantitative Berry–Esseen error approximation
     $\epsilon_{\mathrm{block}}(b) = Q\left(b\sqrt{\frac{T_e}{\delta(1 - \delta)}}\right) +
     O\left(\frac{1}{\sqrt{T_e}}\right)$ (Theorem 3.1 & Appendix A; `EttStepError.lean`).
   - Exact binomial first-moment telescoping identity for the normalized throughput $F_s$,
     Appendix B Lemma lower bound, closed-form evaluation of the Gaussian integral approximation in
     Appendix B with $O(T_t / T_e^{3/2})$ tail remainder, non-asymptotic discrete-to-Gaussian
     throughput bounds ($O(T_t / \sqrt{T_e})$), and lattice-shift refutation of the
     $O(T_t / T_e^{3/2})$ discrete remainder claim (Theorem 3.2 & Appendix B; Note #1;
     `EstimateThenTransmit.lean`).
   - Fixed-$\epsilon_{\mathrm{block}}$ coupled optimization along
     $b(T_e) = \sqrt{\frac{\delta(1 - \delta)}{T_e}} Q^{-1}(\epsilon_{\mathrm{block}})$
     matching Theorem 3.3 / Equation (18) and Appendix C (plus auxiliary constant-$(b,
     \epsilon_{\mathrm{block}})$ partial optimization), yielding unique global maximality,
     $\Theta(T^{2/3})$ exploration length scaling, two-sided $\Theta(T^{2/3})$ regret against the
     actual finite-blocklength oracle `oracleSuccessBits`, and an end-to-end $O(T^{2/3})$ regret
     bound for the discrete `stepSuccessBits` strategy; plus optimal rate backoff $b^*$
     characterization in terms of $\epsilon_{\mathrm{block}}^*$ (Theorem 3.4 & Appendix D).

3. **Windowing Strategies and Regret Comparisons (Sections 3.2–4 & Appendix E)**:
   - Multi-block windowing strategies over $M$ blocks $\vec{T} = (T_1, \dots, T_M)$ where block 1
     is a pure estimation pilot block and blocks $i = 2, \dots, M$ transmit using cumulative prior
     bits $T_{e, i} = \sum_{j=1}^{i-1} T_j > 0$, requiring $M - 1$ empirical erasure rate queries;
     Geometric Windowing specialization $T_i = 2^{i - 1}$ ($T = 2^M - 1$, $M - 1 = \log_2(T + 1) -
     1 = O(\log T)$ queries).
   - Strict positivity of `gaussianPenaltyFactor` on $(0, 1)$ via Mills' ratio, sharp amended
     lower and upper throughput bounds for Geometric Windowing, and two-sided $\Theta(\sqrt{T})$
     regret bounds against both `capacityOracleBits` and actual finite-blocklength
     `oracleSuccessBits` (Theorem 3.5 & Appendix E; Note #2).
   - Asymptotic dominance $\lim_{T \to \infty} \sqrt{T} / T^{2/3} = 0$ comparing Geometric
     Windowing to Estimate-then-Transmit (Section 3.3) and the single-query trade-off lower bound
     $\inf_{0 < n \le T / 2} (T - n) / \sqrt{n} = \sqrt{T / 2}$ discussed in Section 4.

Note: Numerical plots referenced in Sections 2 and 3 (`assets/*.pdf` in the paper source) are
illustrative empirical figures and are not part of the formal theorem statements.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Sections 2–3 (Core definitions) | `Papers/arxiv_2507_08599/Defs.lean` | `gaussianQInv`, `becSingleChannel` (via `InformationTheory.erasureChannel`), `infoCapacity_becSingleChannel`, `becChannel`, `avgErrProb`, `maxErrProb`, `IsBECCode`, `becOptAvgErrProb`, `becOptMaxErrProb`, `ppvUpperBound`, `ppvLowerBound`, `optimalRate`, `optimalAvgRate`, `normalApproxRate`, `oracleSuccessBits`, `strategyRegret`, `effectiveErrProb`, `expectedSuccessBits`, `paperFractionUpperBound`, `stepErrProb`, `normThroughputFs`, `leadingSuccessBits`, `leadingSuccessBitsOfErr`, `windowingSuccessBits`, `geomWindowSuccessBits` |
| Section 2.1–2.2 (`2_preliminaries_and_problem_statement.tex`) | `Papers/arxiv_2507_08599/Preliminaries.lean` | BEC transition law, Definitions 1–3 properties, Theorem 2.1 (`exists_code_avgErrProb_le_ppvUpperBound`, `exists_code_maxErrProb_le_ppvUpperBound`), Theorem 2.2 (`ppvLowerBound_le_avgErrProb`, `ppvLowerBound_le_maxErrProb`) |
| Section 2.2–2.3 (`2_preliminaries_and_problem_statement.tex`) | `Papers/arxiv_2507_08599/NormalApprox.lean` | Theorem 2.3 (`exists_abs_optimalAvgRate_sub_normalApproxRate_le`, `exists_abs_optimalRate_sub_normalApproxRate_le`), Equation (9) (`exists_abs_oracleSuccessBits_sub_capacityOracleBits_le`) |
| Section 3.1 (Eqs. (13)–(16), Thm 3.1) & Appendix A | `Papers/arxiv_2507_08599/EttStepError.lean` | Equations (13)–(15) exact $s_k = \min(1, k / T_e + b)$ bounds (`paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound`, `paperFractionLowerBound_le_expectedSuccessBits_becOptAvgErrProb`, `paperFractionLowerBound_le_expectedSuccessBits_becOptMaxErrProb`, `expectedSuccessBits_ppvLowerBound_eq_paperFractionUpperBound`, `expectedSuccessBits_becOptMaxErrProb_le_paperFractionUpperBound`), Theorem 3.1 (`abs_stepEffectiveErrProb_sub_gaussianEffectiveErrProb_le`) |
| Section 3.1 (Eqs. (16)–(17), Thm 3.2) & Appendix B | `Papers/arxiv_2507_08599/EstimateThenTransmit.lean` | Appendix B Lemma (`leadingThroughputFs_le_gaussianThroughputIntegral`), Theorem 3.2 (`sum_rate_mul_binomialPMF_eq`, `gaussianThroughputIntegral_eq`, `abs_mul_gaussianThroughputIntegral_sub_leadingSuccessBitsOfBackoff_le`, `abs_stepSuccessBits_sub_leadingSuccessBitsOfBackoff_le`), Note #1 counterexamples |
| Section 3.1 (second half) & Appendices C–D | `Papers/arxiv_2507_08599/Optimization.lean` | Theorem 3.3 fixed-$\epsilon_{\mathrm{block}}$ coupled optimization (`hasDerivAt_leadingSuccessBitsOfErr_Te`, `deriv_leadingSuccessBitsOfErr_Te_eq_zero_iff`, `existsUnique_optimal_Te_coupled_in_Ioo`, `optimal_Te_coupled_two_sided_rpow_bounds`), auxiliary constant-$b$ optimization (`hasDerivAt_leadingSuccessBits_Te`, `existsUnique_optimal_Te_in_Ioo`), two-sided $\Theta(T^{2/3})$ oracle regret (`exists_ettRegret_oracle_two_sided_rpow_two_thirds`) and discrete $O(T^{2/3})$ regret (`exists_stepSuccessBits_oracle_regret_le_rpow_two_thirds`), Theorem 3.4 (`hasDerivAt_leadingSuccessBitsOfBackoff`, `existsUnique_optimal_backoff_pos`) |
| Sections 3.2–4 & Appendix E | `Papers/arxiv_2507_08599/Windowing.lean` | Pilot-block-safe `windowingSuccessBits_eq_sum_leadingSuccessBits`, query count `geomWindow_queryCount`, Theorem 3.5 amended bounds (`geomWindowSuccessBits_ge_repairedLowerBound`, `geomWindowSuccessBits_le_repairedUpperBound`), Note #2 counterexamples (`paperGeomWindowUpperBound_lt_geomWindowSuccessBits_half`, `geomWindowSuccessBits_lt_paperLowerBound_witness`), two-sided $\Theta(\sqrt{T})$ regret against both `capacityOracleBits` and `oracleSuccessBits` (`geomWindowRegret_two_sided_sqrt_bounds`, `exists_geomWindowRegret_oracle_two_sided_sqrt_bounds`), strategy comparisons, rate-one weighted block-error identity (`rate_one_weighted_block_error_throughput`) |
| Umbrella export | `Papers/arxiv_2507_08599.lean` | Public re-export of all paper modules |
