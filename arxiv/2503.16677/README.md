# Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL

Lean 4 formalization of Jiewei Feng, Ken R. Duffy, and Muriel Médard,
*"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*,
`arXiv:2503.16677v2` (https://arxiv.org/abs/2503.16677), in `namespace Papers.arxiv_2503_16677`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a mathematical discrepancy identified during the Lean 4 formalization of
Jiewei Feng, Ken R. Duffy, and Muriel Médard,
*"Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL"*,
`arXiv:2503.16677v2` (`ITW_2026.tex`).

---

### Item 1: Low-SNR Limit $\lim_{\beta \to 0} |\Delta|$ in Theorem 1

#### 1. Source Location

- **Version**: `arXiv:2503.16677v2` (`ITW_2026.tex`)
- **Statement**: Section IV (SO Quality - Theory), Theorem 1:
  $$\text{When } \beta \to 0, \text{ which corresponds to the limit of low SNR, we have } \lim_{\beta \to 0} |\Delta| = 2^{-n}.$$
- **Proof step**: Section IV, proof of Theorem 1, eq. (10):
  $$\left|\Delta\right| = \left|1 - 2\psi \pm \sum_{w=0}^{w^*} \Theta(w)\bigl(\rho_0(w, n) - \rho_1(w, n)\bigr)\right| \tag{10}$$
  followed by:
  > *"As $\beta \to 0$, $B_i \to 1/2$, and hence $\Theta(w) \to 2^{-n}$ and $|\Delta| \to 2^{-n}$."*

#### 2. Note

Under the hypotheses of Theorem 1, the bit reliabilities satisfy eq. (6)
($\Gamma_i = \beta i$ for $1$-indexed bit positions $i \in \{1, \ldots, n\}$),
so as $\beta \to 0$:

1. For each $i \in \{1, \ldots, n\}$, $B_i(\beta) = e^{-\beta i} / (1 + e^{-\beta i}) \to 1/2$,
   which gives $\prod_{i=1}^n (1 - 2 B_i(\beta)) \to 0$ and therefore $2\psi(\beta) \to 1$, so
   $1 - 2\psi(\beta) \to 0$.
2. For each logistic weight $w \in \{0, \ldots, w^*\}$,
   $\Theta(w) = e^{-\beta w} \prod_{i=1}^n (1 - B_i(\beta)) \to 2^{-n}$ (eq. (9)).
3. Substituting both limits into eq. (10) yields
   $$\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n} \left|\sum_{w=0}^{w^*} \bigl(\rho_0(w, n) - \rho_1(w, n)\bigr)\right|.$$

By eq. (8) (derived from Euler's Pentagonal Number Theorem, eq. (7)), for $w \le n$:
- $\rho_0(0, n) - \rho_1(0, n) = (-1)^0 = +1$ (for $w = 0 = 0(3\cdot 0 \pm 1)/2$),
- $\rho_0(1, n) - \rho_1(1, n) = (-1)^1 = -1$ (for $w = 1 = 1(3\cdot 1 - 1)/2$),
- $\rho_0(2, n) - \rho_1(2, n) = (-1)^1 = -1$ (for $w = 2 = 1(3\cdot 1 + 1)/2$),
- $\rho_0(3, n) - \rho_1(3, n) = 0$,
- $\rho_0(4, n) - \rho_1(4, n) = 0$,
- $\rho_0(5, n) - \rho_1(5, n) = (-1)^2 = +1$ (for $w = 5 = 2(3\cdot 2 - 1)/2$).

Consequently, the cumulative signed sum
$$S(w^*) = \sum_{w=0}^{w^*} \bigl(\rho_0(w, n) - \rho_1(w, n)\bigr)$$
alternates between $0$ and $\pm 1$ as $w^*$ varies over $\{0, \ldots, n\}$:
- At $w^* = 0$: $S(0) = 1$, so $\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n}$.
- At $w^* = 1$: $S(1) = 1 + (-1) = 0$, so $\lim_{\beta \to 0} |\Delta(\beta)| = 0 \ne 2^{-n}$.
- At $w^* = 2$: $S(2) = 1 - 1 - 1 = -1$, so $\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n}$.

Thus $\lim_{\beta \to 0} |\Delta(\beta)|$ is bounded above by $2^{-n}$ for all $w^* \le n$ (preserving
the paper's concluding interpretation after Theorem 1 that $2^{k-n}|\Delta|$ is bounded by
$2^{k-2n}$ in the low-SNR limit), and equals $2^{-n}$ if and only if $|S(w^*)| = 1$.

#### 3. Lean 4 Counterexample and Sharp Amended Theorems

All results below are formalized and verified in
`Papers/arxiv-2503.16677/OrbgrandDifference.lean`:

- **Counterexample at $w^* = 1$ for every $n \ge 1$**
  (`Papers.arxiv_2503_16677.thm_diff_limit_counterexample_wStar_one`):
  For every block length $n \ge 1$ and received hard-decision word $y \in \mathbb{F}_2^n$, at
  stopping logistic weight $w^* = 1 \le n$,
  $$\lim_{\beta \to 0} |\Delta(\beta)| = 0 \quad \text{and} \quad 0 \ne 2^{-n}.$$
- **Exact low-SNR limit for all $w^* \le n$**
  (`Papers.arxiv_2503_16677.tendsto_abs_orbgrandDelta_nhds_zero`):
  $$\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n} \left|\sum_{w=0}^{w^*} \bigl(\rho_0(w, n) - \rho_1(w, n)\bigr)\right|.$$
- **Universal low-SNR upper bound for all $w^* \le n$**
  (`Papers.arxiv_2503_16677.thm_diff_limit_le_two_pow_neg_n`):
  $$\exists L \le 2^{-n},\quad \lim_{\beta \to 0} |\Delta(\beta)| = L.$$
- **Sharp equality criteria**
  (`Papers.arxiv_2503_16677.thm_diff_limit_eq_two_pow_neg_n` and
  `Papers.arxiv_2503_16677.thm_diff_limit_eq_two_pow_neg_n_at_zero`):
  Whenever $\bigl|\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))\bigr| = 1$ (in
  particular at $w^* = 0$),
  $$\lim_{\beta \to 0} |\Delta(\beta)| = 2^{-n}.$$

## Source & Attribution

- **Title**: *Leveraging Code Structure to Improve Soft Output for GRAND, GCD, OSD, and SCL*
- **Author(s)**: Jiewei Feng, Ken R. Duffy, Muriel Médard
- **Copyright**: Copyright © 2026 Jiewei Feng, Ken R. Duffy, Muriel Médard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16677 (`arXiv:2503.16677v2`); arXiv cs.IT (2025/2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, equations, theorems, proofs, and
calibration identities in Sections II–V of `arXiv:2503.16677v2` (`ITW_2026.tex`) under standard
Lean axioms:

1. **Section II (Soft output formulae)**:
   Memoryless binary-input soft-output channel model, log-likelihood ratios (eq. (1)), bit
   reliabilities, hard-decision demodulation, binary noise effects $Z^n = Y^n \oplus X^n \in
   \mathbb{F}_2^n$, bit error probabilities $B_i = e^{-\Gamma_i} / (1 + e^{-\Gamma_i})$,
   noise-effect posterior likelihoods (eq. (2)), exact ML/MAP blockwise soft output (eq. (3)),
   Forney's approximation (eq. (4)), and the SO-GRAND blockwise soft-output approximation (eq.
   (SO-I)).
2. **Section III (Leveraging Codebook Structure for SO)**:
   Closed-form sum of posterior noise-effect likelihoods over the even and odd Hamming-weight
   cosets of $\mathbb{F}_2^n$, parity-conditioned noise-effect likelihoods, eq. (SO-II)
   (`eq_SO_even`) for Even SO-GRAND (`evenSoGrand`, `thm_even_so`), the generalization to $\delta$
   disjoint even subsets (eq. (5), `eq_SO_disjoint_Sets`), and the Even SO-GCD / OSD extension
   (`evenSoGcd`, `thm_even_so_gcd`).
3. **Section IV (SO Quality - Theory)**:
   One-line-intercept ORBGRAND logistic weight $W(z^n) = \sum_{i=1}^n \pi_i z_i$, the linear
   reliability channel model (eq. (6)) and exponential likelihood profile
   $\Theta(w) = e^{-\beta w} \prod_{i=1}^n (1 - B_i)$ (eq. (9)), the explicit bijection between
   noise-effect vectors of logistic weight $w$ and distinct partitions of $w$ into parts at most
   $n$, the parity difference formula $\rho_0(w, n) - \rho_1(w, n)$ for $w \le n$ via Euler's
   Pentagonal Number Theorem (eqs. (7)–(8)), and Theorem 1: the upper-bound decomposition of
   $|\Delta|$ into the stopping-weight term $2\Theta(w^*)$ plus the tail sum over
   $w \in [n+1, n(n+1)/2]$ (eqs. (10)–(12)), together with the low-SNR limit analysis as
   $\beta \to 0$.
4. **Section V (SO Quality Quantification)**:
   Empirical Brier Score (eq. (13)), the quantized calibration-refinement decomposition (eq. (14)),
   well-calibrated forecaster characterization, Block Error Rate (BLER), the naive
   always-confident estimator identity $\mathrm{BS}(S = 1) = \mathrm{BLER}$, and the Brier Skill
   Ratio (BSR). Empirical AWGN simulation plots in Figures 1 and 2 (`eBCH(16, 11)` curves) are
   numerical illustrations and not separate mathematical theorems.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Soft output formulae), Eqs. (1)–(4), (SO-I) | `Papers/arxiv-2503-16677/ChannelModel.lean` | `wordParity`, `wordParity_eq_zero_iff_even`, `mem_singleParityCheckCode_iff_wordParity_eq_zero`, `isEven_iff_forall_wordParity_eq_zero`, `card_filter_wordParity_eq`, `llr`, `reliability`, `hardDecisionBit`, `hardDecisionWord`, `noiseEffect`, `bitErrorProb`, `noiseLikelihood`, `noiseLikelihood_eq_prod_sub_mul_prod_div`, `noiseLikelihood_bitErrorProb_eq_prod_mul_exp`, `sum_noiseLikelihood_univ`, `memorylessChannelLikelihood`, `mapSoftOutput`, `forneySoftOutput`, `soGrand`, `soGrand_eq_mapSoftOutput_of_unvisited_eq` |
| Section III (Leveraging Codebook Structure for SO), Eq. (SO-II) & SO-GCD extension | `Papers/arxiv-2503-16677/EvenCodeSoftOutput.lean` | `IsEvenCodebook`, `isEven_iff_isEvenCodebook_filter`, `wordParity_receiver_eq_noise`, `sum_signed_noiseLikelihood`, `sum_noiseLikelihood_wordParity_zero`, `sum_noiseLikelihood_wordParity_one`, `evenParityProb`, `two_mul_evenParityProb`, `evenConditionalNoiseLikelihood`, `sum_evenConditionalNoiseLikelihood_univ`, `parityIndicator`, `evenSoGrand`, `thm_even_so`, `thm_even_so_eq_mapSoftOutput`, `infoPrefix`, `paritySuffix`, `splitWordEquiv`, `infoNoiseLikelihood`, `gcdSuffixParityProb`, `two_mul_gcdSuffixParityProb`, `evenSoGcd`, `thm_even_so_gcd`, `thm_even_so_gcd_eq_mapSoftOutput` |
| Section IV (SO Quality - Theory), Eqs. (6)–(9), Logistic Weight & Pentagonal Number Theorem | `Papers/arxiv-2503-16677/PentagonalPartitions.lean` | `logisticWeight`, `rankedLogisticWeight`, `logisticWeight_le_triangular`, `thetaWeight`, `noiseLikelihood_eq_thetaWeight_of_linearReliability`, `noiseLikelihood_eq_thetaWeight`, `thetaWeight_nonneg`, `thetaWeight_antitone`, `activeParts`, `partitionOfWord`, `wordOfPartition`, `wordLogisticWeightEquivDistinctPartition`, `card_parts_wordLogisticWeightEquivDistinctPartition`, `evenLogisticCount`, `oddLogisticCount`, `evenLogisticCount_eq_card_distincts`, `oddLogisticCount_eq_card_distincts`, `coeff_prod_one_sub_X_pow_eq_logisticCount_sub`, `logisticCount_sub_eq_coeff_pentagonalSeries`, `logisticCount_sub_of_pentagonal`, `logisticCount_sub_of_pentagonal_neg`, `logisticCount_sub_of_notMem_pentagonal` |
| Section IV (SO Quality - Theory), Eqs. (10)–(12), Theorem 1 | `Papers/arxiv-2503-16677/OrbgrandDifference.lean` | `unvisitedDenominatorDiff`, `soDifferenceDelta`, `rescaledUnvisitedDiff_eq_two_pow_mul_delta`, `abs_soDifferenceDelta_eq_one_sub_two_psi`, `abs_soDifferenceDelta_eq_unqueried_diff`, `orbgrandDelta`, `shellParityDiff`, `abs_orbgrandDelta_eq_queried_sum`, `abs_orbgrandDelta_eq_unqueried_sum`, `alternating_sum_range_bounds`, `abs_sum_Icc_shellParityDiff_le_two_mul_thetaWeight`, `thm_diff_bound`, `abs_sum_range_logisticCount_sub_le_one`, `linearBitErrorProb`, `tendsto_thetaWeight_nhds_zero`, `tendsto_abs_orbgrandDelta_nhds_zero`, `thm_diff_limit_le_two_pow_neg_n`, `thm_diff_limit_eq_two_pow_neg_n`, `thm_diff_limit_eq_two_pow_neg_n_at_zero`, `thm_diff_limit_counterexample_wStar_one` |
| Section V (SO Quality Quantification), Eqs. (13)–(14) & Intended-Domain Verification | `Papers/arxiv-2503-16677/BrierCalibration.lean` | `forecastBin`, `forecastFreq`, `conditionalAccuracy`, `sum_forecastFreq_eq_one`, `brierCalibrationTerm`, `brierRefinementTerm`, `brierScore_eq_weightedExpectedBrier_bins`, `brierScore_eq_calibration_add_refinement`, `IsWellCalibratedOn`, `brierCalibrationTerm_eq_zero_iff`, `brierScore_eq_refinement_of_isWellCalibratedOn`, `blockErrorRate`, `blockErrorRate_eq_card_filter_zero`, `brierScore_naive_eq_blockErrorRate`, `brierScore_constant_accuracy_le_blockErrorRate`, `brierSkillRatio`, `brierSkillRatio_naive_eq_one`, `intended_domain_even_spc4_verification` |

## Canonical Shared Carriers Reused

- **Coding Theory (`Mathlib` & `TauCeti`)**:
  - `Fin n → ZMod 2` with `hammingNorm` and `hammingDist` (`Mathlib.InformationTheory.Hamming`)
  - `TauCeti.LinearCode`, `TauCeti.singleParityCheckCode`, and `TauCeti.BinaryCode.IsEven`
    (`TauCeti.InformationTheory.Coding.Basic`,
    `TauCeti.InformationTheory.Coding.Elementary.Basic`,
    `TauCeti.InformationTheory.Coding.Binary.Basic`)
- **Enumerative Combinatorics (`Mathlib` & `PaperLib`)**:
  - `Nat.Partition` and `Nat.Partition.distincts`
    (`Mathlib.Combinatorics.Enumerative.Partition.Basic`)
  - `pentagonal`, `PowerSeries.pentagonalSeries`,
    `PowerSeries.coeff_pentagonalSeries_pentagonal`, and
    `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`
    (`Mathlib.Combinatorics.Enumerative.Pentagonal.Basic`,
    `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`)
  - `neg_le_and_le_of_pentagonal_le` and `natAbs_le_of_pentagonal_le`
    (`PaperLib.Combinatorics.Enumerative.Partition`)
- **Proper Scoring Rules (`PaperLib`)**:
  - `Statistics.brierScore`, `Statistics.expectedBinaryBrier`,
    `Statistics.weightedExpectedBrier`, and
    `Statistics.weightedExpectedBrier_eq_uncertainty_add_calibration`
    (`PaperLib.Statistics.GoodnessOfFit.BrierScore`)

## Formalization Context

See `## Formalization Notes` for a detailed analysis of the low-SNR limit
$\lim_{\beta \to 0} |\Delta|$ in Theorem 1, where the limit is
$2^{-n} \bigl|\sum_{w=0}^{w^*} (\rho_0(w, n) - \rho_1(w, n))\bigr| \in \{0, 2^{-n}\}$
rather than uniformly $2^{-n}$ for all $w^* \le n$.
