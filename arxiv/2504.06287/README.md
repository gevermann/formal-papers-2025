# Jointly Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems

Lean 4 formalization of Daniel Gaigall and Stefan Weber, *"Jointly Exchangeable Collective Risk
Models: Interaction, Structure, and Limit Theorems"* (`arXiv:2504.06287v1`, source:
`Risk-model.tex`).

## Formalization Notes

- **Theorem 8 (`\label{thm2}`, `Risk-model.tex:494-516`, `arXiv:2504.06287v1`):** The literal statement
  assumes Assumptions 1–4 and $\sigma_L^2(n) > 0$ for sufficiently large $n$, omitting the
  non-degeneracy hypothesis $\tau^2 > 0$ (`0 < tauSq P G`) used in the proof at
  `Risk-model.tex:1179` ($n^{3/2}/\sigma_L(n) \to 1/\tau$).
  - **Counterexample (`Papers.arxiv_2504_06287.exists_thm2_counterexample`,
    `not_thm2_a_without_tauSq_pos`, `not_thm2_b_without_tauSq_pos`):** On an atomless infinite
    product of fair Bernoulli coin sequences with $I_{i,j} = \mathbf{1}_{i \neq j \wedge \xi_i = \xi_j}$,
    $Z_{i,j} \equiv 1$, and $N(t) = \mathbf{1}_{t \ge 1}$, Assumptions 1–4, `NullSingletonClass`,
    and $\sigma_L^2(n) = n(n-1)/2 > 0$ ($n \ge 2$) all hold while $\tau^2 = 0$, and the
    standardized loss is deterministically bounded below by $-1$, so neither Theorem 8(a) nor
    Theorem 8(b) holds without `0 < tauSq P G`.
  - **Sharp repair:** Adding `0 < tauSq P G` recovers Theorem 8(a) (`thm2_a`), Theorem 8(b)
    (`thm2_b`), and Remark 9 (`\label{rmk2}`, `rmk2_normalMixture_cdf_approx`).
- **Theorem 10 (`\label{thm3}`, `Risk-model.tex:533-546`):** Holds as literally stated without requiring
  `0 < tauSq P G`, proved across all three variance regimes ($\tau^2 > 0$, degenerate off-diagonal
  $\tau^2 = 0$ with $\mathrm{Var}(G_{0,1} + G_{1,0}) > 0$, and purely diagonal) via uniform
  integrability in `PaperLib.Probability.CentralLimitTheorem.DissociatedArrayUI`.
- **Example 6(a) (Section `\label{number}`, `Risk-model.tex:401-402`):** A constant process $N(t) \equiv m$ satisfies
  `Assumption3` (`exa3_a`); requiring $N(0) = 0$ in `IsCountingProcess` is satisfied by $m = 0$
  (`exa3_a_zero`) or $N(t) = \mathbf{1}_{t > 0} m$ (`exa3_a`).
- **Section 4 & Section 5 (`Risk-model.tex:640-1116`):** Section 4 reports Monte Carlo R
  simulation case studies and P-P/Q-Q diagnostic plots; Section 5 is prose conclusion and outlook.

## Modules

### Paper Formalization (`Papers.arxiv_2504_06287`)

- `Papers/arxiv-2504.06287.lean`: Umbrella module re-exporting the formalization.
- `Papers/arxiv-2504.06287/Defs.lean`: Model definitions (`actualLoss`, `IsLossIndicators`,
  `IsLossExpenditures`, `IsCountingProcess`, `IsHomogeneousPoissonProcess`), `Assumption1`–`Assumption4`,
  loss sums (`pairLoss`, `entityLoss`, `totalLoss`, `eventLoss`, `fixedCountPairLoss`,
  `fixedCountTotalLoss`, `claimCount`), moments (`muN`, `sigmaNSq`, `muL`, `sigmaLSq`, `muS`,
  `sigmaSSq`, `tauSq`), and `normalMixture`.
- `Papers/arxiv-2504.06287/Moments.lean`: Theorem 7 (`\label{thm1}`, `thm1_a`, `thm1_b`), Wald
  equations, moment expansions, and asymptotic variance scaling `tendsto_sigmaLSq_div_cube`.
- `Papers/arxiv-2504.06287/LargePortfolioCLT.lean`: Theorem 8 (`\label{thm2}`) counterexample
  (`exists_thm2_counterexample`), repaired Theorem 8(a)–(b) (`thm2_a`, `thm2_b`), and Remark 9
  (`\label{rmk2}`, `rmk2_normalMixture_cdf_approx`).
- `Papers/arxiv-2504.06287/JointCLT.lean`: Theorem 10(a)–(b) (`\label{thm3}`, `thm3_a`, `thm3_b`)
  for joint limits $(n, m) \to \infty$ and $(n, t) \to \infty$ under
  `∀ᶠ n in atTop, 0 < sigmaLSq P G n`.
- `Papers/arxiv-2504.06287/LongHorizonCLT.lean`: Theorem 11(a)–(b) (`\label{thm4}`, `thm4_a`,
  `thm4_b`), Theorem 12(a)–(b) (`\label{thm4b}`) for homogeneous Poisson and Cox processes
  (`thm4b_a`, `thm4b_b`), and Remark 13 (`\label{rmk3b}`, `rmk3b_a`, `rmk3b_b`).
- `Papers/arxiv-2504.06287/CollectiveModel.lean`: Theorem 14 (`\label{thmrel}`, `thmrel`,
  `thmrel_sameSpace`), Remark 15 (`\label{rmk4}`, `rmk4_claimCount_eq_diag`, `rmk4_a`, `rmk4_b`),
  and Section 2.4 inheritance (`actualLoss_jointlyExchangeable_of_indep`,
  `actualLoss_jointlyDissociated_of_indep`).
- `Papers/arxiv-2504.06287/Examples.lean`: Remark 3 (`\label{graphon}`, `rmk_graphon`,
  `rmk_graphon_dissociated`), Example 4 (`\label{exa1}`, `exa1_a`–`exa1_e`,
  `exists_exa1_realizations`), Example 5 (`\label{exa2}`, `exa2_a`–`exa2_c`), Example 6 (Section
  `\label{number}`, `exa3_a`–`exa3_c`), and unconditional joint-hypothesis witness
  (`exists_collective_risk_model_nonvacuous_witness`).

### Reusable Library Modules (`PaperLib`)

- `PaperLib/Probability/CentralLimitTheorem/DissociatedArray.lean` (+ `.tex`): Jointly
  exchangeable and dissociated array covariance structure, variance decomposition, and ergodic
  Aldous–Hoover Hájek $L^2$ projection.
- `PaperLib/Probability/CentralLimitTheorem/DissociatedArrayCLT.lean` (+ `.tex`): Silverman
  (1976) Theorem A / Eagleson–Weber (1978) CLT for dissociated arrays with $\tau^2 > 0$.
- `PaperLib/Probability/CentralLimitTheorem/DissociatedArrayUI.lean` (+ `.tex`): Three-regime
  uniform integrability of squared standardized square sums and joint-limit CLT
  `ProbabilityTheory.tendstoInDistribution_prod_iid_sum_of_dissociated_array`.

## Faithful Theorem Mapping

| Source Label (`Risk-model.tex`) | Description | Lean Declaration (`Papers.arxiv_2504_06287.`) |
|---|---|---|
| `con0`, `g:def` | Contagious loss model $G_{i,j} = I_{i,j} Z_{i,j}$ | `actualLoss`, `IsLossIndicators`, `IsLossExpenditures` |
| `exc` Definitions 1–2 | Joint exchangeability & dissociatedness | `TauCeti.Probability.JointlyExchangeable`, `JointlyDissociated` |
| Remark 3 (`\label{graphon}`) | Infinite graph & graphon representations | `rmk_graphon`, `rmk_graphon_dissociated` |
| `a1`–`a4` | Model Assumptions 1–4 | `Assumption1`–`Assumption4` |
| Example 4 (`\label{exa1}`) a)–e) | Standard, Erdős–Rényi, countermonotonic, contagion | `exa1_a`–`exa1_e`, `exists_exa1_realizations` |
| Example 5 (`\label{exa2}`) a)–c) | Independent, comonotonic, bivariate expenditures | `exa2_a`–`exa2_c` |
| Example 6 (`\label{number}`) a)–c) | Constant, homogeneous Poisson, Cox counting processes | `exa3_a`, `exa3_a_zero`, `exa3_b`, `exa3_c` |
| `total` | Dynamic and fixed-count losses & claim counts | `pairLoss`, `entityLoss`, `totalLoss`, `eventLoss`, `fixedCountTotalLoss`, `claimCount` |
| Theorem 7 (`\label{thm1}`) a)–b) | Expectation and variance (Wald equations) | `thm1_a`, `thm1_b` |
| Theorem 8 (`\label{thm2}`) a)–b) | Large-portfolio CLT (counterexample & `0 < tauSq` repair) | `exists_thm2_counterexample`, `thm2_a`, `thm2_b` |
| Remark 9 (`\label{rmk2}`) | Normal-mixture uniform CDF approximation | `rmk2_normalMixture_cdf_approx` |
| Theorem 10 (`\label{thm3}`) a)–b) | Joint $(n, m) \to \infty$ and $(n, t) \to \infty$ CLTs | `thm3_a`, `thm3_b` |
| Theorem 11 (`\label{thm4}`) a)–b) | Long-horizon CLTs for fixed portfolio size $n$ | `thm4_a`, `thm4_b` |
| Theorem 12 (`\label{thm4b}`) a)–b) | Homogeneous Poisson & Cox long-horizon CLTs | `thm4b_a`, `thm4b_b` |
| Remark 13 (`\label{rmk3b}`) a)–b) | Uniform Gaussian / mixture CDF approximations | `rmk3b_a`, `rmk3b_b` |
| Theorem 14 (`\label{thmrel}`) | Collective risk model distributional equivalence | `thmrel`, `thmrel_sameSpace` |
| Remark 15 (`\label{rmk4}`) a)–b) | Binomial and Poisson claim-count specializations | `rmk4_claimCount_eq_diag`, `rmk4_a`, `rmk4_b` |
| Joint witness | Unconditional atomless Poisson model witness | `exists_collective_risk_model_nonvacuous_witness` |

## Source & Attribution

- **Title:** Jointly Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems
- **Authors:** Daniel Gaigall, Stefan Weber
- **Original paper copyright:** Copyright © 2026 Daniel Gaigall, Stefan Weber (retained under CC BY 4.0).
- **Source:** [arXiv:2504.06287](https://arxiv.org/abs/2504.06287) (`arXiv:2504.06287v1`)
- **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer:** This formalization is an AI-authored Lean 4 adaptation of the mathematical
  statements and proofs in the source paper, provided without warranties (§5 of CC BY 4.0). No
  endorsement by the original authors is implied.
