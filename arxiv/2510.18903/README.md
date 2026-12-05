# Centered-Innovation MA for Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to Bank-Asset Shares

## Source & Attribution

- **Title**: *Centered-Innovation MA for Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to Bank-Asset Shares*
- **Author(s)**: Harrison Katz
- **Copyright**: Copyright © 2026 Harrison Katz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18903 (`arXiv:2510.18903v1`); DOI: https://doi.org/10.1002/for.70205; arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all mathematical definitions, lemmas, propositions, and theorems of
`arXiv:2510.18903v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2.1**: Open simplex $\mathring{\Delta}^{J-1}$ and $\epsilon$-interior simplex,
  additive log-ratio (ALR) transform $\mathrm{alr}_{j^\star}$ and inverse softmax map
  $\mathrm{alr}_{j^\star}^{-1}$, conditional ALR mean $\mathbf{g}(\mu, \phi)$ (equation (3)),
  digamma link $H(\eta, \phi) = \mathbf{g}(\mathrm{alr}^{-1}(\eta), \phi)$, observation-driven
  linear predictor and heteroskedastic log-precision recursion (equation (1)), raw MA residual
  $\epsilon_t^{\mathrm{raw}}$ vs. centered MA innovation $\epsilon_t^\circ$ (equation (2)), and
  finite-precision bias $b_t = \mathbf{g}(\mu_t, \phi_t) - \eta_t$.
- **Section 2.2**: Log-multivariate Beta differentiation, **Lemma 1** (Dirichlet log-moment
  identity), and **Proposition 1** (conditional ALR mean under a Dirichlet observation
  distribution).
- **Section 2.3**: **Proposition 2** (centered innovation is a martingale difference sequence
  while raw MA residual has conditional bias $b_t$), **Proposition 3** (multi-step forecast
  recursion under centered vs. raw MA innovations), and the one-step ($h = 1$) forecast bias
  cancellation remark.
- **Section 2.4**: **Lemma 2** (second-order and first-order uniform digamma-ALR expansion
  bounds), centered-innovation ALR recursion (C), digamma-link DARMA recursion (D), discrepancy
  recursion (4), block companion operator $\mathcal{B}$ (Assumption 3) and stacked state
  transition, Assumptions 1--4, and **Theorem 1** (pathwise uniform $O(\max_s \phi_s^{-1})$
  recursion-level first-order equivalence).
- **Sections 3.1, 3.3, and 3.4**: Probability-floor and renormalization preprocessing, realized
  ALR volatility proxy, one-lag $(P, Q) = (1, 1)$ raw and centered B-DARMA predictors, log
  predictive density scoring, and a concrete 4-part ($J = 4, K = 3$, loans reference) H.8
  intended-domain verification of joint hypothesis satisfiability
  (`h8_intended_domain_nonvacuity`).

The empirical Federal Reserve H.8 time-series dataset evaluation, Stan NUTS MCMC posterior
sampling tables, and rolling forecast plots in Sections 3--5 are non-theorem empirical case
study artifacts.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, equations (1)--(3) | `Papers/arxiv_2510_18903/DirichletALR.lean` | `NonRefIdx`, `openSimplex`, `interiorSimplex`, `alr`, `alrInv`, `alr_alrInv`, `alrInv_alr`, `alrEquiv`, `condALRMean`, `digammaLink`, `rawInnovation`, `centeredInnovation`, `rawInnovationBias`, `rawInnovation_eq_centeredInnovation_add_bias` |
| Section 2.2, Lemma 1 | `Papers/arxiv_2510_18903/DirichletALR.lean` | `logMultivariateBeta`, `hasDerivAt_logMultivariateBeta`, `integrable_log_eval_dirichletMeasure`, `integral_log_eval_dirichletMeasure`, `integral_log_eval_of_hasLaw_dirichletMeasure` |
| Section 2.2, Proposition 1 | `Papers/arxiv_2510_18903/DirichletALR.lean` | `integrable_alr_dirichletMeasure`, `integral_alr_eval_dirichletMeasure`, `integral_alr_dirichletMeasure`, `integral_alr_of_hasLaw_dirichletMeasure` |
| Section 3.1 | `Papers/arxiv_2510_18903/DirichletALR.lean` | `floorShare`, `sum_flooredShare_sub_le`, `renormalizeFlooredShare`, `renormalizeFlooredShare_mem_openSimplex` |
| Section 2.1, equation (1) & Sections 3.3--3.4 | `Papers/arxiv_2510_18903/ForecastRecursion.lean` | `arMeanTerm`, `bdarmaEta`, `bdarmaEta_eq_sum_ar_add_sum_ma`, `bdarmaLogPrecision`, `bdarmaPrecision`, `alrIncrement`, `realizedALRVolRMS`, `trailingFourWeekVol`, `laggedTrailingVol`, `standardizeTrainCovariate`, `rawBDARMAOneLagEta`, `centeredBDARMAOneLagEta`, `dirichletDensity`, `mixtureLogPredictiveDensity`, `expectedLogPredictiveDensity` |
| Section 2.3, Proposition 2 | `Papers/arxiv_2510_18903/ForecastRecursion.lean` | `integral_centeredInnovation_dirichletMeasure`, `integral_rawInnovation_dirichletMeasure`, `condExp_alr_of_indep_dirichletMeasure`, `condExp_centeredInnovation_ae_eq_zero`, `condExp_rawInnovation_ae_eq_bias` |
| Section 2.3, Proposition 3 & one-step remark | `Papers/arxiv_2510_18903/ForecastRecursion.lean` | `sum_ma_split_at_horizon`, `condExp_future_shock_eq_zero_of_mds`, `condExp_future_raw_shock_eq_condExp_bias`, `forecast_recursion_centered`, `forecast_recursion_centered_of_gt`, `forecast_recursion_raw`, `forecast_recursion_centered_one_step`, `forecast_recursion_raw_one_step` |
| Section 2.4, Lemma 2 | `Papers/arxiv_2510_18903/RecursionEquivalence.lean` | `abs_digamma_sub_log_add_inv_two_mul_le`, `digamma_alr_expansion_second_order`, `isBigO_digamma_alr_expansion`, `condALRMean_sub_alr_abs_le`, `digammaDiscrepancyConst`, `norm_condALRMean_sub_alr_le`, `norm_digammaLink_sub_self_le`, `isBigO_condALRMean_sub_alr` |
| Section 2.4, Recursions (C), (D), (4) & Assumptions 1--4 | `Papers/arxiv_2510_18903/RecursionEquivalence.lean` | `IsCenteredALRRecursion`, `IsDigammaLinkRecursion`, `linkDiscrepancy`, `innovationDiscrepancy`, `innovationDiscrepancy_recursion`, `discrepancyCompanionMatrix`, `discrepancyCompanionCLM`, `stackedDiscrepancy`, `stackedForcing`, `stackedDiscrepancy_step`, `stackedDiscrepancy_iter`, `exists_pow_norm_bound_of_gelfandRadius_lt_one`, `precisionWindow`, `maxInvPrecision` |
| Section 2.4, Theorem 1 & Section 3.4 non-vacuity | `Papers/arxiv_2510_18903/RecursionEquivalence.lean` | `norm_stackedDiscrepancy_le`, `equivInnovConst`, `equivStateConst`, `recursion_first_order_equivalence`, `max_recursion_first_order_equivalence`, `recursion_first_order_equivalence_isBigO`, `H8AssetIdx`, `h8LoansRef`, `h8_intended_domain_nonvacuity` |
