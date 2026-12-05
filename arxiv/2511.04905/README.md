# Lean 4 Formalization of `arXiv:2511.04905`

## Source & Attribution

- **Title**: *Robust Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal Increments Observed with Noise and Cointegrated Sequences*
- **Author(s)**: Maksym Luz, Mykhailo Moklyachuk
- **Copyright**: Copyright © 2025 Maksym Luz, Mykhailo Moklyachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04905v1 (`arXiv:2511.04905v1`, posted to arXiv in 2025); originally published in *Statistics, Optimization & Information Computing*, Vol. 10, March 2022, pp. 295–338 (DOI: https://doi.org/10.19139/soic-2310-5070-1408).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, structural spectral representations, fractional Gegenbauer
moving-average expansions, Hilbert-space classical and factorized forecasting theorems, seasonal
cointegration extensions, and minimax-robust spectral density characterizations from Maksym Luz and
Mykhailo Moklyachuk, *Robust Forecasting of Sequences with Periodically Stationary Long Memory
Multiplicative Seasonal Increments Observed with Noise and Cointegrated Sequences*
(`arXiv:2511.04905`, `ArXiv-Luz-Mokl-Extrapol.tex`, lines 1–3860).

### Scope Notes

- **Sections 2–4**: Every numbered definition, lemma, proposition, theorem, and corollary in the
  compiled LaTeX source (`ArXiv-Luz-Mokl-Extrapol.tex`) is formalized and proved with zero `sorry`s.
- **Section 5 (Numerical Simulations / Illustrative Tables)**: Section 5 of the paper consists of
  illustrative numerical examples with zero formal theorem/lemma statements; its mathematical
  content is instead represented by the compiling intended-domain non-vacuity witnesses in
  `Papers.arxiv_2511_04905.MinimaxWitnesses` (`nonvacuity_T1_thm_4_2_and_4_3` and
  `nonvacuity_T2_psd_kkt_saddlePoint`) and `exists_thm_frac_witness` (`FractionalIncrements.lean`).
- **Source Discrepancies**: Three minor mathematical discrepancies in `ArXiv-Luz-Mokl-Extrapol.tex` are
  rigorously documented in [Formalization Notes](#formalization-notes), accompanied by compiling counterexamples and
  sharp repairs (`counterexample_printed_simple_poh`, `counterexample_cointegrated_alpha_scaling`,
  and `counterexample_eq_4_2f_rank`–`counterexample_eq_4_2f_genuine_gm`).

## Module Architecture

- **Reusable `PaperLib` Modules**:
  - `PaperLib.Statistics.TimeSeries.WoldDecomposition` (paired with `PaperLib/Statistics/TimeSeries/WoldDecomposition`): Wold decomposition of wide-sense stationary Hilbert-space vector time series into orthogonal regular and singular subspaces, and equivalence between regularity and one-sided moving-average representation.
  - `PaperLib.Statistics.TimeSeries.SpectralRepresentation` (paired with `PaperLib/Statistics/TimeSeries/SpectralRepresentation`): Cramér–Khintchine spectral measure and isometric stochastic spectral representation on $[-\pi, \pi]$ for wide-sense stationary Hilbert-space vector sequences.
- **Paper Modules (`namespace Papers.arxiv_2511_04905`)**:
  - `Papers/arxiv-2511.04905.lean`: Root export umbrella importing all 17 paper modules.
  - `Papers/arxiv-2511.04905/Defs.lean`: Generalized multiple (GM) increment operators $\chi_{\overline{\mu},\overline{s}}^{(d)}(B)$, frequency characteristics, polynomial expansion coefficients $e_\gamma, d_\mu, \beta^{(d)}$, stationary/periodic GM increment definitions, Gladyshev vectorization, admissible coefficients, minimality conditions, Fourier block operators $\mathbf{P}, \mathbf{T}, \mathbf{Q}, \mathbf{D}$, and seasonal cointegration.
  - `Papers/arxiv-2511.04905/SpectralTheory.lean`: Gladyshev vectorization theorem, Theorem 2.1 (structural & spectral representation), additive noise spectral density, Theorem 2.2 (Wold decomposition for GM increments), Theorem 2.3 (moving-average representation), and canonical factorization identity.
  - `Papers/arxiv-2511.04905/GegenbauerSeries.lean`: Gegenbauer polynomial power series, Pochhammer/Gamma expansions, product identities, and fractional operator disk factorization (Lemma 2.1).
  - `Papers/arxiv-2511.04905/FractionalIncrements.lean`: Fractional multiple seasonal increment operator $\chi_{\overline{s}}^{(R+D)}$, radial-to-boundary $L^2$ convergence, spectral density & invertibility (Theorem 2.4), and `exists_thm_frac_witness`.
  - `Papers/arxiv-2511.04905/ForecastingFunctionals.lean`: Linear forecasting functionals $A\vec{\xi}, A_N\vec{\xi}$, Lemma 3.1, Corollary 3.1, Hilbert-space orthogonal projection onto closed past span, and spectral MSE & optimal spectral characteristic definitions.
  - `Papers/arxiv-2511.04905/ClassicalForecasting.lean`: Theorems 3.1 and 3.2, Corollaries 3.2 and 3.3 (infinite-horizon and finite-horizon forecasting of vector sequences with stationary GM increments observed with noise).
  - `Papers/arxiv-2511.04905/PeriodicForecasting.lean`: Theorems 3.4 and 3.5 and Corollary 3.4 (forecasting of scalar sequences with periodically stationary GM increments via Gladyshev reduction).
  - `Papers/arxiv-2511.04905/OperatorFactorization.lean`: Canonical spectral factorizations and operator identities (Lemmas 3.2 and 3.3).
  - `Papers/arxiv-2511.04905/FactorizedMSE.lean`: Theorem 3.3 (factorized spectral characteristic & MSE) plus Erratum 1 disproof `counterexample_printed_simple_poh`.
  - `Papers/arxiv-2511.04905/CointegratedForecasting.lean`: Factorized forecasting theorem (`thm_factorizedForecast`), Theorems 3.6–3.8 (cointegrated vector sequences with exact $\alpha^{-1}, \alpha^{-2}$ scaling), plus Erratum 2 disproof `counterexample_cointegrated_alpha_scaling`.
  - `Papers/arxiv-2511.04905/MinimaxCore.lean`: Least favorable spectral densities, minimax-robust spectral characteristics, saddle-point equivalence, convex-class converse (Fatou's lemma + Hilbert projection), subdifferential characterization (`TauCeti.subdifferential`), and Lemma 4.1.
  - `Papers/arxiv-2511.04905/MinimaxFactorized.lean`: Lemmas 4.2–4.4 and linearized trace-integral MSE reductions for classical, factorized, and cointegrated problems.
  - `Papers/arxiv-2511.04905/MinimaxClassesD0.lean`: Spectral density classes $\mathcal{D}_{f0}^k$ and $\mathcal{D}_{Vg}^{Uk}$ ($k = 1, 2, 3, 4$), PSD-cone KKT conditions, and Theorems 4.1–4.3.
  - `Papers/arxiv-2511.04905/MinimaxClassesD0Coint.lean`: Cointegrated strip classes $\mathcal{D}_{Vp}^{Uk}$ ($k = 1, 2, 3, 4$), Theorem 4.4, and Erratum 3 rank counterexamples (`counterexample_eq_4_2f_rank`–`counterexample_eq_4_2f_genuine_gm`).
  - `Papers/arxiv-2511.04905/MinimaxClassesEps.lean`: $\varepsilon$-contaminated and $L^1$-neighborhood classes $\mathcal{D}_{f\varepsilon}^k$, $\mathcal{D}_{g1\delta}^k$, $\mathcal{D}_{p1\delta}^k$ ($k = 1, 2, 3, 4$) and PSD-cone KKT inequalities.
  - `Papers/arxiv-2511.04905/MinimaxClassesEpsCoint.lean`: Exact $T = 1$ Euler–Lagrange bridges and Theorems 4.5–4.8 for all four classes $k = 1, 2, 3, 4$.
  - `Papers/arxiv-2511.04905/MinimaxWitnesses.lean`: Intended-domain non-vacuity witnesses `nonvacuity_T1_thm_4_2_and_4_3` ($T = 1$, strictly positive-definite densities) and `nonvacuity_T2_psd_kkt_saddlePoint` ($T = 2$, strictly nonzero PSD-cone slack).

## Fidelity Table

| Source Item (`ArXiv-Luz-Mokl-Extrapol.tex`) | TeX Line(s) | Lean Identifier (`Papers.arxiv_2511_04905.*`) | Module | Hypothesis Fidelity | Conclusion Fidelity | Status |
|---|---|---|---|---|---|---|
| Definition 2.1 (`GM_Pryrist`) | 192–206 | `gmIncrement`, `gmVecIncrement` | `Defs.lean` | Exact (`d, s : Fin r → ℕ`, `μ : Fin r → ℤ`) | Exact multiplicative seasonal difference operator | Formalized |
| Definition 2.2 (`oznStPryrostu`) | 209–227 | `IsStationaryHilbertGMIncrements` | `Defs.lean` | Exact wide-sense stationarity of increments & cross-covariance | Exact structural function invariance | Formalized |
| Definition 2.3 (`OznPeriodProc`) | 242–253 | `IsPeriodicHilbertGMIncrements` | `Defs.lean` | Exact $T$-periodic increment stationarity | Exact Gladyshev vector equivalence | Formalized |
| Theorem 2.1 (`thm1`) | 273–306 | `gmMean_eq_mul_prod_pow`, `existsUnique_gmUnitSpectralMeasure`, `exists_gmSpectralRepresentation` | `SpectralTheory.lean` | Part 1 exact; Part 2 (`exists_gmSpectralRepresentation`) assumes `HasSpectralDensity` | Exact Cramér–Khintchine spectral measure & isometric representation | Formalized |
| Definition 2.4 (regular GM increment) | 342–346 | `IsRegularGMIncrement`, `IsSingularGMIncrement` | `SpectralTheory.lean` | Exact past closed linear span intersection `{0}` | Exact canonical regularity/singularity predicates | Formalized |
| Theorem 2.2 (`rozklad`) | 348–367 | `gmIncrement_woldDecomposition` | `SpectralTheory.lean` | Exact completeness & stationarity hypotheses | Exact orthogonal Wold decomposition into regular + singular parts | Formalized |
| Theorem 2.3 (`odnostRuhSer` / `thm 4`) | 378–396 | `isRegularGMIncrement_iff_exists_movingAverage` | `SpectralTheory.lean` | Exact regularity & spectral factorization hypotheses | Exact one-sided moving-average representation | Formalized |
| Definition 2.5 (`def_fract_Pryrist`) | 448–450 | `fmIncrement` | `FractionalIncrements.lean` | Exact `R, s : Fin (r + 1) → ℕ`, `D : Fin (r + 1) → ℝ` | Exact fractional multiple seasonal increment operator | Formalized |
| Lemma 2.1 (`frac_incr_2`) | 462–481 | `one_sub_pow_eq_prod_cos`, `fracOperator_factorization_disk` | `GegenbauerSeries.lean` | Exact `0 < s j`, `‖z‖ < 1`, distinct Gegenbauer frequencies | Exact Gegenbauer generating-function expansion | Formalized |
| Theorem 2.4 (`thm_frac`) | 486–496 | `thm_frac`, `thm_frac_stationary_spectralDensity`, `thm_frac_invertible` | `FractionalIncrements.lean` | Exact fractional order bounds on `D` & `R` | Exact stationary spectral density & causal invertibility | Formalized |
| Lemma 3.1 (`lema predst A`) | 568–600 | `forecastFunctional_eq_targetFunctional_sub_initFunctional` | `ForecastingFunctionals.lean` | Exact summability & positivity `0 < μ j * s j` | Exact decomposition `Aξ = Hξ - Vξ` | Formalized |
| Corollary 3.1 (`nas predst A_N`) | 604–634 | `forecastFunctionalFin_eq_targetFunctionalFin_sub_initFunctionalFin` | `ForecastingFunctionals.lean` | Exact finite horizon `N` & `0 < μ j * s j` | Exact finite-horizon decomposition `A_N ξ = H_N ξ - V_N ξ` | Formalized |
| Theorem 3.1 (`thm1_e_st.n_d`) | 932–951 | `thm_classicalForecast_inf` | `ClassicalForecasting.lean` | Minimality condition, admissible `a`, plus explicit `hc` ($\ell^1$) and `hsol` (`IsSpectralOperatorSolution`) | Exact optimal linear forecast & spectral MSE | Formalized |
| Corollary 3.2 (`optSpectralChar_eq_sub`) | 954–984 | `optSpectralChar_eq_sub` | `ClassicalForecasting.lean` | Exact summability of `c₁, c₂` | Exact two-part representation of `h_μ(λ)` | Formalized |
| Theorem 3.2 (`thm2AN`) | 1091–1107 | `thm_classicalForecast_fin` | `ClassicalForecasting.lean` | Exact finite-horizon operator equation & minimality | Exact finite-horizon optimal forecast & MSE | Formalized |
| Corollary 3.3 (`nas xi_e_d`) | 1118–1203 | `cor_classicalForecast_singleCoord` | `ClassicalForecasting.lean` | Exact single-coordinate target `ξ_p(N)` | Exact single-coordinate optimal forecast & MSE | Formalized |
| Lemma 3.2 (`lema_fact_2`) | 1254–1271 | `lema_fact_2` | `OperatorFactorization.lean` | Exact canonical factorization of `p(λ)` | Exact operator action of `D_μ` on `Ψ_μ` | Formalized |
| Lemma 3.3 (`lema_fact_1`) | 1329–1338 | `lema_fact_1` | `OperatorFactorization.lean` | Exact canonical factorizations of `p(λ)` and `g(λ)` | Exact operator representation of `T_μ` | Formalized |
| Theorem 3.3 (`thm3_e_st.n_d`) | 1530–1536 | `thm_factorizedForecast` (`counterexample_printed_simple_poh` for printed MSE) | `CointegratedForecasting.lean`, `FactorizedMSE.lean` | Exact canonical factorizations of `p(λ)` and `g(λ)` | Exact factorized spectral characteristic & repaired MSE (Erratum 1) | Formalized (repaired) |
| Theorem 3.4 (`thm_est_Azeta`) | 1577–1595 | `thm_periodicForecast_inf` | `PeriodicForecasting.lean` | Exact `0 < T`, periodic GM increments, minimality | Exact infinite-horizon periodic sequence forecast | Formalized |
| Theorem 3.5 (`thm_est_A_Nzeta`) | 1620–1637 | `thm_periodicForecast_fin` | `PeriodicForecasting.lean` | Exact `0 < T`, finite horizon `M`, minimality | Exact finite-horizon periodic sequence forecast | Formalized |
| Corollary 3.4 (`nas zeta_e_d`) | 1647–1666 | `cor_periodicForecast_single` | `PeriodicForecasting.lean` | Exact single-step target `ϑ(M)` | Exact single-value periodic forecast & MSE | Formalized |
| Definition 3.1 (`ozn_coint`) | 1677–1682 | `IsSeasonallyCointegrated` | `Defs.lean` | Exact `α : ℝ`, GM increment relation `χ(ζ) = α χ(ξ) + η` | Exact seasonal cointegration predicate | Formalized |
| Theorem 3.6 (`thm4_e_st.n_d`) | 1811–1822 | `thm_cointForecast_inf` | `CointegratedForecasting.lean` | Exact `α ≠ 0`, minimality on `p(λ)`, operator equation | Exact cointegrated forecast & MSE with `α⁻¹, α⁻²` (Erratum 2) | Formalized (repaired) |
| Theorem 3.7 (`thm5_e_st.n_d`) | 1909–1917 | `thm_cointForecast_fin` | `CointegratedForecasting.lean` | Exact `α ≠ 0`, finite horizon `N`, operator equation | Exact finite-horizon cointegrated forecast & MSE | Formalized (repaired) |
| Theorem 3.8 (`thm6_e_st.n_d`) | 1953–1961 | `thm_cointFactorizedForecast` (`counterexample_cointegrated_alpha_scaling`) | `CointegratedForecasting.lean` | Exact `α ≠ 0` and canonical factorizations | Exact factorized cointegrated forecast & MSE | Formalized (repaired) |
| Definition 4.1 (least favorable densities) | 1997–2007 | `IsLeastFavorable` | `MinimaxCore.lean` | Exact class `D_f × D_g` & optimal map `hOpt` | Exact minimax-worst-case spectral density pair | Formalized |
| Definition 4.2 (minimax-robust characteristic) | 2009–2017 | `IsMinimaxRobust` | `MinimaxCore.lean` | Exact admissible spectral characteristic class | Exact worst-case MSE minimizer | Formalized |
| Lemma 4.1 (`minimax1`) | 2022–2051 | `lemma_minimax1`, `lemma_minimax1_minimaxRobust`, `isLeastFavorable_implies_saddlePoint_of_convex` | `MinimaxCore.lean` | Exact saddle-point & convex-class hypotheses | Exact saddle-point / least-favorable / minimax equivalence | Formalized |
| Lemma 4.2 (`simple_minimax1_e_st.n_d`) | 2053–2076 | `lemma_simple_minimax1` | `MinimaxFactorized.lean` | Exact canonical factorizations of `f⁰` and `g⁰` | Exact factorized saddle-point condition | Formalized |
| Lemma 4.3 (`simple_minimax2_e_st.n_d`) | 2079–2101 | `lemma_simple_minimax2` | `MinimaxFactorized.lean` | Exact known `f` and canonical factorization of `g⁰` | Exact known-`f` least-favorable condition | Formalized |
| Lemma 4.4 (`simple_minimax3_e_st.n_d`) | 2103–2122 | `lemma_simple_minimax3` | `MinimaxFactorized.lean` | Exact known `g` and canonical factorization of `f⁰` | Exact known-`g` least-favorable condition | Formalized |
| Theorem 4.1 (Subsec. 4.1, `D_{f0}^k × D_{Vg}^{Uk}`) | 2511–2516 | `thm_minimax_D0_DVU_1`..`4` | `MinimaxClassesD0.lean` | Exact moment & Loewner-strip constraints (`k = 1..4`) + PSD KKT | Exact least-favorable & minimax-robust characterization (Erratum 3) | Formalized (repaired) |
| Theorem 4.2 (Subsec. 4.1, factorized) | 2635–2642 | `thm_minimax_D0_DVU_fact_1`..`4` | `MinimaxClassesD0.lean` | Exact canonical factorizations & strip constraints (`k = 1..4`) | Exact factorized least-favorable & minimax characterization | Formalized (repaired) |
| Theorem 4.3 (Subsec. 4.1, known `g`) | 2644–2651 | `thm_minimax_D0_knownG_fact_1`..`4` | `MinimaxClassesD0.lean` | Exact known `g` & moment constraints (`k = 1..4`) | Exact known-noise least-favorable characterization | Formalized (repaired) |
| Theorem 4.4 (Subsec. 4.2, cointegrated `D_{f0}^k × D_{Vp}^{Uk}`) | 2864–2870 | `thm_minimax_D0_DVpU_coint_1`..`4` (`counterexample_eq_4_2f_rank`..`genuine_gm`) | `MinimaxClassesD0Coint.lean` | Exact `α ≠ 0`, minimality on `p⁰`, weighted strip constraints (`k = 1..4`) | Exact cointegrated least-favorable & minimax characterization | Formalized (repaired) |
| Theorem 4.5 (Subsec. 4.3, `D_{fε}^k × D_{g1δ}^k`) | 3091–3098 | `thm_minimax_DfEps_DgDelta_1`..`4` | `MinimaxClassesEpsCoint.lean` | Exact `ε`-contamination & `L¹`-neighborhood constraints (`k = 1..4`) | Exact least-favorable & minimax characterization | Formalized (repaired) |
| Theorem 4.6 (Subsec. 4.3, factorized) | 3240–3248 | `thm_minimax_DfEps_DgDelta_fact_1`..`4` | `MinimaxClassesEpsCoint.lean` | Exact canonical factorizations & neighborhood constraints (`k = 1..4`) | Exact factorized least-favorable & minimax characterization | Formalized (repaired) |
| Theorem 4.7 (Subsec. 4.3, known `g`) | 3250–3257 | `thm_minimax_DfEps_knownG_fact_1`..`4` | `MinimaxClassesEpsCoint.lean` | Exact known `g` & `ε`-contamination constraints (`k = 1..4`) | Exact known-noise least-favorable characterization | Formalized (repaired) |
| Theorem 4.8 (Subsec. 4.4, cointegrated `D_{fε}^k × D_{p1δ}^k`) | 3444–3451 | `thm_minimax_DfEps_DpDelta_coint_1`..`4` | `MinimaxClassesEpsCoint.lean` | Exact `α ≠ 0`, minimality on `p⁰`, weighted `L¹` constraints (`k = 1..4`) | Exact cointegrated least-favorable & minimax characterization | Formalized (repaired) |

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source `ArXiv-Luz-Mokl-Extrapol.tex`
(`arXiv:2511.04905`; Maksym Luz and Mykhailo Moklyachuk, *Robust Forecasting of Sequences with
Periodically Stationary Long Memory Multiplicative Seasonal Increments Observed with Noise and
Cointegrated Sequences*, Statistics Opt. Inform. Comput., Vol. 10, March 2022, pp. 295–338,
DOI: `10.19139/soic-2310-5070-1408`), together with Lean 4 counterexamples and sharp repairs.

---

### Formalization Conventions & Explicit Hypotheses

- **Spectral-density restriction in `exists_gmSpectralRepresentation` (Theorem 2.1, Part 2)**:
  While Part 1 of Theorem 2.1 (`gmMean_eq_mul_prod_pow`, `existsUnique_gmMean_vector`,
  `gmStructuralMatrix_quad_eq_integral`, `existsUnique_gmUnitSpectralMeasure`) establishes the
  general `MatrixSpectralMeasure` on `Circle` without a density assumption, Part 2
  (`exists_gmSpectralRepresentation` in `Papers/arxiv_2511_04905/SpectralTheory.lean`) assumes
  `HasSpectralDensity` on the unit-step GM increment sequence so that the stochastic integral
  matches `PaperLib.IsOrthogonalIncrementProcess` on $[-\pi, \pi]$.
- **Explicit $\ell^1$ and operator-solution hypotheses in `thm_classicalForecast_inf` (Theorem 3.1)**:
  Theorem 3.1 (`thm_classicalForecast_inf` in `Papers/arxiv_2511_04905/ClassicalForecasting.lean`)
  and its specializations (`thm_classicalForecast_fin`, `cor_classicalForecast_singleCoord`, and
  `thm_cointForecast_inf`) explicitly take `hc : Summable fun k : ℕ ↦ ‖c k‖` and
  `hsol : IsSpectralOperatorSolution d s μ f g a c` (respectively `IsCointOperatorSolution`) as
  hypotheses, rather than deriving existence of an $\ell^1$ solution from the minimality
  condition alone. Under canonical spectral factorizations, `thm_factorizedForecast`
  (`Papers/arxiv_2511_04905/CointegratedForecasting.lean`) and `thm_cointFactorizedForecast`
  explicitly construct `c := factorizedOperatorSol` and prove both `hc` and `hsol`.

---

### Erratum 1: Factorized Mean-Square Error Formula (`simple_poh A_e_st.n_d` and Copies)

- **Source location**: `ArXiv-Luz-Mokl-Extrapol.tex`, lines 1520–1524 (equation `simple_poh A_e_st.n_d`,
  used in Theorem 3.3 `thm3_e_st.n_d`, lines 1530–1536), and repeated in Theorem 3.8
  (lines 1947–1950) and Lemmas 4.2–4.4 (lines 2062–2115).
- **Discrepancy**: The printed mean-square error formula in terms of the canonical moving-average
  factors $\Phi(B), \Theta(B), \Psi(B)$ writes
  $$\|\Phi^{\top}\mathbf{a}_{\overline{\mu}}\|^2 + \|\widetilde{\Phi}\mathbf{a}_{\overline{\mu}}\|_1^2 + \langle \Theta^{\top} \mathbf{D} \mathbf{a} - \overline{\Psi} \mathbf{c}, \Theta^{\top} \mathbf{D} \mathbf{a} \rangle - \langle \Theta^{\top} \mathbf{D} \mathbf{a}, \mathbf{Z} \mathbf{a}_{\overline{\mu}} \rangle - \langle \mathbf{Z} \mathbf{a}_{\overline{\mu}}, \overline{\Psi} \mathbf{c} \rangle_1$$
  with two discrepancies:
  1. The leading terms evaluate $\Phi^{\top}$ and $\widetilde{\Phi}$ on the transformed coefficient
     vector $\mathbf{a}_{\overline{\mu}}$ rather than on the original target coefficient vector
     $\mathbf{a}$ (whereas $\chi_{\overline{\mu},\overline{s}}^{(d)}(B)\Phi(B) = \Psi(B)$, so
     $\Phi^{\top}\mathbf{a} = \Psi^{\top}\mathbf{a}_{\overline{\mu}}$).
  2. The cross-term signs mis-collect the expansion of
     $\|\Theta^{\top} \mathbf{D} \mathbf{a} - \mathbf{Z} \mathbf{a}_{\overline{\mu}} - \overline{\Psi}\mathbf{c}\|_1^2 + \|\Theta^{\top} \mathbf{D} \mathbf{a}\|_2^2$:
     expanding the square yields
     $$\|\Theta^{\top} \mathbf{D} \mathbf{a}\|^2 - \|\overline{\Psi}\mathbf{c}\|_1^2 - 2\operatorname{Re}\langle \Theta^{\top} \mathbf{D} \mathbf{a}, \mathbf{Z} \mathbf{a}_{\overline{\mu}} \rangle$$
     at the optimal $\mathbf{c}$, rather than the printed cross-terms.
- **Counterexample (`Papers.arxiv_2511_04905.counterexample_printed_simple_poh`,
  `Papers/arxiv-2511.04905/FactorizedMSE.lean`)**: For $T = 1$, $r = 1$, $d = s = \mu = (1)$,
  $a(0) = 1, a(k) = 0$ ($k \ge 1$), unit increment spectral density $f(\lambda) = 1$, and unit
  white noise $g(\lambda) = 1$, the true optimal mean-square error is $(1 + \sqrt{5})/2$, whereas
  the printed formula (`printedFactorizedMSE`) evaluates to $(5 + \sqrt{5})/2$.
- **Sharp repair**: Evaluate the leading moving-average norms on $\mathbf{a}$ and use the exact
  quadratic expansion (`factorizedMSE` in `Papers/arxiv-2511.04905/FactorizedMSE.lean`), which is
  proved equal to the spectral mean-square error in `spectralMSE_factorizedSpectralChar_eq_factorizedMSE`
  and used in `thm_factorizedForecast` (`Papers/arxiv-2511.04905/CointegratedForecasting.lean`).

---

### Erratum 2: Missing $1/\alpha$ and $1/\alpha^2$ Scaling Factors in Cointegrated Forecasting

- **Source location**: `ArXiv-Luz-Mokl-Extrapol.tex`, Subsection 3.4 (equations following
  Definition 3.1 `ozn_coint`, lines 1737–1961, including Theorems 3.6–3.8: `thm4_e_st.n_d`,
  `thm5_e_st.n_d`, `thm6_e_st.n_d`) and Subsections 4.2 and 4.4 (lines 2656–2871,
  3260–3452).
- **Discrepancy**: For seasonally cointegrated sequences
  $$\chi_{\overline{\mu},\overline{s}}^{(d)}(\vec{\zeta}(m)) = \alpha\,\chi_{\overline{\mu},\overline{s}}^{(d)}(\vec{\xi}(m)) + \vec{\eta}(m) \quad (\alpha \neq 0),$$
  solving for $\chi_{\overline{\mu},\overline{s}}^{(d)}(\vec{\xi}(m)) = \alpha^{-1}(\chi_{\overline{\mu},\overline{s}}^{(d)}(\vec{\zeta}(m)) - \vec{\eta}(m))$
  rescales the target coefficient vector by $\alpha^{-1}$. Consequently, the optimal linear
  forecasting functional carries an overall factor $\alpha^{-1}$ and the leading term of the
  mean-square error carries $\alpha^{-2}$ whenever $\alpha \neq \pm 1$; these factors are omitted
  in the displayed formulas of Subsection 3.4 (which match the $\alpha = 1$ specialization).
- **Counterexample (`Papers.arxiv_2511_04905.counterexample_cointegrated_alpha_scaling`,
  `Papers/arxiv-2511.04905/CointegratedForecasting.lean`)**: At $r = T = 1$, $d = s = \mu = (1)$,
  $\alpha = 2$, $f(\lambda) = |\beta^{(d)}(i\lambda)|^2 / |\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})|^2$,
  $a(k) = \delta_{k,0}$, and noiseless cointegrated observation $\vec{\zeta}(m) = 2\vec{\xi}(m)$
  ($p(\lambda) = 4 f(\lambda)$, $g(\lambda) = 0$), the true optimal mean-square error
  (`cointSpectralMSE` and `cointMSEOperatorForm`) and two-integral display
  (`printedCointMSEIntegral`) both equal $1$, whereas the unscaled printed operator formula
  (`printedCointMSE`) evaluates to $4$ ($4 \neq 1$).
- **Sharp repair**: Retain the explicit $\alpha^{-1}$ factor in `cointSpectralChar` /
  `cointFactorizedSpectralChar` and the $\alpha^{-2}$ factor in `cointMSEOperatorForm` /
  `cointMSEOperatorFormFin` / `cointFactorizedMSE` (`Papers/arxiv-2511.04905/CointegratedForecasting.lean`),
  recovering the paper's exact displayed formulas at $\alpha = 1$ (`cointSpectralChar_one`,
  `cointMSEOperatorForm_one`, `cointFactorizedMSE_one`).

---

### Erratum 3: Matrix KKT Equalities for $T \ge 2$ and Minor Index/Adjoint Typos in Section 4

- **Source location**: `ArXiv-Luz-Mokl-Extrapol.tex`, Subsections 4.1–4.4, lines 2395–2405
  (`eq_4_2f`), 2431–2438 (`eq_4_3f`), 2473–2480 (`eq_4_4f`), 2570–2575
  (`eq_4_2f_fact`), and 2769–2775 (`eq_4_2g_coint`).
- **Discrepancies**:
  1. **Rank obstruction for $T \ge 2$**: In the matrix-valued case $T \ge 2$, the paper writes the
     Euler–Lagrange stationarity conditions for the spectral density $f^0(\lambda)$ as matrix
     equalities whose left-hand side is a rank-one outer product $\vec{C}(\lambda)\vec{C}^*(\lambda)$
     (or $\vec{C}_{\alpha}(\lambda)\vec{C}_{\alpha}^*(\lambda)$) of column vectors in $\mathbb{C}^T$,
     while the right-hand side is a strictly positive-definite $T \times T$ matrix such as
     $\alpha_f^2 (w(\lambda) p^0(\lambda))^2$ whenever $\alpha_f \neq 0$ and $p^0(\lambda) > 0$.
     Since $\operatorname{rank}(\vec{C}\vec{C}^*) \le 1 < 2 \le T$, no vector $\vec{C}(\lambda)$
     can satisfy the printed matrix equality at $T \ge 2$; the true Karush–Kuhn–Tucker optimality
     condition on the positive-semidefinite matrix cone requires complementary slackness
     $(W(\lambda) - D(\lambda)) \succeq 0$ and $\operatorname{Tr}((W(\lambda) - D(\lambda)) f^0(\lambda)) = 0$
     (which reduces to the paper's scalar/vector equations when $T = 1$).
  2. **Minor transpose/conjugation and parameter typos in Section 4**:
     - Line 2361 (`eq_4_1g`): $g^0(\lambda)\mathbf{A}$ vs $g^{0\top}(\lambda)\mathbf{A}$.
     - Line 2628 (`eq_4_4f_fact`): $B_1$ vs $B_1^{\top}$.
     - Lines 3370, 3378 (`eq_5_3f_coint`): $\alpha_f$ and $\alpha$ swapped in the prefactor.
- **Counterexamples (`Papers/arxiv-2511.04905/MinimaxClassesD0Coint.lean`)**:
  - `Papers.arxiv_2511_04905.counterexample_eq_4_2f_rank`
  - `Papers.arxiv_2511_04905.counterexample_eq_4_3f_rank`
  - `Papers.arxiv_2511_04905.counterexample_eq_4_4f_rank`
  - `Papers.arxiv_2511_04905.counterexample_eq_4_2f_fact_rank`
  - `Papers.arxiv_2511_04905.counterexample_eq_4_2g_coint_rank`
  - `Papers.arxiv_2511_04905.counterexample_eq_4_2f_genuine_gm` (concrete instantiation at
    $r = 1, T = 2, d = s = \mu = (1)$, $f^0 = g^0 = I_2$, $\lambda = \pi/2$).
- **Sharp repair**: State Theorems 4.1–4.8 for arbitrary dimension $T \ge 1$ using the exact
  positive-semidefinite cone KKT predicates (`IsKktDf0_1..4`, `IsKktDVgU_1..4`,
  `IsKktDVpU_1..4`, `SatisfiesKKTDfEps_1..4`, `SatisfiesKKTWeightedL1_1..4`) and prove
  bridge theorems (`isKktDf0_1_of_paper_eq_one`, `satisfiesKKTDfEps_1_of_eq_5_1f`,
  `satisfiesKKTDfEps_3_of_eq_5_3f`, etc.) showing that at $T = 1$ the paper's printed equations
  imply the KKT conditions. Moreover, `nonvacuity_T2_psd_kkt_saddlePoint`
  (`Papers/arxiv-2511.04905/MinimaxWitnesses.lean`) constructs an explicit $T = 2$ saddle point
  with nonzero PSD slack.
