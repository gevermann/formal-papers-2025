# Formalization of `arXiv:2501.02396v1`

## Source & Attribution

- **Title**: *On the entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic volatility model*
- **Author(s)**: Yuri Kabanov, Mikhail A. Sonin
- **Copyright**: Copyright © 2025 Yuri Kabanov, Mikhail A. Sonin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02396 (`arXiv:2501.02396v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization in Lean 4 (under `namespace Papers.arxiv_2501_02396` and standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of `Sonin_03.01.2025.tex` (`arXiv:2501.02396v1`), together with formal repairs and counterexamples for discrepancies identified in the preprint (see [Formalization Notes](#formalization-notes)).

Specifically:
- Sections 2–6 and Section 7 (`ExpOUModel.lean`–`ExpOUMinimalEMM.lean`) formalize the exponential Ornstein–Uhlenbeck model, Section 4 entropy duality and existence theorems, the two-factor Hobson Girsanov construction and PDE reduction (`SatisfiesHobsonEquation`, `IsHobsonPDESolution`, Propositions 5.1 and 6.1), and Theorem 7.1 under its valid true-martingale regime ($\rho \le 0$, $s_0 > 0$).
- Formal counterexamples under standard Lean axioms witness the unconditioned Section 4 integrability / Lemma 4.1 claim (`lemma_4_1_log_integrability_counterexample`), the unconditioned Lemma 4.4 $J^o$ infimum claim (`lemma_4_4_equiv_infimum_counterexample`), the omitted $+ 2e^{-1}$ bound (`log_pos_bound_without_constant_counterexample`), the swapped $\rho / \bar{\rho}$ statement of Proposition 6.1 (`hobsonPDE_swapped_rho_counterexample`), the reversed-sign closed form for $f(t)$ (`expOUValueFn_printed_formula_counterexample`), and the strict-local-martingale failure of Theorem 7.1 when $\rho > 0$ (`expOU_rho_pos_strict_local_martingale_counterexample`).
- Section 8 of the preprint consists of numerical option-pricing simulations and two empirical plots (`mean_reverting_pub.png`, `real_prices_vs_model.png`) rather than formal mathematical theorems; its parameter configuration (`Y₀ = 0.3, μ = 0.25, κ = 0, σ = 0.5, α = 0.75, θ = 0.1, β = 0.2, ρ = -0.5`) is instantiated and verified in [`expOUBenchmarkParams`](Papers/arxiv_2501_02396/ExpOUMinimalEMM.lean) and [`exists_nontrivial_expOU_minimalEMM`](Papers/arxiv_2501_02396/ExpOUMinimalEMM.lean) on canonical planar glued Wiener space, proving `Q^o ~ P`, `Q^o ≠ P`, `relativeEntropy Q^o P = 1 / 8`, `IsEntropyMinimalEMM`, and the risk-neutral SDEs `(7.2)`–`(7.3)`.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2501.02396.lean`](Papers/arxiv_2501_02396/) | Root export | Re-exports all 17 modules |
| [`Defs.lean`](Papers/arxiv_2501_02396/Defs.lean) | Sections 2, 3, 4, 7 | `entropyPhi`, `IsProbDensitySet`, `relativeEntropy`, `IsEntropyMinimalEMM`, `ExpOUParams`, `expOUValueFn` |
| [`EntropyBasics.lean`](Papers/arxiv_2501_02396/EntropyBasics.lean) | Sections 3–4 (Lemmas 4.1–4.2) | `klDiv_withDensity_eq`, `relativeEntropy_withDensity_eq`, `integral_mul_log_pos_le`, `hasDerivWithinAt_entropyInterp`, `ae_pos_of_isMin_entropy` |
| [`GeneralEntropy.lean`](Papers/arxiv_2501_02396/GeneralEntropy.lean) | Section 4 (Lemmas 4.3–4.4) | `minEntropyOverEquiv_eq_iff_exists_normalCone`, `ae_eq_of_isMin_entropy`, `exists_minEntropyOverAll_of_isClosedInMeasure`, `exists_minEntropy_of_isClosedInMeasure` |
| [`EntropyErrata.lean`](Papers/arxiv_2501_02396/EntropyErrata.lean) | Section 4 errata (`:295`, `:297–298`, `:345–348`) | `lemma_4_1_log_integrability_counterexample`, `lemma_4_4_equiv_infimum_counterexample` |
| [`SpacetimeIto.lean`](Papers/arxiv_2501_02396/SpacetimeIto.lean) | Section 6 (time-dependent Itô formula) | `ito_formula_spacetime_ae_eq` |
| [`HobsonComplexMartingale.lean`](Papers/arxiv_2501_02396/HobsonComplexMartingale.lean) | Section 5 complex martingale machinery | `stochasticExp_congr_driver_indist`, `girsanovDrift_congr_driver_indist`, `martingale_stochasticExp_mul_levyComplexExp_of_itoQuadVar_le` |
| [`HobsonGirsanov.lean`](Papers/arxiv_2501_02396/HobsonGirsanov.lean) | Section 5 two-factor Girsanov (`(5.1)`–`(5.2)`) | `hobsonDensity`, `hobsonMeasure`, `supermartingale_hobsonDensity`, `martingale_hobsonDensity_min_iff_integral_eq_one`, `hobsonMeasure_girsanov_brownian` |
| [`HobsonConstruction.lean`](Papers/arxiv_2501_02396/HobsonConstruction.lean) | Sections 5–6 (Props. 5.1, 6.1) | `SatisfiesHobsonEquation`, `hobson_relativeEntropy_eq`, `hobson_isEntropyMinimalEMM`, `IsHobsonPDESolution`, `hobson_algebraic_identity`, `hobsonPDE_yields_hobsonEquation` |
| [`ExpOUModel.lean`](Papers/arxiv_2501_02396/ExpOUModel.lean) | Sections 2, 7 (Eqs. `(2.1)`–`(2.3)`, `(7.4)`) | `expOUVolatilityLog`, `expOUStochasticVol`, `expOUAssetPrice`, `isItoProcess_expOUAssetPrice`, `expOUValueFn_solves_reduced_ode`, `expOUValueFn_solves_hobsonPDE` |
| [`ExpOUGirsanov.lean`](Papers/arxiv_2501_02396/ExpOUGirsanov.lean) | Section 7 Girsanov & Bayes bridge | `localItoIntegral_girsanovDrift_eq`, `martingale_Q_of_martingale_mul`, `isItoProcess_mul_of_isItoProcess`, `isFilteredCorrelatedBrownian_girsanovDrift_zero` |
| [`ExpOUMartingale.lean`](Papers/arxiv_2501_02396/ExpOUMartingale.lean) | Section 7 (`\rho \le 0` true martingale) | `isFilteredCorrelatedBrownian_girsanovDrift_of_bdd`, `isFilteredCorrelatedBrownian_girsanovDrift_det`, `martingale_expOUAssetPrice_of_rho_nonpos` |
| [`ExpOUContinuousMod.lean`](Papers/arxiv_2501_02396/ExpOUContinuousMod.lean) | Section 7 localization & `L¹` convergence | `nullCompletedFiltration`, `exists_continuous_stronglyAdapted_nullCompleted`, `itoIntegral_mul_stronglyMeasurable_Ioc_ae_eq`, `tendsto_integral_mul_of_klDiv_ne_top` |
| [`ExpOUEMMStopping.lean`](Papers/arxiv_2501_02396/ExpOUEMMStopping.lean) | Section 7 stopped EMM orthogonality | `expOU_hitting_bounds`, `expOUStopTime`, `expOU_stopped_girsanovBrownian_zero_expectation` |
| [`ExpOUEMMOrthogonality.lean`](Papers/arxiv_2501_02396/ExpOUEMMOrthogonality.lean) | Section 7 finite-entropy EMM orthogonality | `integrable_sSup_abs_brownian_of_klDiv_ne_top`, `expOU_girsanovBrownian_zero_expectation_under_emm`, `expOU_marketPrice_itoIntegral_zero_expectation_under_emm` |
| [`ExpOUMinimalEMM.lean`](Papers/arxiv_2501_02396/ExpOUMinimalEMM.lean) | Sections 7–8 (Theorem 7.1 & benchmark witness) | `expOUMinimalEMM`, `expOUMinimalEMM_properties`, `expOUMinimalEMM_isEntropyMinimalEMM`, `expOUMinimalEMM_dynamics`, `expOUMinimalEMM_sde_system`, `expOUBenchmarkParams`, `exists_nontrivial_expOU_minimalEMM` |
| [`ExpOUErrata.lean`](Papers/arxiv_2501_02396/ExpOUErrata.lean) | Section 7 erratum (`\rho > 0` counterexample) | `expOU_rho_pos_strict_local_martingale_counterexample` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02396/ErrataCounterexamples.lean) | Errata counterexamples (`:295`, `:427`, `:478`) | `log_pos_bound_without_constant_counterexample`, `hobsonPDE_swapped_rho_counterexample`, `expOUValueFn_printed_formula_counterexample` |

## Formalization Notes

Verified mathematical discrepancies in `Sonin_03.01.2025.tex`
(`arXiv:2501.02396v1`):

1. **Omitted `+ 2e⁻¹` term in the log-plus bound (`Sonin_03.01.2025.tex:295`, Section 4)**
   - **Printed claim**: Immediately after deriving
     $\mathbb{E}[Z \ln^+ \tilde{Z}] \le \mathbb{E}[\varphi(Z)] + \mathbb{E}[\varphi(\tilde{Z})] + 2e^{-1}$,
     line 295 states: *"Similarly, $\mathbf{E} Z\ln^+ \tilde Z\le \mathbf{E} \varphi(Z)+\mathbf{E} \varphi(\tilde Z)<\infty$."*
   - **Discrepancy**: The inequality without the additive constant $2e^{-1}$ is false in general
     because $\varphi(x) = x \ln x$ is negative on $(0, 1)$, so $\mathbb{E}[\varphi(Z)]$ can be
     negative while $\mathbb{E}[Z \ln^+ \tilde{Z}] \ge 0$.
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.log_pos_bound_without_constant_counterexample`](Papers/arxiv_2501_02396/ErrataCounterexamples.lean)
     constructs a two-point probability space (`Bool` with weights $1/4, 3/4$) and $Z = \tilde{Z}$
     taking values $2$ and $2/3$, showing
     $\mathbb{E}[Z \ln^+ \tilde{Z}] = \frac{1}{2}\ln 2 > \ln 2 + \ln \frac{2}{3} = 2\mathbb{E}[\varphi(Z)]$.
     [`Papers.arxiv_2501_02396.integral_mul_log_pos_le`](Papers/arxiv_2501_02396/EntropyBasics.lean) proves the sharp bound
     with $+ 2e^{-1}$ (`Sonin_03.01.2025.tex:293`).

2. **Integrability of $Z \ln \tilde{Z}$ and unconditioned Lemma 4.1 (`Sonin_03.01.2025.tex:295, 297–298`, Section 4)**
   - **Printed claim**: Line 295 states *"Thus the random variable $Z\ln \tilde Z$ in this
     framework is integrable."*, and Lemma 4.1 (`:297–298`) states for $Z, \tilde{Z} \in \mathcal{Z}_\varphi$
     that $F'_0 = \mathbb{E}[f'_0] = \mathbb{E}[Z\ln \tilde{Z}] - \mathbb{E}[\varphi(\tilde{Z})]$
     (where $F_t = \mathbb{E}[\varphi(tZ + (1 - t)\tilde{Z})]$).
   - **Discrepancy**: While $Z \ln^+ \tilde{Z}$ is integrable whenever $Z, \tilde{Z} \in \mathcal{Z}_\varphi$,
     the negative part $Z \ln^- \tilde{Z}$ can still have infinite expectation even when both
     $Z, \tilde{Z} \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ are strictly positive. In that case
     $Z \ln \tilde{Z} \notin L^1(P)$ and $F$ need not possess a finite right-hand derivative at
     $t = 0$ (where the right-hand derivative is $-\infty$).
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.lemma_4_1_log_integrability_counterexample`](Papers/arxiv_2501_02396/EntropyErrata.lean)
     constructs $\Omega = \mathbb{N}$ with $P(\{n\}) = 2^{-(n+1)}$, $Z \equiv 1$, and
     $\tilde{Z}(n) = e^{-2^{n+1}}$ for $n \ge 1$ (normalized at $n = 0$), proving
     $Z, \tilde{Z} \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ while
     `¬ Integrable (fun ω ↦ Z ω * Real.log (Z_tilde ω)) P` and
     `∀ L : ℝ, ¬ HasDerivWithinAt (fun t ↦ ∫ ω, entropyPhi (t * Z ω + (1 - t) * Z_tilde ω) ∂P) L (Ici 0) 0`.
     [`Papers.arxiv_2501_02396.hasDerivWithinAt_entropyInterp`](Papers/arxiv_2501_02396/EntropyBasics.lean) states Lemma 4.1
     under the explicit hypotheses `Z_tilde ∈ equivDensitySet P Zset` and
     `Integrable (fun ω ↦ Z ω * Real.log (Z_tilde ω)) P`; Lemmas 4.2 and 4.3
     ([`ae_pos_of_isMin_entropy`](Papers/arxiv_2501_02396/EntropyBasics.lean),
     [`minEntropyOverEquiv_eq_iff_exists_normalCone`](Papers/arxiv_2501_02396/GeneralEntropy.lean)) bypass the false
     integrability step via direct comparison and monotone convergence.

3. **Omitted $\mathcal{Z}^e \cap \mathcal{Z}_\varphi \ne \emptyset$ hypothesis in Lemma 4.4 (`Sonin_03.01.2025.tex:345–348`, Section 4)**
   - **Printed claim**: Lemma 4.4 (`:345–348`) states: *"If $\mathcal{Z}$ is closed in $L^0$ and
     $\widehat{J}^o < \infty$, then there is $Z^o \in \mathcal{Z}$ such that $J^o = \mathbb{E}\varphi(Z^o)$."*
   - **Discrepancy**: The hypothesis $\widehat{J}^o < \infty$ guarantees only $\mathcal{Z}_\varphi \ne \emptyset$,
     which yields a minimizer $Z^o \in \mathcal{Z}_\varphi$ attaining
     $\widehat{J}^o = \mathbb{E}[\varphi(Z^o)]$. When $\mathcal{Z}^e \cap \mathcal{Z}_\varphi = \emptyset$,
     the infimum $J^o$ over $\mathcal{Z}^e$ is $+\infty$ (in Lean, the empty `sInf` is `0`), so
     $J^o = \mathbb{E}[\varphi(Z^o)]$ fails unless $\mathcal{Z}^e \cap \mathcal{Z}_\varphi \ne \emptyset$
     is assumed (by Lemma 4.2).
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.lemma_4_4_equiv_infimum_counterexample`](Papers/arxiv_2501_02396/EntropyErrata.lean)
     on uniform `Bool` with $\mathcal{Z} = \{Z\}$ ($Z(\mathrm{true}) = 2$, $Z(\mathrm{false}) = 0$)
     proves $\mathcal{Z}$ is closed under convergence in measure and
     `(finiteEntropyDensitySet P Zset).Nonempty`, yet
     `equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset = ∅` and
     `minEntropyOverEquiv P Zset ≠ ∫ ω, entropyPhi (Z₀ ω) ∂P` for all $Z_0 \in \mathcal{Z}$.
     [`Papers.arxiv_2501_02396.exists_minEntropyOverAll_of_isClosedInMeasure`](Papers/arxiv_2501_02396/GeneralEntropy.lean)
     proves existence of the $\widehat{J}^o$-minimizer under `(finiteEntropyDensitySet P Zset).Nonempty`,
     and [`Papers.arxiv_2501_02396.exists_minEntropy_of_isClosedInMeasure`](Papers/arxiv_2501_02396/GeneralEntropy.lean)
     derives the $J^o$-minimizer under `(equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset).Nonempty`.

4. **Omitted $Q^\xi \in \mathcal{M}^e$ condition in Proposition 5.1(b) (`Sonin_03.01.2025.tex:398–401`, Section 5)**
   - **Printed claim**: Proposition 5.1(b) (`:398–401`) states that if $(H, \xi, J)$ solves `(5.3)`,
     $(H - \lambda) \cdot B^\lambda$ is a $Q^\xi$-martingale, and $(H - \lambda) \cdot B^\lambda$ is
     a $Q$-martingale for every equivalent martingale measure $Q$ with finite entropy, then $Q^\xi$
     is the entropy-minimal EMM and $I(Q^\xi, P) = J = J^o$.
   - **Discrepancy**: As in Hobson (2004, Theorem 3.1), $Q^\xi$ is only an entropy-minimal EMM if
     $Q^\xi \in \mathcal{M}^e$ itself (i.e., the discounted asset price processes in $\mathcal{X}$ are
     $Q^\xi$-martingales; e.g., for $\lambda = H = \xi = 0$ and $\mathcal{X} = \{t \mapsto B_t + t\}$,
     `(5.3)` holds with $J = 0$ and $(H - \lambda)\cdot B^\lambda = 0$, yet $Q^\xi = P \notin \mathcal{M}^e$).
   - **Repair**: [`Papers.arxiv_2501_02396.hobson_isEntropyMinimalEMM`](Papers/arxiv_2501_02396/HobsonConstruction.lean)
     explicitly includes `hQ_emm : IsEquivMartingaleMeasure ℱ P T 𝒳 (hobsonMeasure P hB hBtilde lam xi T)`.

5. **Swapped $\rho$ and $\bar{\rho}$ in Proposition 6.1 (`Sonin_03.01.2025.tex:427` vs `:435`, Section 6)**
   - **Printed claim**: The statement of Proposition 6.1 (`Sonin_03.01.2025.tex:427`) prints
     $\xi_t = \rho(t, Y_t)\beta(t, Y_t)f'(t, Y_t)$ and
     $H_t = \bar{\rho}(t, Y_t)\beta(t, Y_t)f'(t, Y_t)$, whereas line 435 of its proof defines
     $\xi_t := \bar{\rho}_t \theta_t$ and $H_t := \rho_t \theta_t$ with $\theta_t = \beta(t, Y_t)f'(t, Y_t)$.
   - **Discrepancy**: With $\rho$ and $\bar{\rho} = \sqrt{1 - \rho^2}$ swapped, $(H, \xi)$ fails
     the Hobson equation `(5.3)` in general (only coinciding when $\rho = 1/\sqrt{2}$).
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.hobsonPDE_swapped_rho_counterexample`](Papers/arxiv_2501_02396/ErrataCounterexamples.lean)
     constructs an explicit bounded smooth solution $f$ of the Hobson PDE `(6.1)` with continuous
     coefficients $\alpha = 0$, $\beta = 1$, $\lambda$ on canonical planar Wiener space with
     $\rho = 0$ ($\bar{\rho} = 1$) and $T = 1$, and shows that the swapped assignment `(0, β f')`
     violates `SatisfiesHobsonEquation`.
     [`Papers.arxiv_2501_02396.hobsonPDE_yields_hobsonEquation`](Papers/arxiv_2501_02396/HobsonConstruction.lean) proves
     the corrected Proposition 6.1 using $(H_t, \xi_t) = (\rho \beta f'(t, Y_t), \bar{\rho}\beta f'(t, Y_t))$.

6. **Strict local martingale failure of Theorem 7.1 for positive correlation $\rho \in (0, 1]$ (`Sonin_03.01.2025.tex:233, 448–462`, Section 7)**
   - **Printed claim**: Theorem 7.1 (`:448–462`) states without restricting Section 2's correlation
     range $\rho \in [-1, 1]$ (`:233`) that $Q^o$ with density $Z^o_T = \mathcal{E}(-\lambda \cdot B)_T$
     (`7.1`) is the entropy-minimal EMM in $\mathcal{M}^e$, where Section 3 (`:262`) defines
     $\mathcal{M}, \mathcal{M}^e$ via true martingales.
   - **Discrepancy**: When $\rho \in (0, 1]$ ($s_0 > 0, T > 0$), the discounted exponential OU asset
     price $S_{t \wedge T}$ under $Q^o$ can be a strict local martingale satisfying
     $\mathbb{E}^{Q^o}[S_T] < s_0$ (cf. Sin 1998; Lions–Musiela 2007), so $Q^o \notin \mathcal{M}^e$
     under the true-martingale definition of Section 3. Theorem 7.1 holds unconditionally across all
     $\mu, \kappa, \theta, v \in \mathbb{R}$ and $\sigma, \alpha, \beta > 0$ when $\rho \in [-1, 0]$
     and $s_0 > 0$ (including Section 8's numerical setting $\rho = -0.5$).
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.expOU_rho_pos_strict_local_martingale_counterexample`](Papers/arxiv_2501_02396/ExpOUErrata.lean)
     instantiates $\rho = 1 > 0$, $\mu = \kappa = \theta = v = 0$, $\alpha = \beta = 1$,
     $\sigma = 10000$, $s_0 = 1$, $T = 1$ on canonical planar Wiener space (where $Q^o = P$) and
     proves `∫ ω, S 1 ω ∂Q₀ < 1`, `¬ Martingale (fun t ω ↦ S (min t 1) ω) ℱ Q₀`, and
     `¬ IsEquivMartingaleMeasure ℱ P 1 {S} Q₀`.
     [`Papers.arxiv_2501_02396.martingale_expOUAssetPrice_of_rho_nonpos`](Papers/arxiv_2501_02396/ExpOUMartingale.lean),
     [`Papers.arxiv_2501_02396.expOU_marketPrice_itoIntegral_zero_expectation_under_emm`](Papers/arxiv_2501_02396/ExpOUEMMOrthogonality.lean),
     and [`Papers.arxiv_2501_02396.expOUMinimalEMM_isEntropyMinimalEMM`](Papers/arxiv_2501_02396/ExpOUMinimalEMM.lean)
     prove the repaired Theorem 7.1 for all `p.ρ ≤ 0` and `0 < s₀`.

7. **Reversed time sign in the explicit antiderivative $f(t)$ (`Sonin_03.01.2025.tex:478`, Section 7)**
   - **Printed claim**: In the proof of Theorem 7.1 (`Sonin_03.01.2025.tex:478`), the solution to
     the terminal value ODE $\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$, $f(T) = 0$ with
     $\lambda(t) = (\mu + \kappa t)/\sigma$ is printed as
     $f(t) = \frac{(\mu + \kappa(T - t))^3 - \mu^3}{6\sigma^2\kappa}$.
   - **Discrepancy**: Differentiating that expression gives
     $-\frac{(\mu + \kappa(T - t))^2}{2\sigma^2}$ instead of $-\frac{1}{2}\lambda(t)^2 = -\frac{(\mu + \kappa t)^2}{2\sigma^2}$
     (and divides by $\kappa$ when $\kappa = 0$). The exact solution is
     $f(t) = \int_t^T \frac{(\mu + \kappa s)^2}{2\sigma^2}\,ds$, which equals
     $\frac{(\mu + \kappa T)^3 - (\mu + \kappa t)^3}{6\sigma^2\kappa}$ for $\kappa \ne 0$ and
     $\frac{\mu^2 (T - t)}{2\sigma^2}$ for $\kappa = 0$ (matching $I(Q^o, P) = f(0) = \frac{(\mu + \kappa T)^3 - \mu^3}{6\sigma^2\kappa}$
     at $t = 0$).
   - **Formal witness & repair**:
     [`Papers.arxiv_2501_02396.expOUValueFn_printed_formula_counterexample`](Papers/arxiv_2501_02396/ErrataCounterexamples.lean)
     proves that the printed expression fails $\dot{f}(t) + \frac{1}{2}\lambda(t)^2 = 0$ whenever
     $\kappa \ne 0$, $2t \ne T$, and $2\mu + \kappa T \ne 0$.
     [`Papers.arxiv_2501_02396.expOUValueFn`](Papers/arxiv_2501_02396/Defs.lean) and
     [`Papers.arxiv_2501_02396.expOUValueFn_solves_reduced_ode`](Papers/arxiv_2501_02396/ExpOUModel.lean) formalize the
     exact integral solution and prove both closed forms for $\kappa \ne 0$ and $\kappa = 0$.

8. **Minor typographical and notation slips (`Sonin_03.01.2025.tex:237, 287, 366, 459`)**
   - Equation `(2.3)` (line 237) prints $(\mu + kt)e^{V_t}$, whereas line 239 and
     Section 7 write $\kappa$ (unified as `ExpOUParams.κ`).
   - Line 287 prints $t \in [0, T]$ instead of $t \in [0, 1]$ for the convex combination
     $tZ + (1 - t)\tilde{Z}$ (`convexCombo_mem_finiteEntropyDensitySet`,
     `hasDerivWithinAt_entropyInterp`).
   - Line 366 prints the initial condition $V_0 = v$ alongside $dY_t = \alpha_t\,dt + \beta_t\,dW_t$
     (whereas Proposition 6.1 uses initial value $Y_0 = y_0$).
   - Equation `(7.3)` (line 459) prints $Y_y$ in place of $Y_t$ on the right-hand
     side (`expOUMinimalEMM_sde_system`).
