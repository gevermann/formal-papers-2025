# Formalization of *Towards optimal control of ensembles of discrete-time systems* (`arXiv:2511.04230`)

Lean 4 formalization of Christian Fiedler and Alessandro Scagliotti, *Towards optimal control of ensembles of discrete-time systems* (`arXiv:2511.04230v1`, submitted 2025-11-06; `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Module Structure

- [`Papers/arxiv_2511_04230.lean`](Papers/arxiv_2511_04230/) (`Papers.arxiv_2511_04230`): top-level umbrella module re-exporting all definitions, theorems, and formalization notes counterexamples.
- [`Papers/arxiv_2511_04230/Defs.lean`](Papers/arxiv_2511_04230/Defs.lean): discrete-time ensemble dynamics (`stateTrajectorySeq`, `stateTrajectory`), individual finite-horizon cost functionals (`totalCost0`, `totalCost`), ensemble average cost (`avgCost`), value function (`valueFunc`), additive decomposition of `avgCost`, and standing assumptions (`TransitionContinuityAssump`, `LossContinuityAssump`, `MeasurabilityAssump`, `StageCostCoercivityAssump`, `AdditionalContinuityAssump`, `IntegralTermsConvergenceAssump`).
- [`Papers/arxiv_2511_04230/Continuity.lean`](Papers/arxiv_2511_04230/Continuity.lean): measurability of trajectories and costs (`Lemma 1`), Kellett weak triangle inequality and $\mathcal{K}_\infty$-continuity bounds for trajectories and stage/terminal costs (`Lemmas 2–3`), metric characterization of $\Gamma$-convergence (`Definition 1`), sequential lower semicontinuity (`Definition 2`), equivalence of strict-sublevel coercivity (`IsPaperCoercive`, `Definition 3`) with `TauCeti.IsCoerciveFunctional`, and distance-power coercivity on proper metric spaces and `PiLp` / $\mathbb{R}^d$ (`Example 1`).
- [`Papers/arxiv_2511_04230/Existence.lean`](Papers/arxiv_2511_04230/Existence.lean): Borel measurability from continuity, lower semicontinuity of `avgCost` (`Lemma 4`), concrete stage-cost coercivity criteria (`Assumption 4`), coercivity of `avgCost` (`Lemma 5`), and existence of optimal control sequences via the direct method (`Theorem 6`).
- [`Papers/arxiv_2511_04230/GammaConvergence.lean`](Papers/arxiv_2511_04230/GammaConvergence.lean): empirical probability measure evaluation, Varadarajan almost-sure empirical measure convergence (`Remark 2`), Dirac sequence weak convergence and joint continuity in $(\theta, \underline{u})$, compact-$\Theta$ and uniform-integrability sufficient conditions for `IntegralTermsConvergenceAssump` (`Lemmas 7–8`), $\Gamma$-convergence of approximating average cost functionals (`Theorem 9` and `Remark 4`), and convergence of optimal values and minimisers (`Corollary 10`).
- [`Papers/arxiv_2511_04230/Errata.lean`](Papers/arxiv_2511_04230/Errata.lean): compiling counterexamples on genuine carriers for the three source discrepancies documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Location | Result | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2.2, Equations (1)–(3) | Recursive trajectories & total costs $J_N^0, J_N$ | `stateTrajectorySeq`, `stateTrajectory`, `totalCost0`, `totalCost` |
| Section 2.2, Lemma 1 | Measurability & well-definedness | `measurable_totalCost_of_measurabilityAssump`, `avgCost_eq_lintegral_finalCost_add_sum_of_measurabilityAssump` |
| Section 2.2, Equations (5)–(7) | Ensemble average cost $\bar{J}_N$ & value function $\bar{V}_N$ | `avgCost`, `valueFunc` |
| Section 2.3, Assumption 1 | $\mathcal{K}_\infty$-continuity of $f$ | `TransitionContinuityAssump` |
| Section 2.3, Lemma 2 | Continuity of trajectories | `stateTrajectorySeq_dist_le_sum`, `stateTrajectory_dist_le_sum` |
| Section 2.3, Assumption 2 | Regularity of $\ell_0, \ell_u, F_N$ | `LossContinuityAssump` |
| Section 2.3, Lemma 3 (Equations (10)–(11)) | Continuity of stage & terminal costs | `stageCost_dist_le_sum`, `terminalCost_dist_le_sum` |
| Section 2.4, Definitions 1–3 | $\Gamma$-convergence, l.s.c., coercivity | `tendstoGamma_iff_dist`, `lowerSemicontinuous_iff_seq`, `IsPaperCoercive`, `isPaperCoercive_iff_isCoerciveFunctional` |
| Section 2.4, Example 1 | Coercivity of $C \, d_Z(z, z_0)^q$ | `isCoerciveFunctional_ofReal_mul_dist_rpow`, `isCoerciveFunctional_ofReal_mul_norm_rpow_piLp`, `isCoerciveFunctional_ofReal_mul_lpSum_rpow` |
| Section 3, Assumption 3 & Remark 1 | Measurability & continuity remark | `MeasurabilityAssump`, `measurabilityAssump_of_continuous` |
| Section 3, Lemma 4 | Lower semicontinuity of $\bar{J}_N$ | `lowerSemicontinuous_avgCost` |
| Section 3, Assumption 4 | Stage-cost coercivity & concrete criteria | `StageCostCoercivityAssump`, `stageCostCoercivityAssump_of_dist_rpow`, `stageCostCoercivityAssump_of_piLp_norm_rpow` |
| Section 3, Lemma 5 | Coercivity of $\bar{J}_N$ | `coercive_avgCost` |
| Section 3, Theorem 6 | Existence of minimisers | `exists_minimizer_avgCost` |
| Section 4, Equation (14) & Remark 2 | Empirical approximation & Varadarajan remark | `avgCost_empiricalMeasureOfFintype`, `ae_tendsto_empiricalMeasure_of_iIndepFun`, `exists_empiricalMeasure_tendsto` |
| Section 4.1, Assumption 5 & Remark 3 | Joint continuity, measurability remark, Dirac intuition | `AdditionalContinuityAssump`, `measurabilityAssump_of_additionalContinuityAssump`, `avgCost_diracProba`, `tendsto_diracProba_of_tendsto`, `continuous_totalCost_prod` |
| Section 4.1, Assumption 6 & Lemmas 7–8 | Convergence of integral terms (compact $\Theta$ & uniform integrability) | `IntegralTermsConvergenceAssump`, `integralTermsConvergenceAssump_of_compactSpace`, `integralTermsConvergenceAssump_of_uniformIntegrable`, `integralTermsConvergenceAssump_of_tendsto_limsup_tail` |
| Section 4.2, Theorem 9 & Remark 4 | $\Gamma$-convergence & $\liminf$-only remark | `tendstoGamma_avgCost`, `liminf_avgCost_le_of_tendsto` |
| Section 4.2, Corollary 10 | Convergence of infima & minimisers | `tendsto_valueFunc_of_tendsto`, `isMinOn_avgCost_of_tendsto_minimizers`, `isCompact_closure_range_minimizers_of_valueFunc_ne_top` |

## Scope & Verification

- **Axioms**: Every declaration in `Papers.arxiv_2511_04230` depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Three minor technical hypotheses omitted in the preprint (`ProperSpace` in Example 1, upper summation index `M - 1` vs `M` in Lemma 3, and finiteness of the limit value function for precompactness of minimizer sequences in Corollary 10) are documented with formal counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2511_04230/Errata.lean) and repaired in the corresponding theorems.

## Formalization Notes

Compiled source checked: `main.tex` together with `macros.tex` (`arXiv:2511.04230v1`, submitted 2025-11-06).

1. **Non-proper locally compact metric spaces in Example 1 (Section 2.4)**:
   - *Source statement*: Example 1 asserts that if $(Z, d_Z)$ is a locally compact metric space and $z_0 \in Z$, then $z \mapsto C (d_Z(z, z_0))^q$ is coercive (every strict sublevel $\{z \in Z \mid g(z) < t\}$ is precompact) for all $C, q \in \mathbb{R}_{>0}$.
   - *Mathematical discrepancy*: Local compactness does not imply that closed metric balls are compact (the Heine–Borel property characterizes *proper* metric spaces). On the locally compact open interval $Z = (0, 1) \subset \mathbb{R}$ with the Euclidean metric, $z_0 = 1/2$, and $C = q = 1$, the strict sublevel $\{z \in (0, 1) \mid |z - 1/2| < 2\}$ is all of $(0, 1)$, whose closure in $(0, 1)$ is $(0, 1)$ itself and is not compact.
   - *Counterexample & repair*: Disproved in [`counterexample_example1_locallyCompact_not_coercive`](Papers/arxiv_2511_04230/Errata.lean). The amended statement is proved under `[ProperSpace Z]` in [`isCoerciveFunctional_ofReal_mul_dist_rpow`](Papers/arxiv_2511_04230/Continuity.lean) (which covers all finite-dimensional normed spaces such as $(\mathbb{R}^d, \|\cdot\|_p)$ in [`isCoerciveFunctional_ofReal_mul_norm_rpow_piLp`](Papers/arxiv_2511_04230/Continuity.lean) and [`isCoerciveFunctional_ofReal_mul_lpSum_rpow`](Papers/arxiv_2511_04230/Continuity.lean)).

2. **Upper control-summation index in Lemma 3 (Section 2.3, Equation (11))**:
   - *Source statement*: For $\underline{u}, \underline{u}' \in U^M$ ($M \in \mathbb{N}_+$), Lemma 3 introduces $\tilde{\gamma}_0, \ldots, \tilde{\gamma}_M \in \mathcal{K}_\infty$ and writes
     $$|F_N(\phi_{\underline{u}, x_0}^\theta(M), \theta) - F_N(\phi_{\underline{u}', x_0}^\theta(M), \theta)| \leq \sum_{m=0}^{M} \tilde{\gamma}_m(d_U(\underline{u}(m), \underline{u}'(m))).$$
   - *Mathematical discrepancy*: A horizon-$M$ control sequence $\underline{u} \in U^M$ is indexed by $\{0, \ldots, M-1\}$ (`Fin M`), so the terminal term $m = M$ evaluates $\underline{u}(M)$ and $\underline{u}'(M)$ outside their domain (already for $M = 1$, $\underline{u} \in U^1$ has only index $0$). As shown in the proof of Lemma 2, $\phi_{\underline{u}, x_0}^\theta(M)$ depends only on $\underline{u}(0), \ldots, \underline{u}(M-1)$, so the upper summation index is $M - 1$.
   - *Counterexample & repair*: Verified in [`counterexample_lemma3_upper_index_boundary`](Papers/arxiv_2511_04230/Errata.lean) for $M = 1$, and proved with upper index $M - 1$ (summing over `Fin M`) in [`terminalCost_dist_le_sum`](Papers/arxiv_2511_04230/Continuity.lean).

3. **Unbounded minimizer sequences in Corollary 10 when the limit infimum is $+\infty$ (Section 4.2)**:
   - *Source statement*: Under Assumptions 1–6 (`TransitionContinuityAssump`, `LossContinuityAssump`, `MeasurabilityAssump`, `StageCostCoercivityAssump`, `AdditionalContinuityAssump`, `IntegralTermsConvergenceAssump`) and $\mu_k \rightharpoonup \mu$, Corollary 10 asserts that any sequence $(\underline{u}^{(k)})_k$ of global minimizers of $\underline{u} \mapsto \bar{J}_N(\bar{x}_0, \underline{u}, \mu_k)$ is precompact in $U^N$.
   - *Mathematical discrepancy*: When $\bar{J}_N(\bar{x}_0, \cdot, \mu) \equiv +\infty$ (so $\bar{V}_N(\bar{x}_0, \mu) = +\infty$), every control $\underline{u} \in U^N$ attains the infimum $+\infty$ and is a global minimizer. Taking $X = U = \Theta = \mathbb{R}$, $N = 1$, $f(x, u, \theta) = x + u$, $\bar{x}_0(\theta) = \theta$, $\ell_0(x, u, \theta) = |x|$, $\ell_u(u) = |u|$, $F_N(x, \theta) = 0$, and constant $\mu_k = \mu = \sum_{m=0}^\infty 2^{-(m+1)} \delta_{2^{m+1}}$, all standing assumptions (Assumptions 1–6) and $\mu_k \rightharpoonup \mu$ hold, while $\bar{J}_1(\bar{x}_0, u, \mu) = +\infty$ for all $u \in \mathbb{R}^1$; thus $u^{(k)} = (k)$ is a sequence of global minimizers whose closure is non-compact. (Note: the second conclusion of Corollary 10—that every cluster point of $(\underline{u}^{(k)})_k$ is a global minimizer of $\bar{J}_N(\bar{x}_0, \cdot, \mu)$—holds unconditionally.)
   - *Counterexample & repair*: Formalized in [`counterexample_corollary1_unbounded_minimizers`](Papers/arxiv_2511_04230/Errata.lean). Unconditional cluster-point optimality is proved in [`isMinOn_avgCost_of_tendsto_minimizers`](Papers/arxiv_2511_04230/GammaConvergence.lean), and precompactness of global minimizer sequences under the finite-infimum condition `valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ ≠ ⊤` is proved in [`isCompact_closure_range_minimizers_of_valueFunc_ne_top`](Papers/arxiv_2511_04230/GammaConvergence.lean).

## Source & Attribution

- **Title**: *Towards optimal control of ensembles of discrete-time systems*
- **Author(s)**: Christian Fiedler, Alessandro Scagliotti
- **Copyright**: Copyright © 2025 Christian Fiedler, Alessandro Scagliotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04230 (`arXiv:2511.04230v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
