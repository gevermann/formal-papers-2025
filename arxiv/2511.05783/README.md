# Formalization of "Stability of parabolic equations in non-cylindrical domains" (`arXiv:2511.05783`)

Lean 4 formalization of Lingyang Liu, *"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`, `Manuscript.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

The paper studies the large-time $L^\infty$-stability of classical/weak solutions to the 1D degenerate/nondegenerate parabolic problem in a growing non-cylindrical domain $\Omega_t = (0, l(t))$ with moving boundary $l(t) = L_0 (1 + k t)^\gamma$ ($0 \le \alpha < 1$, $L_0 > 0$, $k > 0$, $\gamma \in \mathbb{R}$):
$$
\begin{cases}
y_t - (\xi^\alpha y_\xi)_\xi = 0, & (\xi, t) \in \Omega_t \times (0, \infty), \\
y(0, t) = y(l(t), t) = 0, & t \in (0, \infty), \\
y(\xi, 0) = y_0(\xi), & \xi \in \Omega_0 = (0, L_0).
\end{cases}
$$

The formalization covers all definitions, remarks, comparison principles, energy and $L^\infty$ decay estimates, self-similar Sturm–Liouville eigenmode lower bounds, and complete stability classifications from Sections 1–3:

1. **Uniform $L^\infty$ stability (`IsLInftyStable`)**: $\lim_{t \to \infty} \|y(\cdot, t)\|_{L^\infty(\Omega_t)} = 0$ holds for every $0 \le \alpha < 1$ and every $\gamma \in \mathbb{R}$ (`systemSolution_isLInftyStable`, via Barenblatt self-similar super-solutions).
2. **Nondegenerate classification ($\alpha = 0$, Theorem 1.1)**:
   - $\gamma \le 0$: exponential $L^\infty$ stability (`nondegenerate_exponential_stable`);
   - $0 < \gamma < 1/2$: subexponential $L^\infty$ stability (`nondegenerate_subexponential_stable`);
   - $\gamma \ge 1/2$: polynomial $L^\infty$ stability (`nondegenerate_polynomial_stable_at_half`, `nondegenerate_polynomial_stable_gt_half`), and failure of subexponential and exponential $L^\infty$ stability (`degenerate_not_subexponential_stable_crit`, `degenerate_not_subexponential_stable_gt_crit`).
3. **Degenerate classification ($0 < \alpha < 1$, Theorem 1.2)**:
   - $\gamma \le 0$: exponential $L^\infty$ stability (`degenerate_exponential_stable`);
   - $0 < \gamma < 1/(2 - \alpha)$: subexponential $L^\infty$ stability (`degenerate_subexponential_stable`);
   - $\gamma = 1/(2 - \alpha)$: exact polynomial $L^\infty$ stability (`degenerate_polynomial_stable_at_crit`, `degenerate_not_subexponential_stable_crit`);
   - $\gamma > 1/(2 - \alpha)$: uniform $L^\infty$ stability (`systemSolution_isLInftyStable`), and failure of subexponential and exponential $L^\infty$ stability (`degenerate_not_subexponential_stable_gt_crit`).
4. **Remarks**: strictness of the stability hierarchy (`stability_hierarchy_strict`, Remark 1.1), positive effect of degeneracy at $\gamma = 1/2$ (`degeneracy_improves_critical_half_stability`, Remark 1.3), and general moving-boundary comparison (`general_boundary_supNorm_le_of_upper`, Remark 1.4).

All stability and instability results — including supercritical instability for $\gamma > 1/(2 - \alpha)$ in Theorems 1.1 and 1.2 — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external well-posedness hypotheses or megatheorem axioms. Global existence of a supercritical moving-boundary solution dominating the critical Sturm–Liouville eigenmode is established directly via parabolic regularization $a_\varepsilon(\xi) = (\xi^2 + \varepsilon^2)^{\alpha/2}$, even/odd periodic reflection, uniform a priori and interior parabolic Schauder estimates, and Arzelà–Ascoli compactness.

## Module Structure

- `Papers/arxiv_2511_05783.lean` — root export module importing all paper modules.
- `Papers/arxiv_2511_05783/Definitions.lean` — non-cylindrical and cylindrical domains, parabolic boundaries, moving boundary $l(t) = L_0 (1 + k t)^\gamma$, weighted $L^2$ norms, solution predicates (`IsSystemSolution`), and stability notions (`Definition 1.1`, `Remark 1.1`).
- `Papers/arxiv_2511_05783/MaximumPrinciple.lean` — parabolic extremum and comparison principles on non-cylindrical and cylindrical domains (`Lemma 2.1`, `Lemma 3.1`, `Lemma 3.2`, and narrower-domain comparison).
- `Papers/arxiv_2511_05783/HeatKernelComparison.lean` — heat-kernel super-solution comparison for $\alpha = 0$, $\gamma > 1/2$ (`Theorem 1.1` (iii) Case 2).
- `Papers/arxiv_2511_05783/NondegenerateEstimates.lean` — weighted $L^2 \to L^\infty$ smoothing and energy estimates for $\alpha = 0$ (`Proposition 2.1`, `Remark 2.2`, `Theorem 1.1` (i), (ii), and (iii) Case 1).
- `Papers/arxiv_2511_05783/DegenerateEstimates.lean` — cylindrical degenerate $L^2 \to L^\infty$ smoothing (`Proposition 3.1`, `Remark 3.2`), spatial rescaling $x = \xi / l(t)$, and subcritical/critical upper bounds for $0 < \alpha < 1$ (`Theorem 1.2` (1) and (2)).
- `Papers/arxiv_2511_05783/PeriodicHolderReflection.lean` — even/odd $2$-periodic parabolic Hölder reflection and global 1D Dirichlet parabolic solver (`dirichletParabolicSol`) with horizon consistency.
- `Papers/arxiv_2511_05783/RegularizedInitialData.lean` — regularized diffusion $a_\varepsilon(\xi) = (\xi^2 + \varepsilon^2)^{\alpha/2}$, cylindrical drift-eliminating gauge transformation, and pullback to the regularized moving-boundary PDE.
- `Papers/arxiv_2511_05783/CompatibleInitialData.lean` — smooth compatible regularized initial data $y_0^\varepsilon$ converging uniformly to $y_0$, uniform flux-derivative and linear right bounds, and eigenmode domination.
- `Papers/arxiv_2511_05783/InteriorSchauder.lean` — uniform-in-$\varepsilon$ interior parabolic Schauder estimates and $C^{2,1}$ Hölder equicontinuity on interior boxes.
- `Papers/arxiv_2511_05783/ParabolicLimitTools.lean` — sequential Arzelà–Ascoli and diagonal subsequence extraction, $C^{2,1}$ uniform-limit differentiation, gauge-factor convergence, and direct energy-dissipation verification for classical limits.
- `Papers/arxiv_2511_05783/RegularizedEstimates.lean` — global regularized solutions and uniform-in-$\varepsilon$ barrier, time-Lipschitz, flux, spatial Hölder, and interior $C^{2,1}$ estimates.
- `Papers/arxiv_2511_05783/SupercriticalExistence.lean` — diagonal compactness limit $\varepsilon_n \to 0^+$ proving unconditional global existence (`exists_systemSolution_limitInit`, `exists_systemSolution_ge_abs_eigenmode`).
- `Papers/arxiv_2511_05783/EigenmodeSharpness.lean` — critical Sturm–Liouville eigenmode construction, self-similar exact solution $y(\xi, t) = (1 + k t)^{-\lambda/k} \varphi(\xi / L(t))$, supercritical comparison lower bound, and unconditional failure of subexponential/exponential decay for $\gamma \ge 1/(2 - \alpha)$.
- `Papers/arxiv_2511_05783/MainResults.lean` — Barenblatt super-solution decay (`IsLInftyStable`), general moving-boundary comparison (`Remark 1.4`), unconditional `nondegenerate_stability_classification` (`Theorem 1.1`), unconditional `degenerate_stability_classification` (`Theorem 1.2`), `degeneracy_improves_critical_half_stability` (`Remark 1.3`), and `stability_hierarchy_strict` (`Remark 1.1`).

### Supporting PaperLib Modules

- `PaperLib/Analysis/SturmLiouville/WeightedHardy.lean` — 1D weighted Hardy inequalities on $(0, 1)$ (`Lemma 3.3`, `MeasureTheory.integral_rpow_sub_two_mul_sq_le_weighted_hardy`, `MeasureTheory.integral_sq_le_weighted_hardy`).
- `PaperLib/Analysis/SturmLiouville/PrincipalEigenvalue.lean` — existence of a positive principal eigenvalue and classical eigenfunction for singular/degenerate Sturm–Liouville operators $-(p u')' = \lambda k u$ on $(0, 1)$ (`SturmLiouville.exists_pos_eigenvalue_interval`).

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, and remarks in Lingyang Liu, *"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`, `Manuscript.tex`) formalized in `Papers/arxiv_2511_05783/` hold as stated under the manuscript's standing assumptions.

## Source & Attribution

- **Title**: Stability of parabolic equations in non-cylindrical domains
- **Author / Creator**: Lingyang Liu
- **Source**: `arXiv:2511.05783` (<https://arxiv.org/abs/2511.05783>)
- **Copyright**: Copyright © 2025 Lingyang Liu
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Distributed under CC BY 4.0 without warranties (Section 5 of CC BY 4.0).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from the source preprint (mathematical statements and proofs translated and formalized in Lean 4).
- **Non-Endorsement Notice**: No endorsement by the original author is implied.
