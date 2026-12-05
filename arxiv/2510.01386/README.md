# A Single-Equation Approach to Classifying Neuronal Operational Modes (`arXiv:2510.01386v1`)

## Formalization Notes

1. **Sufficient threshold condition for interior integrator equilibria (Section 2.4, `knowles_etal.tex`, line 192)**:
   - *Source statement*: Assuming a stable negative leak (`\beta_1 = -1`), if `\beta_m > 0` (where `m = \min \{ j \ge 2 : \beta_j \ne 0 \}`), then `f'(y) > 0` and there exists an interior repellor near rest enabling integration to threshold (`y \in (0, 1]`).
   - *Note*: The sign `\beta_m > 0` alone does not guarantee that `R(y)` crosses zero or reaches positive slope `R'(y) > 0` on `(0, 1]`. Specifically, in `Perturbation.lean`, `errata_counterexample_small_positive_beta2` proves that for the genuine polynomial `R(y) = \frac{1}{4} y^2 - y` (satisfying `R(0) = 0`, `\beta_1 = -1`, `m = 2`, `\beta_2 = \frac{1}{4} > 0`), both `R(y) < 0` and `R'(y) < 0` hold everywhere on `(0, 1]`, so no interior equilibrium or positive-slope point lies in `(0, 1]`.
   - *Formalized repair*: `integrator_interior_equilibrium_and_pos_slope` and `integrator_repelling_equilibrium_of_nonneg_tail` add the super-threshold crossing hypothesis `R(1) > 0` (which holds whenever `\beta_2` is sufficiently large relative to `|\beta_1| = 1`, e.g., `\beta_2 > 1` for `R(y) = -y + \beta_2 y^2`), under which an interior subthreshold equilibrium `y_* \in (0, 1)` and positive-derivative region rigorously exist.

2. **Display-equation index and typographic conventions (Appendix A.1 & A.3, `knowles_etal.tex`, lines 359, 365, 424)**:
   - In Appendix A.1, the display formula for `c_2` writes `\sum_{k=1}^n \frac{k(k-1)}{2} a_k E_{\mathrm{rest}}^{k-2}`; since the `k = 1` summand vanishes identically (`1 \cdot 0 / 2 = 0`), `restCenterPoly_coeff_two_eq_sum` indexes over `k \in [2, n]` cleanly avoiding negative exponents when `k = 1`. Similarly, `Q(X) = c_i X^i` denotes `\sum_{i=1}^n c_i X^i` (`restCenterPoly_eval_eq_sum_from_one`).
   - In Appendix A.3, `n_\infty(V) \_\infty(V)` stands for the steady-state gating product `n_\infty(V) l_\infty(V)` (`polyIonicCurrent`).

## Source & Attribution

- **Title**: *A Single-Equation Approach to Classifying Neuronal Operational Modes*
- **Author(s)**: Lindsey Knowles, Cesar Ceballos, Rodrigo Pena
- **Copyright**: Copyright © 2025 Lindsey Knowles, Cesar Ceballos, Rodrigo Pena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01386 (`arXiv:2510.01386v1`); arXiv q-bio.NC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, reductions, and dynamical-systems claims in the compiled preprint `knowles_etal.tex` (`arXiv:2510.01386v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical Mathlib and TauCeti polynomial and differential-calculus carriers.

Empirical MATLAB simulation sweeps and numerical trajectory plots comparing fitted seventh-order polynomials to Hodgkin–Huxley conductance traces (`§3.1`, Figures 1, 3, and 4) are outside the scope of deductive proof; the underlying mathematical model equations, degree bounds, coordinate shifts, nondimensionalization, and phase-line stability theorems are fully formalized.

## Module Map

- [`Papers/arxiv_2510_01386/Defs.lean`](Papers/arxiv_2510_01386/Defs.lean): Sigmoidal gating curve `hhSteadyState`, polynomial ionic current `polyIonicCurrent`, rest-centered Taylor polynomial `restCenterPoly`, nondimensionalized coefficients `nondimCoeff`, drift polynomial `nondimPoly`, rescaled input `nondimInput`, and lowest nonlinear order `lowestNonlinearIndex` / `lowestNonlinearCoeff`.
- [`Papers/arxiv_2510_01386/Nondimensionalization.lean`](Papers/arxiv_2510_01386/Nondimensionalization.lean): Hodgkin–Huxley resting equilibrium, fast-gating polynomial reduction and `2n + 3` degree bounds (`§3.1`), binomial Taylor formulas, and forward/reverse chain-rule ODE nondimensionalization equivalence.
- [`Papers/arxiv_2510_01386/OperationalModes.lean`](Papers/arxiv_2510_01386/OperationalModes.lean): Linear stability definitions and phase-line attraction/repulsion, coincidence detector mode (`Figure 2(a)`), and integrator interior-equilibrium and repelling-threshold theorems (`Figure 2(b)`).
- [`Papers/arxiv_2510_01386/Perturbation.lean`](Papers/arxiv_2510_01386/Perturbation.lean): `|\beta_m|` curvature monotonicity, lowest nonlinear deviation sign near rest, hyperbolic equilibrium persistence under linear-leak perturbations, positive-leak calcium/potassium dichotomy (`\label{system}`, `Figure 5`), and the counterexample documented in `## Formalization Notes`.
- [`Papers/arxiv_2510_01386.lean`](Papers/arxiv_2510_01386/): Public umbrella import exporting all modules in `Papers.arxiv_2510_01386`.
