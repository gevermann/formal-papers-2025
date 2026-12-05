# Asymptotic Approximations for Convection Onset with Ekman Pumping at Low Wavenumbers

Lean 4 formalization of the analytical mathematical results in Sara Tro, Ian Grooms, and Keith Julien, *"Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers"* (`arXiv:2501.01543v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Intermediate Maclaurin series for $(1 + e^x)^{-1}$ in Section 3.3 (`main1223.tex`, line 429)**:
   - **Preprint statement**: In the prose following Eq. (3.15), when taking the small-wavenumber overlap limit $k_\perp \ll \varepsilon$ ($x = k_\perp/\varepsilon \to 0^+$) of
     $$\widetilde{Ra}_0 = \sqrt{\frac{2}{\varepsilon}}\left(\frac{1}{2} + \frac{1}{x}\frac{1}{1+e^x} - \frac{1}{x}\frac{1}{1+e^{-x}}\right)^{-1},$$
     the preprint writes $\frac{1}{1+e^x} \approx \frac{1}{2} + \frac{x}{2} - \frac{x^3}{48}$ and concludes $\widetilde{Ra}_0 \sim 24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}$.
   - **Discrepancy & formalization**: The Maclaurin expansion of $(1 + e^x)^{-1}$ around $x = 0$ is
     $$\frac{1}{1+e^x} = \frac{1}{2} - \frac{x}{4} + \frac{x^3}{48} + \mathcal{O}(x^5),$$
     with linear coefficient $-1/4$ (rather than $+1/2$) and cubic coefficient $+1/48$ (rather than $-1/48$). Substituting the misprinted expansion $\frac{1}{2} + \frac{x}{2} - \frac{x^3}{48}$ into the denominator bracket produces $\frac{3}{2} - \frac{x^2}{24}$ instead of $\frac{x^2}{24} + \mathcal{O}(x^4)$, whereas the true series yields $\frac{x^2}{24} + \mathcal{O}(x^4)$ and therefore confirms the preprint's stated asymptotic limit $\widetilde{Ra}_0 \sim 24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}$.
   - **Formalized theorems**: In `Papers/arxiv_2501_01543/Case3And4.lean`, `logistic_taylor_remainder_bound` establishes the fifth-order remainder bound around $\frac{1}{2} - \frac{x}{4} + \frac{x^3}{48}$, `tendsto_case3Ra₀_div_case4Ra₀_zero` proves the asymptotic matching ratio $\widetilde{Ra}_0 / (24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}) \to 1$ as $k_\perp \to 0^+$, and `errata_misprinted_logistic_series_ne` records the counterexample comparing the misprinted polynomial with $(1 + e^x)^{-1}$.

## Source & Attribution

- **Title**: *Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers*
- **Author(s)**: Sara Tro, Ian Grooms, Keith Julien
- **Copyright**: Copyright © 2025 Sara Tro, Ian Grooms, Keith Julien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01543 (`arXiv:2501.01543v1`); DOI: https://doi.org/10.1017/jfm.2024.1207; J. Fluid Mech. 1003 (2025) A3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside in `namespace Papers.arxiv_2501_01543` and are proved under standard Lean axioms:

- **Problem Formulation & Stress-Free Baseline (`Papers/arxiv_2501_01543/Formulation.lean`)**:
  - Dimensionless parameter relations $E = \varepsilon^3$ and $\widetilde{Ra} = Ra\,E^{4/3} = Ra\,\varepsilon^4$ (Section 2, Eq. (2.1)).
  - Marginal-stability ($s = 0$) normal-mode linear system for the Composite Quasi-Geostrophic (CQG) model with Ekman pumping boundary conditions (Eqs. (2.5)–(2.6)) and exact equivalence with the rescaled system under $\psi = k_\perp^{-2}\varepsilon^{-1/2}\check{\psi}$ (Section 3, Eqs. (3.1)–(3.2)).
  - Stress-free / unpumped leading-order eigenfunctions and marginal Rayleigh number $\widetilde{Ra} = (k_\perp^6 + n^2\pi^2)/k_\perp^2$ (Eqs. (2.7)–(2.8)), including both forward verification and uniqueness/completeness on $[0, 1]$.
- **Asymptotic Regimes (i) and (ii) (`Papers/arxiv_2501_01543/Case1And2.lean`)**:
  - Case (i) ($k_\perp^2 \sim \varepsilon^{1/2}$, Section 3.1, Eqs. (3.5)–(3.8)): leading-order ODE boundary-value problem, trigonometric eigenfunctions, transcendental eigenvalue dispersion relation, uniqueness on $[0, 1]$, and the small-$k_\perp$ asymptotic limit $\widetilde{Ra}_0 \to 2\sqrt{2}/\varepsilon^{1/2}$ matching Case (ii).
  - Case (ii) ($\varepsilon^{1/2} \gtrsim k_\perp^2 \gtrsim \varepsilon^2$, Section 3.2, Eqs. (3.9)–(3.11)): leading-order ODE boundary-value problem, affine streamfunction profile, critical Rayleigh number $\widetilde{Ra}_0 = 2\sqrt{2}/\varepsilon^{1/2}$, and full uniqueness characterization on $[0, 1]$.
- **Asymptotic Regimes (iii) and (iv) (`Papers/arxiv_2501_01543/Case3And4.lean`)**:
  - Case (iii) ($k_\perp^2 \sim \varepsilon^2$, Section 3.3, Eqs. (3.12)–(3.15)): leading-order ODE boundary-value problem, positivity of the dispersion denominator, exponential boundary-layer eigenfunctions, critical Rayleigh number, uniqueness on $[0, 1]$, and both high-$k_\perp/\varepsilon$ and low-$k_\perp/\varepsilon$ asymptotic matching limits to Cases (ii) and (iv) (see also `## Formalization Notes` regarding the intermediate Taylor series printed on line 429).
  - Case (iv) ($k_\perp^2 \lesssim \varepsilon^2$, Section 3.4, Eqs. (3.16)–(3.18)): leading-order ODE boundary-value problem, polynomial eigenfunctions, critical Rayleigh number $\widetilde{Ra}_0 = 24\sqrt{2}\varepsilon^{3/2}/k_\perp^2$, and full uniqueness characterization on $[0, 1]$.
- **Unstable Wavenumber Range & iNSE Asymptotic Justification (`Papers/arxiv_2501_01543/AsymptoticJustification.lean`)**:
  - Comparison of unstable wavenumber intervals $24\sqrt{2}\varepsilon^{3/2}/\widetilde{Ra} \le k_\perp^2 \le \widetilde{Ra}^{1/2}$ (for $\widetilde{Ra} > 2\sqrt{2}/\varepsilon^{1/2}$) and $\pi^2/\widetilde{Ra} \le k_\perp^2 \le \widetilde{Ra}^{1/2}$ (Section 4, Eqs. (4.1)–(4.2)).
  - Equivalence between the linearized $s = 0$ incompressible Navier–Stokes normal-mode system (Eq. (2.2)) and its rescaled form (Appendix, Eqs. (A1)–(A4)), and derivation of the Case (iii) and Case (iv) leading-order ODE systems from the two-scale expansion in $k_\perp\varepsilon^{3/2}$ (Appendix, Eqs. (A6)–(A10)).

Numerical figures comparing the analytical asymptotic formulas against discretized incompressible Navier–Stokes eigenvalue computations (Figures 1–5) are empirical/numerical visualizations and are outside the scope of the analytical formalization.
