# Fractional Brownian Motion with Negative Hurst Exponent

Lean 4 formalization of Baruch Meerson and Pavel V. Sasorov, *"Fractional Brownian Motion with Negative Hurst Exponent"* (`arXiv:2507.05977v1`).

## Scope

All definitions, equations, asymptotic regimes, variational optimality theorems, and multi-regime classifications in `arXiv:2507.05977v1` are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Illustrative numerical plots in Figures 1–6 visualize these analytical formulas, with all analytical limiting properties shown in those plots (such as convergence at $H \to 0$) formalized directly.

## Module Structure

| Module | Paper Section / Equations | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_05977.lean` | Umbrella | Public root export of all formalized modules for `arXiv:2507.05977v1` (`MS_JSTAT_revision2.tex`). |
| `Papers/arxiv_2507_05977/Basic.lean` | Eqs. (1)–(47) | Autocorrelation functions, spectral densities, Gaussian filter normalization and Fourier transform, OFM and fOU definitions, and Gamma reflection/duplication identities. |
| `Papers/arxiv_2507_05977/BareFbm.lean` | Section 2.1, Eqs. (7)–(9) | Ultraviolet divergence at $\tau = 0$, mixed double integration of extended fGn with vanishing boundary terms at $-\infty$, and Riemann–Liouville white-noise overlap integral. |
| `Papers/arxiv_2507_05977/SmoothedFbm.lean` | Section 2.2, Eqs. (11)–(15) | Double Gaussian-filter Fourier identity (plus counterexamples to the typographical slip on line 196), Kummer ${}_1F_1$ inverse Fourier transform, covariance-kernel positive semidefiniteness, and double filter convolution equivalence. |
| `Papers/arxiv_2507_05977/SmoothedLimitsAndFgn.lean` | Sections 2.2–2.3, Eqs. (16)–(25) | Filter-scale universality $D\Delta^{2H}$, ultraviolet ($\Delta \to 0^+$) and white-noise ($H \to (-1/2)^+$) limits, large-lag equivalence to bare fBm, continuous matching at $H = 0$ with standard fBm and fOU, and smoothed fGn second-derivative relation $c_\Delta = -\kappa_\Delta''$. |
| `Papers/arxiv_2507_05977/OptimalFluctuations.lean` | Section 3, Eqs. (26)–(42) | Optimal fluctuation paths $x_\lambda(t)$, $x(t)$, and $x_\Delta(t)$, Lagrange multiplier $\lambda(X)$, RKHS variational action minimization, short- and long-time asymptotics, conjugate derivative relation $dS/dX = \lambda(X)$, and normalized trajectory identity $x_\Delta(t)/x_\Delta(0) = \kappa_\Delta(t)/\kappa_\Delta(0)$. |
| `Papers/arxiv_2507_05977/FractionalOrnsteinUhlenbeck.lean` | Sections 4–5, Eqs. (43)–(47) | Fourier double exponential integral, bare extended fOU ${}_1F_2$ autocorrelation and second-order ODE, smoothed fOU spectral density and upper incomplete Gamma variance, asymptotic insensitivity as $k\Delta \to 0^+$, limiting regimes ($H \to 0^-$ and $H \to (-1/2)^+$), and the four-regime variance classification. |

Reusable special-function infrastructure for complex/real ${}_1F_2$ and the second-order Volterra ODE of $x^\beta({}_1F_2(1; (\beta+1)/2, (\beta+2)/2; k^2 x^2 / 4) - 1)$ is provided in `PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo`.

## Formalization Notes

1. **Typographical slip in the double Gaussian-filter Fourier integrand (`MS_JSTAT_revision2.tex`, Section 2.2, line 196)**:
   In the unnumbered display equation on line 196 of `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`), the exponential factor inside the double integral over $\tau_1, \tau_2$ is printed with the external time difference $t_1 - t_2$ rather than the integration variables $\tau_1 - \tau_2$:
   $$\int_{-\infty}^{\infty} d\tau_1 \int_{-\infty}^{\infty} d\tau_2 \, g(t_1 - \tau_1)\, g(t_2 - \tau_2)\, e^{-i\omega (t_1 - t_2)} = e^{-\Delta^2 \omega^2 - i\omega(t_1 - t_2)}.$$
   Because $e^{-i\omega(t_1 - t_2)}$ is independent of $\tau_1, \tau_2$ and $\int_{-\infty}^{\infty} g(u)\,du = 1$ for every $\Delta > 0$, the literal left-hand side evaluates to $e^{-i\omega(t_1 - t_2)}$, which differs in modulus from $e^{-\Delta^2 \omega^2 - i\omega(t_1 - t_2)}$ whenever $\Delta > 0$ and $\omega \neq 0$ (for example at $\Delta = 1$, $t_1 = t_2 = 0$, $\omega = 1$, where the literal integral equals $1$ while the right-hand side equals $e^{-1}$).
   - **Formalized counterexamples**: `Papers.arxiv_2507_05977.gaussianFilter_double_fourier_literal_lhs_ne_rhs` and `Papers.arxiv_2507_05977.gaussianFilter_double_fourier_literal_counterexample` in `Papers/arxiv_2507_05977/SmoothedFbm.lean`.
   - **Formalization**: Replacing $e^{-i\omega(t_1 - t_2)}$ by $e^{-i\omega(\tau_1 - \tau_2)}$ (matching the Fourier expansion of $\kappa(\tau_1 - \tau_2)$ on line 194) yields the intended identity, proved in `Papers.arxiv_2507_05977.integral_gaussianFilter_double_fourier` in `Papers/arxiv_2507_05977/SmoothedFbm.lean`.

## Source & Attribution

- **Title**: *Fractional Brownian Motion with Negative Hurst Exponent*
- **Author(s)**: Baruch Meerson, Pavel V. Sasorov
- **Copyright**: Copyright © 2025–2026 Baruch Meerson, Pavel V. Sasorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05977 (`arXiv:2507.05977v1`, 2025; revised manuscript `MS_JSTAT_revision2.tex`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
