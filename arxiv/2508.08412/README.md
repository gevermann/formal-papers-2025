# Multiple Regression Analysis of Unmeasured Confounding (`arXiv:2508.08412v1`)

Lean 4 formalization of Brian Knaeble and R. Mitchell Hughes,
*Multiple Regression Analysis of Unmeasured Confounding*, `arXiv:2508.08412v1` (2025).

All declarations live in `namespace Papers.arxiv_2508_08412` and verify unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Module Overview

- [`Papers/arxiv_2508_08412/Projections.lean`](Papers/arxiv_2508_08412/Projections.lean) — Hilbert-space orthogonal
  least-squares geometry in finite-dimensional real inner product spaces: projections (`lsProj`),
  residuals (`lsResid`), partialled-out confounder subspaces (`residSubspace`), coefficients of
  determination (`rSquared`), multiple correlations (`rCoeff`), inner-product correlations
  (`vecCorr`), partial regression slopes (`olsPartialSlope`), Pythagorean and double-residual
  identities, and exact bridges to `ProbabilityTheory.multipleOlsEstimate`,
  `ProbabilityTheory.empiricalCorrelation`, and `ProbabilityTheory.sampleStdDev` (Section 2.1).
- [`Papers/arxiv_2508_08412/PartialDetermination.lean`](Papers/arxiv_2508_08412/PartialDetermination.lean) — Standing
  $R^2$ monotonicity bounds, the Frisch–Waugh–Lovell partialling-out slope
  equivalence (`\label{Danny}`, Eq. `(\ref{slopeidentify})`) in both Hilbert-space and
  full-column-rank matrix OLS forms, the exact coefficient of partial determination decomposition
  (`\label{mainprop}`, Eq. `(\ref{mainpropeq})`, Remark `\label{partialR2}`), induced upper bounds
  (`\label{cor}`, Eq. `(\ref{algobounds})`), and Euclidean counterexamples for two typographical
  notation discrepancies in Sections 2.1 and 2.2.
- [`Papers/arxiv_2508_08412/ConfoundingIntervals.lean`](Papers/arxiv_2508_08412/ConfoundingIntervals.lean) — The
  Knaeble–Osting–Abramson confounding interval (CI) algorithm (`ciUpperCore`, `ciLowerCore`,
  `ciUpperBound`, `ciLowerBound`, `confoundingInterval`, `practicalSignificanceRegion`), partial
  identification soundness, and exact omitted-variable
  bias decompositions
  (Sections 2.4, 2.6, 3, and 4).
- [`Papers/arxiv_2508_08412/Sharpness.lean`](Papers/arxiv_2508_08412/Sharpness.lean) — Section 4 point-identification
  collapse when $B_x = R^2_{W; x}$ and $B_y = R^2_{W; y}$, monotonicity in $(B_x, B_y)$, sharp
  confounder attainability in $E$, and a concrete non-degenerate witness on
  `EuclideanSpace ℝ (Fin 5)`.
- [`Papers/arxiv_2508_08412/Applications.lean`](Papers/arxiv_2508_08412/Applications.lean) — Exact rational and
  square-root bracketing verification of the Section 3 numerical partial determination bounds,
  confounding intervals, and practical-significance contour classifications for the smoking and
  birth-weight example
  and the Salt Lake City wind and $\ln(\mathrm{PM2.5})$ air-quality example. Raw observational datasets from the NCHS and EPA AQS
  are external empirical data; Section 3 verification operates on the sufficient summary statistics
  reported in the text.

## Formalization Notes

1. **Coefficients of determination in Section 2.1 (`main.tex`, line 125, p. 3).**
   The prose at the end of Section 2.1 writes
   $R^2_{w,u;y} = |\hat{y}_{w,u}| / |y|$ and $R^2_{w,u;x} = |\hat{y}_{w,u}| / |x|$,
   omitting squares on the $L^2$ norms and repeating $\hat{y}_{w,u}$ in the numerator of
   $R^2_{w,u;x}$ in place of $\hat{x}_{w,u}$. In the proof of Proposition 2.2 (`\label{mainprop}`,
   Eqs. `(\ref{rephrased})`–`(\ref{conclusion})`, lines 176–184), the paper uses the standard
   squared-norm definition $R^2_{V; z} = \|\hat{z}_V\|^2 / \|z\|^2$. Accordingly,
   `Papers.arxiv_2508_08412.rSquared` is defined as `‖lsProj V v‖ ^ 2 / ‖v‖ ^ 2` (with unsquared
   multiple correlation `rCoeff V v = √(rSquared V v) = ‖lsProj V v‖ / ‖v‖`), and
   `counterexample_unsquared_norm_ratio_ne_rSquared` and
   `counterexample_cross_numerator_norm_ratio_ne_rSquared` in `PartialDetermination.lean` exhibit
   concrete vectors in `EuclideanSpace ℝ (Fin 2)` separating the inline Section 2.1 expressions from
   the squared-norm definition required by Proposition 2.2.

2. **Second conjunct of Equation `(\ref{upperbounds})` in Section 2.2 (`main.tex`, line 131, p. 3).**
   Equation `(\ref{upperbounds})` writes
   $0 \le R^2_{w;y} \le R^2_{w,u;y} \le B_y < 1$ and
   $0 \le R^2_{w;y} \le R^2_{w,u;y} \le B_x < 1$,
   repeating the response subscripts $y$ in the second conjunct instead of the treatment subscripts
   $0 \le R^2_{w;x} \le R^2_{w,u;x} \le B_x < 1$ cited in Section 2.5 (line 191), Corollary 2.4
   (`\label{cor}`, Eq. `(\ref{algobounds})`), and Section 2.6 (`\label{summary}`, line 205).
   In `PartialDetermination.lean` and `ConfoundingIntervals.lean`, the upper bound $B_x$ constrains
   `rSquared (W ⊔ U) x ≤ Bx < 1`, and `counterexample_upperbounds_repeated_response` in
   `PartialDetermination.lean` gives a concrete `EuclideanSpace ℝ (Fin 2)` example where
   $0 \le R^2_{W; x} \le R^2_{W \sqcup U; x} \le B_x < 1$ holds while $R^2_{W \sqcup U; y} \le B_x$
   fails.

## Source & Attribution

- **Title**: *Multiple Regression Analysis of Unmeasured Confounding*
- **Author(s)**: Brian Knaeble, R Mitchell Hughes
- **Copyright**: Copyright © 2025 Brian Knaeble, R Mitchell Hughes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08412 (`arXiv:2508.08412v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
