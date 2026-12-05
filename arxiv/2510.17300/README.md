# Counterexamples to a Conjecture on First Derivative Bounds of Rational Bézier Curves

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Mao Shi, *"Counterexamples to a Conjecture on First Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`, `Zhengshigao.tex`).

## Formalization Notes

The notes below record minor statement discrepancies and formalization conventions identified while formalizing Mao Shi, *"Counterexamples to a Conjecture on First Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`, `Zhengshigao.tex`).

### 1. Denominator Exponent in Section 2, Example 1 (`Zhengshigao.tex`, lines 125–130)

- **Location**: Section 2 ("Counterexample"), Example 1 (`Zhengshigao.tex`, lines 125–130).
- **Note**: Line 125 writes
  $$\| \mathbf{r}'(t) \| = \frac{\|\mathbf{p}'(t)\omega(t) - \mathbf{p}(t)\omega'(t)\|}{\omega(t)^2} = \frac{\sqrt{Q(t)}}{P(t)^4},$$
  where $P(t)$ on line 129 is the degree-$7$ polynomial
  $$P(t) = -13.31 + 8.47 t - 2.31 t^2 + 0.35 t^3 - 66.85 t^4 + 119.91 t^5 - 79.94 t^6 + 19.039 t^7 = -10\,\omega(t).$$
  Because $\omega(t)^2 = P(t)^2 / 100$ and $Q(t) = 10000\,\|\mathbf{p}'(t)\omega(t) - \mathbf{p}(t)\omega'(t)\|^2$, the true denominator in the rightmost expression is $P(t)^2$ (equivalently $\omega(t)^2 = P(t)^2/100$), whereas $P(t)^4 = 10000\,\omega(t)^4$ carries an extra factor of $P(t)^2$.
- **Formalization & witness**:
  - `Papers.arxiv_2510_17300.example1DenomPoly_eq` proves $P(t) = -10\,\omega(t)$ identically for all $t \in \mathbb{R}$, and `example1Denom_sq_eq` proves $\omega(t)^2 = P(t)^2 / 100$.
  - `Papers.arxiv_2510_17300.example1_denom_exponent_discrepancy_at_zero` provides a concrete witness at $t = 0$, proving that $\|\mathbf{r}'(0)\| = \sqrt{q_0} / P(0)^2$ while $\|\mathbf{r}'(0)\| \ne \sqrt{q_0} / P(0)^4$ (since $q_0 > 0$ and $P(0) = -13.31$).

### 2. Automatic Strict Inequality $m > n$ in Section 3.3, Theorem 7 (`Zhengshigao.tex`, lines 450, 454, 509)

- **Location**: Section 3.3 ("Determining the Minimal Elevation Degree for a Given Tolerance"), Theorem 7 (`Zhengshigao.tex`, lines 450, 454, and 509).
- **Note**: Theorem 7 defines
  $$m = \min\{m_{\text{even}},\, m_{\text{odd}}\}, \qquad m_{\text{even}} = 2\left\lceil \frac{A + 1}{2} \right\rceil, \qquad m_{\text{odd}} = 2\left\lceil \frac{\max\{n + 1,\, m^*\} - 1}{2} \right\rceil + 1,$$
  where $A = n(n - 1)/(8T)$ and $T = \varepsilon / C$, and concludes on line 509 that *"This $m$ is guaranteed to be larger than $n$ by construction."* While $m_{\text{odd}}$ explicitly clamps against $n + 1$ and therefore always satisfies $m_{\text{odd}} > n$, the even candidate $m_{\text{even}}$ omits the $\max\{n + 1, \cdot\}$ guard; whenever $A + 1 \le n$, one can have $m_{\text{even}} \le n$ and consequently $m = \min\{m_{\text{even}}, m_{\text{odd}}\} \le n$. (The Remark on line 513 notes the fallback $m = n + 1$ in the event that candidates are $\le n$.)
- **Formalization, counterexample, and repair**:
  - `Papers.arxiv_2510_17300.minElevationDegree_le_self_counterexample` constructs an explicit degree-$4$ rational Bézier curve in $\mathbb{R}^1$ with unit weights $\omega = (1, 1, 1, 1, 1)$, control points $\mathbf{r} = (0, 1, 0, 1, 0)$, and tolerance $\varepsilon = 10$, proving $C = 2 > 0$, $T = 5$, $A = 3/10$, and $m = \min\{2, 5\} = 2 \le 4$.
  - `Papers.arxiv_2510_17300.minElevationDegree_tolerance_bound` formalizes Theorem 7 as stated under the exact condition $n < m_{\text{even}}$.
  - `Papers.arxiv_2510_17300.minElevationDegreeRepaired_tolerance_bound` establishes the adjusted formulation replacing $m_{\text{even}}$ with $m_{\text{even}}^{\text{rep}} = 2\lceil \max\{n + 1, A + 1\} / 2 \rceil$, which unconditionally satisfies $m^{\text{rep}} > n$ and achieves uniform tolerance $\varepsilon$ on $[0, 1]$ for every degree $n \in \mathbb{N}$ and $\varepsilon > 0$.

### 3. Constant $C$ and Positivity Hypothesis in Section 3.3, Theorem 7 (`Zhengshigao.tex`, lines 446–450)

- **Location**: Section 3.3 ("Determining the Minimal Elevation Degree for a Given Tolerance"), Theorem 7 (`Zhengshigao.tex`, lines 446–450).
- **Note**: Theorem 7's statement writes
  $$C = \max_{0 < i < n} \left( \frac{\|\Delta_2(\omega\mathbf{r})_i\|}{\min_{0\le k\le n} \omega_k} + \frac{|\Delta_2 \omega_i| \max_{0\le j\le n} \|\mathbf{r}_j\|}{\min_{0\le k\le n} \omega_k} \right),$$
  whereas Theorem 7's proof invokes Theorem 6's bound with
  $$C_{\text{Thm6}} = \frac{\max_{0<i<n}\|\Delta_2(\omega\mathbf{r})_i\| + \|\Delta_2\omega\|_\infty \max_{0\le j\le n}\|\mathbf{r}_j\|}{\min_{0\le k\le n} \omega_k}$$
  (where $\|\Delta_2\omega\|_\infty = \max_{0<i<n} |\Delta_2\omega_i|$). Moreover, $T = \varepsilon / C$ requires $C > 0$.
- **Formalization**:
  - `Papers.arxiv_2510_17300.minElevationDegree_tolerance_bound` and `Papers.arxiv_2510_17300.minElevationDegreeRepaired_tolerance_bound` use Theorem 6's `rationalPolygonConst w r` ($C_{\text{Thm6}}$, matching Theorem 6 and Theorem 7's proof) and assume `0 < rationalPolygonConst w r`.

## Source & Attribution

- **Title**: *Counterexamples to a Conjecture on First Derivative Bounds of Rational Bézier Curves*
- **Author(s)**: Mao Shi
- **Copyright**: Copyright © 2025 Mao Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17300 (`arXiv:2510.17300v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, conjectures, lemmas, theorems, remarks, and mathematical example families in `Zhengshigao.tex` (`arXiv:2510.17300v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Counterexamples to the Li et al. conjecture (Section 2, Example 1 & Section 4, Example 3)**:
  - Defines the adjacent weight-ratio variation $M$ (`weightVariation`), maximum control-polygon edge length (`maxControlEdge`), Zhang–Ma derivative bound expression (`zhangMaBound`), and the general-degree conjecture of Li et al. (2013) (`LiConjectureAt`, `LiConjecture`).
  - Constructs the degree-$7$ planar rational Bézier curve of Example 1 with weights $\omega_i = (11/10)^{|i-3|}$, proves $M = 11/10$ and $7.7018 < \text{zhangMaBound} < 7.7019$, proves $\|r'(11/25)\| > 7.7064$ at $t = 11/25 = 0.44 \in [0, 1]$, and refutes both `LiConjectureAt 7 2` and `LiConjecture` (`not_liConjecture`).
  - Analyzes the degree-$n$ collinear family of Example 3 ($n \ge 2$), proves $\text{zhangMaBound} = 2n$, and proves $\|r'(8/9)\| > 22$ at $n = 11, t = 8/9 \in [0, 1]$, refuting `LiConjectureAt 11 2` (`not_liConjectureAt_eleven`).
- **Explicit first-derivative representation and convergence rate (Section 3.1 & Section 3.2, Theorems 1–3, Lemmas 1–2)**:
  - Expresses $r'(t)$ for any positive-weight degree-$n$ rational Bézier curve in $\mathbb{R}^d$ ($n > 0$) as a degree-$2n$ rational Bézier curve with quadratic weight coefficients $\omega^{[1]}_{i,2n}$ and tangent control points $Q^{[1]}_{i,2n} = (n / \omega^{[1]}_{i,2n}) \widehat{R}^{[1]}_{i,2n}$ (`deriv_rationalBezierEval_eq_final_ratio`), and under arbitrary degree elevation $e \ge 0$ to degree $2n + e$ (`deriv_rationalBezierEval_eq_elevated_final`).
  - Proves the weighted vector ratio norm bound (`norm_weighted_sum_div_le_max`), the computable degree-elevation upper bound $\|r'(t)\| \le \text{degreeElevationUpperBound}\ e\ w\ r$ (`norm_deriv_le_degreeElevationUpperBound`, `sSup_norm_deriv_le_degreeElevationUpperBound`), convergence to $\sup_{t \in [0, 1]} \|r'(t)\|$ as $e \to \infty$ (`tendsto_degreeElevationUpperBound`), and the quantitative $O(1 / (2n + e))$ convergence rate (`exists_degreeElevationUpperBound_sub_sSup_le`, `degreeElevationUpperBound_rate_isBigO`).
- **Control-polygon bounds, minimal elevation degree, and numerical validation families (Section 3.3, Theorems 4–7 & Section 4, Examples 2–3)**:
  - Establishes the Nairn–Peters–Lutterkort polynomial control-polygon bound (`bezier_controlPolygon_distance_bound`), its degree-elevated contraction (`bezier_elevated_controlPolygon_distance_bound`), and the rational control-polygon approximation bound (`rational_elevated_controlPolygon_distance_bound`).
  - Formalizes the even and odd target-degree formulas $m_{\text{even}}, m_{\text{odd}}$ of Theorem 7, proves their respective tolerance bounds (`even_candidate_tolerance_bound`, `odd_candidate_tolerance_bound`), proves Theorem 7 under $n < m_{\text{even}}$ (`minElevationDegree_tolerance_bound`), provides the sharp amended formula `minElevationDegreeRepaired` valid unconditionally for all $n$ (`minElevationDegreeRepaired_tolerance_bound`), and formalizes the threshold-clamped elevation order $e = \min(E, m - n)$ (`clampedElevationOrder`) together with the curve families of Examples 2 and 3.
- **Boundary of formalization**: Empirical MATLAB execution timings and figure plots (Tables 1–2 and Figures 1–3) are non-theorem experimental benchmarks; all mathematical formulas, parameter definitions, and counterexample inequalities in Examples 1–3 are formalized.

## Module Map

- **`PaperLib` prerequisites**:
  - `PaperLib/NumericalAnalysis/Approximation/BezierCurve.lean`: Bernstein basis identities, polynomial and rational Bézier evaluation, quotient-rule derivatives, Farouki–Rajan product and degree-elevation identities, and the weighted vector ratio inequality.
  - `PaperLib/NumericalAnalysis/Approximation/ControlPolygon.lean`: Piecewise-linear control polygons, discrete second differences, the Nairn–Peters–Lutterkort constant $N_\infty(n)$, discrete Green-kernel distance bounds, second-difference contraction under degree elevation, and rational control-polygon bounds.
- **`Papers/arxiv-2510.17300/` modules** (all declarations in `namespace Papers.arxiv_2510_17300`):
  - `Papers/arxiv-2510.17300.lean`: Root export module re-exporting all formalization leaves.
  - `Papers/arxiv-2510.17300/Defs.lean`: Weight variation $M$, maximum edge length, Zhang–Ma bound, `LiConjectureAt`, `LiConjecture`, explicit derivative parameters, and `degreeElevationUpperBound`.
  - `Papers/arxiv-2510.17300/Counterexample.lean`: Section 2 Example 1 ($n = 7$) and Section 4 Example 3 ($n = 11$) counterexamples refuting `LiConjecture`, plus denominator polynomial verification.
  - `Papers/arxiv-2510.17300/DerivativeBounds.lean`: Theorem 1, Lemma 1, Lemma 2, Theorem 2 (pointwise, supremum, and limit bounds), and Theorem 3 ($O(1/(2n + e))$ rate).
  - `Papers/arxiv-2510.17300/ToleranceDegree.lean`: Theorems 4, 5, 6, Theorem 7 (conditional and repaired), threshold clamping, formalization note counterexample, and Examples 2–3.
  - `## Formalization Notes`: Formalization notes documenting minor statement discrepancies and conventions in `arXiv:2510.17300v1`.
