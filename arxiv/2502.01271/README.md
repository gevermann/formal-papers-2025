# Formalization of *On tail dependence parameters for non-continuous and autocorrelated margins* (`arXiv:2502.01271v1`)

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Victory Idowu, *On tail dependence parameters for non-continuous and autocorrelated margins* (`arXiv:2502.01271v1`, `main.tex`). All counterexamples referenced below are formalized on canonical copula and probability-measure carriers in [`Papers/arxiv-2502.01271/Errata.lean`](Papers/arxiv_2502_01271/Errata.lean).

### 1. Endpoint Order Condition in Bivariate Copula Two-Increasingness and `C`-Volume (`main.tex:77-80, 85-88`)

- **Source statement (`arXiv:2502.01271v1`, Section 2, Definitions 1 and 2)**:
  For a bivariate copula $C \colon [0, 1]^2 \to [0, 1]$ and rectangle $[u_1, u_2] \times [v_1, v_2]$, Definitions 1 and 2 write the endpoint inequalities as $u_1 \le v_1,\; u_2 \le v_2$ before requiring
  $$V_C([u_1, u_2] \times [v_1, v_2]) = C(u_2, v_2) - C(u_2, v_1) - C(u_1, v_2) + C(u_1, v_1) \ge 0.$$
  (Definition 1 also includes symmetry $C(u, v) = C(v, u)$ among the defining properties of a bivariate copula.)
- **Note**: The standard two-increasingness and planar volume inequalities require axis-aligned endpoint ordering $u_1 \le u_2$ and $v_1 \le v_2$. Under the cross-coordinate inequalities $u_1 \le v_1$ and $u_2 \le v_2$, taking $u_1 = w$, $u_2 = 0$, $v_1 = w$, and $v_2 = 1$ yields
  $$C(0, 1) - C(0, w) - C(w, 1) + C(w, w) = C(w, w) - w < 0$$
  whenever $C(w, w) < w$, which occurs for every bivariate copula distinct from the Fréchet–Hoeffding upper bound $M(u, v) = \min(u, v)$ (for example, the symmetric independence copula $\Pi(u, v) = u v$ at $w = 1/2$ gives $-1/4 < 0$).
- **Formalization resolution**: Bivariate copulas and rectangular volumes are modeled via `ProbabilityTheory.Copula` and `ProbabilityTheory.Copula.rectVol` using the standard inequalities $u_1 \le u_2$ and $v_1 \le v_2$. The counterexamples to the cross-coordinate inequalities are proved in `Papers.arxiv_2502_01271.indep_literal_two_increasing_neg`, `exists_literal_two_increasing_neg_of_diag_lt`, and `exists_literal_two_increasing_neg_of_ne_frechetUpper`.

### 2. Omitted Limit-Existence and Sklar-Uniqueness Hypotheses in Generalized Autocorrelation Tail Dependence (`main.tex:208-213`)

- **Source statement (`arXiv:2502.01271v1`, Section 3, Lemma 3.2)**:
  For identically distributed random variables $X_1, \dots, X_n$ with continuous or non-continuous common CDF $F$ and a bivariate Sklar copula $\tilde{C}$ of $(X_i, X_{i+h})$, Lemma 3.2 states unconditionally that
  $$\tilde{\lambda}_{X_{i+h} \mid X_i} = \lim_{t \to 1^-} \frac{V_{\tilde{C}}([t, 1] \times [t, 1])}{1 - t}$$
  is well defined, citing Theorem 3.1.
- **Note**: Theorem 3.1 explicitly assumes existence of the limit (*"if $\tilde{\lambda}_U, \tilde{\lambda}_L$ exist then they are well defined"*), whereas Lemma 3.2 omits both existence of the $t \to 1^-$ limit and uniqueness of the Sklar copula $\tilde{C}$:
  1. *Continuous margins without a limit*: Taking the Fredricks–Nelsen symmetric copula `oscCopula` with oscillating diagonal $d(u) = u - (1 - u)\bigl(\frac{1}{4} + \frac{1}{4}\sin \log(1 - u)\bigr)$ near $u = 1$, the alternating coordinate process on `oscCopula.measure` has identical atomless `Uniform[0, 1]` marginals and unique symmetric Sklar copula `oscCopula`, yet $V_{\tilde{C}}([t, 1] \times [t, 1]) / (1 - t)$ oscillates between $1/2$ and $1$ as $t \to 1^-$.
  2. *Non-continuous margins with non-unique Sklar copulas*: For the fair Bernoulli($1/2$) diagonal coupling `bernoulliDiagCoupling`, both $M$ and the binary ordinal sum $M \oplus_{1/2} \Pi$ are symmetric Sklar copulas of $(X_i, X_{i+h})$, yet their upper-tail volume limits equal $1$ and $0$, respectively.
- **Formalization resolution**: In `Papers.arxiv_2502_01271.GeneralizedTailDependence`, `HasGenAutoTailDep` records the Sklar copula `C` and limit `c`, `hasGenAutoTailDep_wellDefined` proves uniqueness and $[0, 1]$ bounds whenever the limit exists, and `hasGenAutoTailDep_eq_of_isSklarCopula` proves invariance across all Sklar copulas whenever $1$ is a left-accumulation point of the common marginal CDF-range closure. Both counterexamples are formalized in `Papers.arxiv_2502_01271.oscAutoSeq_not_exists_upperVol_limit` and `exists_identDistrib_noncontinuous_two_sklarCopulas_ne_upperTailDep`.

### 3. Extra `1 - z / x - w / x` Term in the Rescaled Survival-Volume Limit (`main.tex:215-239`)

- **Source statement (`arXiv:2502.01271v1`, Section 3, Theorem 3.2 and Equations (7) and (9))**:
  Theorem 3.2 writes
  $$\nu(w, z) := \lim_{x \to \infty} x \left[ 1 - \frac{z}{x} - \frac{w}{x} + V_C\left(\left[1 - \frac{z}{x}, 1\right] \times \left[1 - \frac{w}{x}, 1\right]\right) \right]$$
  and Equation (9) equates $\mathbb{P}(X / U_X(x) > Z,\; Y / U_Y(x) > W)$ to $1 - \frac{z}{x} - \frac{w}{x} + V_C([1 - \frac{z}{x}, 1] \times [1 - \frac{w}{x}, 1])$.
- **Note**: By the upper-right rectangle identity
  $$V_C\left(\left[1 - \frac{z}{x}, 1\right] \times \left[1 - \frac{w}{x}, 1\right]\right) = \frac{z}{x} + \frac{w}{x} - 1 + C\left(1 - \frac{z}{x}, 1 - \frac{w}{x}\right),$$
  adding $1 - z / x - w / x$ cancels the linear terms and leaves $x \, C(1 - z / x, 1 - w / x)$, which diverges to $+\infty$ as $x \to \infty$ for every bivariate copula $C$ and all $w, z > 0$ (since $C(1 - z / x, 1 - w / x) \to 1$). The upper-quadrant survival probability is $V_C([1 - z / x, 1] \times [1 - w / x, 1])$ itself.
- **Formalization resolution**: In `Papers.arxiv_2502_01271.GeneralizedTailDependence`, `HasUpperTailDepFun` and `prob_div_tailQuantile_gt_one_eq_upperQuadrantVol` / `prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol` formalize the intended rescaled copula volume $x \, V_C([1 - z / x, 1] \times [1 - w / x, 1])$ and the substitution $t = 1 - 1 / x$ yielding $\tilde{\lambda}_U = \nu(1, 1)$. Two scope adjustments are made relative to the source presentation:
  1. `hasGenUpperTailDep_of_hasUpperTailDepFun` derives `HasGenUpperTailDep C (ν 1 1)` directly from `HasUpperTailDepFun C ν` without proving `IsNonStandardBivariateRV` (whereas `hasGenUpperTailDep_of_isNonStandardBivariateRV` proves the converse implication from `IsNonStandardBivariateRV` to `HasGenUpperTailDep`).
  2. For Equation (9), `prob_div_tailQuantile_gt_one_eq_upperQuadrantVol` treats general atomless marginals at $w = z = 1$, while `prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol` proves Equation (9) for arbitrary $w, z > 0$ under `paretoMeasure 1 1` marginals using thresholds $1 / z$ and $1 / w$.
  The exact algebraic reduction $x \, C(1 - z / x, 1 - w / x)$ and divergence to $+\infty$ of the printed bracket are proved in `Papers.arxiv_2502_01271.literalThm32Bracket_eq_mul_copula` and `tendsto_literalThm32Bracket_atTop`.

## Source & Attribution

- **Title**: *On tail dependence parameters for non-continuous and autocorrelated margins*
- **Author(s)**: Victory Idowu
- **Copyright**: Copyright © 2025 Victory Idowu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01271 (`arXiv:2502.01271v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This repository contains a Lean 4 formalization of Victory Idowu, *On tail dependence parameters for non-continuous and autocorrelated margins* (`arXiv:2502.01271v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Section 2 (`Preliminaries`)**: Conditional-quantile upper and lower tail dependence (Equations (1)–(2)) and exact Sklar copula representations for continuous (atomless) marginals; auto-tail-dependence function and parameter (Definition 3) with shift invariance for stationary lagged pairs and i.i.d. sequences and vanishing at positive lags for atomless i.i.d. sequences; tail quantile functions `U_μ(x)` and non-standard / standard bivariate regular variation (Definition 4, Equations (3)–(4)) together with their equivalence under identical marginal laws.
- **Section 3 (`Generalized Tail Dependence`)**: Volume-based generalized upper and lower tail dependence `V_C([t, 1] × [t, 1]) / (1 - t)` and `V_C([0, t] × [0, t]) / t` (Definition 5, Equations (5)–(6)); equivalence with classical conditional-quantile tail dependence on continuous margins (Lemma 3.1); 2D grid partition additivity and well-definedness (Theorem 3.1, plus Sklar-invariance across discontinuous margins at CDF-range accumulation points); generalized autocorrelation tail dependence (Definition 6 and Lemma 3.2); and upper-quadrant survival volumes and equivalence with bivariate regular variation via `t = 1 - 1 / x` (Theorem 3.2 and Equations (7)–(9)).
- **Statement Discrepancies (`Errata`)**: Three minor statement discrepancies in `arXiv:2502.01271v1` (cross-coordinate endpoint inequalities in Definitions 1–2, omitted limit-existence and Sklar-uniqueness hypotheses in Lemma 3.2, and an extra `1 - z / x - w / x` term in Theorem 3.2 / Equations (7) and (9)) are documented in `## Formalization Notes` with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2502_01271/Errata.lean).

## Module Structure

- [`Papers/arxiv-2502.01271.lean`](Papers/arxiv_2502_01271/): Root entry point importing all formalization modules.
- [`Papers/arxiv-2502.01271/Preliminaries.lean`](Papers/arxiv_2502_01271/Preliminaries.lean): Conditional-quantile tail dependence (Equations (1)–(2)), Sklar copula representations on atomless margins, and auto-tail dependence (Definition 3).
- [`Papers/arxiv-2502.01271/RegularVariation.lean`](Papers/arxiv_2502_01271/RegularVariation.lean): Tail quantile function `U_μ(x)`, Pareto quantile evaluation, and non-standard / standard bivariate regular variation (Definition 4, Equations (3)–(4)).
- [`Papers/arxiv-2502.01271/GeneralizedTailDependence.lean`](Papers/arxiv_2502_01271/GeneralizedTailDependence.lean): Generalized copula-volume tail dependence (Definition 5, Equations (5)–(6)), continuous-margin equivalence (Lemma 3.1), grid partition additivity and well-definedness (Theorem 3.1), generalized autocorrelation tail dependence (Definition 6, Lemma 3.2), and regular-variation equivalence (Theorem 3.2, Equations (7)–(9)).
- [`Papers/arxiv-2502.01271/Errata.lean`](Papers/arxiv_2502_01271/Errata.lean): Counterexamples on canonical copula and probability-measure carriers for the three statement discrepancies in `arXiv:2502.01271v1`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2502.01271v1`) | Lean 4 Declarations (`Papers.arxiv_2502_01271`) |
|:--- |:--- |
| Definition 1 (Bivariate Copula) & Definition 2 (`C`-volume `V_C`) | `ProbabilityTheory.Copula`, `ProbabilityTheory.Copula.rectVol` (with discrepancy counterexamples `indep_literal_two_increasing_neg`, `exists_literal_two_increasing_neg_of_ne_frechetUpper` in `Errata.lean`) |
| Equations (1)–(2) (Standard tail dependence `λ_U`, `λ_L`) | `condUpperTailQuotient`, `condLowerTailQuotient`, `HasCondUpperTailDep`, `HasCondLowerTailDep`, `condUpperTailQuotient_eq_two_sub`, `condLowerTailQuotient_eq_div`, `hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula`, `hasCondLowerTailDep_iff_hasLowerTailDep_sklarCopula` |
| Definition 3 (Auto tail dependence parameter) | `autoTailDepFun`, `HasAutoTailDep`, `autoTailDepFun_eq_of_identDistrib_pair`, `autoTailDepFun_eq_of_iid`, `hasAutoTailDep_zero_of_iid` |
| Definition 4 & Equations (3)–(4) (Non-standard & standard bivariate regular variation) | `tailQuantile`, `tailQuantile_eq_quantile`, `tailQuantile_paretoMeasure_one`, `IsBivariateExponentMeasure`, `bivariateTailRescale`, `IsNonStandardBivariateRV`, `IsStandardBivariateRV`, `isStandardBivariateRV_iff_isNonStandardBivariateRV` |
| Definition 5 & Equations (5)–(6) (Generalized tail dependence `λ̃_U`, `λ̃_L`) | `genUpperTailQuotient`, `genLowerTailQuotient`, `HasGenUpperTailDep`, `HasGenLowerTailDep`, `hasGenUpperTailDep_iff_hasUpperTailDep`, `hasGenLowerTailDep_iff_hasLowerTailDep` |
| Lemma 3.1 (Equivalence on continuous margins) | `rectVol_lower_diag_eq`, `rectVol_upper_diag_eq`, `genUpperTailQuotient_eq_two_sub`, `genLowerTailQuotient_eq_div`, `hasGenUpperTailDep_iff_hasCondUpperTailDep`, `hasGenLowerTailDep_iff_hasCondLowerTailDep` |
| Theorem 3.1 (Grid decomposition & well-definedness) | `genLowerTailQuotient_eq_grid_sum`, `genUpperTailQuotient_eq_grid_sum`, `hasGenLowerTailDep_wellDefined`, `hasGenUpperTailDep_wellDefined`, `hasGenUpperTailDep_eq_of_isSklarCopula`, `hasGenLowerTailDep_eq_of_isSklarCopula` |
| Definition 6 & Lemma 3.2 (Generalized autocorrelation tail dependence) | `HasGenAutoTailDep`, `hasGenAutoTailDep_wellDefined`, `hasGenAutoTailDep_eq_of_isSklarCopula`, `hasGenAutoTailDep_iff_hasAutoTailDep` (with limit-existence and Sklar-uniqueness counterexamples `oscAutoSeq_not_exists_upperVol_limit`, `exists_identDistrib_noncontinuous_two_sklarCopulas_ne_upperTailDep` in `Errata.lean`) |
| Theorem 3.2 & Equations (7)–(9) (Upper-quadrant survival volumes & regular variation) | `upperQuadrantVol`, `HasUpperTailDepFun`, `upperQuadrantVol_eq_grid_sum`, `prob_div_tailQuantile_gt_one_eq_upperQuadrantVol`, `prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol`, `hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep`, `hasGenUpperTailDep_of_hasUpperTailDepFun`, `hasGenUpperTailDep_of_isNonStandardBivariateRV` (with bracket-divergence theorems `literalThm32Bracket_eq_mul_copula`, `tendsto_literalThm32Bracket_atTop` in `Errata.lean`) |
