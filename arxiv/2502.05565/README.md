# Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees (`arXiv:2502.05565`)

## Formalization Notes

The following statement discrepancies and formalization clarifications were identified while formalizing Baheri and Shahbazi, *Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees* (`arXiv:2502.05565`, `main.tex`). Statement discrepancies in Theorems 3 and 5 are accompanied by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean) and sharp amended formulations in [`Allocation.lean`](Papers/arxiv_2502_05565/Allocation.lean) and [`Asymptotics.lean`](Papers/arxiv_2502_05565/Asymptotics.lean).

---

### 1. Theorem 3: Log-Convexity and Negative-Elasticity Monotonicity (`main.tex` lines 428, 520, 564)

#### Note

In Theorem 3 (`main.tex`, lines 424–567), each scale's expected prediction-set size $f_k(\alpha_k) = \mathbb{E}[|C_n^{(k)}(X_{n+1})|]$ is assumed positive, decreasing, and convex in $\alpha_k \in (0, 1)$, and the proof minimizes $\sum_{k=1}^K \ln f_k(\alpha_k)$ subject to $\sum_{k=1}^K \alpha_k = \alpha$ via the first-order stationarity condition
$$\psi_k(\alpha_k) := \frac{f_k'(\alpha_k)}{f_k(\alpha_k)} = -\lambda.$$
Two mathematical issues arise in this argument:

1. **Convexity of $f_k$ does not imply convexity of $\ln f_k$**: A positive, strictly decreasing, convex function $f_k$ need not be log-convex. For example, for linear curves $f_0(\alpha_0) = 4 - 3\alpha_0$ and $f_1(\alpha_1) = 4 - \frac{5}{2}\alpha_1$ on $(0, 1)$ with $\alpha_{\mathrm{tot}} = 1/2$, $(\ln f_k)''(\alpha_k) = -(f_k'(\alpha_k)/f_k(\alpha_k))^2 < 0$, so $\sum_k \ln f_k(\alpha_k)$ is strictly concave and its stationary point $(\alpha_0^*, \alpha_1^*) = (7/60, 23/60)$ (where $\psi_0(7/60) = \psi_1(23/60) = -60/73$) is a strict local **maximum** rather than a minimum (`theorem3_decreasing_convex_not_log_convex` in [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean)).
2. **Sign of $\psi_k'(\alpha_k)$ under log-convexity**: Differentiating $\psi_k(\alpha_k) = (\ln f_k)'(\alpha_k)$ gives
   $$\psi_k'(\alpha_k) = \frac{f_k''(\alpha_k) f_k(\alpha_k) - (f_k'(\alpha_k))^2}{f_k(\alpha_k)^2}.$$
   When each $\ln f_k$ is strictly convex (so the Lagrangian stationary point is indeed the unique global minimizer), $\psi_k'(\alpha_k) > 0$, meaning $\psi_k(\alpha_k) < 0$ is **strictly increasing** in $\alpha_k$ and $|\psi_k(\alpha_k)| = -\psi_k(\alpha_k)$ is **strictly decreasing** in $\alpha_k$. Consequently, if scale $0$ has larger $|\psi_0(\bar{\alpha})| > |\psi_1(\bar{\alpha})|$ (i.e. $\psi_0(\bar{\alpha}) < \psi_1(\bar{\alpha})$) at an equal budget $\bar{\alpha}$, equalizing $\psi_0(\alpha_0^*) = \psi_1(\alpha_1^*)$ requires $\alpha_0^* > \alpha_1^*$ rather than $\alpha_0^* < \alpha_1^*$. Conversely, $\alpha_0^* < \alpha_1^*$ holds when $\psi_k$ is strictly decreasing (strict log-concavity of $f_k$). For $f_0(\alpha_0) = (\alpha_0 + 1/5)^{-1}$ and $f_1(\alpha_1) = (\alpha_1 + 1/2)^{-1}$ with $\alpha_{\mathrm{tot}} = 1/2$, both curves are strictly positive, strictly decreasing, strictly convex, and strictly log-convex on $(0, 1)$, $|\psi_0(\bar{\alpha})| > |\psi_1(\bar{\alpha})|$ for all $\bar{\alpha} \in (0, 1)$, and the unique global minimizer is $(\alpha_0^*, \alpha_1^*) = (2/5, 1/10)$ with $\alpha_0^* > \alpha_1^*$ (`theorem3_logConvex_allocation_direction` in [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean)).

#### Formalization Resolution

In [`Allocation.lean`](Papers/arxiv_2502_05565/Allocation.lean), we formalize:
- First-order stationarity $\psi_k(\alpha_k^*) = -\lambda$ at any interior local minimizer (`equal_negElasticity_of_isLocalMin`).
- Global optimality of any interior stationary point when each $\ln f_k$ is convex on $(0, 1)$ (`global_min_of_convexOn_log`).
- Both directional allocation theorems under explicit monotonicity hypotheses on $\psi_k$: `allocation_lt_of_strictAntiOn_negElasticity` (when $\psi_k$ is strictly decreasing) and `allocation_gt_of_strictMonoOn_negElasticity` (when $\psi_k$ is strictly increasing).

---

### 2. Theorem 4: Positive Dependence on Realized Conformal $p$-Values (`main.tex` lines 570–725)

#### Note

Theorem 4 (`main.tex`, line 570) informally assumes that the conformity scores across scales are positively dependent, without specifying a formal dependence notion or how calibration scores interact with the test point.

#### Formalization Resolution

In [`Coverage.lean`](Papers/arxiv_2502_05565/Coverage.lean), we clarify this implicit convention by assuming positive association (`ProbabilityTheory.IsAssociated`, in `multiScale_conservative_coverage_of_isAssociated`) or positive quadrant dependence (`ProbabilityTheory.IsPosQuadrantDepFun`, in `multiScale_conservative_coverage_of_isPosQuadrantDepFun`) directly on the realized conformal $p$-value vector `k ↦ multiScalePValue ...` at the test point, proving conservative coverage $1 - \alpha_{\mathrm{tot}} < 1 - \alpha_{\mathrm{dep}} \le \mathbb{P}(Y_{n+1} \in C_n(X_{n+1}))$ and providing a non-vacuous exchangeable witness (`exists_strict_conservative_coverage`).

---

### 3. Theorem 5: Asymptotic Threshold $\max_k \alpha_k$ vs. Nominal Level $\alpha$ (`main.tex` lines 751–755, 841, 868–874)

#### Note

In Step 4 of Theorem 5 (`main.tex`, line 841), the proof derives the asymptotic multi-scale prediction set
$$C_\infty(x) = \bigcap_{k=1}^K C^{(k)}(x) = \left\{y \in \mathcal{Y} : p_\infty(y) > \max_{k=1,\dots,K} \alpha_k\right\},$$
where $p_\infty(y) = \mathbb{P}(P(Y \mid X) \le P(y \mid x))$. Lines 868–874 then conclude that $C_\infty(x)$ coincides with the minimal-cardinality oracle prediction set $C^*(x)$ achieving conditional coverage $1 - \alpha$.

When $K \ge 2$ and $\alpha_k > 0$ with $\sum_{k=1}^K \alpha_k = \alpha$, we have $\max_{k=1,\dots,K} \alpha_k < \alpha$. Because the lower threshold $\max_k \alpha_k$ admits more labels than threshold $\alpha$, $C_\infty(x)$ corresponds to the conservative level $1 - \max_k \alpha_k > 1 - \alpha$ rather than $1 - \alpha$, and can therefore have strictly larger cardinality than $C^*(x)$. For example, with $K = 2$, $\alpha_0 = \alpha_1 = 1/5$ ($\alpha_{\mathrm{tot}} = 2/5$), a single feature state, and three labels $\mathcal{Y} = \{0, 1, 2\}$ having conditional probabilities $(1/2, 1/4, 1/4)$, the minimal oracle set $C^*$ at coverage level $1 - \alpha_{\mathrm{tot}} = 3/5$ is $\{0, 1\}$ (cardinality $2$, coverage $3/4$), whereas $p_\infty = (1, 1/2, 1/2) > \max_k \alpha_k = 1/5$ yields $C_\infty = \{0, 1, 2\}$ (cardinality $3 > 2$, coverage $1$; `theorem5_asymptotic_set_strictly_larger_than_oracle` in [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean)).

#### Formalization Resolution

In [`Asymptotics.lean`](Papers/arxiv_2502_05565/Asymptotics.lean), we formalize the valid components separately under explicit regularity and structural hypotheses:
- **Convergence of empirical survival functions and conformal $p$-values** (`tendsto_multiScalePValue_of_tendsto_grid`, `tendsto_multiScalePValue_of_tendsto`, `tendsto_multiScalePValue_of_uniform_tendsto`, `tendsto_multiScalePValue_ae`): requires continuity of the population survival function at `s x y` (`hCont : ContinuousAt (fun t ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}) (s x y)`) so empirical survival convergence at shifted thresholds `s x y ± ε` passes to `asymptoticPValue μ s X Y x y`.
- **Exact stabilization of $C_n(x)$ to $C_\infty(x) = \{y \in \mathcal{Y} : p_\infty(y) > \max_k \alpha_k\}$** (`asymptoticMultiScalePredSet_eq_gt_sup'`, `eventually_multiScalePredSet_eq_asymptotic`, `eventually_multiScalePredSet_eq_asymptotic_ae`): assumes a shared limiting $p$-value `p_inf : 𝒴 → ℝ` across all scales and the non-boundary condition `hnb : ∀ k y, p_inf y ≠ α k` so strict-inequality membership stabilizes for all sufficiently large $n$.
- **Conditional coverage** (`asymptoticMultiScalePredSet_coverage_ge`, `asymptoticMultiScalePredSet_coverage_ge_one_sub_tot`): proves $\sum_{y \in C_\infty(x)} q(y) \ge 1 - \max_k \alpha_k \ge 1 - \alpha_{\mathrm{tot}}$ using the conditional-CDF representation `hp_def : ∀ y, p_inf y = ∑_{q y' ≤ q y} q y'` in place of the joint `asymptoticPValue`.
- **Neyman–Pearson minimal cardinality theorem for $C^*(x)$** (`ncard_oracleTopProbSet_le_of_mass_ge`, `ncard_oracleTopProbSet_le_of_injective`): requires boundary tie uniqueness `htie : (Finset.univ.filter fun y ↦ q y = t_star).card ≤ 1` (or injectivity of `q`) so that `oracleTopProbSet q t_star = {y | t_star ≤ q y}` contains no excess tied elements at the threshold `t_star`.

## Source & Attribution

- **Title**: *Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees*
- **Author(s)**: Ali Baheri, Marzieh Amiri Shahbazi
- **Copyright**: Copyright © 2025 Ali Baheri, Marzieh Amiri Shahbazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05565 (`arXiv:2502.05565`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the complete theoretical framework of Baheri and Shahbazi (`arXiv:2502.05565`, Sections 2–4, Theorems 1–5 and accompanying remarks) in Lean 4, proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports synthetic numerical experiments and plots, which lie outside the scope of mathematical theorem formalization.

All declarations live inside `namespace Papers.arxiv_2502_05565` and are built directly on canonical probability, exchangeability, dependence, and nonparametric statistics definitions from `Mathlib`, `TauCeti`, and `PaperLib` (`ProbabilityTheory.IsExchangeable`, `TauCeti.Probability.ExchangeableAt`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IsAssociated`, `ProbabilityTheory.IsPosQuadrantDepFun`, and `ProbabilityTheory.empiricalCdfOfFintype`).

Two statement discrepancies in the proofs of Theorems 3 and 5 are documented, illustrated with compiling Lean counterexamples, and repaired with sharp hypotheses in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean).

## Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) & Section 3 (Methodology) | [`Basic.lean`](Papers/arxiv_2502_05565/Basic.lean) | `conformalPValue`, `conformalPredSet`, `multiScalePValue`, `scalePredSet`, `multiScalePredSet`, `IsValidMiscoverageSplit`, `measurable_conformalPValue`, `measurable_conformalPValue_realized` |
| Section 4, Theorem 2 (Efficiency Improvement via Intersection) | [`Basic.lean`](Papers/arxiv_2502_05565/Basic.lean) | `multiScalePredSet_subset_scalePredSet`, `ncard_multiScalePredSet_le`, `finsetCard_multiScalePredSet_le`, `measure_multiScalePredSet_le`, `exists_strict_efficiency_improvement` |
| Section 2 & Section 4, Theorem 1 (Coverage Validity) | [`Coverage.lean`](Papers/arxiv_2502_05565/Coverage.lean) | `conformalUpwardRank`, `card_conformalUpwardRank_le`, `measureReal_conformalPValue_le`, `singleScale_coverage_valid`, `singleScale_coverage_valid_of_exchangeableAt`, `multiScale_coverage_valid`, `multiScale_coverage_valid_of_exchangeableAt` |
| Section 4, Theorem 4 (Conservative Coverage Under Positive Dependence) | [`Coverage.lean`](Papers/arxiv_2502_05565/Coverage.lean) | `depMiscoverageBound`, `prod_one_sub_ge_one_sub_sum`, `prod_one_sub_gt_one_sub_sum`, `depMiscoverageBound_lt`, `prod_measureReal_Ioi_le_of_isAssociated`, `multiScale_conservative_coverage_of_isAssociated`, `multiScale_conservative_coverage_of_isPosQuadrantDepFun`, `exists_strict_conservative_coverage` |
| Section 4, Theorem 3 (Optimal Allocation of Miscoverage Levels) | [`Allocation.lean`](Papers/arxiv_2502_05565/Allocation.lean) | `expected_multiScaleCard_eq_sum_prod`, `uniformSurrogate_expectedCard_eq`, `negElasticity`, `allocationLagrangian`, `equal_negElasticity_of_isLocalMin`, `global_min_of_convexOn_log`, `allocation_lt_of_strictAntiOn_negElasticity`, `allocation_gt_of_strictMonoOn_negElasticity` |
| Section 4, Theorem 5 (Asymptotic Optimality) | [`Asymptotics.lean`](Papers/arxiv_2502_05565/Asymptotics.lean) | `asymptoticPValue`, `asymptoticPValue_neg_condProb`, `tendsto_multiScalePValue_of_tendsto_grid`, `tendsto_multiScalePValue_of_uniform_tendsto`, `tendsto_multiScalePValue_ae`, `asymptoticMultiScalePredSet_eq_gt_sup'`, `eventually_multiScalePredSet_eq_asymptotic`, `oracleTopProbSet`, `ncard_oracleTopProbSet_le_of_mass_ge`, `asymptoticMultiScalePredSet_coverage_ge` |
| Section 4, Theorems 3 & 5 (Counterexamples) | [`Errata.lean`](Papers/arxiv_2502_05565/Errata.lean) | `theorem3_decreasing_convex_not_log_convex`, `theorem3_logConvex_allocation_direction`, `theorem5_asymptotic_set_strictly_larger_than_oracle` |
