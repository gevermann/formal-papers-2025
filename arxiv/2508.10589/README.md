## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing the compiled source of Auricchio, Loli, and Veneroni (*On the computation of the infinity Wasserstein distance and the Wasserstein Projection Problem*, `arXiv:2508.10589v1`, `2025-08-14`, `main.tex`) in Lean 4.

### 1. Cost-Image Threshold Search in the Climbing Algorithm (`main.tex:1550`, Algorithm 1)

- **Source location**: `main.tex`, Section 4.1, line 1550 and Algorithm 1 (lines 1560–1576), in `arXiv:2508.10589v1` (`2025-08-14`).
- **Note**:
  1. Line 1550 states in general (with a generic utility function $s^{(t)}_{x,y}$ in scope, lines 1536–1540):
     > *Notice that if $\mathcal{T}$ is the image of $c_{x,y}$ for every $(x,y) \in X \times X$, the Climbing Algorithm always returns the minimal saturation threshold.*
     While this holds for the constant utility $s^{(t)}_{x,y} = 1$ (proved in [`minSaturationThreshold_constUtility_mem_range`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) and [`climbingSearch_costImageList_constUtility`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean)), it does not hold in general for the complementary cost utility $s^{(t)}_{x,y} = t - c_{x,y}$. Under $s^{(t)}_{x,y} = t - c_{x,y}$, the minimal saturation threshold $\tau_s(\mu, \nu)$ can lie strictly between consecutive values of $\mathrm{Im}(c)$ and therefore outside $\mathcal{T} = \mathrm{Im}(c)$.
  2. In Algorithm 1 (line 1568), the loop guard `while Δm ≥ δ` requires $\delta > 0$ strictly (since at $\delta = 0$, saturation gives $\Delta m = 0 \ge 0$ and the loop drains $\mathcal{T}$ without stopping) and $\delta$ smaller than the smallest pre-saturation mass deficit $1 - |\eta^{(t)}|$ over $t < \tau_s(\mu, \nu)$ in $\mathcal{T}$; otherwise the loop terminates prematurely before $\tau_s(\mu, \nu)$. Notice also that the prose at line 1538 describes the exact stopping rule (stop when a solution achieves total mass $1$), which avoids the $\delta$-tuning condition.
- **Lean Counterexamples & Edge-Case Witnesses**:
  - **Four-point `compCostUtility` counterexample** ([`minSaturationThreshold_counterFour`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean), [`nineteen_tenths_notMem_range_counterFourCost`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean), [`climbingSearch_counterFour_costImageList_ne`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean)): on $X = \{-1, 0, \frac{1}{10}, \frac{11}{10}\} \subset \mathbb{R}$ with Euclidean cost $c(x,y) = |x - y|$ and probability measures
    $$\mu = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_{11/10}, \qquad \nu = \tfrac{1}{2}\delta_{-1} + \tfrac{1}{2}\delta_{1/10},$$
    the cost image is $\{0, \frac{1}{10}, 1, \frac{11}{10}, \frac{21}{10}\}$. Yet under $s^{(t)}_{x,y} = t - |x-y|$, any saturated nearby flow at $t \in [1, \frac{21}{10})$ must place $\frac{1}{2}$ on $(0,-1)$ and $\frac{1}{2}$ on $(\frac{11}{10}, \frac{1}{10})$ with objective $t - 1$, whereas the unsaturated nearby flow placing $\frac{1}{2}$ on $(0, \frac{1}{10})$ has objective $\frac{1}{2}(t - \frac{1}{10})$. Consequently $\tau_s(\mu, \nu) = \frac{19}{10} \notin \mathrm{Im}(c)$, and searching $\mathrm{Im}(c)$ cannot return $\tau_s(\mu, \nu)$.
  - **Tolerance edge-case witnesses** ([`climbingSearchTol_zero_finTwo_witness`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) for $\delta = 0$ non-stopping, and [`climbingSearchTol_large_tol_premature_finTwo_witness`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) for premature stopping at $\delta = \frac{1}{2}$).
- **Amended Statement & Lean Verification**:
  - Under the constant utility $s^{(t)}_{x,y} = 1$ (used for $W_\infty$ and $W_\infty$-projections in Sections 4.2–4.3), $\tau_1(\mu, \nu) \in \mathrm{Im}(c)$ always holds and exact-saturation search over ascending $\mathrm{Im}(c)$ returns $\tau_1(\mu, \nu) = W_{c,\infty}(\mu, \nu)$ ([`climbingSearch_costImageList_constUtility_eq_discreteWassersteinInfCost`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean)).
  - For general utilities (including $s^{(t)}_{x,y} = t - c_{x,y}$), exactness holds for [`climbingSearch`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) over any ascending nonnegative list $T$ containing $\tau_s(\mu, \nu)$ whenever $\tau_s(\mu, \nu)$ is attained ([`climbingSearch_eq_some_minSaturationThreshold`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean)), and for the tolerance loop [`climbingSearchTolWhile`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) whenever $0 < \delta \le 1$, $\tau_s(\mu, \nu) \in T$, and $\delta \le 1 - \max \{|\eta| : \eta \in \Theta^{(t)}_{\mu,\nu}\}$ for every $t \in T$ with $t < \tau_s(\mu, \nu)$ ([`climbingSearchTolWhile_eq_some_minSaturationThreshold`](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean)).

### Formalization Notes (Routine Domain & Notation Clarifications)

- **Remark 2 (`main.tex:1306`, Eq. (22))**: The relative error denominator $(1 - |\eta|_{N_t}) W_1^{(t)}(\mu, \nu)$ assumes $W_1^{(t)}(\mu, \nu) > 0$ (as well as $|\eta|_{N_t} < 1$, from Theorem 2(ii)). The Lean bound [`abs_discreteWasserstein_one_sub_truncWasserstein_one_div_le`](Papers/arxiv_2508_10589/TruncatedProjection.lean) states both positivity hypotheses explicitly.
- **Theorem 3 (`main.tex:1359–1365`, Eq. (23)) and Corollary 1 (`main.tex:1472–1476`, Eq. (28))**: The constraint equations sum only over $B_t(x)$ and $B_t(y)$ with objective summed over $N_t$, so values of $\eta$ off $N_t$ do not affect feasibility or objective, while $|\eta|_{X\times X} = 1$ is interpreted on $\eta|_{N_t}$ (`restrictNearby` / `IsNearbyFlow`). Both the nearby-flow formulation ([`isWassersteinProjection_one_of_isMaxNearbyFlow`](Papers/arxiv_2508_10589/TruncatedProjection.lean), [`isWassersteinProjection_top_of_isMaxNearbyFlow`](Papers/arxiv_2508_10589/TruncatedProjection.lean)) and the explicit ball-sum formulation ([`isWassersteinProjection_one_of_ballFlow`](Papers/arxiv_2508_10589/TruncatedProjection.lean), [`isWassersteinProjection_top_of_ballFlow`](Papers/arxiv_2508_10589/TruncatedProjection.lean)) are proved.
- **Corollary 1 (`main.tex:1458–1519`)**: At $T = \tau_1(\mu, f)$, any optimal flow $\eta$ for the constant-utility MNF problem automatically satisfies $|\eta|_{N_T} = 1$, proved explicitly in [`matrixMass_eq_one_of_isMaxNearbyFlow_constUtility_minSaturationThreshold`](Papers/arxiv_2508_10589/TruncatedProjection.lean).

## Source & Attribution

- **Title**: *On the computation of the infinity Wasserstein distance and the Wasserstein Projection Problem*
- **Author(s)**: Gennaro Auricchio, Gabriele Loli, Marco Veneroni
- **Copyright**: Copyright © 2025 Gennaro Auricchio, Gabriele Loli, Marco Veneroni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10589 (`arXiv:2508.10589v1`, dated `2025-08-14`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

# Lean 4 Formalization of `arXiv:2508.10589v1`

This directory formalizes the mathematical theory from compiled Sections 2–4 of Gennaro Auricchio, Gabriele Loli, and Marco Veneroni, *On the computation of the infinity Wasserstein distance and the Wasserstein Projection Problem* (`arXiv:2508.10589v1`, version dated `2025-08-14`) in Lean 4 (`v4.36.0`, `module` system, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` via `Mathlib`, `TauCeti`, and `PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling`).

## Scope & Limitations

- **Formalized scope**: All definitions, structural properties, lemmas, theorems, corollaries, remarks, algorithmic specifications, and discrete examples from compiled `main.tex` (lines 658–1684 and 2268–2307), plus explicit counterexamples and exact boundary conditions recorded in `## Formalization Notes`.
- **Empirical / solver boundary**: Numerical experiments on external DOTmark greyscale image datasets, external IBM CPLEX Linear Programming solver runs, external `.csv` benchmark tables (`tabWinftyDist.tex`, `tabWinftyTime.tex`, `tabProjWinfThresholdsOld.tex`, `tabProjWinfTime.tex`, `tables/tabProjWinfThresholds.tex`), and the omitted figure file `ProjWinftyGrid` are outside the formalization scope; the mathematical pixel-grid distance metric `1/N`, `N/2` zero-padding, and `K_{θ,μ}` projection constraints of Sections 4.2–4.3 are formalized directly.

## Section-to-Module Mapping

| Paper section | Source reference | Lean module | Summary of formalized content |
|:--- |:--- |:--- |:--- |
| Section 2.1–2.2, 2.3 (metric) | `main.tex:751–836` | [DiscreteTransport.lean](Papers/arxiv_2508_10589/DiscreteTransport.lean) | Positive measures, discrete couplings, `W_p` polytope attainment, exact bridges to `TauCeti.wassersteinEDist`, `W_∞`, `W_p → W_∞`, metric axioms |
| Section 2.3 | `main.tex:832–880` | [ProjectionProblem.lean](Papers/arxiv_2508_10589/ProjectionProblem.lean) | `IsWassersteinProjection`, `K_f = upperBoundedProbSet f` (`convex`, `isCompact`, `nonempty`), existence (`1 ≤ p ≤ ∞`), `{0, 1, 2}` non-uniqueness witness |
| Section 3, 3.1 | `main.tex:935–1114` | [NearbyFlow.lean](Papers/arxiv_2508_10589/NearbyFlow.lean) | Nearby pairs `N_t` and balls `B_t`, `IsNearbyFlow`, MNF attainment, `constUtility`, `compCostUtility`, `minSaturationThreshold`, `W_∞ = τ_1` |
| Section 3.2 | `main.tex:1117–1520` | [TruncatedProjection.lean](Papers/arxiv_2508_10589/TruncatedProjection.lean) | `W_p^{(t)}`, MNF equivalence, complementary slackness, a-posteriori absolute & relative error bounds, `W_1` / `W_c` / `W_p` / `W_∞` projection theorems onto `K_f`, `PiLp` `ℓ_p` extensions, non-vacuity witnesses |
| Section 4.1–4.3 | `main.tex:1522–1684` | [ClimbingAlgorithm.lean](Papers/arxiv_2508_10589/ClimbingAlgorithm.lean) | `climbingSearch` and `climbingSearchTolWhile`, soundness/exactness for `constUtility` on `Im(c)`, 4-point `compCostUtility` counterexample (`τ_s = 1.9 ∉ Im(c)`), pixel-grid metric, `N/2` padding, `1/N` lower bounds |
| Umbrella entrypoint | — | [../arxiv_2508_10589.lean](Papers/arxiv_2508_10589/) | Re-exports all five modules under `namespace Papers.arxiv_2508_10589` |

## Build & Check

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2508_10589
```
