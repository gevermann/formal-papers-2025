# Ideal Observer for Segmentation of Dead Leaves Images

Lean 4 formalization of the mathematical model, prior decomposition, geometric leaf-probability
derivation, likelihood factorization, posterior decomposition, and ideal observer algorithm from:

> Swantje Mahncke, Malte Ott, Lars C. Reining, and Thomas S. A. Wallis,
> *Ideal Observer for Segmentation of Dead Leaves Images*, `arXiv:2512.05539v3` (2026).

All declarations live inside `namespace Papers.arxiv_2512_05539` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ideal Observer for Segmentation of Dead Leaves Images*
- **Author(s)**: Swantje Mahncke, Malte Ott, Lars C. Reining, Thomas S. A. Wallis
- **Copyright**: Copyright © 2026 Swantje Mahncke, Malte Ott, Lars C. Reining, Thomas S. A. Wallis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05539 (`arXiv:2512.05539v3`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Repaired Preprint Discrepancies

The formalization covers every mathematical definition, lemma, proposition, theorem, corollary,
running 3 × 3 example calculation, and algorithm across Sections 2–3 and Appendix A of
`arXiv:2512.05539v3` (`dead_leaves_model.tex`, `ideal_observer.tex`, `prior.tex`,
`likelihood.tex`, `posterior.tex`, and `appendix.tex`). Intended-domain non-vacuity of the joint
power-law disk and Gaussian color/texture dead leaves model is proved in
`Papers.arxiv_2512_05539.powerLawGaussian_joint_witness` ([`JointModelWitness.lean`](Papers/arxiv_2512_05539/JointModelWitness.lean)).
Mathematical discrepancies in the manuscript (and historical v1-only regressions) are documented
in [Formalization Notes](#formalization-notes) below, repaired in the main theorems, and
accompanied by compiling Lean counterexamples on canonical carriers in
[`DiscrepancyCounterexamples.lean`](Papers/arxiv_2512_05539/DiscrepancyCounterexamples.lean).

## Module Overview

| Paper Section / File | Lean Module | Contents |
| :--- | :--- | :--- |
| Section 2 & Appendix A (`dead_leaves_model.tex`, `appendix.tex`) | [`DeadLeavesModel.lean`](Papers/arxiv_2512_05539/DeadLeavesModel.lean) | Random closed sets (`def:random closed set`), dead leaves environment (`def:environment`), visible parts (`def:visible parts`), dead leaves partitions (`def:partition`), Bell discretization (`Nat.bell`), membership function (`def:membership function`), dead leaves image (`def:image`), power-law disk model (`def:model`, `∫ f_X = 1`), image generation (Algorithm 1, `alg:dlm`), and Example 1.a / Example 1.b (`ex1: environment`, `ex1: projection`). |
| Section 3 & Section 3.1.1 (`ideal_observer.tex`, `prior.tex`) | [`PriorDecomposition.lean`](Papers/arxiv_2512_05539/PriorDecomposition.lean) | Bayes' theorem (`eq:Bayes`), MAP equivalence (`eq:MAP`), ordered and unordered partitions (`n!` permutations), sequential first-hit leaf events, recursive prior decomposition (Theorem 1, `thm:prior decomposition`), non-empty leaf probability `Q_a`, and bounding-box scaling invariance. |
| Section 3.1.2 & Section 3.4 (`prior.tex`, `ideal_observer.tex`) | [`PossiblePositions.lean`](Papers/arxiv_2512_05539/PossiblePositions.lean) | Leaf position sets `p_{r, v}` and `\bar{p}_{r, ∅}` (Lemma 1, `lem:area of possible positions`), boundary circle parametrization and outward/inward normal signs `c_v` (Lemma 2, `lem:boundary parametrization`), and 2 × 2 checkerboard partition impossibility. |
| Section 3.1.2 (`prior.tex`) | [`SingularPoints.lean`](Papers/arxiv_2512_05539/SingularPoints.lean) | Center-to-center azimuth `α_{ij}`, half-chord angle `β_{ij}(r) = \arccos(\lVert x_i - x_j \rVert / (2r))`, and two-circle intersection points `x_{ij±}` with swap symmetries (Lemma 3, `lem:singular points`). |
| Section 3.1.2 (`prior.tex`) | [`RelevantIntersections.lean`](Papers/arxiv_2512_05539/RelevantIntersections.lean) | Frontier characterization of relevant singular points `δ_{r, v}` (Lemma 4, `lem:relevant ip`) and Pitkow's four-set reconstruction `\bar{δ}_r`. |
| Section 3.1.2 (`prior.tex`) | [`CriticalRadii.lean`](Papers/arxiv_2512_05539/CriticalRadii.lean) | Pairwise critical radii `r_{ij}^*`, triple circumradii `r_{ijk}^*_v` and Heron formula, non-collinearity on circles, sorted critical-radius subdivision of `[r_min, r_max]`, and constancy of relevant intersection indicators on open subintervals `(r_l, r_{l+1})` (Lemma 5, `lem:constant number of subcurves`). |
| Section 3.1.2 (`prior.tex`) | [`BoundarySubcurves.lean`](Papers/arxiv_2512_05539/BoundarySubcurves.lean), [`AreaBoundaryIntegral.lean`](Papers/arxiv_2512_05539/AreaBoundaryIntegral.lean), [`BoundaryArcDecomposition.lean`](Papers/arxiv_2512_05539/BoundaryArcDecomposition.lean), [`BoundaryArcSum.lean`](Papers/arxiv_2512_05539/BoundaryArcSum.lean), [`LeafProbabilityTheorem.lean`](Papers/arxiv_2512_05539/LeafProbabilityTheorem.lean) | 1D slice boundary-jump identities, Fubini reduction of `Area(p_{r, v})` and `Area(\bar{p}_{r, ∅})` to signed circular boundary arc integrals (Theorem 2, `thm:leaf prob`), and integer branch-wrap accounting on open critical-radius subintervals. |
| Section 3.1.2 (`prior.tex`) | [`LeafProbability.lean`](Papers/arxiv_2512_05539/LeafProbability.lean) | Closed-form Clausen function `Cl_2` antiderivative `b(r; x_{ij±})`, constructive leaf probability (Proposition 1, `prop:constructive computation`), pre-critical singleton integral (Corollary 1, `cor:area before first cr`), and pre-critical / interval integral components of Algorithm 2 (`alg:prior`). |
| Section 3.2 (`likelihood.tex`) | [`LikelihoodPosterior.lean`](Papers/arxiv_2512_05539/LikelihoodPosterior.lean), [`GaussianLikelihood.lean`](Papers/arxiv_2512_05539/GaussianLikelihood.lean) | Discrete and continuous likelihood factorization (Proposition 2, `prop:likelihood`), discrete uniform likelihood constancy, Gaussian leaf covariance matrix `Σ_i` (positive definiteness, determinant, inverse, multivariate Gaussian density, and multi-channel log-likelihood), and Example 1.d (`ex1: likelihood full`) calculations. |
| Section 3.1.2, 3.3 & 3.4 (`prior.tex`, `posterior.tex`, `ideal_observer.tex`) | [`PosteriorIdealObserver.lean`](Papers/arxiv_2512_05539/PosteriorIdealObserver.lean), [`JointModelWitness.lean`](Papers/arxiv_2512_05539/JointModelWitness.lean) | Recursive prior algorithm (Algorithm 2, `alg:prior`), unordered and repaired ordered posterior factorizations, log-space ideal observer maximization (Algorithm 3, `alg:io`), and an explicit two-pixel joint non-vacuity witness and bridge theorems for the power-law disk environment. |
| Section 3 (`prior.tex`, `posterior.tex`, `ideal_observer.tex`) | [`DiscrepancyCounterexamples.lean`](Papers/arxiv_2512_05539/DiscrepancyCounterexamples.lean) | Concrete Lean counterexamples on canonical carriers for the source discrepancies documented in [Formalization Notes](#formalization-notes). |

## Formalization Notes

The active discrepancies in `arXiv:2512.05539v3` (Items 2–5 and the critical-radius count in Item 6) are repaired in the main formalization (`Papers.arxiv_2512_05539`), with every downstream theorem proved in full and each original expression accompanied by a compiling standard-Lean-axioms counterexample in [`DiscrepancyCounterexamples.lean`](Papers/arxiv_2512_05539/DiscrepancyCounterexamples.lean) (Items 1 and the numerical part of Item 6 are retained as historical v1-only regression checks, as noted below):

1. **Historical v1-only note — Universal vs. existential quantifier in $\bar{p}_{r, \emptyset}$ (Lemma 1, `lem:area of possible positions`, `prior.tex`, fixed in `arXiv:2512.05539v3`)**:
   - In `arXiv:2512.05539v1`, the final set-builder expression for disk centers producing a non-empty leaf in the visible pixel set $a$ was written $\{p \in \mathbb{R}^2 \mid \lVert p - x \rVert \le r\;\forall x \in a\}$ rather than the union $\bigcup_{x \in a} \overline{B}(x, r) = \{p \in \mathbb{R}^2 \mid \exists x \in a,\; \lVert p - x \rVert \le r\}$. In the staged `arXiv:2512.05539v3` manuscript, this has already been corrected to $\exists x \in a$.
   - Historical v1 regression witness: `Papers.arxiv_2512_05539.discrepancy1_nonEmptyPos_universal_counterexample` ($a = \{(0, 0), (2, 0)\}$, $r = 1$, $p = (0, 0)$).
   - Main declarations (matching v3 directly): `Papers.arxiv_2512_05539.nonEmptyPos` and `Papers.arxiv_2512_05539.nonEmptyPos_eq_exists_dist_le` in [`PossiblePositions.lean`](Papers/arxiv_2512_05539/PossiblePositions.lean).

2. **Constructive radius antiderivative and interval sum (Proposition 1, `prop:constructive computation`, and Algorithm 2, `alg:prior`, `prior.tex`, `arXiv:2512.05539v3`)**:
   - **(a) Inner-product coefficient**: In $b(r; x_{ij\pm})$, the final term carries factor $2 \langle x_i, \vec{n}(\alpha_{ij}) \rangle / \lVert x_i - x_j \rVert$ rather than $\langle x_i, \vec{n}(\alpha_{ij}) \rangle / \lVert x_i - x_j \rVert$, because the proof substitutes $\sin^2\theta = 1 - \cos(2\theta)$ in place of $\sin^2\theta = \frac{1}{2}(1 - \cos(2\theta))$. Counterexample: `Papers.arxiv_2512_05539.discrepancy2a_antideriv_factor_two_counterexample`.
   - **(b) Left-endpoint indicator evaluation (`alg:prior`)**: Algorithm 2 evaluates $\delta_{v, r}$ and $c_v$ at the left critical endpoint $r_l^*$ rather than an interior point $r_{l+1/2} = (r_l + r_{l+1}) / 2 \in (r_l, r_{l+1})$, where degenerate tangencies or triple intersections can change $\delta_{v, r}$. Counterexample: `Papers.arxiv_2512_05539.discrepancy2b_left_endpoint_indicator_counterexample`.
   - **(c) Omitted full-circle branch-wrap term (`prop:constructive computation`, `alg:prior`)**: Both the singular-point sum alone and reducing each subinterval sum modulo $2\pi \log(r_{l+1} / r_l)$ drop the integer winding/branch-wrap term $2\pi m_l \log(r_{l+1} / r_l)$ from branch cuts of $\alpha_{ij} \pm \beta_{ij}(r)$ and isolated full boundary circles with zero singular points. Counterexample: `Papers.arxiv_2512_05539.discrepancy2c_omitted_wrap_term_counterexample`.
   - Repaired declarations: `Papers.arxiv_2512_05539.leafAntideriv`, `Papers.arxiv_2512_05539.integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub`, `Papers.arxiv_2512_05539.inclusionProb_constructive`, `Papers.arxiv_2512_05539.prob_leafHitNonempty_constructive`, `Papers.arxiv_2512_05539.interval_integral_possiblePos_eq_antideriv_sum_add_wrap`, `Papers.arxiv_2512_05539.algPrior`, and `Papers.arxiv_2512_05539.algPrior_eq_unorderedPrior` in [`LeafProbability.lean`](Papers/arxiv_2512_05539/LeafProbability.lean) and [`PosteriorIdealObserver.lean`](Papers/arxiv_2512_05539/PosteriorIdealObserver.lean).

3. **Unclamped first critical radius and critical-radius edge cases (Lemma 5, `lem:constant number of subcurves`, and Corollary 1, `cor:area before first cr`, `prior.tex`, `arXiv:2512.05539v3`)**:
   - **(a) Unclamped upper limit (`cor:area before first cr`)**: The pre-critical singleton integral integrates over $[r_{\min}, r_i^*]$ without clamping the upper limit at $r_{\max}$ when $r_i^* > r_{\max}$. Counterexample: `Papers.arxiv_2512_05539.discrepancy3a_unclamped_first_critical_radius_counterexample`.
   - **(b) Open vs. half-open intervals and collinear triples (`lem:constant number of subcurves`)**: Relevant intersection indicators are constant on open subintervals $(r_l, r_{l+1})$ rather than half-open intervals $[r_l, r_{l+1})$ (new intersection pairs appear or disappear at $r = r_l$), and Heron's circumradius formula for $r_{ijk}^*$ applies to non-collinear triples. Counterexample: `Papers.arxiv_2512_05539.discrepancy3b_half_open_and_collinear_heron_counterexample`.
   - Repaired declarations: `Papers.arxiv_2512_05539.firstCriticalRadius` ($\min(r_i^*, r_{\max})$) and `Papers.arxiv_2512_05539.singleton_before_first_critical_radius_integral` in [`LeafProbability.lean`](Papers/arxiv_2512_05539/LeafProbability.lean), and `Papers.arxiv_2512_05539.tripleCriticalRadius_eq_heron`, `Papers.arxiv_2512_05539.tripleCriticalRadius_of_collinear`, and `Papers.arxiv_2512_05539.relevantCircleInterBool_const_on_Ioo` in [`CriticalRadii.lean`](Papers/arxiv_2512_05539/CriticalRadii.lean).

4. **Shifted remaining-pixel index in ordered posterior factorization (Section 3.3, `sec: posterior`, `posterior.tex:32–33`, `arXiv:2512.05539v3`)**:
   - The $i$-th normalization denominator in the ordered posterior product is written $P(L_{a_{\setminus i}, i} \ne \emptyset)$ with $a_{\setminus i} = a \setminus \bigcup_{j=1}^i v_j$ (which becomes $\emptyset$ with zero probability at $i = n$) rather than $P(L_{a_{\setminus i-1}, i} \ne \emptyset)$ with $a_{\setminus i-1} = a \setminus \bigcup_{j=1}^{i-1} v_j$ (matching Theorem 1).
   - Counterexample: `Papers.arxiv_2512_05539.discrepancy4_shifted_remaining_pixels_counterexample`.
   - Repaired declaration: `Papers.arxiv_2512_05539.orderedPosterior_eq_prod` in [`PosteriorIdealObserver.lean`](Papers/arxiv_2512_05539/PosteriorIdealObserver.lean) using `Papers.arxiv_2512_05539.remainingPixels`.

5. **Zero threshold initialization in log-space MAP search (Algorithm 3, `alg:io`, `ideal_observer.tex:53, 58`, `arXiv:2512.05539v3`)**:
   - Algorithm 3 initializes $\mathrm{MAP} \gets 0$ and updates only when $\log P(m_a \mid S) > \mathrm{MAP}$, which fails to update when all partitions have strictly negative log-posterior scores (as occurs with continuous Gaussian densities or small discrete probabilities).
   - Counterexample: `Papers.arxiv_2512_05539.discrepancy5_zero_init_map_counterexample`.
   - Repaired declarations: `Papers.arxiv_2512_05539.algIoRun` and `Papers.arxiv_2512_05539.algIoRun_map_optimal` in [`PosteriorIdealObserver.lean`](Papers/arxiv_2512_05539/PosteriorIdealObserver.lean), tracking the running best partition in `Option (Finpartition a × ℝ)` initialized to `none`.

6. **Critical-radius count in Example 5 / Example 1.e (`ex1: prior subset`, `prior.tex`, `arXiv:2512.05539v3`) & historical v1 numerical check**:
   - For the 9-pixel grid $a = \{0, 1, 2\}^2$ on $[1, 2]$, the prose in `arXiv:2512.05539v3` still states "eight radii" while listing $7$ distinct critical radii $\{1, \sqrt{5}/2, 5\sqrt{2}/6, 5/4, \sqrt{2}, \sqrt{10}/2, 2\}$.
   - Historical v1-only numerical errors (`2.178`, `22.528`, `7.437e-4` in v1) were **already fixed in `arXiv:2512.05539v3`** to $2\pi \log 2 \approx 4.355$, $15.156$, and $7.438 \cdot 10^{-4}$.
   - Counterexamples: `Papers.arxiv_2512_05539.ex1_criticalRadiusSet_card_eq_seven` (exact cardinality $7$ in v3) and `Papers.arxiv_2512_05539.discrepancy6_ex1_prior_numerical_counterexample` (exact cardinality $7$, singleton integral $2\pi \log 2$, and historical v1 numerical regression check) in [`DiscrepancyCounterexamples.lean`](Papers/arxiv_2512_05539/DiscrepancyCounterexamples.lean).
