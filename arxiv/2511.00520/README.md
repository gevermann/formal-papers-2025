# Cutting plane methods with gradient-based heuristics (`arXiv:2511.00520v1`)

Lean 4 formalization of the cutting-plane and projected-gradient heuristic framework from Hòa T. Bùi and Alberto De Marchi, *Cutting plane methods with gradient-based heuristics* (`arXiv:2511.00520v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2511.00520v1`).

### 1. Section 1.1 (`main.tex` lines 97, 99): Cutting-Plane Bound Direction

- **Source text (`arXiv:2511.00520v1`, Section 1.1, lines 97 & 99)**: States that when $f$ is convex, `CP(A)` provides an *"upper bound"* for `(NDP)` (line 97) and that `θ_a` provides *"a valid upper bound"* for `(NDP)` (line 99), whereas line 116, line 121 (`\LB_{k+1} \gets \theta_{k+1}`), and Algorithm 2 consistently treat `CP(A_k)` as the **lower bound** problem.
- **Note**: For convex differentiable $f$, every tangent hyperplane `f(x_a) + ⟪∇f(x_a), x - x_a⟫` underestimates `f(x)`, so the minimum `θ` of `CP(A)` is a valid **lower bound** (`θ ≤ min_{x ∈ X} f(x)`), not an upper bound.
- **Lean counterexample & repair (`Papers/arxiv_2511_00520/Problem.lean`)**:
  - Counterexample: [`Papers.arxiv_2511_00520.exists_cuttingPlaneOptimal_lt_min_witness`](Papers/arxiv_2511_00520/Problem.lean) exhibits the `(NDP)` instance $n = 1$, $P = [0, 1]$, $X = \mathbb{Z} \cap P = \{0, 1\}$, $f(x) = x^2$, and $\mathcal{A} = \{1\}$, where $(0, -1)$ solves `CP(A)` with $\theta = -1 < 0 = \min_{x \in X} f(x)$.
  - Amended statements: [`Papers.arxiv_2511_00520.cuttingPlaneOptimal_le_of_convex`](Papers/arxiv_2511_00520/Problem.lean) (`θ ≤ f y` for all `y ∈ X`) and [`Papers.arxiv_2511_00520.isMinOn_iff_isCuttingPlaneOptimal_of_subset`](Papers/arxiv_2511_00520/Problem.lean) (equivalence when `X ⊆ A`).

### 2. Algorithm 1 (`main.tex` line 113): Termination Return Iterate

- **Source text (`arXiv:2511.00520v1`, Algorithm 1 `\label{alg:cp}`, line 113)**: Returns `x^k` when `UB_k - LB_k ≤ ε` (and line 110 initializes `UB_k ← f(x^0), LB_k ← -∞` with index `0` intended before the `for` loop).
- **Note**: At iteration `k ≥ 1`, `x^k` is the lower-bound iterate from `CP(A_{k-1})` rather than the incumbent `x_{UB}^k` achieving `UB_k = min {f(x^0), ..., f(x^k)}`. When `CP(A_{k-1})` has multiple optimal solutions for the lower-bound value `θ_k`, a tie-breaking choice `x^k` need not achieve `f(x^k) ≤ min_X f + ε` even after `UB_k - LB_k ≤ ε` holds (unlike Algorithm 2 line 210, which returns `x_{UB}^k`).
- **Lean counterexample & repair (`Papers/arxiv_2511_00520/CuttingPlane.lean`)**:
  - Counterexample: [`Papers.arxiv_2511_00520.exists_cpm_return_xLB_nonoptimal_witness`](Papers/arxiv_2511_00520/CuttingPlane.lean) constructs an `(NDP)` instance on $X = \{0, e_0\} \subseteq \{0, 1\}^2$ with $f(x) = x_0^2$, $\varepsilon = 1/2$, and $x^0 = 0$: at $k = 0$, $(e_0, 0)$ solves `CP({0})` with `UB₁ - LB₁ = 0 ≤ 1/2`, yet $f(e_0) = 1 > 0 + 1/2$, while the incumbent `x_{UB}^1 = 0` is globally optimal.
  - Amended statements: [`Papers.arxiv_2511_00520.CPMIter`](Papers/arxiv_2511_00520/CuttingPlane.lean) tracks `xUB` alongside `ub`, and [`Papers.arxiv_2511_00520.forall_selector_cpm_finite_termination`](Papers/arxiv_2511_00520/CuttingPlane.lean) proves `ε`-optimality of `(s K).xUB`.

### 3. Algorithm 1 (`main.tex` line 118): Oracle Update Iterate Index

- **Source text (`arXiv:2511.00520v1`, Algorithm 1 `\label{alg:cp}`, line 118)**: Writes `A_{k+1} ← A_k ∪ {x^k}` after solving `CP(A_k)` for `(x^{k+1}, θ_{k+1})` (line 115).
- **Note**: Adding `x^k` (which already lies in `A_k`) leaves `A_{k+1} = A_k` and stalls the cutting-plane outer approximation; the intended update adds the new lower-bound solution `x^{k+1}` (as stated in the prose at line 127 and implemented in Algorithm 2 lines 236–239).
- **Lean counterexample & repair (`Papers/arxiv_2511_00520/CuttingPlane.lean`)**:
  - Counterexample: [`Papers.arxiv_2511_00520.exists_cpm_stalled_if_insert_prev_witness`](Papers/arxiv_2511_00520/CuttingPlane.lean) constructs an `(NDP)` instance on $X = \{0, e_0\} \subseteq \mathbb{Z}^2$ with $f(x) = x_0^2$ and non-optimal $x^0 = e_0$, where `CP({e₀})` returns $x^1 = 0, \theta_1 = -1$: `insert x⁰ {x⁰} = {x⁰}` stalls, whereas `insert x¹ {x⁰}` strictly enlarges the oracle and locates the global minimum.
  - Repaired formalization: [`Papers.arxiv_2511_00520.IsCPMStep`](Papers/arxiv_2511_00520/CuttingPlane.lean) inserts `x^{k+1}` (`s'.oracle = insert xNext s.oracle`), yielding `IsCPMFiniteSeq.le_ncard` and finite termination.

### 4. Appendix B (`main.tex` line 592): Quality Ratio in Linearized Trust-Region Backtracking

- **Source text (`arXiv:2511.00520v1`, Appendix B `\label{sec:trust_region}`, line 592)**: States that backtracking in the linearized trust-region subproblem `(TR)` finds a radius `Δ_j > 0` delivering sufficient decrease *"in the sense of `\eqref{eq:PGsuffdecrease}` or `\eqref{eq:PGqualityratio}`"*.
- **Note**: Unlike Euclidean metric projection (where `\eqref{eq:PGqualityratio}` with `α > 0` and `x^{j+1} ≠ x^j` implies `\eqref{eq:PGsuffdecrease}` and hence strict objective decrease `f(x^{j+1}) < f(x^j)`), a distinct iterate `xNext ∈ trLinearStepSet` can tie at zero linear-model slope `⟪∇f(x^j), x^j - xNext⟫ = 0`, satisfying `\eqref{eq:PGqualityratio}` trivially with `f(xNext) = f(x^j)` and `f(xNext)` failing to strictly decrease. Finite termination via cardinality counting therefore requires either checking `\eqref{eq:PGsuffdecrease}` or pairing `\eqref{eq:PGqualityratio}` with strict decrease `f(x^{j+1}) < f(x^j)`.
- **Lean counterexample & repair (`Papers/arxiv_2511_00520/TrustRegion.lean`)**:
  - Counterexample: [`Papers.arxiv_2511_00520.exists_tr_qualityRatio_nondecreasing_witness`](Papers/arxiv_2511_00520/TrustRegion.lean) exhibits $A = \{0, e_1\} \subseteq \{0, 1\}^2$ and convex smooth $f(x) = x_0^2$, where `e₁` is an optimal `ℓ₁` trust-region step from `0` at radius `Δ = 1` that satisfies `SatisfiesPGQualityRatio f (1/2) 0 e₁` while violating `SatisfiesPGSuffDecrease` and having `f(e₁) = f(0)`.
  - Amended statements: [`Papers.arxiv_2511_00520.IsTRInnerFirstStop`](Papers/arxiv_2511_00520/TrustRegion.lean) pairs `SatisfiesPGQualityRatio` with `f xNext < f xPrev` in the second disjunct, supporting [`Papers.arxiv_2511_00520.forall_selector_tr_finite_termination`](Papers/arxiv_2511_00520/TrustRegion.lean).

## Source & Attribution

- **Title**: Cutting plane methods with gradient-based heuristics
- **Authors**: Hòa T. Bùi and Alberto De Marchi
- **Copyright**: Copyright © 2025 Hòa T. Bùi and Alberto De Marchi (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2511.00520`](https://arxiv.org/abs/2511.00520) (`arXiv:2511.00520v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" basis without warranties of any kind (see Section 5 of CC BY 4.0 at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2511_00520.lean`, `Papers/arxiv_2511_00520/*.lean`), together with `Papers/arxiv_2511_00520/README.md`, is an AI-generated translation and formalization of the mathematical definitions, algorithms, statements, and proofs adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundaries

- **Coverage & Boundaries**: All mathematical problem definitions, cutting-plane and projected-gradient algorithms, optimality/stationarity theory, finite-termination proofs, Section 4 benchmark problem formulations/parameters (`section4Tau0 = ⊤`, `section4_tau0_saturation`)/metrics/regularizations, and Appendices A–C of `main.tex` (`arXiv:2511.00520v1`) are formalized. Empirical computational benchmarks (Python/`HiGHS` wall-clock runtimes, `MDPLIB` `GKD-a/b/c` and Lima–Grossmann test-instance datasets, and quantile/distribution plots in Section 4 and Appendix C) are experimental evaluations outside the scope of formal proof.
- **Algorithm 2 Termination Boundary**: Universal finite termination (`K ≤ 2 * |X|`) and `ε`-optimality are proved for `CPM`, `PGM-τ`, `PGM-LB` (with monotone local search), and `PGM-τ-LB`; [`Papers.arxiv_2511_00520.exists_pgmConfig_nonterminating_witness`](Papers/arxiv_2511_00520/HybridCPM.lean) constructs a 2D convex quadratic binary `(NDP)` instance on `{0, 1}²` where plain `PGM` (`useOffset = false`, `useLBCuts = false`) cycles indefinitely.

## Module Guide

| Paper Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 `(NDP)`, Sec. 1.1 `CP(A)`, Sec. 3.1 `C_{A,UB}`, Sec. 3.2, Fig. 1 | [`Problem.lean`](Papers/arxiv_2511_00520/Problem.lean) | `intLattice`, `discreteFeasibleSet`, `exists_isMinOn_ndp`, `IsCuttingPlaneOptimal`, `cuttingPlaneOptimal_le_of_convex`, `isMinOn_iff_isCuttingPlaneOptimal_of_subset`, `cutSet`, `exists_pos_offset_inter_cutSet_nonempty`, `tangentLinearization_le_of_ordered` |
| Sec. 2 `Π_A`, Alg. 3 (`PGM`), Thm. 2.1, App. A | [`ProjectedGradient.lean`](Papers/arxiv_2511_00520/ProjectedGradient.lean) | `metricProjSet`, `mem_metricProjSet_iff_isMinOn_binary`, `SatisfiesPGSuffDecrease`, `SatisfiesPGQualityRatio`, `IsPGMCritical`, `IsPGMStationary`, `IsPGMCritical.isPGMStationary`, `forall_selector_pgm_finite_exact_termination`, `exists_pgm_finite_exact_termination` |
| Sec. 1.1 Alg. 1 (`CPM`), Tab. 1, Sec. 3.1–3.2, Alg. 2 steps | [`CuttingPlane.lean`](Papers/arxiv_2511_00520/CuttingPlane.lean) | `IsCPMStep`, `forall_selector_cpm_finite_termination`, `SolverConfig`, `ShouldAddLBCut`, `IsOffsetSelected`, `IsHybridCPMStepWith`, `IsHybridCPMStep`, `isHybridCPMStep_cpmConfig_iff`, `IsHybridCPMFiniteSeq.eps_optimal` |
| App. B Linearized `ℓ₁`/`ℓ_∞` Trust-Region Local Method | [`TrustRegion.lean`](Papers/arxiv_2511_00520/TrustRegion.lean) | `l1Norm`, `linftyNorm`, `isConvexPolyhedron_trL1Ball`, `isConvexPolyhedron_trLInftyBall`, `trLinearStepSet`, `IsTRCritical`, `forall_selector_tr_finite_termination`, `exists_tr_l1_finite_termination`, `exists_tr_linfty_finite_termination` |
| Alg. 2 Global Finite Termination & Alg. 3 Coupling | [`HybridCPM.lean`](Papers/arxiv_2511_00520/HybridCPM.lean) | `hybridPotential`, `IsHybridCPMFiniteSeq.le_two_mul_ncard`, `forall_selector_hybridCPM_finite_termination`, `metricProjSet_eq_singleton_of_finite`, `exists_hybridCPM_finite_termination`, `forall_selector_hybridCPM_pgm_finite_termination`, `exists_pgmConfig_nonterminating_witness` |
| Sec. 4 Parameters, Residue Profiles, CBQP/MDP, Sec. 4.3 Regularization, App. C Overlap | [`Benchmarks.lean`](Papers/arxiv_2511_00520/Benchmarks.lean) | `IsPGMQualityFiniteSeq`, `forall_selector_pgm_qualityRatio_finite_exact_termination`, `residueProfile`, `hybridUBTrace`, `residueDistribution`, `cardBinarySet`, `quadFormObj`, `quadFormReg`, `posSemidef_add_smul_one_of_row_dom`, `convexOn_quadFormReg_of_row_dom`, `exists_cbqp_regularized_hybridCPM_pgm_witness`, `isHybridCPMFiniteSeq_pgmLB_of_not_shouldAddLBCut` |
