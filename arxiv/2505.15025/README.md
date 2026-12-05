# Inverse Optimization via Learning Feasible Regions (`arXiv:2505.15025v1`)

Lean 4 formalization of the mathematical theory, reformulations, smoothing analysis, and power
network optimization models in *Inverse Optimization via Learning Feasible Regions* by Ke Ren,
Peyman Mohajerin Esfahani, and Angelos Georghiou (`arXiv:2505.15025v1`, May 21, 2025).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
`ICML_2025_CameraReady.tex` (*Inverse Optimization via Learning
Feasible Regions* by Ke Ren, Peyman Mohajerin Esfahani, and Angelos Georghiou, `arXiv:2505.15025v1`,
May 21, 2025). Each note pairs a compiling counterexample on the intended mathematical carriers with
a amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Compactness / Recession Condition in the Scalar-Scaling Convex Reformulation

- **Source location**: Section 3.3, Proposition 3.7 (*Tractable convex reformulation*) and equation
  `(11)` (`convex:predictability`, `ICML_2025_CameraReady.tex`, lines 544–561).
- **Note**: Under `A_θ(s) = α I` with `α ∈ ℝ₊`, the change of variables
  `ζ_i = α z_i` relaxes `H z_i - h ∈ K` to `H ζ_i - α h ∈ K` over `α ≥ 0`. The derivation notes
  that when `α = 0` one obtains `ζ_i = α z_i = 0`; however, at `α = 0` the homogenized constraint
  `H ζ_i - 0 · h ∈ K` only restricts `ζ_i` to the recession cone `{ζ | H ζ ∈ K}` of the primitive
  set `Z = {z | H z - h ∈ K}`. When `Z` is unbounded with a nonzero recession vector, `α = 0`
  permits arbitrary nonzero shifts `ζ_i` in `x_i + γ_i = ζ_i + b_θ(s_i)` whereas the unreformulated
  feasible set `0 · Z + b_θ(s_i) = {b_θ(s_i)}` collapses to a singleton.
- **Counterexample & repair (`ConvexReformulation.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_convex_predictability_unbounded_disproof`: on `Z = [1, ∞) ⊆ ℝ`
    (`H = [1]`, `h = [1]`, `K = ℝ₊`), `c = -1`, and two observations `x_0 = 0, x_1 = 10`, the
    homogenized convex program achieves `convexPredOptVal = 0` at `α = 0` via `ζ_0 = 0, ζ_1 = 10`,
    whereas `scalarErmPredOptVal = 5`.
  - `Papers.arxiv_2505_15025.convexPredSampleFeasible_iff_predReform_of_pos`,
    `Papers.arxiv_2505_15025.convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact`,
    `Papers.arxiv_2505_15025.convexPredOptVal_eq_scalarErmPredOptVal_conic_compact`, and
    `Papers.arxiv_2505_15025.convexPredOptVal_eq_scalarErmPredOptVal_socUnitBall`: prove exact
    equivalence unconditionally for `0 < α`, and across all `α ≥ 0` whenever `Z` is compact (which
    forces `{ζ | H ζ ∈ K} = {0}`), including unconditionally on the second-order-cone unit ball.

---

### 2. Lower-Dimensional Optimal Faces in Discrete vs. Continuous Simplex Primitive Sets

- **Source location**: Section 3.3, Observation (*Discrete vs. continuous primitive sets*,
  `ICML_2025_CameraReady.tex`, lines 566–568) and Appendix D proof commentary (line 867).
- **Note**: Comparing the binary vertex set `Z_1 = {z ∈ {0, 1}^p | eᵀ z = 1}` and
  the continuous simplex `Z_2 = {z ∈ [0, 1]^p | eᵀ z = 1}`, the observation states that the two
  predictability training programs share the same optimal value whenever `c(s)ᵀ A_{θ*}(s)` is not
  parallel to any facet of `Z_2`. For `p ≥ 4`, the `(p - 2)`-dimensional facets of `Δ_{p - 1}` do
  not exhaust its positive-dimensional faces: an objective vector can fail to be constant on every
  facet (and have nonzero inner product with every facet's relative normal) while still attaining
  its minimum along a 1-dimensional edge `conv{e_j, e_k}`, allowing interior edge points to achieve
  zero continuous-simplex loss that no discrete vertex set can match.
- **Counterexample & repair (`SimplexMILP.lean`)**:
  - `Papers.arxiv_2505_15025.obs_facet_parallel_counterexample`: for `p = 4`, `n = 2`,
    `c = (1, 0)`, and `A = [[1, 1, 2, 3], [0, 1, 0, 0]]`, the induced simplex cost
    `w = Aᵀ c = (1, 1, 2, 3)` is non-constant on all four 2-dimensional facets of `Δ_3` and
    satisfies `4 w_j ≠ ∑_k w_k` for every `j`, yet `ermPredOptVal` is `0` on
    `Optimization.stdSimplex (Fin 4)` and at least `1 / 20` on `binSimplexSet 4` across 5 samples
    on the optimal edge.
  - `Papers.arxiv_2505_15025.ermPredOptVal_contSimplex_le_binSimplex` and
    `Papers.arxiv_2505_15025.ermPredOptVal_binSimplex_eq_contSimplex_of_uniqueVertex`: establish
    the unconditional inequality `V_cont ≤ V_bin` and exact equality whenever `c(s_i)ᵀ A_{θ*}(s_i)`
    has a unique minimizing vertex at each training sample.

---

### 3. Dual Inequality Sign in the Simplex MILP Reformulation

- **Source location**: Appendix D, Proposition D.1 (`prop:milp`) and equation `(20)`
  (`reform:bilinear1`, `ICML_2025_CameraReady.tex`, lines 824–837).
- **Note**: Dualizing `min_{z ≥ 0, eᵀ z = 1} c(s)ᵀ (A_θ(s) z + b_θ(s))` introduces
  a scalar multiplier `λ ∈ ℝ` for `eᵀ z = 1` and requires the dual inequality
  `c(s)ᵀ A_θ(s) + λ eᵀ ≥ 0` componentwise (arising from `z ≥ 0`). Equation `(20)` (`reform:bilinear1`)
  writes the equality `c(s)ᵀ A_θ(s) + λ eᵀ = 0`, which is infeasible whenever `c(s)ᵀ A_θ(s)` has two
  distinct coordinates.
- **Counterexample & repair (`SimplexMILP.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_prop_milp_eq_disproof`: for `n = 1, p = 2`, `A = [[0, 1]]`,
    `b = 0`, `c = 1`, and optimal observation `x = 0`, the true binary-simplex predictability loss
    is `0` while `origSimplexMILPOptVal` equals `⊤` (infeasible).
  - `Papers.arxiv_2505_15025.repairedSimplexMILPOptVal_eq_conicPredLoss_binSimplex` and
    `Papers.arxiv_2505_15025.repairedSimplexMILPErmOptVal_eq_ermPredOptVal_binSimplex`: prove
    exact pointwise and empirical-risk equivalence for all `p > 0` with `0 ≤ (Aᵀ c)_j + λ`.

---

### 4. Pointwise vs. Empirical Monotonicity and Penalty Updates in Convergence Analysis

- **Source location**: Section 3.2, Proposition 3.6 (`prop_convergence`, `ICML_2025_CameraReady.tex`,
  lines 519–520) and Appendix C proof (`ICML_2025_CameraReady.tex`, lines 816–820).
- **Note**: Proposition 3.6 (`prop_convergence`) states that for any pair `(x, s)`,
  `ℓ_{θ^t}(x, s) ≥ ℓ_{θ^{t+1}}(x, s) ≥ 0` along the iterates of Algorithm 1 and Algorithm 2. First,
  Armijo line search and coordinate minimization decrease the empirical average training objective
  `(1 / N) ∑_{i=1}^N ℓ_θ(x_i, s_i)` rather than every individual pair `(x, s)`. Second, Algorithm 2
  periodically doubles the penalty weights `(ε_1, ε_2)` starting from `(1, 1)`, which increases the
  penalized smoothed objective whenever the corresponding slack residuals are nonzero.
- **Counterexamples & repair (`SmoothedAlgorithms.lean` and `SmoothingAndConvergence.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_prop_convergence_pointwise_disproof`: on `Z = [0, 1]` with
    `c(s) = s`, `N = 8` training samples (`4` at `(0, 1)`, `3` at `(0, 2)`, and `1` at `(3, -1)`),
    exact global `(b_0, b_1)`-minimization attains the unique global minimizer `(b_0, b_1) = (0, 0)`
    across `|a_0 - 2| < 1/2, |a_1| < 1/2`. Starting from `(a_0, a_1) = (2, 0)`, the joint Armijo
    gradient updates `algVanillaStepA0 (1 / 8)` and `algVanillaStepA1 (1 / 8)` produce
    `(17 / 8, -1 / 8)` and strictly decrease the empirical training risk from `1 / 8` to `3 / 32`
    (valid for every Armijo factor `σ ≤ 1`), while `(b_0, b_1) = (0, 0)` remains the unique global
    `(b_0, b_1)`-minimizer, yet the pointwise predictability loss at `(xEval, sEval) = (2, -1)`
    strictly increases from `0` to `1 / 4`.
  - `Papers.arxiv_2505_15025.erratum_alg2_adaptive_eps_nonmonotone`: on `n = 1, l = 2, p = 1,
    K = 0, N = 2` with `Z = [0, 100]`, `c = 1`, `xData = ![0, 200]`, and stationary slack change
    `0`, `algSmoothPenaltyStep 1 1 0 0` doubles Algorithm 2's initial penalty weights `(1, 1)` to
    `(2, 2)` and strictly increases `smoothedPredOptVal` from `2` to `4`.
  - `Papers.arxiv_2505_15025.alg_empirical_monotone_convergent`,
    `Papers.arxiv_2505_15025.ermPredLoss_coordinate_monotone_convergent`,
    `Papers.arxiv_2505_15025.ermSuboptLossWith_coordinate_monotone_convergent`, and
    `Papers.arxiv_2505_15025.smoothedPred_coordinate_monotone_convergent`: prove monotone decrease
    and convergence to a nonnegative limit for the empirical training objectives under nonincreasing
    coordinate updates (with fixed penalty weights `(ε_1, ε_2)` in the smoothed case).

---

### 5. Operator-Norm, Strong-Convexity, and Prox-Diameter Scaling in Nesterov Smoothing

- **Source location**: Appendix E, Definition E.1 (`def:Nesterov smoothing`,
  `ICML_2025_CameraReady.tex`, lines 875–879).
- **Note**: For `J(x) = max_{y ∈ Y} {⟪A x + b, y⟫ - φ(y)}` smoothed by a
  `σ`-strongly convex prox-function `d` (`min_{y ∈ Y} d(y) = 0`) on a compact convex set `Y`, the
  text states that `J_ε` has `1 / ε`-Lipschitz gradient and satisfies `J_ε(x) ≤ J(x) ≤ J_ε(x) + ε / 2`.
  In general (cf. Nesterov 2005), the gradient Lipschitz constant scales as `‖A‖² / (ε σ)` and the
  uniform upper gap scales as `ε max_{y ∈ Y} d(y)`.
- **Counterexample & repair (`NesterovSmoothing.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_nesterov_smoothing_constants_disproof`: on `ℝ` with
    `Y = [-2, 2]`, `A = 2 · id`, `b = 0`, `φ = 0`, `d(y) = y² / 2` (`σ = 1`, `min_Y d = d 0 = 0`),
    and `ε = 1`, both unscaled bounds fail (`J(1/2) - J_1(1/2) = 3/2 > 1/2` and
    `|J_1'(1/2) - J_1'(0)| = 2 > 1/2`).
  - `Papers.arxiv_2505_15025.nesterovSmooth_sandwich` and
    `Papers.arxiv_2505_15025.hasGradientAt_and_lipschitz_grad_nesterovSmooth`: prove the exact
    sandwich `J_ε(x) ≤ J(x) ≤ J_ε(x) + ε D` (`D = max_{y ∈ Y} d(y)`) and `‖A‖² / (ε σ)`-Lipschitz
    Fréchet/Hilbert gradient on arbitrary real Hilbert spaces.

---

### 6. Norm Exponent in the Smoothed Predictability Derivation

- **Source location**: Appendix E, equations `(25)`–`(26)` (`J_eps` and `pred_smooth`,
  `ICML_2025_CameraReady.tex`, lines 902–913).
- **Note**: Evaluating `J_ε(θ, Z)` yields
  `∑_{i=1}^N ((1 / (2 ε)) ‖x_i - (A_θ(s_i) z_i + b_θ(s_i))‖² - (1 / (2 ε)) ‖γ_i‖²)`. Equation
  `(26)` (`pred_smooth`) combines this quadratic `- (1 / (2 ε)) ‖γ_i‖²` term with the unsquared
  predictability objective `(1 / N) ∑_{i=1}^N ‖γ_i‖` and writes `((1 / N) - 1 / (2 ε)) ‖γ_i‖`,
  claiming cancellation at `ε = N / 2`. Exact cancellation at `ε = N / 2` holds when the
  predictability objective uses squared norms `(1 / N) ∑_{i=1}^N ‖γ_i‖²`.
- **Counterexample & repair (`NesterovSmoothing.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_pred_smooth_linear_norm_disproof`: for `N = 2` and
    `ε = N / 2 = 1` with `x_i = A_θ(s_i) z_i + b_θ(s_i) = 0`, `(1 / 2) ∑ ‖γ_i‖ + J_1` equals
    `(1 / 2) ∑ (‖γ_i‖ - ‖γ_i‖²)`, which evaluates to `-6` at `γ_i = (3)` and is unbounded below.
  - `Papers.arxiv_2505_15025.smoothedEqLagrangian_eq` and
    `Papers.arxiv_2505_15025.squared_predSmooth_eq_at_half_N`: prove the closed form of `J_ε` and
    exact `γ_i`-cancellation for squared predictability loss `(1 / N) ∑ ‖γ_i‖²` at `ε = N / 2`.

---

### 7. Dual Box-Constraint Sign in the Problem 2 Power-Flow MILP

- **Source location**: Appendix G, equation `(29)` (`refor:flow`,
  `ICML_2025_CameraReady.tex`, line 1053).
- **Note**: Dualizing the forward flow LP over `z` with `H z - h ≥ 0` (dual
  multiplier `λ_i ≥ 0`) and `G (A z + s_i^demand) - g ≥ 0` (i.e., `G A z ≥ g - G s_i^demand`, dual
  multiplier `β_i ≥ 0`) yields optimal value `c_iᵀ s_i^demand + λ_iᵀ h + β_iᵀ (g - G s_i^demand)`,
  so zero suboptimality requires
  `c_iᵀ (x_i + γ_i) - c_iᵀ s_i^demand - λ_iᵀ h - β_iᵀ g + β_iᵀ G s_i^demand ≤ 0`. Equation
  `(29)` (`refor:flow`) reverses the two `β_i` signs to `+ β_iᵀ g - β_iᵀ G s_i^demand ≤ 0`; since
  `g ≤ 0` and `G s_i^demand ≤ 0` inside `[0, 3.5]^5`, scaling `β_i ≥ 0` makes `+ β_iᵀ g ≤ 0`
  arbitrarily negative and allows zero-loss solutions on suboptimal observations.
- **Counterexamples & repair (`PowerNetwork.lean`)**:
  - `Papers.arxiv_2505_15025.erratum_refor_flow_disproof`,
    `Papers.arxiv_2505_15025.erratum_refor_flow_disproof_posCost`, and
    `Papers.arxiv_2505_15025.erratum_refor_flow_disproof_section4Boxes`: construct explicit
    counterexamples—including under all standing Section 4 5-bus benchmark bounds simultaneously
    (`fBar = 3.5`, `demand ∈ fiveBusTrainingDemandBox`, generator costs in `fiveBusTrainingCostBox`,
    `xObs ∈ [0, 3.5]^5`, and the 10-column `K_5` incidence matrix)—where `origFlowMILPOptVal = 0`
    while both `problem2PredSqOptVal` and `repairedFlowMILPOptVal` are at least `9 / 11`.
  - `Papers.arxiv_2505_15025.isProblem2ForwardOptimal_iff_exists_repairedFlowMILPSampleFeasible`
    and `Papers.arxiv_2505_15025.repairedFlowMILPOptVal_eq_problem2PredSqOptVal`: prove exact
    samplewise and empirical squared-loss equivalence for the sign-corrected MILP formulation.

---

**Additional regularity & convention clarifications**:
- In Section 2 (Proposition 2.1, `prop:full`), `suboptLoss = 0 ↔ x ∈ argmin` holds unconditionally
  for `p ≥ 1`, while `predLoss = 0 ↔ x ∈ argmin` requires closedness of `forwardArgmin` (implied
  by lower semicontinuity of `f` and `g`).
- In Section 3 (Example 3.2, `example1`), the unconstrained minimizer of `xᵀ Q x + s aᵀ x` for
  symmetric positive-definite `Q` is `-(1 / 2) Q⁻¹ a s` (differing by `-1 / 2` from `Q⁻¹ A s`),
  which remains linear in `s`; `not_exists_quadCost_minimizer_matching_twoGenPolicy` proves the
  impossibility on any convex feasible set without relying on unconstrained interiority.
- In Section 3.1 (Theorem 3.3, `thm:convex`) and Appendix B (Lemma B.1, `lemma:reformulation`),
  standard strong-duality regularity (`Nonempty` in the polyhedral case; primal Slater regularity and
  closed image / compactness in the general proper-cone case) is stated explicitly.

## Source & Attribution

- **Title**: *Inverse Optimization via Learning Feasible Regions*
- **Author(s)**: Ke Ren, Peyman Mohajerin Esfahani, Angelos Georghiou
- **Copyright**: Copyright © 2025 Ke Ren, Peyman Mohajerin Esfahani, Angelos Georghiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15025 (`arXiv:2505.15025v1` / `arXiv:2505.15025`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & Axioms**: Every declaration is defined inside `namespace Papers.arxiv_2505_15025`
  and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
  custom axioms, external megatheorems, or open-conjecture hypotheses.
- **Mathematical Coverage**: Covers the compiled mathematical definitions, lemmas, propositions,
  theorems, remarks, analytical update operators for Algorithms 1 and 2, analytical examples, and
  benchmark optimization programs in `ICML_2025_CameraReady.tex`
  (`arXiv:2505.15025v1`). Where a compiled statement requires a regularity, sign, or scaling
  adjustment, we prove both a concrete counterexample to the literal formulation and the repaired
  theorem under sharp hypotheses; see `## Formalization Notes`.
- **Empirical & Illustrative Material Outside Theorem Scope**: Numerical solver runtime and test
  loss tables (Tables 1–5) and figure graphics omitted from the arXiv e-print source archive
  (`LossFunctions1.pdf`, `LossFunctions2a.pdf`, `LossFunctions2b.pdf`, `PowerNetwork2.pdf`,
  `14bus.pdf`, `noisy200.png`, `comparison_smoothing.png`, `plot_evolution.png`) are empirical or
  illustrative assets outside mathematical theorem scope. For the 5-bus and IEEE 14-bus benchmarks
  in Section 4 and Appendix F, concrete directed network topologies matching all tabulated
  generator, line-capacity, demand-box, and cost-box specifications are constructed and proved
  feasible over their entire training demand boxes.

## Module Map

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `LossFunctions.lean` | Section 2 (`sec:loss`, `sec:perf`), Proposition 2.1 (`prop:full`), Appendix A | `forwardFeasible`, `forwardOptVal`, `forwardArgmin`, `suboptimalityFn`, `predLoss`, `suboptLoss`, `suboptLoss_eq_zero_iff`, `predLoss_eq_zero_iff_mem_closure`, `isClosed_forwardArgmin`, `predLoss_eq_zero_iff`, `empiricalRisk`, `truePredLoss`, `trueSuboptLoss`, `truePredLoss_eq_recovered_predLoss_of_unique` |
| `HypothesisClass.lean` | Section 3 (`hypothesis`), Remark 3.1 (`rem:primitive`), Example 3.2 (`example1`) | `conicPrimitiveSet`, `conicConstraint`, `affineMatrixParam`, `affineVecParam`, `finSecondOrderCone`, `conicPrimitiveSet_socUnitBall_eq_closedBall`, `exists_slater_socUnitBall`, `twoGenPolicy`, `twoGen_exact_recovery`, `not_exists_quadCost_minimizer_matching_twoGenPolicy` |
| `ExactReformulation.lean` | Section 3.1 (`thm:convex`, `predictability_problem`, `suboptimality_problem`), Appendix B (`lemma:reformulation`) | `linearSubopt`, `conicPredLoss`, `conicSuboptLossWith`, `suboptGap_reform_polyhedral`, `predSubopt_reform_polyhedral`, `suboptGap_reform_conic`, `predSubopt_reform_conic`, `PredReformFeasible`, `SuboptReformFeasible`, `thm_convex_polyhedral`, `thm_convex_conic`, `thm_convex_socUnitBall` |
| `ConvexReformulation.lean` | Section 3.3 (`convex:predictability`), Appendix H.1 (`synthe:model1`) | `ConvexPredSampleFeasible`, `convex_convexPredTupleSet`, `convexOn_convexPredObj`, `convexPredOptVal_eq_scalarErmPredOptVal_polyhedral_compact`, `convexPredOptVal_eq_scalarErmPredOptVal_conic_compact`, `convexPredOptVal_eq_scalarErmPredOptVal_socUnitBall`, `convexPredOptVal_zero_of_exact_scaled_data`, `erratum_convex_predictability_unbounded_disproof` |
| `SimplexMILP.lean` | Section 3.3 (Discrete vs. Continuous Observation & McCormick envelopes), Appendix D (Proposition D.1 `prop:milp`, eq. `(20)` `reform:bilinear1`) | `binSimplexSet`, `linearSubopt_binSimplexSet_eq_contSimplexSet`, `ermPredOptVal_contSimplex_le_binSimplex`, `ermPredOptVal_binSimplex_eq_contSimplex_of_uniqueVertex`, `obs_facet_parallel_counterexample`, `repairedSimplexMILPOptVal_eq_conicPredLoss_binSimplex`, `erratum_prop_milp_eq_disproof`, `matrix_mul_binSimplex_mccormick_iff`, `binaryMatrix_mul_box_mccormick_iff`, `ternaryMatrix_mul_box_mccormick_iff` |
| `NesterovSmoothing.lean` | Appendix E (`app:smoothing`, Definition E.1 `def:Nesterov smoothing`, `J`, `predictability_problem_J`, eqs. `(25)`–`(26)` `J_eps`, `pred_smooth`) | `maxLinearConjugate`, `nesterovSmooth`, `nesterovSmooth_sandwich`, `exists_lipschitz_argmax_nesterovSmooth`, `hasGradientAt_and_lipschitz_grad_nesterovSmooth`, `eqConstraintLagrangian`, `predPenalizedOptVal`, `predictability_problem_J_eq_reformPredOptVal`, `smoothedEqLagrangian_eq`, `squared_predSmooth_eq_at_half_N`, `erratum_nesterov_smoothing_constants_disproof`, `erratum_pred_smooth_linear_norm_disproof` |
| `SmoothedAlgorithms.lean` | Sections 3.1–3.2 (`alg:vanilla`, `smoothed_formulation`, `Alg:smooth`), Appendix E (`Section_adaptive_smoothing`, `smoothed_formulation1`) | `predLagrangian`, `predMatrixGrad`, `hasFDerivAt_predLagrangian_A0`, `hasFDerivAt_predLagrangian_A1`, `algVanillaStepA0`, `algVanillaStepA1`, `SmoothedPredSampleFeasible`, `smoothedPredOptVal`, `smoothedPredEmpiricalObj`, `SmoothedSuboptSampleFeasible`, `smoothedSuboptOptValWith`, `smoothedPredOptVal_le_reformPredOptVal`, `smoothedSuboptOptValWith_le_reformSuboptOptValWith`, `algSmoothPenaltyStep` |
| `SmoothingAndConvergence.lean` | Section 3.2 (Proposition 3.6 `prop_convergence`), Appendix C (convergence proof) | `exists_armijo_step_of_hasGradientAt`, `alg_empirical_monotone_convergent`, `ermPredLoss_coordinate_monotone_convergent`, `ermSuboptLossWith_coordinate_monotone_convergent`, `smoothedPred_coordinate_monotone_convergent`, `erratum_prop_convergence_pointwise_disproof`, `erratum_alg2_adaptive_eps_nonmonotone` |
| `PowerNetwork.lean` | Section 4 (`app:model`, `learningnetwork`), Appendix F (`app:ieee14`), Appendix G (`app:flow`, eq. `(29)` `refor:flow`) | `PowerNetworkTopology`, `isPowerFlowFeasible`, `exists_isPowerFlowOptimal_of_feasible`, `exists_isPowerFlowFeasible_fiveBus_of_mem_box`, `exists_isPowerFlowFeasible_ieee14_of_mem_box`, `isProblem2ForwardOptimal_iff_mem_forwardArgmin`, `repairedFlowMILPOptVal_eq_problem2PredSqOptVal`, `repairedFlowMILPSampleFeasible_mccormick_iff`, `erratum_refor_flow_disproof_section4Boxes` |

## Upstream Foundations Reused

- **Conic & Linear Programming Duality**: `ProperCone`, `ProperCone.nonnegOrthant`,
  `ProperCone.secondOrderCone`, `ProperCone.innerDual`, `ProperCone.prodLp`,
  `ProperCone.HasPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal`,
  `LinearMap.isClosed_image_nonneg`, and
  `LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible`.
- **Simplex Geometry, Nonsmooth Envelope Calculus & Line Search**: `Optimization.stdSimplex`,
  `Optimization.isCompact_stdSimplex`, `Optimization.existsUnique_isMaxOn_of_strongConcaveOn`,
  `Optimization.hasGradientAt_sSup_of_isMaxOn`, `Matrix.frobeniusReInnerCLM`, and
  `Optimization.exists_armijo_backtrack_of_hasDerivWithinAt`.
- **Mixed-Integer Linearization & Network Incidence**: `UnitCommitment.IsBinaryMatrix`,
  `ElectricalNetwork.directedIncidenceMatrix`, and `ElectricalNetwork.assignmentMatrix`.
