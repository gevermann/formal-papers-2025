# Learning Based Convex Approximation for Constrained Parametric Optimization

Lean 4 formalization of the mathematical definitions, algorithms, theorems, proofs, and analytical
benchmark formulations in Kang Liu, Wei Peng, and Jianchen Hu, *"Learning based convex
approximation for constrained parametric optimization"* (`arXiv:2505.04037v1`).

## Formalization Notes

The notes below record five mathematical statement and proof discrepancies encountered while formalizing
the compiled source `neurips_2025.tex` of Kang Liu, Wei Peng, and
Jianchen Hu, *"Learning based convex approximation for constrained parametric optimization"*
(`arXiv:2505.04037v1`). Each note is paired with a compiling counterexample in
`namespace Papers.arxiv_2505_04037` satisfying the standing regularity assumptions of the paper,
together with the corresponding sharp theorem(s) proved under standard Lean axioms.

---

### 1. Nonconvex Uniform Approximation Step in the Proof of Theorem A.5

- **Source location**: Appendix A.1.1, Theorem A.5 (`\label{thm:icnn_accuracy_app}`, lines
  600–625, specifically lines 611–614; also summarized in Section 5.1, line 384).
- **Statement / proof note**: Theorem A.5 states that under Assumptions A.1–A.3 (nonempty compact
  feasible region, $C^1$ objective and constraints, and LICQ/MFCQ), for every $\epsilon > 0$ there
  exist ICNN parameters $\theta$ such that a minimizer $y_k \in \arg\min_{y \in \mathcal{Y}}
  f_\theta(y)$ satisfies $L_\rho(y_k; x, \mu, \lambda) \le \min_{y \in \mathcal{Y}} L_\rho(y; x,
  \mu, \lambda) + \epsilon$. The proof (lines 611–614) invokes uniform approximation
  $\sup_{y \in \mathcal{Y}} \lvert L_\rho(y) - f_\theta(y) \rvert \le \epsilon / 2$ for arbitrary
  continuous $L_\rho$ on $\mathcal{Y}$. Because every nonnegative-weight ReLU ICNN is convex in its
  input (Section 4.2), uniform approximation within
  $\epsilon / 2$ fails whenever $L_\rho$ is nonconvex on $\mathcal{Y}$.
- **Counterexample**: `nonconvexConcave1DProgram` and
  `counterexample_nonconvex_augLagrangian_uniform_approx`
  (`Papers/arxiv_2505_04037/InnerApproximationAndRelu.lean`) define the smooth 1D program
  $\min_{y_0 \in [-1, 1]} (-y_0^2)$ subject to $y_0^2 - 1 \le 0$, prove `HasCompactFeasible`,
  `HasSmoothFunctions`, `HasLICQOnFeasible`, and `HasMFCQOnFeasible`, and show that at $\rho = 1$,
  $\mu = 0$ no nonnegative-weight ReLU `Ficnn` of any depth or width achieves uniform error
  $< 1 / 2$ on $\mathcal{Y}$ against either `alnAugLagrangian` or `classicalAugLagrangian`.
- **Formalized resolution**: The conclusion of Theorem A.5 holds unconditionally without convexity
  of $L_\rho$ by centering a width-$1$ nonnegative-weight ReLU `Ficnn` (`pointInfNormFicnn yStar`)
  at a compact-domain minimizer $y^*$ of $L_\rho$, proved in `exists_ficnn_exact_min_aln`,
  `exists_ficnn_exact_min_classical`, `exists_ficnn_inner_approx_aln`, and
  `exists_ficnn_inner_approx_classical`. In addition, when $L_\rho$ is convex on the convex compact
  domain $\mathcal{Y}$, the paper's uniform $\epsilon / 2$ proof path holds verbatim via
  `exists_ficnn_uniform_and_inner_approx_of_convexOn`, `exists_ficnn_uniform_and_inner_approx_aln`,
  and `exists_ficnn_uniform_and_inner_approx_classical`.

---

### 2. Penalty Enforcement, Interior Stationarity, and Multiplier Pairing in Theorems 5.4 and A.6

- **Source location**: Section 5.1, Theorem 5.4 (`\label{thm:aln_to_kkt_main}`, lines
  377–388) and Appendix A.1.2, Theorem A.6 (`\label{thm:inexact_alm_app}`, lines 632–682,
  specifically Condition 2 on line 639 and Step 3 on lines 663–670).
- **Statement / proof notes**:
  1. *Penalty schedule*: Condition 2 of Theorem A.6 writes $\rho^{k+1} \ge \rho^k > 0$ (and
     Algorithm 1 caps $\rho^k$ at $\rho_{\max}$ in `\label{eq:rho_update}`). If $\rho^k$ remains
     bounded without constraint violations tending to zero, an ALM sequence can oscillate outside
     the feasible set without approaching any KKT point.
  2. *Boundary minimization vs. unconstrained gradient*: Step 3 (lines 663–665) passes from
     $L_{\rho^k}(y^{k+1}, \mu^k, \lambda^k) \le \min_{y \in \mathcal{Y}} L_{\rho^k}(y, \mu^k,
     \lambda^k) + \epsilon_k$ ($\epsilon_k \to 0$) to $\lVert \nabla_y L_{\rho^k}(y^{k+1}, \mu^k,
     \lambda^k) \rVert \to 0$ and unscoped KKT stationarity (without normal-cone terms for
     $\partial \mathcal{Y}$). When $y^{k+1}$ lies on the boundary of $\mathcal{Y}$, even an exact
     minimizer ($\epsilon_k = 0$) can have $\lVert \nabla_y L_{\rho^k}(y^{k+1}) \rVert = 1$; also,
     as noted on line 670, stationarity pairs $y^{k+1}$ with the updated multipliers
     $(\mu^{k+1}, \lambda^{k+1})$.
- **Counterexamples**: In `Papers/arxiv_2505_04037/ReluKktAndMainConvergence.lean`:
  - `constantPenalty1DProgram` and `counterexample_constant_penalty_inexact_alm` verify all standing
    assumptions (`HasCompactFeasible`, `HasSmoothFunctions`, `HasLICQOnFeasible`,
    `HasMFCQOnFeasible`) on $\mathcal{Y} = [-2, 2]$ for $f(y) = \tfrac{1}{4} y_0^4 - \tfrac{3}{4}
    y_0^2$ subject to $y_0 = 0$, and construct an exact-minimization ALM trajectory with
    $\rho^k \equiv 1$ and $\lambda^k = (-1)^{k+1} / 2$ alternating between strictly interior points
    $y^{k+1} = (-1)^k \in \mathrm{int}(\mathcal{Y})$ satisfying exact stationarity $\nabla_y
    L_{\rho^k}(y^{k+1}, \lambda^k) = 0$, whose limit points $\pm 1$ are infeasible and admit no KKT
    multipliers.
  - `boundaryLinear1DProgram` and `counterexample_boundary_value_min_nonzero_grad` verify all
    standing assumptions on $\mathcal{Y} = [0, 1]$ for $f(y) = y_0$ with $\rho^k = k + 1 \to
    +\infty$, where $y^{k+1} = 0$ is the exact global minimizer on $\mathcal{Y}$ with zero
    constraint violation, yet $\lVert \nabla L_{\rho^k}(0) \rVert = 1$ for every $k$ and $0$ is not
    an unconstrained KKT stationary point.
- **Formalized resolution**:
  - `tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped`
    (`Papers/arxiv_2505_04037/InexactAlmConvergence.lean`) proves that the uncapped geometric
    schedule automatically enforces the dichotomy $\rho^k \to +\infty \lor \nu_k \to 0$.
  - `norm_grad_le_sqrt_two_mul_lip_eps` proves that at interior iterates at distance
    $> \sqrt{2 \epsilon_k / M_k}$ from $\mathcal{Y}^c$, $\epsilon_k$-value optimality of an
    augmented Lagrangian whose gradient is $M_k$-Lipschitz on $\mathcal{Y}$ implies
    $\lVert \nabla_y L_{\rho^k}(y^{k+1}) \rVert \le \sqrt{2 M_k \epsilon_k}$.
  - `exists_convergent_subseq_isKKTPoint_classical`, `exists_convergent_subseq_isKKTPoint_aln`,
    `icnn_alm_converges_to_kkt_classical`, and `icnn_aln_exact_inner_converges_to_kkt` establish
    primal feasibility, MFCQ dual boundedness, and subsequential KKT convergence for the post-update
    primal-dual iterates $(y^{k+1}, \mu^{k+1}, \lambda^{k+1})$.

---

### 3. Complementary Slackness under Positive Initialization of the ReLU Multiplier Update

- **Source location**: Appendix A.1.3, Case A (`\label{app:sub:relu_kkt}`, lines 706–713).
- **Statement / proof note**: For the ALN update $\mu^{k+1}_j = \max\{0, \mu^k_j + \rho^k
  \mathrm{ReLU}(g_j(x, y^{k+1}))\}$, when a constraint is strictly inactive at the limit
  ($g_j(x, \bar{y}) < 0$), eventually $\mathrm{ReLU}(g_j(x, y^{k_r+1})) = 0$ and
  $\mu^{k_r+1}_j = \mu^{k_r}_j$. Because $\mathrm{ReLU}(g_j) \ge 0$ never decreases $\mu^k_j$
  (unlike the classical Rockafellar update $\max\{0, \mu^k_j + \rho^k g_j\}$), any positive initial
  multiplier $\mu^0_j > 0$ remains frozen at $\bar{\mu}_j = \mu^0_j > 0$, so raw complementary
  slackness $\bar{\mu}_j g_j(x, \bar{y}) = 0$ requires either zero initialization with nonpositive
  iterates (as noted conditionally on line 712) or bounded $\rho^k$ paired with vanishing auxiliary
  violation $\nu_k \to 0$.
- **Counterexample**: `inactiveBox1DProgram` and
  `counterexample_relu_update_positive_init_slackness`
  (`Papers/arxiv_2505_04037/ReluKktAndMainConvergence.lean`) verify `HasCompactFeasible`,
  `HasSmoothFunctions`, `HasLICQOnFeasible`, and `HasMFCQOnFeasible` on $\mathcal{Y} = [-1, 1]$ for
  $f(y) = \tfrac{1}{2} y_0^2$ subject to $g_0(y) = y_0 - 1 \le 0$. Starting from $\mu^0_0 = 1 \ge 0$
  with $\rho^k = k + 1$ and exact interior minimizer $y^{k+1} = 0 \in \mathrm{int}(\mathcal{Y})$
  ($g_0(0) = -1 < 0$), `alnUpdateMu` keeps $\mu^k_0 = 1$ for all $k$, so $(0, 1)$ violates
  complementary slackness, whereas $(0, 0)$ is a KKT point.
- **Formalized resolution**: `relu_update_caseA_inactive` proves $\bar{\mu}_j = 0$ along both raw
  ALN regimes ($\mu^0_j = 0$ with $g_j(x, y^{k+1}) \le 0$, or $0 < \rho \le \rho_{\max}$ with
  `maxConstrViolation` $\to 0$). Furthermore,
  `exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian` and
  `exists_convergent_subseq_isKKTPoint_aln` prove that the effective Clarke subgradient multiplier
  $\mu^{\mathrm{eff}}_j$ of `alnAugLagrangian` satisfies $\mu^{\mathrm{eff}}_j = 0$ whenever
  $g_j(x, y^{k+1}) < 0$ regardless of $\mu^0_j$, yielding KKT complementary slackness in the limit.

---

### 4. Lower Hemicontinuity of the Feasible Correspondence in Section 5.2 vs. Theorem A.8

- **Source location**: Section 5.2, Item 1 (line 393) vs. Appendix A.2, Theorem A.8
  (`\label{thm:berge_corollary_app}`, lines 760–773, specifically line 770).
- **Statement / proof note**: Section 5.2 (line 393) states that continuity of functions,
  compactness of feasible sets, and upper semicontinuity of $Y(x)$ suffice for upper semicontinuity
  of the optimal solution mapping $S(x)$. As Theorem A.8 explicitly remarks in its parenthetical
  note on line 770, Berge's Maximum Theorem requires $Y(x)$ to be *continuous* (both upper and lower
  hemicontinuous): upper hemicontinuity of $Y(x)$ alone yields lower semicontinuity of $v(x)$, while
  lower hemicontinuity of $Y(x)$ is needed for upper semicontinuity of $v(x)$ and hence for upper
  hemicontinuity of $S(x)$.
- **Counterexample**: `uhcOnly1DProgram` and `counterexample_uhc_only_not_uhc_solutionSet`
  (`Papers/arxiv_2505_04037/BergeBridgeAndBenchmarks.lean`) consider $\min_{y_0 \in [0, 2]} y_0$
  subject to $y_0(1 - y_0) + x^2 / (1 + x^2) \le 0$, prove `HasCompactFeasible x`,
  `HasSmoothFunctions x`, `HasLICQOnFeasible x`, and `HasMFCQOnFeasible x` for every $x \in
  \mathbb{R}$ together with joint continuity and `UpperHemicontinuous uhcOnly1DProgram.feasibleSet`,
  and show that `feasibleSet` fails lower hemicontinuity at $0$, `optValue` is discontinuous at $0$
  ($v(0) = 0$ vs. $v(x) \ge 1$ for $x \ne 0$), and `solutionSet` is not upper hemicontinuous.
- **Formalized resolution**: `upperSemicontinuous_correspondenceInf` and
  `lowerSemicontinuous_correspondenceInf` (`Papers/arxiv_2505_04037/StabilityAndEffectiveness.lean`)
  isolate the exact one-sided hypotheses, while `berge_min_continuous_and_upperHemicontinuous` and
  `ParametricConstrainedProgram.berge_optValue_continuous_and_solutionSet_upperHemicontinuous`
  establish continuity of $v(x)$ and upper hemicontinuity of $S(x)$ for continuous compact-valued
  feasible correspondences.

---

### 5. Boundary Lower Semicontinuity for Constrained Strong Convexity in Theorem A.9

- **Source location**: Appendix A.2, Theorem A.9 (`\label{thm:convex_mapping_app}`, lines
  814–828).
- **Statement / proof note**: Theorem A.9 considers $y^*(x) = \arg\min_{y \in Y} \{a(x)^\top y +
  \phi(y)\}$ for a closed convex set $Y \subseteq \mathbb{R}^d$, an $m$-strongly convex function
  $\phi$ on $Y$ ($m > 0$), and $a(x) = A x + b$, asserting that $x \mapsto y^*(x)$ is single-valued
  and $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz on $\mathbb{R}^p$ (with the proof on line 827
  noting that existence holds when $Y$ is compact or under conditions ensuring attainment). In
  finite dimensions, a convex function is automatically continuous on the *interior* of its domain,
  so unconstrained $m$-strong convexity on $Y = \mathbb{R}^d$ guarantees global continuity,
  coercivity, and attainment without extra hypotheses; however, on a closed (even compact) convex
  set $Y$ with boundary, an $m$-strongly convex function can jump upward on $\partial Y$ and fail to
  attain a minimum unless $\phi$ is lower semicontinuous on $Y$.
- **Counterexample**: `counterexample_strongConvexOn_compact_no_minimizer`
  (`Papers/arxiv_2505_04037/StabilityAndEffectiveness.lean`) constructs the nonempty compact convex
  set $Y = [0, 1] \subseteq \mathbb{R}^1$ and $\phi(y) = \tfrac{1}{2} \lVert y \rVert^2 +
  \mathbf{1}_{y_0 = 0}$, proves `StrongConvexOn Y 1 φ`, and shows that
  `linearStrongConvexObj 0 0 φ 0` attains no minimum on $Y$.
- **Formalized resolution**: Uniqueness and the differentiability-free sensitivity bound
  $\lVert y_1 - y_2 \rVert \le (\lVert A \rVert_{\mathrm{op}} / m) \lVert x_1 - x_2 \rVert$ are
  proved for any attained minimizers without smoothness or semicontinuity hypotheses
  (`eq_of_isMinOn_linearStrongConvexObj`, `norm_sub_le_of_isMinOn_linearStrongConvexObj`). Global
  existence, uniqueness, and $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz continuity are proved
  on any nonempty closed convex $Y$ under `LowerSemicontinuousOn φ Y`
  (`existsUnique_isMinOn_linearStrongConvexObj`, `lipschitzWith_linearStrongConvexSol`,
  `lipschitzWith_linearStrongConvexSol_matrix`), and unconditionally on $Y = \mathbb{R}^d$
  (`existsUnique_isMinOn_linearStrongConvexObj_univ`, `lipschitzWith_linearStrongConvexSol_univ`,
  `contDiff_one_linearStrongConvexSol_univ`, `linearStrongConvexSol_quadratic_eq_affine`).

## Source & Attribution

- **Title**: *Learning based convex approximation for constrained parametric optimization*
- **Author(s)**: Kang Liu, Wei Peng, Jianchen Hu
- **Copyright**: Copyright © 2025 Kang Liu, Wei Peng, Jianchen Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04037 (`arXiv:2505.04037v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source version**: `arXiv:2505.04037v1` (`neurips_2025.tex`).
- **Namespace**: All paper-specific declarations reside inside `namespace Papers.arxiv_2505_04037`
  and are re-exported by `Papers/arxiv_2505_04037.lean`.
- **Empirical boundary**: Numerical solver wall-clock comparisons (`OSQP`, `qpth`, `IPOPT`,
  `PYPOWER`, `DC3`, `PDL`), neural-network training curves, and empirical test-set tables in
  Section 6 are experimental evaluations rather than mathematical claims and are not formalized. All
  mathematical benchmark formulations in Section 6 and Appendix B.2 (parametric quadratic programs,
  sinusoidal nonconvex programs, and the AC Optimal Power Flow power-balance program together with a
  concrete feasible 2-bus, 1-line network) are formalized.
- **Formalization notes**: Five statement and proof subtleties encountered in `arXiv:2505.04037v1`
  — together with compiling counterexamples satisfying the paper's standing assumptions and the
  corresponding amended theorems — are documented in `## Formalization Notes`.

## Module Map

### Shared Prerequisite (`PaperLib`)

- `PaperLib/Optimization/InputConvexNetwork/UniversalApprox.lean`: constructive realization of
  finite pointwise maxima of affine functionals as nonnegative-weight ReLU fully input-convex neural
  networks (`Optimization.Ficnn.ofMaxAffine`), scalar and multi-output universal approximation on
  compact convex domains (`exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact`,
  `forall_exists_ficnn_abs_sub_lt_iff`, `exists_ficnn_eval_norm_sub_lt_of_convexOn_compact`), and
  sharpness for nonconvex targets (`not_exists_ficnn_approx_neg_sq`).

### Paper Formalization (`Papers/arxiv_2505_04037/`)

1. `Papers/arxiv_2505_04037/ProblemAndMethodology.lean` — **Sections 3, 4, 5.1 (Assumptions), 6 &
   Appendix B.2**:
   - Parametric constrained optimization carrier `ParametricConstrainedProgram`, feasibility,
     optimal value `optValue`, argmin mapping `solutionSet`, bridge `toNonlinearProgram` to
     `Optimization.NonlinearProgram`, KKT optimality (`IsKKTPoint`,
     `exists_isKKTPoint_of_isLocalMinOn_hasMFCQ`), and standing regularity predicates
     (`HasCompactFeasible`, `HasSmoothFunctions`, `HasMFCQOnFeasible`, `HasLICQOnFeasible`).
   - Augmented Lagrangian formulations (`alnAugLagrangian` and smooth Rockafellar
     `classicalAugLagrangian`), $C^1$ regularity and closed-form gradient of
     `classicalAugLagrangian`, dual multiplier updates (`alnUpdateMu`, `classicalUpdateMu`,
     `almUpdateLam`), maximal violation `maxConstrViolation`, KKT residual `almKktResidual`, and
     capped/uncapped penalty updates (`almUpdatePenalty`, `almUpdatePenaltyUncapped`).
   - Input convex neural network composition principle (`icnn_convex_composition`,
     `evalFicnnEuclidean`, `convexOn_evalFicnnEuclidean`) and all three Section 4.3 constraint
     correction operators (`paramCorrectionStep`, `paramCorrectionLifted`, `jointCorrectionStep`,
     `jointCorrectionIter`).
   - Benchmark problem families (`parametricQP`, `parametricSinProgram`, `AcopfNetwork`,
     `acopfProgram`) and their smoothness/convexity properties.
2. `Papers/arxiv_2505_04037/InnerApproximationAndRelu.lean` — **Appendix A.1.1 & Lemma A.7**:
   - Uniform-approximation-to-minimization bounds (`sub_le_two_mul_of_uniform_approx`,
     `le_sInf_add_two_mul_of_uniform_approx`, `exists_isMinOn_and_sub_le_two_mul`).
   - Exact and $\varepsilon$-accurate inner augmented Lagrangian minimization via
     `pointInfNormFicnn` without convexity assumptions (`exists_ficnn_inner_approx_aln`,
     `exists_ficnn_inner_approx_classical`), structural convexity and simultaneous uniform
     $\varepsilon/2$ + inner $\varepsilon$ approximation (`exists_ficnn_uniform_and_inner_approx_aln`,
     `exists_ficnn_uniform_and_inner_approx_classical`), and the nonconvex uniform-approximation
     counterexample (`counterexample_nonconvex_augLagrangian_uniform_approx`).
   - Smooth and nonsmooth Fréchet/Clarke subdifferential calculus for ReLU compositions
     (`relu_comp_neg_nhds`, `relu_comp_pos_nhds`, `relu_comp_zero_not_differentiableAt`,
     `relu_comp_zero_frechetSubdiff`, `relu_comp_zero_clarkeSubdiff`).
3. `Papers/arxiv_2505_04037/InexactAlmConvergence.lean` — **Appendix A.1.2**:
   - Primal compactness (`inexact_alm_step1_primal_compact_subseq`), uncapped penalty dichotomy
     (`tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped`), interior $M$-smooth gradient residual
     bound (`norm_grad_le_sqrt_two_mul_lip_eps`), MFCQ multiplier boundedness
     (`inexact_alm_dual_bounded_along_subseq`), and classical inexact ALM subsequential KKT
     convergence (`isFeasible_limit_of_classical_alm_subseq`, `isKKTPoint_of_classical_alm_subseq`,
     `exists_convergent_subseq_isKKTPoint_classical`).
4. `Papers/arxiv_2505_04037/ReluKktAndMainConvergence.lean` — **Section 5.1 & Appendix A.1.2–A.1.3**:
   - ReLU multiplier update Case A/B/C analysis (`relu_update_caseA_inactive`,
     `relu_update_caseB_active`, `relu_update_caseC_no_violation`) and ALN limit feasibility
     (`isFeasible_limit_of_aln_subseq`).
   - Effective Clarke subgradient multiplier theorem
     (`exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian`), ALN nonsmooth KKT
     convergence (`exists_convergent_subseq_isKKTPoint_aln`), and end-to-end ICNN-proxy ALM
     convergence (`icnn_alm_converges_to_kkt_classical`, `icnn_aln_exact_inner_converges_to_kkt`).
   - Concrete 2D joint non-vacuity (`joint2DProgram`, `exists_joint_nonvacuity_2d_icnn_alm`) and
     sharpness counterexamples (`counterexample_constant_penalty_inexact_alm`,
     `counterexample_boundary_value_min_nonzero_grad`,
     `counterexample_relu_update_positive_init_slackness`).
5. `Papers/arxiv_2505_04037/StabilityAndEffectiveness.lean` — **Section 5.2 & Appendix A.2**:
   - Parametric minimization value and argmin correspondences (`correspondenceInf`,
     `argminCorrespondence`), one-sided semicontinuity, and Berge continuity/upper hemicontinuity
     (`berge_min_continuous_and_upperHemicontinuous`, `continuous_of_argminCorrespondence_eq_singleton`).
   - Linear-strongly convex parametric programs (`linearStrongConvexObj`, `linearStrongConvexSol`):
     differentiability-free uniqueness and $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz
     sensitivity (`norm_sub_le_of_isMinOn_linearStrongConvexObj`,
     `lipschitzWith_linearStrongConvexSol_matrix`), constrained attainment under lower
     semicontinuity (`existsUnique_isMinOn_linearStrongConvexObj`), unconstrained attainment on
     $\mathbb{R}^d$ (`existsUnique_isMinOn_linearStrongConvexObj_univ`), global $C^1$ regularity and
     implicit-function Jacobian (`contDiff_one_linearStrongConvexSol_univ`), positive-definite
     quadratic affine closed form (`linearStrongConvexSol_quadratic_eq_affine`), and boundary
     discontinuity counterexample (`counterexample_strongConvexOn_compact_no_minimizer`).
   - Empirical least-squares convex regression via ICNNs (`empiricalMseLoss`,
     `exists_ficnn_empiricalMseLoss_le_add`, `sInf_icnnMapSet_eq_sInf_contConvexMapSetOn`,
     `sInf_icnnMapSet_eq_sInf_convexMapSetOn_univ`).
6. `Papers/arxiv_2505_04037/BergeBridgeAndBenchmarks.lean` — **Sections 4.3.1, 5.2, 6 & Appendix A.2/B.2**:
   - Parametrized equality-correction Fréchet derivative and gradient chain rule
     (`fderiv_paramIneqViolation`, `gradient_paramIneqViolation`) and feasibility preservation
     (`paramCorrectionLifted_isFeasible_of_isFeasible`).
   - Direct `ParametricConstrainedProgram` Berge bridge
     (`isCompact_and_upperHemicontinuous_feasibleSet`,
     `berge_optValue_continuous_and_solutionSet_upperHemicontinuous`) and UHC-only counterexample
     (`uhcOnly1DProgram`, `counterexample_uhc_only_not_uhc_solutionSet`).
   - Active-constraint 2D QP joint witness (`twoDimConstrainedQP_inexact_alm_joint_witness`) and
     non-degenerate 2-bus, 1-line ACOPF witness (`twoBusAcopfNetwork`,
     `hasCompactFeasible_twoBusAcopfNetwork`, `hasSmoothFunctions_twoBusAcopfNetwork`).
