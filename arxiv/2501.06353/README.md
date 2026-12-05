# Event Constrained Programming (`arXiv:2501.06353v1`)

Lean 4 formalization of **Event Constrained Programming** by Daniel Ovalle, Stefan Mazzadi,
Carl D. Laird, Ignacio E. Grossmann, and Joshua L. Pulsipher (`arXiv:2501.06353v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies in compiled display equations of
Daniel Ovalle, Stefan Mazzadi, Carl D. Laird, Ignacio E. Grossmann, and Joshua L. Pulsipher,
*Event Constrained Programming* (`arXiv:2501.06353v1`, `main.tex`),
together with compiling counterexamples and amended formulations proved under standard Lean
axioms in `Papers/arxiv_2501_06353/`.

---

### 1. Radical Sign in Smooth-Max Complementarity (`main.tex`, lines 403 & 411)

- **Compiled location**: Section 2.4, Equations
  `\eqref{eq:max_cc_approximation}` (`main.tex:403`) and
  `\eqref{eq:binary_complementarity_constraints_approx}` (`main.tex:411`).
- **Note**: Smoothing the exact max-complementarity equation
  $y^1 - \max(0, y^1 - y^0) = 0$ (`\eqref{eq:max_cc_reformulation}`, `main.tex:398`) via
  $\max(0, x) \approx \frac{1}{2}(x + \sqrt{x^2 + \delta^2})$ at $x = y^1 - y^0$ yields
  $\frac{1}{2}\big(y^1 + y^0 - \sqrt{(y^1 - y^0)^2 + \delta^2}\big)$, whereas Equations
  `\eqref{eq:max_cc_approximation}` and `\eqref{eq:binary_complementarity_constraints_approx}`
  print $(y^1 + y^0)^2 + \delta^2$ under the square root.
- **Formalized counterexamples** (`Papers/arxiv_2501_06353/MPCC.lean`):
  - `printedSmoothMaxResidual_lt_zero` / `printedSmoothMaxResidual_ne_zero`: for every nonzero
    smoothing parameter $\delta \neq 0$, `printedSmoothMaxResidual δ y₀ y₁ < 0` on all of
    $\mathbb{R}^2$, so `\eqref{eq:max_cc_approximation}` has no real solutions.
  - `printedSmoothMaxResidual_pos_neg_witness`: at $\delta = 0$, the printed expression equals
    $\min(y^0 + y^1, 0)$ and vanishes at the non-binary interior midpoint $(y^0, y^1) = (1/2, 1/2)$
    satisfying $y^0 + y^1 = 1$.
  - `isPrintedRelaxedMPCC_half_of_le` / `isPrintedRelaxedMPCC_half_self` /
    `exists_nonbinary_isPrintedRelaxedMPCC_of_mem_Ioc`: for every relaxation tolerance
    $\varepsilon \in (0, 1]$ and $0 \leq \delta \leq 2\sqrt{\varepsilon}$ (including
    $\delta = \varepsilon \to 0^+$), $(1/2, 1/2)$ satisfies `IsPrintedRelaxedMPCC`.
- **Formalized repair** (`MPCC.lean`): `smoothMaxResidual` and `IsSmoothMaxMPCC` replace
  $(y^1 + y^0)^2$ with $(y^1 - y^0)^2$, restoring $C^\infty$ regularity for $\delta \neq 0$
  (`contDiff_smoothMaxResidual`), uniform $|\delta|/2$ approximation of $\min(y^0, y^1)$
  (`abs_smoothMaxResidual_sub_min_le`), exclusion of $(1/2, 1/2)$ when
  $\varepsilon + |\delta|/2 < 1/2$ (`not_isSmoothMaxMPCC_half_of_lt`), and $O(\varepsilon + |\delta|)$
  convergence to $\{0, 1\}$ (`IsSmoothMaxMPCC.min_abs_binary_dist_le`,
  `isSmoothMaxMPCC_zero_iff_isMPCCBinary`).

---

### 2. Equal-Budget Bonferroni Parameter (`main.tex`, line 251)

- **Compiled location**: Section 2.1.3, prose immediately following
  Equation `\eqref{eq:bonferroni_approximation}` (`main.tex:248–251`).
- **Note**: Equation `\eqref{eq:bonferroni_approximation}` states
  $\mathbb{P}_\xi(h_i(\xi) > 0) \leq 1 - \alpha_i$ subject to
  $\sum_{i \in \mathcal{I}} (1 - \alpha_i) \leq 1 - \alpha$ and $\alpha_i \in (0, 1]$, and line
  251 writes the equal-budget choice as $\alpha_i = (1 - \alpha)/|\mathcal{I}|$ rather than
  $1 - \alpha_i = (1 - \alpha)/|\mathcal{I}|$ (i.e., $\alpha_i = 1 - (1 - \alpha)/|\mathcal{I}|$).
- **Formalized counterexample** (`Papers/arxiv_2501_06353/ChanceApprox.lean`):
  - `bonferroni_printed_formula_counterexample`: on the continuous uniform probability space
    `volume.restrict (Set.Icc (0 : ℝ) 1)` with $|\mathcal{I}| = 2$ and $\alpha = 9/10$,
    `printedBonferroniAlpha 2 (9 / 10) = 1 / 20` yields $1 - \alpha_i = 19/20$
    ($\sum_{i=1}^2 (1 - \alpha_i) = 19/10 > 1/10 = 1 - \alpha$), and two measurable constraints
    violated on disjoint intervals of measure $2/5 \leq 19/20$ satisfy the individual bounds while
    joint satisfaction holds only on measure $1/5 < 9/10$.
- **Formalized repair** (`ChanceApprox.lean`): `repairedBonferroniAlpha n α = 1 - (1 - α) / n`
  lies in $(0, 1]$ for $n \geq 1$ and $\alpha \in (0, 1]$ (`repairedBonferroniAlpha_mem_Ioc`),
  satisfies $\sum_{i=1}^n (1 - \alpha_i) = 1 - \alpha$ (`sum_one_sub_repairedBonferroniAlpha`),
  and conservatively implies joint chance feasibility
  (`isMeasureEventFeasible_logicAll_of_repairedBonferroniAlpha`).

---

### 3. Epigraph Nonnegativity $\phi(d) \geq 0$ (and $\alpha = 1$ Boundary) in Infinite-Domain CVaR and SigVaR (`main.tex`, lines 738–744 & 753–759)

- **Compiled location**: Section 4.2.1, Equation `\eqref{eq:infinite_cvar}`
  (`main.tex:738–744`), and Section 4.2.2, Equation
  `\eqref{eq:infinite_sigvar}` (`main.tex:753–759`).
- **Note**: Expanding the positive-part epigraphs $[h(d) - \lambda]_+$ and
  $\phi_{\mathrm{sig}}(h(d)) = [2\frac{1+\beta}{\beta + \exp(-\gamma h(d))} - 1]_+$ requires both
  $\phi(d) \geq 0$ and the lower inequality on $\phi(d)$. Displays `\eqref{eq:infinite_cvar}` and
  `\eqref{eq:infinite_sigvar}` omit $\phi(d) \geq 0$ (which is explicitly specified as
  $\phi \in \mathbb{R}_+$ in the later case-study displays on lines 1144, 1181, 1393, and 1408).
  Moreover, at the boundary $\alpha = 1$ permitted by $\alpha \in (0, 1]$,
  $-\lambda(1 - \alpha) = 0$ in `\eqref{eq:infinite_cvar}` leaves $\lambda > 0$ unconstrained
  even when $\phi(d) \geq 0$.
- **Formalized counterexamples** (`Papers/arxiv_2501_06353/InfiniteMPCC.lean` and
  `Papers/arxiv_2501_06353/SigVaR.lean`):
  - `printedInfiniteCVaR_unitInterval_counterexample`: on `volume.restrict (Set.Icc (0 : ℝ) 1)`
    with $h \equiv 1 > 0$, for every $\alpha \in (0, 1]$, setting $\lambda = 1/\alpha$ and
    $\phi \equiv 1 - 1/\alpha$ satisfies `IsPrintedInfiniteCVaR` while
    $\mathbb{P}_d(h(d) \leq 0) = 0 < \alpha$.
  - `printedInfiniteCVaR_one_nonneg_unitInterval_counterexample`: at $\alpha = 1$ on
    `volume.restrict (Set.Icc (0 : ℝ) 1)` with $h \equiv 1 > 0$, setting $\lambda = 2$ and
    $\phi \equiv 0 \geq 0$ satisfies `IsInfiniteCVaRFeasible` while $h(d) > 0$ everywhere.
  - `exists_isPrintedInfiniteSigVaR_not_feasible`: on `volume.restrict (Set.Icc (0 : ℝ) 1)` with
    $\beta = 10$, $\gamma = 8$, $\alpha = 19/20$, and $h(d) = 8d - 7$, setting
    $\phi(d) = \mathrm{rawSigmoid}\ 10\ 8\ (h(d))$ satisfies `IsPrintedInfiniteSigVaR` while
    $\mathbb{P}_d(h(d) \leq 0) = 7/8 < 19/20$.
- **Formalized repairs** (`InfiniteMPCC.lean` and `SigVaR.lean`): Enforcing `∀ d, 0 ≤ φ d` in
  `IsInfiniteCVaRFeasible` and `IsRepairedInfiniteSigVaR` restores Rockafellar–Uryasev equivalence
  with `ProbabilityTheory.rvExpectedShortfall P α h ≤ 0` and automatic $\lambda \leq 0$ on
  $\alpha \in (0, 1)$ (`exists_isInfiniteCVaRFeasible_iff_rvExpectedShortfall_le_zero`,
  `IsInfiniteCVaRFeasible.lam_nonpos`, `IsInfiniteCVaRFeasible.isMeasureEventFeasible`),
  equivalence of `IsRepairedInfiniteSigVaR` with $\int \phi_{\mathrm{sig}}(h)\,dP \leq 1 - \alpha$
  (`exists_isRepairedInfiniteSigVaR_iff`, `IsRepairedInfiniteSigVaR.isMeasureEventFeasible`), and
  almost-sure exactness at $\alpha = 1$ when paired with $\lambda \leq 0$
  (`exists_isInfiniteCVaRFeasible_one_and_lam_nonpos_iff_ae`).

---

### 4. Right-Hand-Side Sign $+\lambda(1 - \alpha)$ in Case-Study CVaR Displays (`main.tex`, lines 1139–1143 & 1388–1393)

- **Compiled location**: Section 5.2.2, Equation
  `\eqref{eq:pandemic_cvar}` (`main.tex:1139–1143`), and Section 5.3.2,
  Equation `\eqref{eq:diffusion_cvar}` (`main.tex:1388–1393`).
- **Note**: Whereas `\eqref{eq:infinite_cvar}` (`main.tex:739`) has right-hand
  side $-\lambda(1 - \alpha)$, the case-study displays `\eqref{eq:pandemic_cvar}` and
  `\eqref{eq:diffusion_cvar}` print $+\lambda(1 - \alpha)$ alongside $\phi \geq h - \lambda$ and
  $\phi \in \mathbb{R}_+$.
- **Formalized counterexamples** (`Papers/arxiv_2501_06353/PandemicCase.lean` and
  `Papers/arxiv_2501_06353/HeatedPlateCase.lean`):
  - `isPrintedPandemicCVaR_trivial_of_le_one` / `printedPandemicCVaR_seir_counterexample`: for
    every trajectory $i(t) \leq 1$ and every $\alpha \in (0, 1)$, choosing $\lambda = 1$ and
    $\phi \equiv 0$ satisfies `IsPrintedPandemicCVaR`, including on a genuine `[0, 1]`-normalized
    SEIR differential-equation trajectory on $[0, 200]$ that violates `IsPandemicEventFeasible`.
  - `printedPlateCVaR_biquadratic_counterexample`: on $[-1, 1]^2$, the smooth nonlinear PDE
    solution `(biquadraticTemp 2, biquadraticHeater 2)` satisfies `IsHeatedPlatePDE (1 / 20) (1 / 10)`
    and `IsPrintedPlateCVaR` at $\alpha = 9/10$ via $(\lambda, \phi) = (1, 0)$, while violating
    $T(x) \leq 1.1$ across $[-1/2, 1/2]^2$ of fractional plate area $1/4 > 1/10$.
- **Formalized repairs** (`PandemicCase.lean` and `HeatedPlateCase.lean`): `IsRepairedPandemicCVaR`
  and `IsRepairedPlateCVaR` restore $-\lambda(1 - \alpha)$ and guarantee conservative event
  feasibility (`IsRepairedPandemicCVaR.isPandemicEventFeasible`,
  `IsRepairedPlateCVaR.isPlateEventFeasible`).

## Source & Attribution

- **Title**: *Event Constrained Programming*
- **Author(s)**: Daniel Ovalle, Stefan Mazzadi, Carl D. Laird, Ignacio E. Grossmann, Joshua L. Pulsipher
- **Copyright**: Copyright © 2025 Daniel Ovalle, Stefan Mazzadi, Carl D. Laird, Ignacio E. Grossmann, Joshua L. Pulsipher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06353 (`arXiv:2501.06353v1` / `arXiv:2501.06353v1`); DOI: https://doi.org/10.1016/j.compchemeng.2025.109145; *Computers & Chemical Engineering*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers the full mathematical content of Sections 2–5 and
  Appendix A of `arXiv:2501.06353v1`:
  - Classical and conservative chance-constraint reformulations (almost-sure $\alpha = 1$
    characterization, binary and SAA Big-$M$ formulations, multivariate Gaussian analytic linear
    chance constraints and second-order cone convexity, Nemirovski–Shapiro convex conservative
    generators and CVaR tightness, Bonferroni and pointwise-maximum joint reductions).
  - Unifying `InfiniteOpt` modeling abstraction, measure-, density-, and sample-based event
    constraints, uniform and truncated-exponential time-horizon densities, single-atom Dirac
    embedding of deterministic problems, Boolean event logic and constraint-programming
    cardinality operators (`ATLEAST`, `ATMOST`, `EXACTLY`), conjunctive-normal-form mixed-integer
    linear translation, and Lee–Grossmann Hull versus Big-$M$ continuous relaxations.
  - Infinite-dimensional generalized disjunctive programming (GDP) representation and exactness
    (Proposition 1), $\delta$-regularized disjunctions and asymptotic $\delta \to 0^+$ recovery,
    two-sided CNF-coupled Big-$M$ formulations, one-sided Big-$M$ monotone soundness and
    non-monotone counterexamples.
  - Approximate continuous event reformulations via CVaR, Sigmoidal Value-at-Risk (`SigVaR`,
    hyper-parameter calibration $\bar{\beta}$, CVaR/Bernstein dominance, asymptotic exactness as
    $\beta \to \infty$, and Algorithm 1 sequential parameter refinement), and smooth-max MPCC
    binary complementarity relaxations (exactness at zero tolerance, $O(\varepsilon + |\delta|)$
    distance-to-binary bounds, and non-conservativeness witnesses).
  - Analytical formulations and structural theorems for all three case studies and Appendix A
    error metrics: the 14-bus IEEE-14 stochastic power-grid capacity-expansion GDP (`PowerGrid`,
    positive-definite Gaussian demand covariance, global power conservation, Pareto monotonicity,
    and strict Pareto separation between $\Omega_\wedge$ and $\Omega_{\mathrm{atleast}}$), the
    controlled SEIR optimal pandemic control dynamic event problem (population conservation,
    compartmental monotonicity, exact $M = 0.98$ Big-$M$ bound, reformulations, and ISE metrics),
    and the 2D steady-state heated-plate elliptic PDE spatial event problem (coordinate Laplacian
    identity, unheated subharmonicity maximum principle, smooth nonlinear PDE family separating
    hard and spatial event constraints, reformulations, and spatial ISE metrics).
- **Non-theorem empirical benchmarks**: Wall-clock solver runtimes, heuristic MINLP optimality
  gaps, and numerically discretized trajectory/temperature plots generated by external numerical
  solvers (`Gurobi`, `Ipopt`, `Conopt4`, `Juniper`, `BARON`, `SCIP`) in Section 5 and Appendix A
  are empirical computational benchmarks outside deductive theorem scope.
- **Statement discrepancies**: Four typographical sign and epigraph-domain discrepancies in
  compiled display equations of `arXiv:2501.06353v1` are documented with compiling counterexamples
  and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Sections in `arXiv:2501.06353v1` | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_06353/EventLogic.lean` | §2.3, §3.3, §4.1, §5.1 | `EventLogic`, `logicAtLeast`/`logicAtMost`/`logicExactly`, `IsMonotoneLogic`, CNF-to-MIP exactness (`isEventLogicMIP_iff_eq_true`, `isEventLogicCoupledMIP_iff`), `isAtLeastDisjunct_iff` |
| `Papers/arxiv_2501_06353/EventFeasibility.lean` | §2.1, §2.2, §3.1–3.3, §4.2 | `measurableSet_eventSatisfiedSet`, `IsMeasureEventFeasible`, `IsDensityEventFeasible`, `IsSampleEventFeasible`, `IsEventProgramFeasible`, `isEventProgramFeasible_dirac`, `uniformTimeDensity`, `truncExpDensity` |
| `Papers/arxiv_2501_06353/MPCC.lean` | §2.4, §4.2.3 | `IsMPCCBinary`, `maxCompResidual`, `printedSmoothMaxResidual` discrepancy & `smoothMaxResidual` repair, `contDiff_smoothMaxResidual`, `IsSmoothMaxMPCC`, `IsPointwiseMPCCBigM` |
| `Papers/arxiv_2501_06353/ChanceApprox.lean` | §2.1.1–2.1.3 | `le_multivariateGaussian_real_linear_nonpos_iff`, `convex_gaussianLinearChanceSet`, `IsConservativeGenerator`, `convexOn_perspectiveGenerator_integral`, `rvExpectedShortfall_le_zero_of_integral_generator_le`, `isMeasureEventFeasible_logicAll_of_repairedBonferroniAlpha` |
| `Papers/arxiv_2501_06353/SigVaR.lean` | §2.1.2, §4.2.2 | `phiSig`, `sigVaR_le_zero_iff`, `tendsto_integral_phiSig_scaled`, `existsUnique_betaBar`, `phiSig_cvarScaled_le_hinge`, `IsRepairedInfiniteSigVaR.seqSigVaR_succ`, `isEventProgramFeasible_of_seqSigVaR` |
| `Papers/arxiv_2501_06353/GDPFormulation.lean` | §2.2, §2.3, §3.4, §4.1 | `IsInfiniteOptFeasible`, `IsHullRelaxation.isContinuousBigMRelaxation`, `hull_strictly_tighter_than_bigM`, Proposition 1 (`isGDPConstraintDisjunction_iff`, `isInfiniteGDPFeasible_iff`), `IsTwoSidedGDPBigM` |
| `Papers/arxiv_2501_06353/InfiniteMPCC.lean` | §4.2.1, §4.2.3 | `exists_isInfiniteCVaRFeasible_iff_rvExpectedShortfall_le_zero`, `IsInfiniteCVaRFeasible.isMeasureEventFeasible`, `IsInfiniteBMMPCC`, `IsRelaxedInfiniteBMMPCC`, `IsTwoSidedGDPMPCC` |
| `Papers/arxiv_2501_06353/PowerGridCase.lean` | §5.1, App. A.1 | `PowerGrid.toTauCetiNetwork`, `IsGridNodalBalanced.sum_gen_eq_sum_demand`, `isLineSafetyDisjunction_iff_of_nonneg`, `gridParetoCost_mono_atLeast`, `ieee14Grid`, `posDef_ieee14DemandCov`, `ieee14_strict_pareto_separation` |
| `Papers/arxiv_2501_06353/PandemicCase.lean` | §5.2, App. A.2 | `IsSEIRTrajectory.sum_eq_one`, `IsSEIRTrajectory.sub_pandemicIMax_le_pandemicBigM`, `decayInfected_benchmark_eventFeasible_not_hard`, `IsRepairedPandemicCVaR.isPandemicEventFeasible`, `indicatorISE_eq_measureReal_symmDiff` |
| `Papers/arxiv_2501_06353/HeatedPlateCase.lean` | §5.3, App. A.3 | `IsHeatedPlatePDE`, `laplacian_eq_add_second_partials`, `heaters_off_nonpos_on_plateDomain`, `isHeatedPlatePDE_biquadratic`, `heatedPlate_event_strictly_relaxes_hard`, `IsRepairedPlateCVaR.isPlateEventFeasible` |
