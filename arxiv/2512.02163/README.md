# Distributed Time-Varying Coverage Control via Singular Perturbations (`arXiv:2512.02163`)

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of
Brandon Bao, Jorge Cortés, and Sonia Martínez, *Distributed Time-Varying Coverage Control via
Singular Perturbations* (`arXiv:2512.02163v1`).

## Source & Attribution

- **Title**: *Distributed Time-Varying Coverage Control via Singular Perturbations*
- **Author(s)**: Brandon Bao, Jorge Cortés, Sonia Martínez
- **Copyright**: Copyright © 2025 Brandon Bao, Jorge Cortés, Sonia Martínez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02163 (`arXiv:2512.02163v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- All theoretical definitions, lemmas, propositions, and theorems in Sections II–V and the Appendix of
  `arxiv.tex` (`arXiv:2512.02163v1`) are formalized under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  megatheorem axioms.
- Numerical simulation tables and physical Robotarium hardware experiments (Examples IV.2 and V.6,
  Table I, Figures 1–2) are empirical evaluations outside the scope of formal proof; the four
  benchmark time-varying Gaussian densities $\phi_1, \dots, \phi_4$ from Examples IV.2 and V.6
  (`densityEx1`–`densityEx4`) are defined and verified strictly positive (`densityEx1_pos`–`densityEx4_pos`).

## Formalization Notes

1. **Sign of the Voronoi Cost Partial Derivative (Section III, eq. `(11)`, `arXiv:2512.02163v1`)**:
   - **Compiled statement**: Starting from eq. `(9)`,
     $$\frac{\partial H}{\partial p_i} = \int_{V_i(p)} -2 (q - p_i)^\top \phi(q, t)\, dq,$$
     and eq. `(10)`,
     $$m_i = \int_{V_i(p)} \phi(q, t)\, dq, \qquad c_i = \frac{1}{m_i} \int_{V_i(p)} q \phi(q, t)\, dq,$$
     eq. `(11)` states $\frac{\partial H}{\partial p_i} = -2 m_i (p_i - c_i)^\top$.
   - **Discrepancy & repair**: Expanding the integral gives
     $$\int_{V_i(p)} -2 (q - p_i) \phi(q, t)\, dq = -2 m_i (c_i - p_i) = +2 m_i (p_i - c_i),$$
     which is the opposite sign whenever $m_i \ne 0$ and $p_i \ne c_i$. Both eq. `(12)` ($p_i(t) = c_i(p, t)$)
     and Lloyd's gradient-descent law eq. `(13)` ($\dot{p}_i(t) = -\kappa(p_i(t) - c_i(p))$) are
     unaffected.
   - **Lean verification**: Refuted under standing hypotheses on $d = 1$, $n = 1$, $Q = [0, 2]$
     (`Metric.closedBall c₀ 1` with $c_0 = (1)$), $\phi(q, t) = 1$, and $p_0 = 0$ in
     `Papers.arxiv_2512_02163.erratum_def_dHdp2_counterexample` and
     `Papers.arxiv_2512_02163.erratum_def_dHdp2_fderiv_counterexample` in
     [`VoronoiCoverage.lean`](Papers/arxiv_2512_02163/VoronoiCoverage.lean), and formalized with the repaired sign in
     `Papers.arxiv_2512_02163.voronoiCostGrad_eq_two_smul_mass_sub_centroid` and
     `Papers.arxiv_2512_02163.hasFDerivAt_locationalCost_update_eq_centroid`.

2. **Boundary-Layer Initial Condition Sign and Quantitative Regularity/Contraction in Tikhonov's Theorem (Section II, Theorem 2.1, `arXiv:2512.02163v1`)**:
   - **Compiled statement**: While the initial condition hypothesis writes $y_0 = u_0 - h(p_0, t_0)$,
     the conclusion writes the boundary-layer initial condition as $y_0 = h(p_0, t_0) + u_0$ and states
     $\|u(t, \epsilon) - h(\bar{p}(t), t) - \hat{y}(t/\epsilon)\| = O(\epsilon)$ as
     $\epsilon \to 0^+$ on $[0, \infty)$ (omitting the $(t - t_0)/\epsilon$ time shift when $t_0 > 0$).
     Furthermore, the paper states only Lipschitzness of $f, g, h$, global boundedness of $g$,
     uniform asymptotic stability of the reduced origin, and global attractivity of the boundary layer.
   - **Discrepancies & quantitative hypotheses formalized**:
     - At $t = t_0 = 0$, $u(0, \epsilon) - h(\bar{p}(0), 0) - \hat{y}(0) = u_0 - h(p_0, 0) -
       (h(p_0, 0) + u_0) = -2 h(p_0, 0)$, preventing $O(\epsilon)$ matching whenever $h(p_0, t_0) \ne 0$
       (refuted in `Papers.arxiv_2512_02163.tikhonov_init_sign_counterexample`).
     - Qualitative asymptotic stability and global attractivity without quantitative exponential
       contraction rates allow algebraic boundary-layer decay $y(\eta) \sim (2\eta)^{-1/2}$ (e.g.,
       $g(p, u, t) = -\arctan(u^3)$) that induces $\Omega(\epsilon \log(1/\epsilon))$ slow-state
       deviation, violating $O(\epsilon)$ tracking (refuted globally in
       `Papers.arxiv_2512_02163.tikhonov_attractivity_counterexample`, and refined to show uniform
       $O(\epsilon)$ tracking fails inside every neighborhood $|u_0| \le r$, even alongside uniform
       Lyapunov stability $|y(\eta)| \le |y_0|$, in
       `Papers.arxiv_2512_02163.tikhonov_attractivity_neighborhood_counterexample`).
     - In Lean, `Papers.arxiv_2512_02163.tikhonov_singularPerturbation_existsUnique` (and the
       auxiliary trajectory-conditional lemma `Papers.arxiv_2512_02163.tikhonov_singularPerturbation`)
       formalize the quantitative smooth version on $[t_0, \infty)$ with $y_0 = u_0 - h(p_0, t_0)$,
       time shift $(t - t_0)/\epsilon$, uniform $\epsilon^*$ preceding $(t_0, p_0, u_0)$, and explicit
       quadratic inner-product coercivity (`hslow` with $c_{\mathrm{slow}} > 0$, `hfast` with
       $c_{\mathrm{fast}} > 0$), multiplicative variation (`hg_var`), and global Fréchet
       differentiability (`hh_fderiv`, with bounded derivatives `L_hp`, `B_ht`) on $h$ in place of
       global boundedness of $g$; all joint hypotheses and conclusions are inhabited in
       `Papers.arxiv_2512_02163.tikhonov_nonvacuity_witness`.

3. **Uniform Coercivity and Time-Derivative Regularity in `TVD-SP_ε` (Section IV, Theorem 4.1, `arXiv:2512.02163v1`)**:
   - **Compiled statement**: Theorem 4.1 assumes only pointwise invertibility of
     $I - \frac{\partial c}{\partial p}(p, t)$ and local Lipschitz continuity of its inverse for all
     $t$, concluding global existence of $\bar{p}(t)$ and uniform-in-time $O(\epsilon)$ tracking on
     $[0, \infty)$.
   - **Discrepancies & quantitative hypotheses formalized**:
     - Without a uniform upper bound on the norm of $(I - \frac{\partial c}{\partial p}(p, t))^{-1}$
       (or uniform coercivity $\langle (I - J_p) v, v \rangle \ge (1 - \rho) \|v\|^2$ with $\rho < 1$),
       $(I - J_p)^{-1}$ can grow exponentially in time on unconstrained $(c, J_p, J_t)$ (where $c$ is
       unbounded and $1 - J_p < 0$), causing $\bar{p}(t)$ to blow up in finite time: refuted in
       `Papers.arxiv_2512_02163.main_result_blowup_counterexample`.
     - Even in the bounded-centroid regime where $\|c(p, t)\| \le 1/2$ and $I - J_p \equiv I$
       (explicitly realized by a 1-agent Voronoi centroid on $Q = [-1, 1]$ with uniformly positive
       density $\phi(q, t) = q^2 + 1/15 + q^3 \sin(t^2) \ge 1/15$ in
       `Papers.arxiv_2512_02163.uniform_c_eq_voronoiCentroid`), if $\frac{\partial c}{\partial t}(p, t)$
       grows unboundedly in $t$ (here $c(p, t) = \frac{1}{2}\sin(t^2)$), the time derivative of the
       slow manifold $h(p, t)$ is unbounded on $[0, \infty)$, preventing uniform-in-time $O(\epsilon)$
       closeness for any fixed $\epsilon > 0$: refuted in
       `Papers.arxiv_2512_02163.main_result_uniform_counterexample`.
   - **Lean verification**: `Papers.arxiv_2512_02163.tvdSP_main_result` in
     [`SingularPerturbationMain.lean`](Papers/arxiv_2512_02163/SingularPerturbationMain.lean) formalizes the repaired theorem
     with uniform $\epsilon^*$ preceding $(p_0, u_0)$ under explicit uniform one-sided Jacobian
     coercivity ($\rho < 1$), operator-norm bound ($\|J_p\| \le M_J$), bounded time derivative
     ($\|J_t\| \le B_{J_t}$), continuity and local Lipschitzness of $J_p$, and global joint Fréchet
     differentiability (`hc_fderiv`, `hh_fderiv`) with bounded derivatives
     $\|\partial_p h\| \le L_h$ and $\|\partial_t h\| \le B_t$ on `c` and `tvdCField`, alongside the
     trajectory-level lemmas `Papers.arxiv_2512_02163.tvdSP_uniform_approx_tvdC` and
     `Papers.arxiv_2512_02163.tvdSP_uniform_approx_of_jacobian_lt_one` in
     [`SingularPerturbationUniform.lean`](Papers/arxiv_2512_02163/SingularPerturbationUniform.lean) and the 2-agent nonlinear
     time-varying witness `Papers.arxiv_2512_02163.tvd_nonlinear_witness`.

## Module Map

- [`Papers/arxiv_2512_02163.lean`](Papers/arxiv_2512_02163/): top-level umbrella importing all modules below.
- [`Papers/arxiv_2512_02163/VoronoiCoverage.lean`](Papers/arxiv_2512_02163/VoronoiCoverage.lean): Section II Voronoi partitions
  (`voronoiRegion`, eq. `(1)`), interior disjointness and frontier containment
  (`disjoint_interior_voronoiRegion`, `voronoiRegion_inter_subset_frontier`), 1-hop and 2-hop
  Delaunay neighbor graphs (`delaunayNeighbors`, `delaunayTwoHopNeighbors`,
  `mem_delaunayTwoHopNeighbors_iff'`), measure-zero Voronoi boundary intersections, Section III
  locational cost (`locationalCost`, `voronoiCellCost`, eqs. `(7)`–`(8)`), partition optimality
  (`locationalCost_le_of_partition`, `voronoiCellCost_le_of_partition`), mass and centroid
  (`voronoiMass`, `voronoiCentroid`, `voronoiMass_pos`, `voronoiCentroid_mem`, eq. `(10)`), partial
  Fréchet derivative of $H$ (`hasFDerivAt_locationalCost_update`, eq. `(9)`), repaired cost gradient
  identity (`voronoiCostGrad_eq_two_smul_mass_sub_centroid`,
  `hasFDerivAt_locationalCost_update_eq_centroid`, eq. `(11)`), counterexamples
  (`erratum_def_dHdp2_counterexample`, `erratum_def_dHdp2_fderiv_counterexample`), CVT criticality and
  single-agent / joint local minima (`cvt_criticality_iff`,
  `fderiv_locationalCost_update_eq_zero_iff`, `isLocalMin_locationalCost_implies_cvt`,
  `isLocalMin_joint_locationalCost_implies_cvt`, eq. `(12)`), static Lloyd flow and time-varying CVT
  obstruction (`IsLloydSolution`, `lloyd_time_varying_cvt_obstruction`, eq. `(13)`), benchmark
  densities (`densityEx1`–`densityEx4`), and 2D non-vacuity witness (`voronoiCoverage_nonvacuity_witness`).
- [`Papers/arxiv_2512_02163/ContinuousControl.lean`](Papers/arxiv_2512_02163/ContinuousControl.lean): Section IV centralized
  `TVD-C` dynamics (`IsTvdCSolution`, `tvdCField`, eq. `(14)`), exponential CVT tracking convergence
  (`tvdC_error_eq_exp_smul`, `tvdC_norm_error_exp_decay`, `tvdC_error_tendsto_zero`,
  `tvdC_error_eq_exp_smul_of_hasFDerivAt`, `tvdC_error_tendsto_zero_of_hasFDerivAt`), global
  well-posedness (`existsUnique_isGlobalODESolutionIci_of_locallyLipschitz`,
  `existsUnique_tvdCSolution`, `existsUnique_tvdCSolution_of_locallyLipschitz`,
  `existsUnique_tvdCSolution_of_bounded`), fast-timescale least-squares objective and gradient
  (`leastSquaresObjective`, `leastSquaresGrad`, `hasFDerivAt_leastSquaresObjective`, eq. `(15)`),
  invertibility-induced positive definiteness (`posDef_transpose_mul_self_of_isUnit`), unique
  quasi-steady-state equilibrium (`leastSquaresGrad_eq_zero_iff`), `TVD-SP_ε` ODE predicate
  (`IsTvdSPSolution`, `isTvdSPSolution_smul_deriv_u`, eq. `(16)`), and boundary-layer exponential
  stability (`boundaryLayer_exp_stable`, `boundaryLayer_exp_stable_of_isUnit`).
- [`Papers/arxiv_2512_02163/TikhonovTheorem.lean`](Papers/arxiv_2512_02163/TikhonovTheorem.lean): Section II quantitative
  smooth Tikhonov singular perturbation theorem (`tikhonov_singularPerturbation_existsUnique`, plus
  trajectory-conditional lemma `tikhonov_singularPerturbation`, Theorem 2.1).
- [`Papers/arxiv_2512_02163/SingularPerturbationUniform.lean`](Papers/arxiv_2512_02163/SingularPerturbationUniform.lean):
  Neumann-series approximation `TVD-D_k` (`tvdDField`, `one_sub_mul_neumannSum`,
  `tvdDField_residual_eq`, `tvdDField_sub_tvdCField`, `tvdDField_sub_tvdCField_norm_le`,
  `tvdDField_tendsto_tvdCField`), global well-posedness of `TVD-SP_ε` (`tvdSPField`,
  `existsUnique_tvdSPGlobalODE`, `existsUnique_tvdSPSolution`,
  `existsUnique_tvdSPSolution_of_locallyLipschitz`), and uniform $O(\epsilon)$ singular perturbation
  convergence of `TVD-SP_ε` to `TVD-C` with uniform $\epsilon^*$ preceding $(B_h, p_0, u_0)$
  (`tvdSP_uniform_approx_of_ode`, `tvdSP_uniform_approx_tvdC`,
  `tvdSP_uniform_approx_tvdC_of_hasFDerivAt`, `tvdSP_uniform_approx_of_jacobian_lt_one`, Theorem 4.1).
- [`Papers/arxiv_2512_02163/SingularPerturbationMain.lean`](Papers/arxiv_2512_02163/SingularPerturbationMain.lean):
  trajectory-hypothesis-free statement of Theorem 4.1 (`tvdSP_main_result`) and
  concrete 2-agent nonlinear time-varying coverage witness (`tvd_nonlinear_witness`).
- [`Papers/arxiv_2512_02163/SingularPerturbationCounterexamples.lean`](Papers/arxiv_2512_02163/SingularPerturbationCounterexamples.lean):
  counterexamples for Theorem 2.1 (`tikhonov_init_sign_counterexample`,
  `tikhonov_attractivity_counterexample`, `tikhonov_attractivity_neighborhood_counterexample`) and
  Theorem 4.1 (`main_result_blowup_counterexample`,
  `main_result_uniform_counterexample` together with its 1D Voronoi realization
  `uniform_c_eq_voronoiCentroid`), plus the coupled nonlinear Tikhonov non-vacuity witness
  (`tikhonov_nonvacuity_witness`).
- [`Papers/arxiv_2512_02163/DistributedDecompositions.lean`](Papers/arxiv_2512_02163/DistributedDecompositions.lean): Section V
  block-matrix decomposition of $A = (I - J_p)^\top (I - J_p)$ and $b = -(I - J_p)^\top r$ over
  1-hop and 2-hop Delaunay neighborhoods (`IsDelaunaySparseJacobian`,
  `voronoiRegion_update_eq_of_not_mem_delaunayNeighbors`,
  `isDelaunaySparseJacobian_of_voronoiCentroid`, `blockEntries_normalMatrix_diag`,
  `blockEntries_normalMatrix_offDiag`, `blockMat_normalMatrix_eq_zero_of_not_mem`,
  `blockEntries_gradOffset`, `blockVec_normalMatrix_mulVec`, `isSymm_normalMatrix`, Lemma 5.1),
  and the two symmetric fresh/delayed gradient decompositions
  $\mathcal{A}^f + \mathcal{A}^d$ and $\mathsf{A}^f + \mathsf{A}^d$ (`freshMatrixAc`,
  `delayedMatrixAc`, `freshMatrixAf`, `delayedMatrixAf`, `blockVec_freshMatrixAc_mulVec`,
  `blockVec_delayedMatrixAc_mulVec`, `blockVec_freshMatrixAf_mulVec`,
  `blockVec_delayedMatrixAf_mulVec`, `gradient_decomp_Ac`, `gradient_decomp_Af`, Lemma 5.4).
- [`Papers/arxiv_2512_02163/DiscreteTimeConvergence.lean`](Papers/arxiv_2512_02163/DiscreteTimeConvergence.lean): Section V
  and Appendix discrete-time convergence analysis: forward Euler step (`forwardEulerStep`, eq. `(17a)`),
  2-hop fresh-information convergence (`twoHopFreshSeq_tendsto`, `twoHopFreshSeq_leastSquaresGrad_tendsto`,
  eqs. `(17b)`/`(19)`, Theorem 5.2), 1-hop all-neighbors-delayed convergence
  (`allNeighborsDelayedSeq_tendsto`, `allNeighborsDelayedSeq_leastSquaresGrad_tendsto`, eq. `(20)`,
  Theorem 5.3), Appendix root matrix positivity (`roots_matrix_posDef`, Lemma 0.1), 1-hop
  $2 \setminus 1$-neighbors-delayed and $2$-neighbors-delayed convergence
  (`hybridDelayedSeq_tendsto`, `twoMinusOneDelayedSeq_tendsto`, `twoNeighborsDelayedSeq_tendsto`,
  `twoMinusOneDelayedSeq_delaunay_tendsto`, `twoNeighborsDelayedSeq_delaunay_tendsto`,
  eqs. `(21)`–`(23)`, Theorem 5.5), and spectral-bound helpers (`lambdaMax_le`,
  `le_lambdaMin`).
- [`Papers/arxiv_2512_02163/DiscreteTimeWitnesses.lean`](Papers/arxiv_2512_02163/DiscreteTimeWitnesses.lean): non-vacuity
  witnesses for discrete-time Delaunay splittings: the $d = 1, n = 2$ hybrid convergence witness
  (`discreteConvergence_nonvacuity_witness`), the $d = 1, n = 3$ collinear Delaunay witness with
  $N_0 \cap N_0^2 = \emptyset$ (`delaunaySplitting_nonvacuity_witness`), and the $d = 2, n = 3$
  triangle Delaunay witness with overlapping $1$-hop and $2$-hop neighbors separating
  $\mathcal{A}^f, \mathcal{A}^d$ from $\mathsf{A}^f, \mathsf{A}^d$
  (`delaunaySplitting_triangle_witness_fin2`).
