# Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds (`arXiv:2503.12711v1`)

## Formalization Notes

All citations below refer to compiled lines of `root.tex` in `arXiv:2503.12711v1`.

### 1. Inverse of the Canonical Unit-Quaternion Retraction (`Section III`, unnumbered display equation at `root.tex` line 257)

- **Source statement (`arXiv:2503.12711v1`, Section III, `root.tex`, lines 250–259)**:
  Defining the canonical unit-quaternion retraction by $R_q(v) := q \cdot \exp(\omega)$ for $v = q \cdot \omega \in T_q\mathcal{Q}$ ($\omega \in \mathfrak{q} \cong \mathbb{R}^3$), the unnumbered display equation at `root.tex` line 257 states:
  $$R_q^{-1}(p) := q \cdot \log(q \cdot p^{-1}).$$
- **Note**:
  1. Solving $q \cdot \exp(\omega) = p$ on $\mathcal{Q} = S^3 \subset \mathbb{H}$ gives $\exp(\omega) = q^{-1} \cdot p$, so $\omega = \log(q^{-1} \cdot p)$ (and in $T_q\mathcal{Q}$, $q \cdot \log(q^{-1} \cdot p)$). By contrast, $q \cdot p^{-1}$ is not invariant under left multiplication $(q, p) \mapsto (gq, gp)$ and reverses the sign of the vector part at $q = 1$: when $q = 1$ and $p = \exp(\omega)$ with $0 < \|\omega\| < \pi$, $1 \cdot \log(1 \cdot p^{-1}) = \log(p^{-1}) = -\omega \neq \omega$.
  2. In Section V-A (`root.tex`, line 473), the retraction parameter is identified with $\omega \in \mathfrak{q} \cong \mathbb{R}^3$, so the inverse retraction valued in $\mathfrak{q}$ does not carry the left factor of $q$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_quatInvRetract_formula` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) constructs $q = 1 \in \mathcal{Q}$ and $p = R_1(\omega) = \exp(\omega)$ with $\omega = (\pi/4, 0, 0)$ and proves $(q : \mathbb{H}) \cdot \mathrm{pureQuat}(\log(q \cdot p^{-1})) = -\mathrm{pureQuat}(\omega) \neq \mathrm{pureQuat}(\omega)$.
- **Sharp amended statement**:
  `quatInvRetract q p := quatLog ((q : ℍ)⁻¹ * (p : ℍ))` (`Papers/arxiv_2503_12711/QuaternionAttitude.lean`), proved to satisfy `quatInvRetract_quatRetract_of_lt_pi` ($R_q^{-1}(R_q(\omega)) = \omega$ for $\|\omega\| < \pi$) and `quatRetract_quatInvRetract_of_re_gt_neg_one` ($R_q(R_q^{-1}(p)) = p$ whenever $\mathrm{Re}(q^{-1} \cdot p) > -1$).

### 2. Commutator Order in the Differential of Quaternion Rotation (`Section III`, `root.tex` line 241)

- **Source statement (`arXiv:2503.12711v1`, Section III, `root.tex`, lines 238–242)**:
  For $f(q) := q \cdot y_b \cdot q^{-1}$ with $y_b \in \mathbb{R}^3$ (identified with pure quaternions) and $[a, b] := a \cdot b - b \cdot a$, line 241 writes:
  $$\mathrm{d}f_q(v) = q \cdot [y_b, q^{-1} \cdot v] \cdot q^{-1}.$$
- **Note**:
  Differentiating $q \mapsto q \cdot y_b \cdot q^{-1}$ via $\mathrm{d}(q^{-1})_q(v) = -q^{-1} \cdot v \cdot q^{-1}$ yields
  $$\mathrm{d}f_q(v) = v \cdot y_b \cdot q^{-1} - q \cdot y_b \cdot q^{-1} \cdot v \cdot q^{-1} = q \cdot [q^{-1} \cdot v, y_b] \cdot q^{-1} = -q \cdot [y_b, q^{-1} \cdot v] \cdot q^{-1}.$$
  Section V-A (`root.tex`, line 500) uses the corrected commutator order $\mathbf{S}_i^k(\eta_i) = t_o^\top(q_i^k \cdot [(q_i^k)^{-1} \cdot \eta_i, y_b] \cdot (q_i^k)^{-1})$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_quatRotate_diff_sign` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) evaluates both expressions at $q = 1 \in \mathcal{Q}$, $y_b = e_3$, and $v = e_1 \in T_1\mathcal{Q}$, proving $\mathrm{d}f_1(v) = -2e_2$ whereas $1 \cdot [e_3, 1^{-1} \cdot e_1] \cdot 1^{-1} = +2e_2$.
- **Sharp amended statement**:
  `fderiv_quatRotate_apply` and `fderiv_attKeepOut` (`Papers/arxiv_2503_12711/QuaternionAttitude.lean`): $\mathrm{d}f_q(v) = q \cdot [q^{-1} \cdot v, y_b] \cdot q^{-1}$.

### 3. Coercivity / Penalty-Weight Hypothesis Omitted in Lemma IV.2 (`Section IV-D`, Lemma IV.2 in `\subsection{Geodesic Local Sub-problem}`, `root.tex` lines 406–411)

- **Source statement (`arXiv:2503.12711v1`, Section IV-D, Lemma IV.2, `root.tex`, lines 406–408)**:
  *"Suppose the stage costs $\phi(\cdot,\cdot), h(\cdot)$ are twice continuously differentiable and geodesically convex over the strongly geodesically convex sets $U \times V$ and $V$, respectively. Then a solution exists for (eq:LOCP)."*
- **Note**:
  In (`eq:LOCP`) (`root.tex`, lines 379–386), only the control perturbation is norm-bounded ($\|\xi_i\|_{u_i^k} \leq r^k$), while $\eta_i$ and the slack variables $(v_i, s_i')$ are unbounded in norm. Geodesic convexity of $\phi, h$ gives only positive semi-definiteness ($\nabla^2 \phi \succeq 0$, $\nabla^2 h \succeq 0$) without coercivity or positivity of the penalty weights $\lambda_i$. Taking $\mathcal{M} = \mathcal{U} = \mathbb{R}$, $N = 1$, $\phi(x, u) = 0$, $h(x) = x$, $f(x, u) = x$, $s(x, u) = 0$, $P(v, s') = |v| + \max(0, s')$, and $\lambda_0 = 0$, every $(\eta_0, \eta_1, \xi_0, v_0, s_0') = (0, t, 0, t, 0)$ with $t \in \mathbb{R}$ is feasible with $L^k = t \to -\infty$ as $t \to -\infty$, so no minimizer exists. (Algorithm 1, line 429, additionally assumes $\lambda > 0$.)
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_12711.erratum_lemma_locp_unbounded` (`Papers/arxiv_2503_12711/ErrataCounterexamples.lean`) proves on $\mathcal{M} = \mathcal{U} = \mathbb{R}$ that `IsLOCPFeasible` is inhabited at arbitrarily negative values of `penalizedLinearizedCost` and that no global minimizer exists.
- **Sharp amended statement**:
  `lemma_locp_exists_minimizer` (`Papers/arxiv_2503_12711/IntrinsicSCvx.lean`) proves existence of a global minimizer on the closed feasible set of (`eq:LOCP`) under the explicit coercivity bound $c \cdot (\sum_i \|v_i\| + \sum_{i,j} s'_{i,j}) - C_0 \leq L^k(\boldsymbol{\eta}, \boldsymbol{\xi}; \mathbf{v}, \mathbf{s}')$ with $c > 0$.

## Source & Attribution

- **Title**: *Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds*
- **Author(s)**: Spencer Kraisler, Mehran Mesbahi, Behcet Acikmese
- **Copyright**: Copyright © 2025 Spencer Kraisler, Mehran Mesbahi, Behcet Acikmese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12711 (`arXiv:2503.12711v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, propositions, lemmas, algorithms, and closed-form Lie-group formulas of `arXiv:2503.12711v1` (`root.tex`) inside `namespace Papers.arxiv_2503_12711`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized mathematical content (Sections II–V-A)**:
  - Discrete-time trajectory optimal control problem (`eq:OCP`) on smooth manifolds (using 0-indexed trajectories $(x_0, \dots, x_N)$ and $(u_0, \dots, u_{N-1})$ indexed over `Fin N`, consistent with `eq:traj-cost`), smooth curve differentials (`eq:diff`), partial differentials on product manifolds, smooth retractions, local inverse retractions, Euclidean retractions, and product trajectory retractions.
  - Intrinsic manifold linearization (`eq:differentials`), retraction curvature operator $\mathbf{D}_i^k$ (`eq:curvature-operator`), feasibility and vector-space special cases ($\mathbf{D}_i^k = \mathrm{id}$), and first-order Taylor approximation (Proposition IV.1).
  - Coordinate-free exact penalty (`eq:pen-cost`), block-diagonal second-order trajectory cost (`eq:lin-cost`, summed over `i : Fin N` from $0$ to $N - 1$ to match `eq:traj-cost` and `eq:pen-lin-cost`, with $[\eta_i, \eta_i]$ in the state quadratic Hessian term), feasibility of the geodesic local subproblem (`eq:LOCP`), existence of a global minimizer under coercivity of the penalized linearized objective (Lemma IV.2; see `## Formalization Notes` for why coercivity is required), orthonormal frame matrix representations, and Algorithm 1 (`iSCvx`) trust-region acceptance and radius updates.
  - Unit quaternion manifold $\mathcal{Q} = S^3 \subset \mathbb{H}$, tangent space characterization $T_q\mathcal{Q} = \{q \cdot \omega : \omega \in \mathfrak{q}\}$, orthonormal global frame $E_i(q) = q \cdot e_i$, active quaternion rotation differential, quaternion exponential and logarithm (`eq:lie-exp`), canonical retraction and inverse retraction (`eq:lie-retraction`), closed-form derivatives $\mathrm{d}\exp$ and $\mathrm{d}\log$, attitude kinematics and keep-out cone differentials $\mathbf{A}_i^k, \mathbf{B}_i^k, \mathbf{S}_i^k, \mathbf{D}_i^k$, Riemannian gradient and Hessian $\nabla h, \nabla^2 h$, and an explicit intended-domain non-vacuity witness on $\mathcal{Q}$.
- **Scope boundary**:
  - Section V-B (`Numerical Results`, Tables I–II) reports empirical Monte Carlo solver runtimes and iteration statistics from numerical simulations; those simulation tables are outside the scope of formal theorem proving.
  - Global convergence guarantees of `iSCvx` are not proved in `arXiv:2503.12711v1` (the paper cites existing Euclidean SCvx literature for parameter rationale) and are accordingly not claimed here.

## Module Inventory

| Module | Paper Section | Key Declarations (`Papers.arxiv_2503_12711`) |
| --- | --- | --- |
| `Papers/arxiv_2503_12711.lean` | Root re-export | Re-exports all four paper modules |
| `Papers/arxiv_2503_12711/ProblemAndRetraction.lean` | Sections II & III | `trajectoryCost`, `IsFeasibleTrajectory`, `IsOptimalTrajectory`, `differential_eq_curve_deriv`, `mfderiv_prod_eq_add`, `SmoothRetraction`, `LocalInverseRetraction`, `euclideanRetraction`, `trajRetraction` |
| `Papers/arxiv_2503_12711/IntrinsicSCvx.lean` | Section IV | `linDynStateOp`, `linDynControlOp`, `linConStateOp`, `linConControlOp`, `curvatureOp`, `remark_feasible_curvature_eq_id`, `remark_vectorSpace_curvature_eq_id`, `prop_first_order_approx_differential`, `prop_first_order_approx_littleO`, `penalizedCost`, `secondOrderTrajectoryCost`, `penalizedLinearizedCost`, `IsLOCPFeasible`, `lemma_locp_feasible_nonempty`, `lemma_locp_exists_minimizer`, `frameCoords`, `frameMatrix`, `gramMatrix`, `iscvxNextRadius`, `iscvxAcceptUpdate` |
| `Papers/arxiv_2503_12711/QuaternionAttitude.lean` | Sections III & V-A | `UnitQuaternion`, `pureQuat`, `quatVec`, `isUnitQuatTangent_iff_inv_mul_re_zero`, `quatGlobalFrame_orthonormal`, `fderiv_quatRotate_apply`, `quatExp`, `quatLog`, `quatLog_quatExp_of_lt_pi`, `quatExp_quatLog_of_re_gt_neg_one`, `quatRetract`, `quatInvRetract`, `fderiv_quatExp_zero`, `fderiv_quatExp_apply`, `fderiv_quatLog_apply`, `quatPenalty`, `attDynamics`, `attKeepOut`, `attLinDynState`, `attLinDynControl`, `attLinConState`, `attCurvatureOp`, `attRiemannianGrad`, `attRiemannianHess`, `attitude_guidance_concrete_nonvacuity` |
| `Papers/arxiv_2503_12711/ErrataCounterexamples.lean` | Formalization notes verification | `erratum_quatInvRetract_formula`, `erratum_quatRotate_diff_sign`, `erratum_lemma_locp_unbounded` |
