# Dynamics-aware Diffusion Models for Planning and Control (`arXiv:2504.00236v1`)

Lean 4 formalization of Darshan Gadginmath and Fabio Pasqualetti, *Dynamics-aware Diffusion Models
for Planning and Control* (`arXiv:2504.00236v1`).

## Overview & Scope

This formalization covers all mathematical definitions, algorithms, lemmas, theorems, remarks, and
concrete control formulations in `main.tex` (`arXiv:2504.00236v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms:

- **DDPM schedules and Gaussian transitions** (`Schedule.lean`): variance schedule axioms `(C1)`–`(C3)`,
  linear variance schedule $\beta_i = i/L$, one-step and cumulative signal retention $\alpha_i, \bar{\alpha}_i$,
  posterior conditional mean $\mu_q$, and forward/reverse multivariate Gaussian transition laws.
- **Stochastic LTI trajectories and behavioral matrix representation** (`Behavior.lean`): recursive
  state evolution $x(t+1) = Ax(t) + Bu(t) + w(t)$, variation-of-constants expansion, free and forced
  response matrices $\mathcal{A}, \mathcal{C}_T, \mathcal{C}_T^w$, stacked behavior matrices
  $\mathcal{F}, \mathcal{F}^w$, injectivity of $\mathcal{F}$, and exact characterization of
  $\mathrm{range}(\mathcal{F})$ as the subspace of noiseless admissible trajectories.
- **Moore–Penrose trajectory projection, Algorithm 1, and Lemma 1** (`ProjectionDenoising.lean`):
  orthogonal projector identity $\mathcal{F}\mathcal{F}^\dagger = P_{\mathrm{im}(\mathcal{F})}$,
  deterministic and zero-mean stochastic least-squares optimality, scheduled projection operator
  $\sqrt{1-\beta_{i-1}} P_{\mathcal{S}} + \sqrt{\beta_{i-1}} I$, and proof that Algorithm 1
  outputs an admissible, maximum-likelihood trajectory at $i = 1$ ($\beta_0 = 0$).
- **Closed-loop linear/affine feedback and Theorem 2** (`LinearFeedback.lean`): closed-loop
  trajectory recursion, exact multivariate Gaussian distribution $\mathbb{P}(\mathcal{T}\mid\mathcal{E}) = \mathcal{N}(\mu_{\mathcal{T}\mid\mathcal{E}}, \Sigma_{\mathcal{T}\mid\mathcal{E}})$,
  admissibility of $\mu_{\mathcal{T}\mid\mathcal{E}}$, state mean/covariance recursions,
  Mahalanobis distance counterexamples and sharp contraction theorems (see `## Formalization Notes`).
- **Willems' Fundamental Lemma, Algorithm 2, and Remark 1** (`HankelUnknownDynamics.lean`):
  block Hankel matrices $H_{T+1}(x), H_T(u)$, complete proof of Willems' Fundamental Lemma from
  Mathlib via Cayley–Hamilton and finite-horizon controllability, order-$T$ counterexample (see
  `## Formalization Notes`), equivalence of Algorithm 2 with Algorithm 1, and coordinate-linearizable
  nonlinear dynamics.
- **4D double integrator LQR and waypoint-tracking models** (`DoubleIntegrator.lean`): exact 4D
  discretized double integrator matrices $(A, B)$, controllability, positive definite LQR weights
  $(Q, R)$ and Riccati optimal controller verification, non-convex waypoint tracking and circular
  obstacle avoidance objective, and joint non-vacuity instantiation.

Empirical simulation plots and neural network training experiments in Section IV (Figures 2–3) are
outside the scope of theorem proving; the mathematical models, cost functionals, and dynamical
admissibility guarantees of Section IV are formalized in `DoubleIntegrator.lean`.

## Module Map

- [`Papers/arxiv_2504_00236.lean`](Papers/arxiv_2504_00236/) — Root umbrella importing all modules
- [`Papers/arxiv_2504_00236/Schedule.lean`](Papers/arxiv_2504_00236/Schedule.lean) — DDPM schedules `(C1)`–`(C3)` and Gaussian kernels
- [`Papers/arxiv_2504_00236/Behavior.lean`](Papers/arxiv_2504_00236/Behavior.lean) — LTI response matrices and behavior subspace
- [`Papers/arxiv_2504_00236/ProjectionDenoising.lean`](Papers/arxiv_2504_00236/ProjectionDenoising.lean) — Moore–Penrose projection, Algorithm 1, and Lemma 1
- [`Papers/arxiv_2504_00236/LinearFeedback.lean`](Papers/arxiv_2504_00236/LinearFeedback.lean) — Theorem 2 closed-loop Gaussian law and Mahalanobis contraction
- [`Papers/arxiv_2504_00236/HankelUnknownDynamics.lean`](Papers/arxiv_2504_00236/HankelUnknownDynamics.lean) — Willems' Fundamental Lemma, Algorithm 2, and Remark 1
- [`Papers/arxiv_2504_00236/DoubleIntegrator.lean`](Papers/arxiv_2504_00236/DoubleIntegrator.lean) — Section IV 4D double integrator instantiation
- `## Formalization Notes` — Source discrepancies, counterexamples, and amended statements

## Correspondence with `main.tex`

| Paper Item | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Variance schedule `(C1)`–`(C3)` & linear schedule | Section II.A, Conditions `(C1)`–`(C3)` | `IsVarianceSchedule`, `linearSchedule`, `isVarianceSchedule_linearSchedule` |
| Signal retention $\alpha_i, \bar{\alpha}_i$, $\mu_q$, kernels | Section II.A, Equations (3)–(4) and unnumbered displays | `signalRetention`, `cumSignalRetention`, `ddpmPosteriorMean`, `ddpmForwardLaw`, `ddpmReverseLaw` |
| Stochastic LTI system & behavior matrix $\mathcal{F}, \mathcal{F}^w$ | Sections II, III.A, Equations (1) and (5) | `noisyStateTrajectory`, `freeResponseMat`, `forcedResponseMat`, `noiseResponseMat`, `behaviorMat`, `noiseBehaviorMat`, `packTrajectory_noisyStateTrajectory`, `mem_range_behaviorMat_iff` |
| Least-squares projection $\mathcal{F}\mathcal{F}^\dagger \hat{\tau}$ | Section III.A, Equation (6) | `behaviorCLM_comp_moorePenrose`, `norm_sub_behaviorProjector_le`, `expected_sq_norm_sub_minimized` |
| Problem 1 & Algorithm 1 | Sections II.B, III.A, Equation (7), Problem 1, and Algorithm 1 | `scaledProjector`, `knownDynamicsDenoiseStep`, `knownDynamicsDenoiseIter` |
| Lemma 1 (Admissible & ML trajectory generation) | Section III.A, Lemma 1 and Equation (8) | `lemma_1_admissible_trajectory`, `lemma_1_max_likelihood_trajectory` |
| Theorem 2 (Linear/affine feedback Gaussian law & Mahalanobis contraction) | Section III.A, Theorem 2, Equations (9)–(11) | `closedLoopStateTrajectory`, `law_closedLoopTraj_eq_multivariateGaussian`, `closedLoopMeanTraj_mem_admissibleSubspace`, `norm_sub_mean_terminal_le`, `mahalanobisSq_behaviorProjector_le_of_commute`, `mahalanobisSq_weightedBehaviorProjector_le` |
| Problem 2, Willems' Fundamental Lemma & Algorithm 2 | Sections II.B, III.B, Equations (12)–(15), Problem 2, and Algorithm 2 | `blockHankelMat`, `trajectoryHankelMat`, `IsPersistentlyExciting`, `willems_fundamental_lemma`, `unknownDynamicsDenoiseIter`, `unknownDynamicsDenoiseIter_eq_knownDynamicsDenoiseIter`, `algo_2_admissible_trajectory`, `algo_2_max_likelihood_trajectory` |
| Remark 1 (Nonlinear systems & linearizing coordinates) | Section III.B, Remark 1 | `nonlinear_admissible_of_lifted_admissible`, `algo_2_nonlinear_admissible_trajectory` |
| 4D double integrator LQR & waypoint/obstacle models | Section IV, Subsections IV.A–IV.B, Equations (16)–(18) | `doubleIntegratorA`, `doubleIntegratorB`, `isControllable_doubleIntegrator`, `doubleIntegrator_lqrOptimalControl_optimal`, `waypointObstacleCost`, `doubleIntegrator_algo1_exact_dynamics`, `doubleIntegrator_joint_nonvacuity` |

## Formalization Notes

Mathematical discrepancies identified in the compiled source `main.tex`
(*Dynamics-aware Diffusion Models for Planning and Control*, Darshan Gadginmath and Fabio
Pasqualetti, `arXiv:2504.00236v1`), together with compiling counterexamples on canonical carriers
and sharp amended theorems.

### 1. Unconditioned Mahalanobis Distance Monotonicity in Theorem 2

- **Compiled location**: `main.tex`, Section III.A, Theorem 2 (Equations (9)–(10)).
- **Statement in source**: Theorem 2 asserts that at every reverse denoising iteration $i$ of
  Algorithm 1,
  $$d(\tau'_{i-1} \mid \mathbb{P}(\mathcal{T}\mid\mathcal{E})) \le d(\tau'_i \mid \mathbb{P}(\mathcal{T}\mid\mathcal{E})), \qquad d(\tau \mid \mathbb{P}(\mathcal{T}\mid\mathcal{E})) = \|\tau - \mu_{\mathcal{T}\mid\mathcal{E}}\|^2_{\Sigma_{\mathcal{T}\mid\mathcal{E}}^{-1}}.$$
- **Note**:
  1. *Euclidean projector versus $\Sigma^{-1}$-weighted inner product*: Even in the deterministic
     zero-noise limit ($\epsilon_i = 0$) with identity network prediction ($\hat{\tau}_0 = \tau'_1$),
     $\mu_{\mathcal{T}\mid\mathcal{E}} = 0 \in \mathcal{S}$, strictly positive definite precision
     $\Sigma_{\mathcal{T}\mid\mathcal{E}}^{-1} \succ 0$, and at the final step $i = 1$ ($\beta_0 = 0$),
     the projection operator $P(0) = P_{\mathcal{S}} = \mathcal{F}\mathcal{F}^\dagger$ is
     orthogonal with respect to the standard Euclidean inner product rather than the
     $\Sigma^{-1}$-weighted inner product. Whenever $P_{\mathcal{S}}$ does not commute with
     $\Sigma_{\mathcal{T}\mid\mathcal{E}}$, Euclidean projection can strictly *increase* the
     Mahalanobis distance.
  2. *Additive reverse diffusion noise*: In Algorithm 1 (Equation (7)), $\hat{\tau}_{i-1} = \mu_\theta(\tau'_i, i, x_{\mathrm{init}}, \mathcal{E}) + \sqrt{\beta_i}\epsilon_i$. Starting at $\tau'_i = \mu_{\mathcal{T}\mid\mathcal{E}}$ (where $d(\tau'_i) = 0$) with $\sqrt{\beta_i}\epsilon_i \notin \ker(P(\beta_{i-1}))$ yields $d(\tau'_{i-1}) > 0 = d(\tau'_i)$.
- **Compiling counterexamples (`Papers/arxiv_2504_00236/LinearFeedback.lean`)**:
  - `Papers.arxiv_2504_00236.mahalanobisSq_behaviorProjector_not_mono_counterexample`: exhibits a
    1-state, 1-input LTI system ($T = 1$, $A = [0]$, $B = [1]$) with $\mu = 0 \in \mathcal{S}$,
    strictly positive definite precision matrix $W = \mathrm{diag}(1) \oplus \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix} \succ 0$, $\epsilon_1 = 0$, and $\beta_0 = 0$, where $d_M(\tau'_1; 0, W) = 4 < 5 = d_M(\tau'_0; 0, W)$.
  - `Papers.arxiv_2504_00236.mahalanobisSq_noisy_step_not_mono_counterexample`: exhibits an
    exact transition from $d_M(\tau'_1; \mu, I) = 0$ to $d_M(\tau'_0; \mu, I) = 1 > 0$ under
    nonzero step noise $\sqrt{\beta_1}\epsilon_1$.
- **Adjusted formulations (`Papers/arxiv_2504_00236/LinearFeedback.lean`)**:
  - `norm_sub_mean_terminal_le`: because $\mu_{\mathcal{T}\mid\mathcal{E}} \in \mathcal{S}$, the
    terminal projection step ($\beta_0 = 0$) strictly contracts the Euclidean squared distance
    $\|\tau'_0 - \mu_{\mathcal{T}\mid\mathcal{E}}\|^2 \le \|\hat{\tau}_0 - \mu_{\mathcal{T}\mid\mathcal{E}}\|^2$.
  - `mahalanobisSq_behaviorProjector_le_of_commute` & `mahalanobisSq_behaviorProjector_le_isotropic`:
    $P_{\mathcal{S}}$ contracts the Mahalanobis distance whenever $W \succeq 0$ commutes with
    $P_{\mathcal{S}}$ (in particular for isotropic $W = c I$, $c \ge 0$).
  - `mahalanobisSq_weightedBehaviorProjector_le`: replacing $P_{\mathcal{S}}$ with the
    $W$-orthogonal projector $P_{\mathcal{S}}^W$ contracts $d_M(\cdot; \mu, W)$ unconditionally
    for every $W \succ 0$ and $\mu \in \mathcal{S}$.

### 2. Singularity of Closed-Loop Trajectory Covariance $\Sigma_{\mathcal{T}\mid\mathcal{E}}$

- **Compiled location**: `main.tex`, Section III.A, Theorem 2 (Equations (9)–(10)).
- **Statement in source**: Theorem 2 writes the Mahalanobis distance using the matrix inverse
  $\Sigma_{\mathcal{T}\mid\mathcal{E}}^{-1}$ of the covariance of optimal trajectories under
  deterministic initial state $x(0) = x_{\mathrm{init}}$ and linear feedback $u(t) = K(t\mid\mathcal{E})x(t)$.
- **Note**: Because $x(0)$ is deterministic and $u(t) = K(t\mid\mathcal{E})x(t)$
  constrains all control components linearly in terms of the states, the covariance matrix
  $\Sigma_{\mathcal{T}\mid\mathcal{E}} \in \mathbb{R}^{(n(T+1)+mT) \times (n(T+1)+mT)}$ has
  rank at most $nT < n(T+1) + mT$ whenever $m \ge 1$ and $T \ge 1$, so it is singular and
  non-invertible.
- **Compiling counterexample (`Papers/arxiv_2504_00236/LinearFeedback.lean`)**:
  - `Papers.arxiv_2504_00236.closedLoopTrajCov_not_invertible_of_pos_control`: proves
    `¬ IsUnit (closedLoopTrajCov A B K T)` for every system with $m \ge 1$ and $T \ge 1$.
- **Formalization**: Formalize the Mahalanobis quadratic form `mahalanobisSq` / `mahalanobisSqCLM` for an
  arbitrary positive semidefinite/definite precision operator $W$ (which accommodates
  $\Sigma_{\mathcal{T}\mid\mathcal{E}}^\dagger$ on $\mathrm{im}(\Sigma_{\mathcal{T}\mid\mathcal{E}})$
  or non-degenerate precision matrices $W \succ 0$).

### 3. Persistency-of-Excitation Order in Willems' Fundamental Lemma

- **Compiled location**: `main.tex`, Section III.B, Equations (12)–(13).
- **Statement in source**: Section III.B states that an input signal $u(0:S)$ is persistently
  exciting of order $T$ if $H_T(u)$ has full row rank, and invokes Willems' Fundamental Lemma
  to conclude that $\begin{bmatrix} H_{T+1}(x) \\ H_T(u) \end{bmatrix}$ spans all length-$T$
  system trajectories $\tau \in \mathrm{im}(\mathcal{F})$.
- **Note**: For a controllable discrete-time LTI system of state dimension
  $n$, persistency of excitation of order $T$ alone is insufficient to recover the full
  $(n + mT)$-dimensional behavior subspace $\mathrm{im}(\mathcal{F})$: because the initial state
  $x(0) \in \mathbb{R}^n$ is unknown, the classical state-space form of Willems' Fundamental Lemma
  requires persistency of excitation of order $T + n$ (full row rank of $H_{T+n}(u)$).
- **Compiling counterexample (`Papers/arxiv_2504_00236/HankelUnknownDynamics.lean`)**:
  - `Papers.arxiv_2504_00236.not_willems_of_order_T_only`: exhibits a controllable 2-state,
    1-input system ($n = 2, m = 1, T = 1, S = 1$) with $x(0) = 0$ and $u(0) = 1, u(1) = 0$ where
    $H_1(u) = [1]$ has full row rank ($T = 1$), yet $\mathrm{im}\!\begin{bmatrix} H_2(x) \\ H_1(u) \end{bmatrix}$ has dimension $1 < 3 = \dim \mathrm{im}(\mathcal{F})$.
- **Adjusted formulation (`Papers/arxiv_2504_00236/HankelUnknownDynamics.lean`)**:
  - `willems_fundamental_lemma`: proves $\mathrm{im}\!\begin{bmatrix} H_{T+1}(x) \\ H_T(u) \end{bmatrix} = \mathrm{im}(\mathcal{F})$
    unconditionally from Mathlib under controllability of $(A, B)$ and persistency of excitation
    of order $T + n$ (`IsPersistentlyExciting u (T + n) S`).

### 4. Minor Notation & Indexing Corrections Handled in Formalization

- **Projection scaling weight and schedule boundary (Section III.A, Equation (7) and accompanying prose)**:
  The prose immediately following Equation (7) states that the projection is scaled by
  $\sqrt{1 - \bar{\alpha}_i}$ and that $1 - \bar{\alpha}_i \to 1$ as $i \to 0$. Under
  Conditions `(C1)`–`(C3)`, $\alpha_i = 1 - \beta_i \in [0, 1]$ and
  $\bar{\alpha}_i = \prod_{s=1}^i \alpha_s \to 1$ as $i \to 0$, so $1 - \bar{\alpha}_i \to 0$
  rather than $1$; the actual update in Equation (7) and Algorithm 1 uses the weight
  $\sqrt{1 - \beta_{i-1}}$, which indeed approaches $1$ at the final step $i = 1$ ($\beta_0 = 0$).
  At the opposite schedule boundary $i = L$ ($\beta_L = 1$), $\alpha_L = 0$ and $\bar{\alpha}_L = 0$,
  so the DDPM posterior mean $\mu_q$ in Section II.A is well-defined on the interior regime
  $\alpha_i > 0$ ($\beta_i < 1$) and $\bar{\alpha}_i < 1$.
- **Closed-loop sign and transpose (Section III.A, proof of Theorem 2)**: For $u(t) = K(t\mid\mathcal{E})x(t)$
  in $x(t+1) = Ax(t) + Bu(t) + w(t)$, the closed-loop state matrix is $\tilde{A}(t) = A + BK(t\mid\mathcal{E})$
  (rather than $A - BK(t\mid\mathcal{E})$), and the control covariance is $\mathrm{Cov}[u(t)] = K(t\mid\mathcal{E})\,\mathrm{Cov}[x(t)]\,K(t\mid\mathcal{E})^\top$.
- **Hankel matrix column dimension (Section III.B, Equations (12)–(13))**: Both $H_{T+1}(x)$ and
  $H_T(u)$ have $S - T + 1$ columns (indexing $x(0:S)$ and $u(0:S-1)$) so they stack vertically
  into $\mathcal{H} \in \mathbb{R}^{(n(T+1)+mT) \times (S - T + 1)}$, and the combination vector
  satisfies $g \in \mathbb{R}^{S - T + 1}$.
- **Obstacle summation index (Section IV.B, Equation (18))**: The inner sum over
  $j = 1, \dots, O$ obstacles uses obstacle center $o_j$ and radius $r_j$ applied to the 2D
  planar position coordinates $(x_0(t), x_1(t))$.

## Source & Attribution

- **Title**: *Dynamics-aware Diffusion Models for Planning and Control*
- **Author(s)**: Darshan Gadginmath, Fabio Pasqualetti
- **Copyright**: Copyright © 2025 Darshan Gadginmath, Fabio Pasqualetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00236 (`arXiv:2504.00236v1`); arXiv cs.RO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
