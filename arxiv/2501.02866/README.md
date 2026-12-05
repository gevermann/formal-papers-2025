# Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory (`arXiv:2501.02866v1`)

## Source & Attribution

- **Title**: *Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory*
- **Author(s)**: Isin M. Balci, Efstathios Bakolas
- **Copyright**: Copyright © 2025 Isin M. Balci, Efstathios Bakolas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02866 (`arXiv:2501.02866v1`); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This formalization covers **every compiled mathematical definition, assumption, problem formulation, lemma, proposition, theorem, corollary, and remark** in `main.tex` (`arXiv:2501.02866v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live strictly inside `namespace Papers.arxiv_2501_02866` and are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Multivariate Gaussian laws and Gaussian mixtures via `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianMixtureMeasure`, and `TauCeti.Probability.multivariateGaussianMixturePDFReal`.
- Bures–Wasserstein distance and discrete couplings via `PaperLib.MeasureTheory.OptimalTransport.GaussianBures` (`TauCeti.gaussianWassersteinSq`), `PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling` (`MeasureTheory.IsDiscreteCoupling`), and `PaperLib.Analysis.Matrix.OrthogonalProcrustes`.
- Randomized feedback policies as `ProbabilityTheory.Kernel` Markov kernels acting on `EuclideanSpace ℝ (Fin n)`.

Four localized discrepancies in compiled statements of `arXiv:2501.02866v1` (Lemma 2 non-symmetric matrix block, Theorems 2–3 swapped covariance indices in the epigraph cost constraint of Theorem 2, Theorem 4 tightness/invertibility/uniqueness conditions in the auxiliary per-step SDP, and the omitted step-cost constraint in the second Section 6 BCD subproblem) are documented in [`## Formalization Notes`](#formalization-notes), each paired with a formal counterexample theorem proved under standard Lean axioms on genuine controllable, positive-definite carriers and a sharp repaired theorem under which all downstream results hold.

The empirical plots, runtime charts, and `gym-pybullet-drones` simulation outputs in Section 8 (`main.tex:1188–1792`) are not reproduced as numerical solver runs; instead, `NumericalModels.lean` formalizes the exact 2D single-integrator and 4D planar double-integrator dynamical models, proves their controllability, extended covariance positive definiteness, and acceleration/velocity moment and Markov chance bounds, and provides explicit bimodal and drone-swarm instances satisfying all standing hypotheses (`numExp1_hardNlp_witness`, `numExp23_soft_and_total_witness`, `droneSwarm_stepBilinear_joint_witness`).

---

## Module Map

Root entry point: [`Papers/arxiv_2501_02866.lean`](Papers/arxiv_2501_02866/)

| Module | Paper sections & content |
| :--- | :--- |
| [`GmmWasserstein.lean`](Papers/arxiv_2501_02866/GmmWasserstein.lean) | Section 2 Preliminaries (Definitions 1–2): discrete OMT polytope, compactness, attainment, `GaussianMixture`, $W_2^2$, Bures–Wasserstein identity, and `gmmWassersteinSq` / `gmmWasserstein`. |
| [`LinearSystem.lean`](Papers/arxiv_2501_02866/LinearSystem.lean) | Section 2, 3, 5.D: `LinearDynamics`, state transition $\Phi_{k_2, k_1}$, controllability Gramian (Assumption 1), stacked trajectory matrices ($\mathbf{\Gamma}, \mathbf{H_u}, \mathbf{B_N}$), block selectors ($\mathbf{P}_k^x, \mathbf{P}_k^u$), and `QuadraticCost`. |
| [`DensitySteering.lean`](Papers/arxiv_2501_02866/DensitySteering.lean) | Section 2, 3, 8: Markov control policy kernels, joint state-control measure, Problems 1–5 (`IsHardGmmPolicyFeasible`, `softGmmPolicyObjective`, `IsTotalCostGmmPolicyFeasible`, `IsStepCostGmmPolicyFeasible`, `IsGaussianCovSteeringFeasible`), and controllability of `singleIntegrator2D` and `doubleIntegrator4D`. |
| [`SdpLemmas.lean`](Papers/arxiv_2501_02866/SdpLemmas.lean) | Section 3: orthogonal Gram factorization, nuclear-norm SDP characterization and uniqueness (Lemma 1), repaired block-SDP equivalence (`sdpLeft_equiv_sdpRightAtA_of_isUnit_det`, `sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`), non-symmetric counterexample (`lemma2_nonsymmetric_counterexample`), and two-sided covariance / Bures–Wasserstein SDP epigraphs. |
| [`CovarianceSteering.lean`](Papers/arxiv_2501_02866/CovarianceSteering.lean) | Section 3: affine feedback kernels, Gaussian mean/covariance decoupling, closed-form optimal mean steering (Proposition 1), optimal covariance steering (Proposition 2), alternative SDP cost representation (Corollary 1), convexity of $J_\mathrm{mean}^\star$ and $J_\mathrm{cov}^\star$, and $\mathbf{Q} = 0$ specialization (Remark 2). |
| [`GmmPolicy.lean`](Papers/arxiv_2501_02866/GmmPolicy.lean) | Section 4 & Section 7: randomized GMM policy class $\Pi_r$ (`gmmPolicyKernel`), exact joint mixture law and iterated expectations, intermediate and terminal GMM invariance (Proposition 3, Remark 3), and relative / uniform terminal PDF approximation error bounds (Propositions 5–6, Remark 8). |
| [`BilinearPrograms.lean`](Papers/arxiv_2501_02866/BilinearPrograms.lean) | Section 5.A–5.C: hard-constrained LP reduction (Theorem 1), soft-constrained bilinear program reduction (Theorem 2, Remark 4), total-cost-constrained bilinear program reduction (Theorem 3), and swapped-covariance counterexamples (`theorem2_swapped_theta_counterexample`, `theorem3_swapped_theta_counterexample`). |
| [`StepConstrained.lean`](Papers/arxiv_2501_02866/StepConstrained.lean) | Section 5.D: step-cost-constrained NLP, stage-cost convexity, Schur slack characterization, convexified step-cost bilinear program (`IsStepBilinearFeasible`), forward policy lift, and terminal GMM extraction (Theorem 4). |
| [`StepHelperPolicy.lean`](Papers/arxiv_2501_02866/StepHelperPolicy.lean) | Section 5.D: randomized Gaussian-branch helper kernel `gmmNoisyPolicyKernel` (from the proof of Theorem 4), unconditional feasibility/optimality (`isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`), and zero-slack deterministic extraction (`isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`). |
| [`StepAuxSdp.lean`](Papers/arxiv_2501_02866/StepAuxSdp.lean) | Section 5.D: auxiliary per-step SDP (`stepAuxSdpFeasible`), recursive state-feedback equations of Theorem 4, invertible-dynamics tightness/uniqueness (`exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`), deterministic policy reconstruction (`gmmPolicyKernel_of_tight_stepAuxSdp`), and Remark 6 Markov chance bound (`markov_controlNormSq_gt_le_of_expectedStepCost`). |
| [`StepCounterexamples.lean`](Papers/arxiv_2501_02866/StepCounterexamples.lean) | Section 5.D: controllable, positive-definite counterexamples to unguarded Theorem 4 tightness, intermediate covariance invertibility, and singular-$A_k$ uniqueness (`theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`, `theorem4_singular_stepStateCov_singleIntegrator2D`, `theorem4_non_tight_auxSdp_minimizer_singularA`). |
| [`BlockCoordinateDescent.lean`](Papers/arxiv_2501_02866/BlockCoordinateDescent.lean) | Section 6: biconvexity counterexample (`not_convexOn_mul`, `hessian_mul_not_posSemidef`), alternating BCD monotonicity (`bcd_alternating_monotone_and_feasible`), Remark 5 blockwise convexity, slack helper subproblems and recovery, literal second step-cost BCD subproblem counterexample (`stepBilinearSubProblem2_literal_counterexample`), small-$q$ artificial infeasibility, componentwise feasibility for $q \ge r$ (Proposition 4 and Remark 7 in compiled Section 6), and monotonicity in $q$. |
| [`NumericalModels.lean`](Papers/arxiv_2501_02866/NumericalModels.lean) | Section 8: 2D single-integrator (`numExpSingleSys`, `numExp1Cost`, `numExp23Cost`) and 4D drone-swarm (`droneSys`, `droneCost`, `droneExtCov`, `drone_accel_chance_bound`, `drone_expected_accel_vel_bounds`) models, plus joint bimodal and drone-swarm instances (`numExp1_hardNlp_witness`, `numExp23_soft_and_total_witness`, `droneSwarm_stepBilinear_joint_witness`). |

---

## Theorem & Claim Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_2501_02866` | Notes |
| :--- | :--- | :--- |
| Definition 1 | `wassersteinTwoSq`, `gaussianWassersteinSq_eq_wassersteinTwoSq` | Exact $W_2^2$ and Bures–Wasserstein identity. |
| Definition 2 | `GaussianMixture`, `transportPolytope`, `gmmWassersteinSq`, `gmmWasserstein`, `exists_isMinOn_gmmWassersteinSq` | Compactness, attainment, symmetry, nonnegativity. |
| Assumption 1 | `controllabilityGramian`, `LinearDynamics.IsControllable`, `isControllable_iff_posDef` | Equivalence with positive definiteness of $\mathcal{G}_{N:0}$. |
| Problems 1–4 | `IsHardGmmPolicyFeasible`, `softGmmPolicyObjective`, `IsTotalCostGmmPolicyFeasible`, `IsStepCostGmmPolicyFeasible` | Exact Markov-kernel formulations over randomized policies $\Pi$. |
| Problem 5 | `IsGaussianCovSteeringFeasible`, `isLeast_expectedTotalCost_affineFeedbackKernel` | Gaussian decoupling into mean and covariance steering. |
| Proposition 1 | `optMeanDual`, `optMeanControl`, `optMeanVal`, `isLeast_meanSteeringObj`, `existsUnique_meanSteeringObj`, `convexOn_optMeanVal` | Closed-form unique global minimizer and convexity. |
| Proposition 2 | `optCovGainOfOrthogonal`, `optCovGain_mem_and_isMinOn_of_svd`, `optCovVal`, `isLeast_covSteeringObj` | Closed-form SVD-based minimizer and optimal cost. |
| Lemma 1 | `nucNormSdpFeasible`, `isLeast_trace_nucNormSdpFeasible`, `existsUnique_isMinOn_trace_nucNormSdpFeasible_of_isUnit_det` | Nuclear-norm SDP characterization and uniqueness. |
| Lemma 2 | `sdpLeft_equiv_sdpRightAtA_of_isUnit_det`, `sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`, `lemma2_nonsymmetric_counterexample` | Repaired ($A^\top A$ in general; $A A^\top$ for symmetric $A$); see Formalization Notes. |
| Corollary 1 & Remark 2 | `covSteeringSdpObj`, `isLeast_covSteeringSdpObj`, `convexOn_optCovVal`, `optCovGainOfOrthogonal_of_Q_eq_zero` | Alternative SDP representation and $\mathbf{Q} = 0$ case. |
| Proposition 3 & Remark 3 | `gmmPolicyKernel`, `stateLawAt_gmmPolicyKernel_eq_toMeasure`, `terminalStateLaw_gmmPolicyKernel`, `terminalStateLaw_gmmPolicyKernel_eq_reindexed` | Exact mixture propagation and GMM invariance at all steps. |
| Theorem 1 | `hardLpCostMatrix`, `divWeights`, `hardNlp_optimal_of_lp_minimizer`, `isLeast_hardNlpObj` | Exact reduction of hard-constrained steering to LP. |
| Theorem 2 & Remark 4 | `IsSoftBilinearFeasible`, `softBilinear_of_softPolicy`, `softPolicy_optimal_of_softBilinear_isMinOn`, `theorem2_swapped_theta_counterexample` | Repaired epigraph cost constraint + counterexample; see Formalization Notes. |
| Theorem 3 | `IsTotalBilinearFeasible`, `totalBilinear_of_totalPolicy`, `totalPolicy_optimal_of_totalBilinear_isMinOn`, `theorem3_swapped_theta_counterexample` | Repaired epigraph cost constraint + counterexample; see Formalization Notes. |
| Theorem 4 & Remarks 5–6 | `IsStepBilinearFeasible`, `stepBilinear_of_stepPolicy`, `isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`, `isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`, `exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`, `gmmPolicyKernel_of_tight_stepAuxSdp`, `markov_controlNormSq_gt_le_of_expectedStepCost`, `StepCounterexamples.lean` | Helper policy, zero-slack reduction, invertible auxiliary-SDP repair, Markov bound, and 3 counterexamples; see Formalization Notes. |
| Section 6 BCD, Proposition 4 & Remark 7 | `bcd_alternating_monotone_and_feasible`, `convex_isSoftBilinearBlock1Feasible`–`convex_stepBilinearSubProblem2Feasible`, `isTotalBilinearFeasible_of_totalSlack1`–`isStepBilinearFeasible_of_stepSlack2`, `exists_isTotalBilinearFeasible_of_le`, `exists_isStepBilinearFeasible_of_le`, `totalBilinear_feasible_mono_q`, `stepBilinear_feasible_mono_q`, `stepBilinearSubProblem2_literal_counterexample`, `exists_infeasible_small_q_totalBilinear_and_stepBilinear` | BCD convexity, slack recovery, repaired second step-cost BCD subproblem, $q \ge r$ feasibility (Proposition 4, Remark 7), and $q < r$ infeasibility. |
| Propositions 5–6 & Remark 8 | `terminalStateLaw_withDensity_eq_withDensity`, `terminalPdfError_eq_sum_gaussianPDF`, `terminalPdfError_eq_sum_posterior`, `abs_terminalPdfError_div_le`, `abs_terminalPdfError_le` | Exact Lebesgue density propagation, relative error preservation, and uniform PDF error bound. |
| Section 8 Models | `numExp1_hardNlp_witness`, `numExp23_soft_and_total_witness`, `droneSwarm_stepBilinear_joint_witness`, `drone_accel_chance_bound`, `drone_expected_accel_vel_bounds` | Controllable 2D single-integrator and 4D drone-swarm models jointly inhabiting all main theorems. |

---

## Formalization Notes

During formalization of `main.tex` (`arXiv:2501.02866v1`), four localized mathematical discrepancies in compiled displays and theorem statements were identified, counterexampled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on controllable, positive-definite instances, and repaired so that all downstream results hold:

### 1. Lemma 2: Non-symmetric matrix block in SDP equivalence (`main.tex:461–476`)

- **Compiled statement (`arXiv:2501.02866v1`, `main.tex:461–468`)**: For any non-singular
  $A \in \mathbb{R}^{n \times n}$ and $M \in \mathbb{S}_n^{++}$, the SDP
  $$\min_{L \in \mathbb{R}^{n \times n}} \mathrm{tr}(L) \quad \text{s.t.} \quad
    \begin{bmatrix} A M A^\top & L \\ L^\top & I_n \end{bmatrix} \succeq 0$$
  is stated to be equivalent to
  $$\min_{L \in \mathbb{R}^{n \times n}} \mathrm{tr}(L) \quad \text{s.t.} \quad
    \begin{bmatrix} M & L \\ L^\top & A A^\top \end{bmatrix} \succeq 0.$$
- **Mathematical analysis**: Under the change of variables $L = A Y A^{-1}$ (`main.tex:471`),
  the Schur complement $M - A^{-1} L L^\top A^{-\top} \succeq 0$ becomes
  $M - Y A^{-1} A^{-\top} Y^\top = M - Y (A^\top A)^{-1} Y^\top \succeq 0$, whose block-matrix
  form has bottom-right block $A^\top A$ (optimal value $-\lVert A M^{1/2} \rVert_*$) rather than
  $A A^\top$ (optimal value $-\lVert A^\top M^{1/2} \rVert_*$). When $A$ is non-symmetric, these
  two optimal values can differ.
- **Formal counterexample**:
  `Papers.arxiv_2501_02866.lemma2_nonsymmetric_counterexample`
  (`Papers/arxiv_2501_02866/SdpLemmas.lean`) constructs an explicit non-singular $A \in \mathbb{R}^{2 \times 2}$
  and $M \in \mathbb{S}_2^{++}$ for which the optimal values of the two SDPs strictly disagree.
- **Repair and downstream impact**:
  - For arbitrary non-singular $A$, the exact equivalence holds with bottom-right block $A^\top A$
    (`Papers.arxiv_2501_02866.sdpLeft_equiv_sdpRightAtA_of_isUnit_det`).
  - When $A$ is symmetric (`A.IsSymm`), one has $A^\top A = A A^\top$ and the stated equivalence
    with $A A^\top$ holds verbatim
    (`Papers.arxiv_2501_02866.sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`).
  - All downstream applications in the paper (Corollary 1 and Theorems 2–4) invoke Lemma 2 with
    $A = \Sigma_0^{1/2}$, which is symmetric positive definite, so Corollary 1 holds without
    modification.

### 2. Theorems 2 and 3: Swapped covariance matrices in the epigraph cost constraint (`main.tex:720–721, 777`)

- **Compiled statement (`arXiv:2501.02866v1`, `main.tex:720–721`)**: The epigraph cost constraint
  in Theorem 2 (and inherited by reference in Theorem 3, `main.tex:777`) writes
  $$\mathbf{C}_{i,j} \ge J_\mathrm{mean}^\star(\mu_i^0, \mu_j^N) + \mathrm{tr}(\Theta_6 \Sigma_i^0)
    + \mathrm{tr}(\Theta_7 \Sigma_j^N) + \mathrm{tr}(L_{i,j} + L_{i,j}^\top).$$
- **Mathematical analysis**: By Corollary 1 (Eq. (23a), `main.tex:484`), the optimal covariance
  steering cost $J_\mathrm{cov}^\star(\Sigma_i^0, \Sigma_j^N)$ pairs $\Theta_6$ with the terminal
  covariance $\Sigma_j^N$ and $\Theta_7$ with the initial covariance $\Sigma_i^0$, i.e.,
  $\mathrm{tr}(\Theta_6 \Sigma_j^N) + \mathrm{tr}(\Theta_7 \Sigma_i^0)$.
  Because $\Theta_6$ and $\Theta_7$ are unequal whenever the state/terminal cost weights are
  asymmetric, swapping $\Sigma_i^0$ and $\Sigma_j^N$ alters both the optimal objective value in
  Theorem 2 and the feasibility set in Theorem 3.
- **Formal counterexamples**:
  - `Papers.arxiv_2501_02866.theorem2_swapped_theta_counterexample`
    (`Papers/arxiv_2501_02866/BilinearPrograms.lean`): on a controllable 2D single integrator with
    positive-definite initial and desired GMMs, the literal swapped bilinear program
    (`IsSoftBilinearSwappedFeasible`) attains objective value `6`, strictly below the true optimal
    soft-constrained steering value (which is at least `12`).
  - `Papers.arxiv_2501_02866.theorem3_swapped_theta_counterexample`
    (`Papers/arxiv_2501_02866/BilinearPrograms.lean`): on the same controllable 2D single
    integrator with budget $\kappa = 10$, the literal swapped total-cost program
    (`IsTotalBilinearSwappedFeasible`) is feasible with zero Wasserstein error, whereas the true
    total-cost-constrained problem is infeasible.
- **Repair and downstream impact**: Replacing the swapped terms with
  $\mathrm{tr}(\Theta_6 \Sigma_j^N) + \mathrm{tr}(\Theta_7 \Sigma_i^0)$ (`IsSoftBilinearFeasible`,
  `IsTotalBilinearFeasible`) restores exact equivalence for both Theorem 2
  (`Papers.arxiv_2501_02866.softPolicy_optimal_of_softBilinear_isMinOn`) and Theorem 3
  (`Papers.arxiv_2501_02866.totalPolicy_optimal_of_totalBilinear_isMinOn`), as well as the Section 6
  feasibility and BCD results.

### 3. Theorem 4: Tightness, intermediate covariance invertibility, and auxiliary-SDP uniqueness (`main.tex:817–894`)

- **Compiled statement (`arXiv:2501.02866v1`, `main.tex:817–894`)**: Under Assumption 1
  (controllability) alone, Theorem 4 states that the optimal deterministic feedback parameters
  $\mathbf{L}_{i,j}$ of a policy $\pi \in \Pi_r$ solving Problem 4 are extracted via the recursive
  state-feedback equations (`K_k^{i,j} = \bar{Y}_k^{i,j} (\Sigma_{i,j}^k)^{-1}`) from the global
  minimizer of the auxiliary per-step SDP of Theorem 4, asserting in the proof (`main.tex:891`) that
  the LMI constraint of the auxiliary per-step SDP is tight at optimality.
- **Mathematical analysis**:
  1. *Non-tight global minimizers of the step-cost bilinear program*: Even for a controllable 2D
     single integrator with positive-definite GMMs, the step-cost bilinear program of Theorem 4
     admits global minimizers with strictly positive Schur slack $\boldsymbol{\mathcal{W}}_{i,j} \neq 0$,
     for which the direct deterministic gain $\mathbf{L}_{i,j} = \mathbf{Y}_{i,j} (\Sigma_i^0)^{-1}$
     fails covariance steering (while the randomized Gaussian-branch helper policy in the proof of
     Theorem 4 succeeds).
  2. *Singular intermediate covariances*: Controllability of $(A_k, B_k)$ over the horizon does not
     prevent an optimal solution of the step-cost bilinear program from having a vanishing
     intermediate state covariance $\Sigma_{i,j}^k = 0$, rendering $(\Sigma_{i,j}^k)^{-1}$ in the
     feedback gain formula non-invertible and forcing the unique feasible point of the auxiliary
     per-step SDP to be non-tight.
  3. *Non-unique, non-tight auxiliary-SDP minimizers when $A_k$ is singular*: Even when the system
     is controllable, every $B_k$ is invertible, and every $\Sigma_{i,j}^k$ is strictly positive
     definite, a singular $A_k$ permits multiple global minimizers of the auxiliary per-step SDP,
     including a non-tight minimizer whose extracted gain $K_k = Y_k (\Sigma_{i,j}^k)^{-1}$ fails
     to steer $\Sigma_{i,j}^k$ to $\Sigma_{i,j}^{k+1}$.
- **Formal counterexamples** (`Papers/arxiv_2501_02866/StepCounterexamples.lean`):
  - `Papers.arxiv_2501_02866.theorem4_untight_stepBilinear_minimizer_singleIntegrator2D`
  - `Papers.arxiv_2501_02866.theorem4_singular_stepStateCov_singleIntegrator2D`
  - `Papers.arxiv_2501_02866.theorem4_non_tight_auxSdp_minimizer_singularA`
- **Repairs**:
  - **Unconditional randomized helper policy**: For every feasible (or optimal) solution of the
    step-cost bilinear program of Theorem 4, the randomized Gaussian-branch helper policy
    (`gmmNoisyPolicyKernel`) unconditionally achieves exact terminal GMM steering and satisfies all
    per-step cost constraints
    (`Papers.arxiv_2501_02866.isStepCostGmmPolicyFeasible_gmmNoisyPolicyKernel`,
    `Papers/arxiv_2501_02866/StepHelperPolicy.lean`).
  - **Zero-slack deterministic extraction**: Whenever the Schur slack vanishes, the deterministic
    policy `gmmPolicyKernel` with $\mathbf{L}_{i,j} = \mathbf{Y}_{i,j} (\Sigma_i^0)^{-1}$ is
    directly feasible and optimal
    (`Papers.arxiv_2501_02866.isStepCostGmmPolicyFeasible_gmmPolicyKernel_of_tight`).
  - **Repaired auxiliary-SDP deterministic reconstruction**: When $m = n$, every $A_k$ and $B_k$ is
    invertible, and every intermediate covariance $\Sigma_{i,j}^k$ is positive definite, the
    auxiliary per-step SDP of Theorem 4 admits a unique, tight global minimizer
    (`Papers.arxiv_2501_02866.exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`,
    `Papers/arxiv_2501_02866/StepAuxSdp.lean`), and the recursive state-feedback policy satisfies
    all Problem 4 constraints
    (`Papers.arxiv_2501_02866.gmmPolicyKernel_of_tight_stepAuxSdp`).

### 4. Section 6: Omitted step-cost constraint in the second step-cost BCD subproblem (`main.tex:1000–1001`)

- **Compiled statement (`arXiv:2501.02866v1`, `main.tex:1000–1001`)**: The second step-cost BCD
  block update minimizes $\mathrm{tr}(\mathbf{T}_{k+1}^\top \boldsymbol{\beta})$ over
  $\mathcal{S}_\mathrm{step}^2 = (\tilde{\boldsymbol{\lambda}}, \boldsymbol{\beta}, \mathbf{p}_N)$
  subject only to the simplex and marginal transport constraints of Theorem 2, omitting the per-step
  cost constraint of Theorem 4.
- **Mathematical analysis**: Because the per-step cost constraint of Theorem 4 depends linearly on
  $\tilde{\boldsymbol{\lambda}}$, omitting it allows the $\mathcal{S}_\mathrm{step}^2$-update to
  leave the feasible set of the step-cost bilinear program (and also contradicts the slack-relaxation
  discussion on `main.tex:1025`, which explicitly relaxes the per-step cost constraint in both
  subproblems).
- **Formal counterexample**:
  `Papers.arxiv_2501_02866.stepBilinearSubProblem2_literal_counterexample`
  (`Papers/arxiv_2501_02866/BlockCoordinateDescent.lean`) constructs a controllable 2D
  single-integrator instance where a literal minimizer of the second step-cost BCD subproblem
  attains objective value `0` while violating the per-step cost constraint and joint feasibility of
  the step-cost bilinear program.
- **Repair**: Including the per-step cost constraint in the second BCD subproblem
  (`IsStepBilinearSubProblem2Feasible`) yields a convex constraint set
  (`Papers.arxiv_2501_02866.convex_stepBilinearSubProblem2Feasible`), preserves joint feasibility
  and monotonicity along BCD iterates (`Papers.arxiv_2501_02866.bcd_alternating_monotone_and_feasible`),
  and matches the slack-recovery theorem (`Papers.arxiv_2501_02866.isStepBilinearFeasible_of_stepSlack2`).

### 5. Minor index and matrix-transpose slips resolved directly in formalization

- `main.tex:144`: writes $\Delta_N$ instead of $\Delta_M$ for the second marginal simplex (`GmmWasserstein.lean`).
- `main.tex:195`: writes $x'_k$ instead of $x'_N$ in the terminal stage cost $J_N(x_N)$ (`LinearSystem.lean`, matching line 190 and stacked $\mathbf{X'}$ on line 312).
- `main.tex:361, 491, 799`: writes $\mathbf{R} + \mathbf{H_u} \mathbf{Q} \mathbf{H_u}^\top$ for $M = \mathbf{R} + \mathbf{H_u}^\top \mathbf{Q} \mathbf{H_u}$ (matching line 396), omits the transpose on $\Theta_5$ in $\Theta_8$ (matching Eq. (20e)), and omits the transpose on the second $\mathbf{G}_{i,j}$ in the definition of $h(\cdot)$ (`CovarianceSteering.lean`).
- `main.tex:581–583, 1169–1180`: writes $\det(\mathbf{H}_{i,j}^{-1})$ without absolute-value bars in Lebesgue change-of-variables formulas (`GmmPolicy.lean`, using exact Jacobian $|\det(\mathbf{H}_{i,j}^{-1})| = \sqrt{\det(\Sigma_i^0)/\det(\Sigma_j^N)}$).
- `main.tex:694, 807, 824, 843`: writes upper index $r - 1$ and $(\mu_i^0, \Sigma_i^0, \mu_j^N, \Sigma_j^N)$ in the Section 5.B soft-constrained NLP objective instead of $t - 1$ and $(\mu_i^N, \Sigma_i^N, \mu_j^d, \Sigma_j^d)$ (`BilinearPrograms.lean`); cites Eq. (40c) for Eq. (40b) on line 807 and writes $\Phi_{0:N}^\top$ for $\Phi_{N:0}^\top$ on line 824 (`StepConstrained.lean`); writes $(\Sigma_i^k)^{-1}$ for $(\Sigma_{i,j}^k)^{-1}$ on line 843 (`StepAuxSdp.lean`).
- `main.tex:974, 983, 1010, 1024, 1026`: cites the Theorem 3 total-cost bilinear program for the Theorem 2 soft-constrained bilinear program on line 974, writes $\mathrm{tr}(\mathbf{C}_{k+1}^\top \boldsymbol{\beta}) \le \kappa$ for $\mathrm{tr}(\mathbf{C}_{k+1}^\top \tilde{\boldsymbol{\lambda}}) \le \kappa$ in prose on line 983 (matching the total-cost constraint of the second total-cost BCD subproblem on line 987), repeats $\mathcal{S}_\mathrm{soft}^1$ for $\mathcal{S}_\mathrm{soft}^2$ on line 1010, and writes strict $<$ where $\le$ suffices on lines 1024 and 1026 (`BlockCoordinateDescent.lean`).
