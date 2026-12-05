# Collapsing Categories for Regression with Mixed Predictors

Lean 4 formalization of Chaegeun Song, Zhong Zheng, Bing Li, and Lingzhou Xue, *"Collapsing Categories for Regression with Mixed Predictors"*, [arXiv:2511.06542v1](https://arxiv.org/abs/2511.06542).

## Overview and Scope

This repository formalizes the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2511.06542v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model formulation & subdifferential geometry (Section 2.1–2.3)**: Pairwise Vector Fused LASSO (PVF-LASSO) and General PVF-LASSO (GPVF-LASSO) objectives on block-structured Euclidean spaces `(ℝ^p)^m`, contiguous category partitions, group-collapse matrix `A`, within-group contrast matrix `B`, KKT optimality characterization, and piecewise subdifferential structure of pairwise `ℓ₂` fusion penalties.
- **Category collapsing consistency in linear regression (Section 2.3–2.4)**: Strict convexity and uniqueness of the full and reduced oracle estimators, the generalized irrepresentable condition (Assumption 1), deterministic KKT partition recovery, finite-variance score tail bounds, and asymptotic category collapsing consistency (`Theorem 2.7`).
- **Category collapsing consistency in general nonlinear regression & GLMs (Section 3)**: Hessian-weighted projection and Hessian-weighted generalized irrepresentable condition, deterministic and asymptotic category collapsing consistency for general convex differentiable losses (`Theorem 3.1`, incorporating the Hessian-weighting correction documented in Formalization Notes), specialization to canonical exponential-family Generalized Linear Models (GLMs), adaptive PVF-LASSO / GPVF-LASSO formulations, and a concrete counterexample demonstrating why unweighted projection/irrepresentability is insufficient in heteroskedastic nonlinear models.
- **Inexact Proximal Gradient (IPG) and Dual Block Coordinate Descent (BCD) optimization (Section 4)**: Strongly convex quadratic subproblems, exact proximal gradient operator, relative inexactness criterion, global cluster-point convergence for linear regression (`Theorem 4.1`), dual subproblem formulation, weak and strong duality, sufficient stopping criterion, cyclic BCD coordinate updates, finite-iteration termination (`Theorem 4.2`), and global cluster-point convergence for general nonlinear regression (`Assumption 2`, `Theorem 4.3`) with logistic regression step-size majorization.

Empirical simulation benchmarks (Section 5) and real-data experiments (Section 6) in the paper are numerical evaluations rather than mathematical theorems; concrete finite-dimensional benchmark witnesses are included to verify non-vacuity of the formalized model and optimization hypotheses.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2511_06542.Basic`](Papers/arxiv_2511_06542/Basic.lean) | Section 2.1–2.3 | `BlockVec`, `RespVec`, `pairPenalty`, `pvfLinearObj`, `gpvfObj`, `IsContiguousPartition`, `collapseOp`, `contrastOp`, `proposition_kkt`, `lemma_subdifferential_vecfuse`, `lemma_A_hat_gamma`, `lemma_remove_sets_vecfuse`, `lemma_orthogonal_vecfuse`, `lemma_remove_vector_vecfuse`, `lemma_balls` |
| [`Papers.arxiv_2511_06542.LinearIrrepresentable`](Papers/arxiv_2511_06542/LinearIrrepresentable.lean) | Section 2.3–2.4 | `pvfLinearEst`, `reducedPvfEst`, `reducedGramOp`, `irrepProj`, `irrepVector`, `irrepContrast`, `irrepVector_mem_smul_sameGroupSubdiffSum` |
| [`Papers.arxiv_2511_06542.ConsistencyLinear`](Papers/arxiv_2511_06542/ConsistencyLinear.lean) | Section 2.4 | `deterministic_pvf_recovery`, `prob_norm_adjoint_blockDesignOp_ge_le`, `theorem_category_collapsing_linear_case`, `theorem_category_collapsing_linear_case_iid` |
| [`Papers.arxiv_2511_06542.ConsistencyGeneral`](Papers/arxiv_2511_06542/ConsistencyGeneral.lean) | Section 3.1–3.3 | `hessianProjOp`, `deterministic_gpvf_recovery`, `theorem_category_collapsing_nonlinear_case`, `glmLoss`, `glmLossGrad`, `adaptivePvfWeights`, `adaptivePvfObj`, `adaptiveGpvfObj` |
| [`Papers.arxiv_2511_06542.GeneralCounterexample`](Papers/arxiv_2511_06542/GeneralCounterexample.lean) | Section 3.1 (Formalization note) | `heteroskedasticGaussianLoss`, `theorem_nonlinear_unweighted_irrep_counterexample` |
| [`Papers.arxiv_2511_06542.OptimizationIPG`](Papers/arxiv_2511_06542/OptimizationIPG.lean) | Section 4.1 | `pvfSubproblem`, `strongConvexOn_pvfSubproblem`, `exactProxGradMap`, `lipschitzWith_exactProxGradMap`, `IsInexactProxGradStep`, `ipg_step_decrease`, `ipg_clusterPt_isMinOn` |
| [`Papers.arxiv_2511_06542.OptimizationConvergence`](Papers/arxiv_2511_06542/OptimizationConvergence.lean) | Section 4.1–4.2 | `linSmoothGrad`, `linStepSize`, `thm_opt_ls`, `AssumptionGlmOpt`, `thm_opt_glm`, `thm_opt_glm_univ`, `logisticSmoothLoss`, `logisticStepSize`, `logisticSmoothLoss_quad_upper_bound` |
| [`Papers.arxiv_2511_06542.DualBCD`](Papers/arxiv_2511_06542/DualBCD.lean) | Section 4.1 | `dualFeasibleSet`, `dualRowSum`, `dualSubproblemObj`, `primalFromDual`, `weak_duality_pvfSubproblem`, `exists_dual_eq_neg_pvfSubproblem`, `sufficient_stopping_implies_inexact_step`, `ballProj`, `dualCoordUpdate`, `bcdSweep`, `bcdIter`, `thm_opt_ls_sub` |
| [`Papers.arxiv_2511_06542`](Papers/arxiv_2511_06542/) | All | Root umbrella importing all submodules above |

## Paper-to-Lean Correspondence

- **Lemma 2.1** (`lemma:A hat gamma`): `lemma_A_hat_gamma` in `Basic.lean`
- **Proposition 2.1** (`proposition:kkt`): `proposition_kkt_on`, `proposition_kkt` in `Basic.lean`
- **Lemma 2.2** (`lemma:subdifferential vecfuse`): `lemma_subdifferential_vecfuse` in `Basic.lean`
- **Lemma 2.3** (`lemma:remove sets vecfuse`): `lemma_remove_sets_vecfuse` in `Basic.lean`
- **Lemma 2.4** (`lemma:orthogonal vecfuse`): `lemma_orthogonal_vecfuse`, `range_contrastOp_eq_orthogonal` in `Basic.lean`
- **Lemma 2.5** (`lemma:remove vector vecfuse`): `lemma_remove_vector_vecfuse` in `Basic.lean`
- **Lemma 2.6** (`lemma:balls`): `lemma_balls`, `closedBall_inter_orth_subset_sameGroupSubdiffSum` in `Basic.lean`
- **Assumption 1** (`def:irrep`): `irrepVector`, `irrepContrast`, `irrepVector_mem_smul_sameGroupSubdiffSum` in `LinearIrrepresentable.lean`
- **Theorem 2.7** (`theorem:category collapsing: linear case`): `deterministic_pvf_recovery`, `theorem_category_collapsing_linear_case`, `theorem_category_collapsing_linear_case_iid` in `ConsistencyLinear.lean`
- **Theorem 3.1** (`theorem:category collapsing: nonlinear case`): `deterministic_gpvf_recovery`, `theorem_category_collapsing_nonlinear_case` in `ConsistencyGeneral.lean` (see Formalization Notes and `GeneralCounterexample.lean`)
- **Theorem 4.1** (`thm_opt_ls`): `thm_opt_ls` in `OptimizationConvergence.lean`
- **Theorem 4.2** (`thm_opt_ls_sub`): `thm_opt_ls_sub` in `DualBCD.lean`
- **Assumption 2** (`assu_glm_opt`) & **Theorem 4.3** (`thm_opt_glm`): `AssumptionGlmOpt`, `thm_opt_glm`, `thm_opt_glm_univ` in `OptimizationConvergence.lean`

## Formalization Notes

1. **Unweighted Projection and Irrepresentable Condition in Nonlinear Regression (Section 3.1, Theorem 3.1)**
   - **Original statement**: In `arXiv:2511.06542v1` (Section 3.1, Theorem 3.1), Conditions 5 and 6 require that $B^\top X^\top Q_{XA} \nabla_\eta \rho(Y, X A \gamma_0) = O_P(n^{1/2})$ using the unweighted orthogonal projection $Q_{XA} = I - X A (A^\top X^\top X A)^{-1} A^\top X^\top$, and that the unweighted generalized irrepresentable condition (Assumption 1) holds.
   - **Mathematical issue**: For a general nonlinear loss $\rho(Y, \eta)$ with Hessian $H = \nabla_{\eta\eta}^2 \rho(Y, X A \gamma_0)$ that is not a scalar multiple of the identity, the first-order KKT expansion around $\gamma_0$ satisfies
     $$A^\top X^\top H X A (\hat\gamma - \gamma_0) = -A^\top X^\top g_{\eta,0} - A^\top X^\top r - \lambda A^\top v(\hat\gamma),$$
     which projects the score and between-group subgradient via the **Hessian-weighted** projection
     $$P_H = X^\top H X A (A^\top X^\top H X A)^{-1} A^\top X^\top H$$
     rather than the unweighted projection $Q_{XA}$ / $P_{XA}$. When observation weights or Fisher information weights vary across categories within a true group, unweighted Assumption 1 can hold while $P_H v(\gamma_0) - v(\gamma_0)$ exits the interior of the within-group subdifferential cone, causing the global minimizer $\hat\beta$ to fail to collapse categories in that group for arbitrarily small $\lambda > 0$.
   - **Counterexample**: Formalized in [`GeneralCounterexample.lean`](Papers/arxiv_2511_06542/GeneralCounterexample.lean) (`theorem_nonlinear_unweighted_irrep_counterexample`): on a noiseless heteroskedastic Gaussian GLM with $m = 4$, $p = 1$, contiguous partition `sizes = ![2, 1, 1]`, $X = I_4$, observation weights $h = (1, 4, 1, 1)$, true group parameters $\gamma_0 = (4, 2, 0)$ ($\beta_0 = (4, 4, 2, 0)$), and $Y = X\beta_0$, unweighted Assumption 1 holds identically (`irrepVector X sizes γ₀ = 0`), whereas `hessianProjOp sizes X H (betweenSubgrad sizes γ₀) - betweenSubgrad sizes γ₀` has first two entries $(-6/5, 6/5)$ (lying outside `sameGroupSubdiffSum sizes`) and every global minimizer $\hat\beta$ satisfies $\hat\beta_0 \neq \hat\beta_1$ for all $\lambda \in (0, 1/4)$.
   - **Formalization**: Replace the unweighted projection $Q_{XA}$ and unweighted Assumption 1 in Theorem 3.1 with the Hessian-weighted projection $P_H$ and the Hessian-weighted interior irrepresentable condition `hessianProjOp sizes X H (betweenSubgrad sizes γ₀) - betweenSubgrad sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes` (under global convexity of $\rho(Y, \cdot)$ and strict margin $\eta \in (0, 1)$), as formalized in `theorem_category_collapsing_nonlinear_case` in [`ConsistencyGeneral.lean`](Papers/arxiv_2511_06542/ConsistencyGeneral.lean).

2. **Strict Interior Irrepresentable Margin, Contrast Scaling, and Design Conditioning (Section 2.4, Theorem 2.7)**
   - **Original statement**: In `arXiv:2511.06542v1` (Section 2.4, Theorem 2.7), category collapsing consistency is stated under Assumption 1 (`irrepVector`) and the tuning-rate condition $\sqrt{n} \prec \lambda \prec n$, leaving the strict interior margin and design-conditioning rates implicit.
   - **Formalization**: `theorem_category_collapsing_linear_case` in [`ConsistencyLinear.lean`](Papers/arxiv_2511_06542/ConsistencyLinear.lean) (and `irrepVector_mem_smul_sameGroupSubdiffSum` in [`LinearIrrepresentable.lean`](Papers/arxiv_2511_06542/LinearIrrepresentable.lean)) makes explicit: (a) a strict interior irrepresentable margin $\eta \in (0, 1)$ so that `irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes` (implied by the contrast-norm bound `‖irrepContrast X sizes γ₀ u a‖ ≤ (1 - η) * r_u / (r_u - 1)` for group size $r_u = \text{sizes } u \ge 2$), ensuring the KKT residual stays inside `sameGroupSubdiffSum sizes` under finite-sample score and subgradient perturbations; and (b) explicit design-conditioning hypotheses (`Function.Injective (X_u).mulVec`, reduced coercivity $c_1 n \|\gamma\|^2 \le \|X A \gamma\|^2$ with $c_1 > 0$, operator norm bound $\|X\| \le C_2 \sqrt{n}$ with $C_2 > 0$, and $O_P(\sqrt{n})$ score concentration $\|X^\top \varepsilon\| = O_P(\sqrt{n})$, which is discharged for deterministic designs with mean-zero, uncorrelated, bounded-variance errors in `theorem_category_collapsing_linear_case_iid`).

3. **Sublevel Compactness and Collar Hypotheses on Proper Open Domains (Section 4.2, Theorem 4.3)**
   - **Original statement**: In `arXiv:2511.06542v1` (Section 4.2, Assumption 2 and Theorem 4.3), the feasible domain $\mathcal{X} \subseteq \mathbb{R}^{mp}$ is assumed nonempty, open, and convex with bounded sublevel sets $\Omega(\hat{\beta}) = \{\beta \in \mathcal{X} : L(\beta) \le L(\hat{\beta})\}$ and Lipschitz continuous $\nabla L_1$ on $\Omega(\hat{\beta})$, while the proximal subproblem is relaxed to $\mathbb{R}^{mp}$.
   - **Mathematical issue**: When $\mathcal{X} \neq \mathbb{R}^{mp}$ is a proper open subset, boundedness of $\Omega(\beta^0)$ in $\mathcal{X}$ alone does not prevent unconstrained subproblem steps or the line segments $[\beta^t, \beta^{t+1}]$ from leaving $\mathcal{X}$, nor does it rule out $\Omega(\beta^0)$ approaching $\partial \mathcal{X}$ where $\nabla L_1$ may fail to remain uniformly Lipschitz on a neighborhood.
   - **Formalization**: `thm_opt_glm` in [`OptimizationConvergence.lean`](Papers/arxiv_2511_06542/OptimizationConvergence.lean) supplies initial-sublevel compactness (`hcomp : IsCompact Ω₀`) and a closed `cthickening` collar (`hcollar : ∃ r > 0, ∃ β₁ ∈ X_set, Metric.cthickening r Ω₀ ⊆ X_set ∧ ∀ y ∈ Metric.cthickening r Ω₀, L y ≤ L β₁`). On the full space `X_set = Set.univ`, `thm_opt_glm_univ` proves the full convergence conclusion from `AssumptionGlmOpt` alone.

4. **Minor Notational Slips in GLM Score and Spotify Weights (Sections 3.2 and 6)**
   - In Section 3.2 (Generalized linear models), the coordinate score formula carries a leading minus sign $-\dot{\theta}(\eta_{ui})[Y_{ui} - \dot{b}(\theta(\eta_{ui}))]$, which is omitted in the subsequent vector display $\nabla_\eta \rho(Y, X\beta) = \mathrm{diag}(\dot{\theta}(X\beta))[Y - (\dot{b}\circ\theta)(X\beta)]$; `glmLossGrad` in [`ConsistencyGeneral.lean`](Papers/arxiv_2511_06542/ConsistencyGeneral.lean) retains the exact leading minus sign matching `hasGradientAt_glmLoss`.
   - In Section 6 (Spotify music data), the weight $w_u = n_n^{-1}$ is a typographical slip for the inverse category sample size $n_u^{-1}$; `spotifyCategoryWeights` in [`ConsistencyGeneral.lean`](Papers/arxiv_2511_06542/ConsistencyGeneral.lean) uses `(n u : ℝ)⁻¹`.

## Source & Attribution

- **Title**: *Collapsing Categories for Regression with Mixed Predictors*
- **Authors**: Chaegeun Song, Zhong Zheng, Bing Li, Lingzhou Xue
- **Copyright**: Copyright © 2025 Chaegeun Song, Zhong Zheng, Bing Li, Lingzhou Xue
- **Source**: [https://arxiv.org/abs/2511.06542](https://arxiv.org/abs/2511.06542) (`arXiv:2511.06542v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adapted work are provided as-is without warranties of any kind (see CC BY 4.0 Section 5, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This formalization is an AI-generated Lean 4 translation and documentation adapted from the original preprint `arXiv:2511.06542v1`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.
