# Formalization of `arXiv:2505.13499v1`

Lean 4 formalization of *Optimal Control for Transformer Architectures: Enhancing Generalization, Robustness and Efficiency* (`arXiv:2505.13499v1`).

## Source & Attribution

- **Title**: *Optimal Control for Transformer Architectures: Enhancing Generalization, Robustness and Efficiency*
- **Author(s)**: Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis
- **Copyright**: Copyright © 2025 Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13499 (`arXiv:2505.13499v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, derivations, algorithms, lemmas, propositions, theorems, and generalization/robustness bounds in the compiled preprint (`main_arxiv_neurips2025.tex`, `arXiv:2505.13499v1`), spanning Sections 1, 2, 3, 4 and Appendices B, D, E, F.1–F.7, G, and H.1–H.4.
- **Statement discrepancies**: Three statement discrepancies in the compiled preprint—open-domain vs. global Legendre inversion in Appendix G Lemma 2, Dirac feedback non-uniqueness vs. open-loop/full-support uniqueness in Theorem 1, and missing diameter scaling and low-dimension cases in Appendix H.4—are witnessed by compiling counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes).
- **Empirical and narrative sections**: Section 5, Section 6, Appendix A (literature review), Appendices C and I, and the NeurIPS checklist consist of empirical benchmark evaluations (Point Cloud, MNIST, Cats & Dogs, IMDb, nanoGPT, GPT-2), training curves, hyperparameter sweeps, GPU timings, and prose discussion.

## Module Map

- [Papers/arxiv_2505_13499.lean](Papers/arxiv_2505_13499/) — Public umbrella importing all paper modules.
- [Defs.lean](Papers/arxiv_2505_13499/Defs.lean) — Matrix vectorization (`vecMatrix`, `vecFlatEquiv`), Frobenius geometry, output operator norm (`outputOpNorm`), regression/classification losses, multihead self-attention (`thickstunMHSACol`, `selfAttentionCol`), standard vs. OT-Transformer forward passes (`standardTransformerForward`, `otEulerTrajectory`), and continuous-time optimal-control functionals.
- [ArchitectureAndOT.lean](Papers/arxiv_2505_13499/ArchitectureAndOT.lean) — Appendix D multihead self-attention matrix-form equivalence (`thickstunMHSACol_eq_matrixMHSAColWithLN`, `thickstunMHSACol_id_eq_selfAttentionCol`), Algorithm 1 forward-pass accumulator & single-step equivalence (`otDiscreteRegAux_eq_otDiscreteReg`, `otDiscreteSampleObjective_one_step`), and Appendix E Benamou–Brenier / continuity-equation pushforward & Lagrange-multiplier equivalence (`wassersteinEDist_sq_hidden_eq_sInf_continuityEquation`, `saddlePoint_hardConstrained_iff_controlSampleObjective`, `exact_penalty_hardConstrained_of_gt_multiplier`).
- [LossRegularity.lean](Papers/arxiv_2505_13499/LossRegularity.lean) — Appendix F.1 softmax Euclidean $1$-Lipschitzness (`lipschitzWith_one_softmaxVec`), global convexity and $C^2$ regularity of MSE and cross-entropy terminal losses (`convexOn_regressionLoss`, `convexOn_classificationLoss`, `contDiff_classificationLoss`), and joint gradient Lipschitz bounds with sharp constants $L^2$ and $L = \|\boldsymbol{\psi}_o\|_2$ (`lemma_lipschitz_regression`, `lemma_lipschitz_classification`).
- [OptimalControlAndRegularity.lean](Papers/arxiv_2505_13499/OptimalControlAndRegularity.lean) — Appendix G Lemma 2 counterexample (`expAddSubStrip`, `exists_counterexample_lemma_strict_convex_open_convex`) and global Legendre–Fenchel inversion (`lemma_strict_convex_global`), proximal terminal operator (`proxTerminal`), first variation (`hasDerivAt_terminalDensityFunctional`), Hamiltonian optimality (`isGreatest_controlHamiltonianVal`), and classical $C^1$ HJB verification (`hjb_equation_valuePotential`).
- [WellPosednessAndCharacteristics.lean](Papers/arxiv_2505_13499/WellPosednessAndCharacteristics.lean) — Appendix F.5 Proposition 1 (`prop_regular_trajectory`), Section 4 / Appendix F.4 Theorem 1 open-loop equivalence (`thm_well_posed_openLoop_iff`), full-support feedback uniqueness (`feedback_unique_of_fullSupport`), Dirac feedback counterexample (`exists_counterexample_thm_well_posed_dirac_feedback`), and Appendix F.6 Proposition 2 non-intersecting HJB characteristics (`prop_charact_HJB`, `continuous_gradient_valuePotential`).
- [ForwardStability.lean](Papers/arxiv_2505_13499/ForwardStability.lean) — Section 4 / Appendix F.7 Theorem 2 forward stability (`stable_forward_abstract`, `thm_stable_forward_regression`, `thm_stable_forward_classification`) with the sharp 2-operator norm `outputOpNorm ψ_o`, Section 1 `stabilityConstC`/`stabilityConstC'` asymptotics and $\lambda = 0$ blow-up (`exists_unbounded_forward_propagation_of_lam_zero`), and Section 4 / Appendix H.1 Theorem 3 Wasserstein robustness (`thm_wasserstein_stab_l2_*`, `thm_wasserstein_stab_lp_*`).
- [GeneralizationBounds.lean](Papers/arxiv_2505_13499/GeneralizationBounds.lean) — Appendix H.2 perturbation robustness (`wassersteinEDist_map_perturbation_le`, `thm_stability_data_error_*`), McShane–Whitney Lipschitz extension and bounded-domain loss regularity, Appendix H.3 deterministic DRO out-of-distribution generalization (`ood_generalization_abstract`, `thm_ood_generalization_*`), Appendix H.4 counterexample (`exists_counterexample_eq_sample_complexity_unscaled`) and repaired high-probability sample-complexity bounds (`fournierGuillinRadius`, `thm_generalization_bound_high_prob_*`), and the joint multi-token, multi-class intended-domain witness (`exists_joint_ot_transformer_intended_domain_witness`).
- Reusable library module: [PaperLib/MeasureTheory/OptimalTransport/BoundedEmpiricalRate.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/OptimalTransport/BoundedEmpiricalRate.lean) — McDiarmid sub-Gaussian concentration and multiscale dyadic Fournier–Guillin empirical $W_1$ convergence rates on bounded subsets of $\mathbb{R}^d$ across all dimensions $d \ge 1$.

## Source-to-Lean Correspondence

| Compiled Source Item | Formalized Declaration(s) |
| :--- | :--- |
| Sec. 1 `Theorem*` | `thm_stable_forward_regression`, `thm_stable_forward_classification`, `stabilityConstC_pos`, `tendsto_stabilityConstC_nhdsGT_atTop`, `exists_unbounded_forward_propagation_of_lam_zero` |
| Sec. 2–3 & App. B | `thickstunMHSACol`, `selfAttentionCol`, `standardTransformerForward`, `otEulerTrajectory`, `otDiscreteRegAux_eq_otDiscreteReg`, `otDiscreteSampleObjective_one_step` |
| App. D | `inner_queryVec_keyVec_eq_mulVec`, `attentionWeight_eq_matrix_softmax`, `thickstunMHSACol_eq_matrixMHSAColWithLN`, `thickstunMHSACol_id_eq_selfAttentionCol` |
| App. E | `wassersteinEDist_sq_hidden_eq_sInf_continuityEquation`, `isContinuityEquation_flow_pushforward`, `saddlePoint_hardConstrained_iff_controlSampleObjective`, `exact_penalty_hardConstrained_of_gt_multiplier` |
| App. F.1 Lemma 1 | `lipschitzWith_one_softmaxVec`, `convexOn_regressionLoss`, `convexOn_classificationLoss`, `lemma_lipschitz_regression`, `lemma_lipschitz_classification` |
| App. F.2–F.3 (Variational deriv., Hamiltonian, HJB) | `hasDerivAt_terminalDensityFunctional`, `isGreatest_controlHamiltonianVal`, `controlSampleObjective_ge_valuePotential_add_excess`, `hjb_equation_valuePotential` |
| Sec. 4 & App. F.4 Theorem 1 | `thm_well_posed_openLoop_iff`, `feedback_unique_of_fullSupport`, `exists_counterexample_thm_well_posed_dirac_feedback` (see [Formalization Notes](#formalization-notes)) |
| App. F.5 Proposition 1 | `prop_regular_trajectory`, `optimalTrajectory_eq_terminal_add`, `eqOn_optimalTrajectory_of_isHiddenTrajectory` |
| App. F.6 Proposition 2 | `injective_gradient_proxPotential`, `terminal_ne_of_initial_ne`, `prop_charact_HJB`, `continuous_gradient_valuePotential` |
| App. G Lemma 2 | `exists_counterexample_lemma_strict_convex_open_convex`, `lemma_strict_convex_global` (see [Formalization Notes](#formalization-notes)) |
| Sec. 4 & App. F.7 Theorem 2 | `stable_forward_abstract`, `thm_stable_forward_regression`, `thm_stable_forward_classification` |
| Sec. 4 & App. H.1 Theorem 3 | `thm_wasserstein_stab_l2_abstract`, `thm_wasserstein_stab_l2_{regression,classification}`, `thm_wasserstein_stab_lp_{abstract,regression,classification}` |
| App. H.2 | `wassersteinEDist_map_perturbation_le`, `thm_stability_data_error_l2_*`, `thm_stability_data_error_lp_*`, `wassersteinEDist_map_eq_zero_of_zero_mse_loss` |
| App. H.3 | `ood_generalization_abstract`, `thm_ood_generalization_regression`, `thm_ood_generalization_classification` |
| App. H.4 | `exists_counterexample_eq_sample_complexity_unscaled`, `fournierGuillinRadius`, `thm_generalization_bound_high_prob_{regression,classification}` (see [Formalization Notes](#formalization-notes)) |

## Verification

All declarations compile cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.MeasureTheory.OptimalTransport.BoundedEmpiricalRate
lake exe runLinter --no-build PaperLib.MeasureTheory.OptimalTransport.BoundedEmpiricalRate
lake exe module-system 'Papers.arxiv_2505_13499' PaperLib.MeasureTheory.OptimalTransport.BoundedEmpiricalRate
lake exe axioms --module 'Papers.arxiv_2505_13499'
```

## Formalization Notes

All notes below refer to the compiled source `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`). In each case, the paper's intended downstream application holds once the missing side conditions are supplied, and both an explicit counterexample to the stated form and the repaired formalization are proved in Lean 4 under standard Lean axioms.

### 1. Appendix G, Lemma 2 (`\label{lemma:strict_convex}`, lines 1045–1073)

- **Compiled statement**: Let $\mathcal{D} \subseteq \mathbb{R}^k$ be open, $H : \mathcal{D} \to \mathbb{R}$ be strictly convex and continuously differentiable, and $h = \nabla H$. Then $h^{-1}$ exists and is the gradient of a strictly convex function $\psi$ on $h(\mathcal{D})$.
- **Discrepancy**: For an arbitrary open (even open convex) proper subset $\mathcal{D} \subsetneq \mathbb{R}^k$, the gradient image $h(\mathcal{D}) = \nabla H(\mathcal{D})$ need not be convex—so strict convexity of any function $\psi$ on $h(\mathcal{D})$ is undefined/impossible under standard convex-domain requirements—and need not be star-shaped around $0$ as required by the radial line-integral formula $\psi(\mathbf{y}) = \sum_{j=1}^k y_j \int_0^1 [h^{-1}]_j(t\mathbf{y})\,dt$ at lines 1060–1070 (moreover, the proof's appeal to Inverse Function Theorem differentiability of $h^{-1}$ implicitly assumes continuous differentiability of $h$ with nonsingular Hessian, not merely $C^1$ regularity of $H$).
- **Counterexample (`OptimalControlAndRegularity.lean`)**: `expAddSubStrip` and `exists_counterexample_lemma_strict_convex_open_convex` construct $\mathcal{D} = (0, 1) \times \mathbb{R} \subseteq \mathbb{R}^2$ and $H(z_0, z_1) = e^{z_0 + z_1} + e^{z_0 - z_1}$. Here $\mathcal{D}$ is open and convex and $H$ is $C^\infty$ and strictly convex on $\mathcal{D}$, yet $\nabla H(\mathcal{D})$ fails to be convex (midpoint of gradients at $(1/2, \pm 2)$ exits $\nabla H(\mathcal{D})$), admits no strictly convex function $\psi : \mathbb{R}^2 \to \mathbb{R}$ on $\nabla H(\mathcal{D})$, and is not star-shaped around $0$ (scaling $\nabla H(1/2, 0)$ by $(2 e^{1/2})^{-1} \in (0, 1)$ exits $\nabla H(\mathcal{D})$).
- **Repaired formalization (`OptimalControlAndRegularity.lean`)**: `lemma_strict_convex_global` establishes the global Euclidean formulation ($\mathcal{D} = \mathbb{R}^k$) via the Legendre–Fenchel conjugate `legendreDualPotential` (`TauCeti.fenchelConjugate`), showing that $\nabla H(\mathbb{R}^k)$ is open and convex and $(\nabla H)^{-1}$ agrees on $\nabla H(\mathbb{R}^k)$ with $\nabla H^*$, which is $C^1$ and strictly convex. For Proposition 2, $F_0$ is globally strongly convex on $\mathbb{R}^{dn}$ (`bijective_gradient_proxPotential`), so $\nabla F_0(\mathbb{R}^{dn}) = \mathbb{R}^{dn}$ and `proxTerminal_eq_gradient_legendreDualPotential` completes the argument without the restricted-domain gap.

### 2. Section 4, Theorem 1 (`\label{thm:well-posed}`, lines 281–283; Appendix F.4, lines 884–894)

- **Compiled statement**: There exists a unique solution to the continuous-time non-parametric optimization problem `\eqref{eq:training_obj_nonpara}` over velocity fields $f$ if and only if $\lambda > 0$.
- **Discrepancy**: In `\eqref{eq:training_obj_nonpara}`, optimization is over feedback velocity fields $f(\mathbf{X}, t)$ under an initial joint distribution of $(\mathbf{X}_0, \mathbf{y})$. While $\lambda > 0$ is necessary and sufficient for uniqueness of the *open-loop* optimal trajectory and control $(\gamma, u)$ from each fixed initial condition $\mathbf{X}_0$, and guarantees uniqueness of a continuous *feedback* field $f(\mathbf{X}, t)$ on $E \times [0, T]$ when the initial distribution $\mu$ has full topological support, feedback uniqueness fails globally for degenerate initial distributions such as a Dirac mass $\mu = \delta_{\mathbf{X}_0}$: infinitely many distinct smooth/Lipschitz feedback velocity fields agree along the optimal trajectory from $\mathbf{X}_0$ while differing off the trajectory.
- **Counterexample (`WellPosednessAndCharacteristics.lean`)**: For any nontrivial finite-dimensional Euclidean space $E$, $\lambda > 0$, $T > 0$, initial point $X_0 \in E$, and convex $C^1$ terminal loss $G(\cdot, y)$ with Lipschitz gradient, `exists_counterexample_thm_well_posed_dirac_feedback` constructs a family $f_c(X, t) = f^*(X, \min(t, T)) + c\,\|X - \gamma_0(t)\|\,e_0$ ($c \in \mathbb{R}$, $e_0 \neq 0$) of distinct jointly continuous, globally $X$-Lipschitz feedback fields that all generate the optimal trajectory $\gamma_0$ from $X_0$ and attain the minimum $\delta_{X_0}$-expected cost `valuePotential`.
- **Repaired formalization (`WellPosednessAndCharacteristics.lean`)**: `thm_well_posed_openLoop_iff` proves the sharp if-and-only-if equivalence for open-loop minimizers on $[0, T]$ (`existsUnique_openLoop_minimizer_pos` for $\lambda > 0$, `infinite_optimal_controls_of_lam_zero` for $\lambda = 0$, and `not_bddBelow_controlSampleObjective_of_neg` for $\lambda < 0$), and `feedback_unique_of_fullSupport` establishes global feedback uniqueness on $E \times [0, T]$ under the natural full-support assumption on $\mu$.

### 3. Appendix H.4 (`\label{eq:sample_complexity}`, lines 1157–1167)

- **Compiled statement**: Under bounded-domain assumptions $\Omega \subseteq \mathbb{R}^d$, there exists $C > 0$ such that with probability at least $1 - \delta$,
  $$W_1(\mu, \hat{\mu}_N) \le C N^{-1/d} + \sqrt{\frac{\log(1/\delta)}{N}}.$$
- **Discrepancy**: Two missing hypotheses/scales make this display false as written:
  1. The sub-Gaussian concentration fluctuation term $\sqrt{\log(1/\delta)/N}$ omits the domain diameter factor $D = \mathrm{diam}(\Omega)$ (from McDiarmid's bounded-differences constant $D / N$). Without scaling the $\sqrt{\log(1/\delta)/N}$ term by $D$, no constant $C > 0$ can prevent the bound from failing when $D > 2$ (even when $C$ is chosen after fixing $\mu$ and $\Omega$).
  2. Writing $N^{-1/d}$ uniformly across all dimensions omits the $d = 1$ ($O(D N^{-1/2})$) and $d = 2$ ($O(D N^{-1/2}(1 + \log N))$) rate regimes in the cited Fournier–Guillin (2015) bound.
- **Counterexample (`GeneralizationBounds.lean`)**: `exists_counterexample_eq_sample_complexity_unscaled` constructs, for every dimension $d \ge 1$, a fixed symmetric two-point Borel probability measure $\mu = \frac{1}{2}\delta_{p_-} + \frac{1}{2}\delta_{p_+}$ supported on a set $S$ of diameter $D = 4$ in $\mathbb{R}^d$ such that for every $C > 0$, choosing $N \ge \max(1, \lceil (2C)^d \rceil + 1)$ and $\delta = 2^{-(N+1)} \in (0, 1]$ yields $C N^{-1/d} + \sqrt{\log(1/\delta)/N} < 2$, whereas the event $\{\omega \equiv p_+\}$ has probability $2^{-N} = 2\delta > \delta$ and empirical distance $W_1(\mu, \hat{\mu}_N) = 2$.
- **Repaired formalization (`GeneralizationBounds.lean` & `BoundedEmpiricalRate.lean`)**: `MeasureTheory.empiricalWassersteinRateFactor` captures all three dimension regimes ($d = 1$, $d = 2$, $d \ge 3$), `fournierGuillinRadius` scales both terms by $D$ (`C * D * empiricalWassersteinRateFactor m N + D * Real.sqrt (Real.log (1 / δ) / N)`), and `generalization_bound_high_prob_abstract`, `generalization_bound_high_prob_of_ge_three`, `thm_generalization_bound_high_prob_regression`, and `thm_generalization_bound_high_prob_classification` establish the repaired high-probability generalization guarantees.
