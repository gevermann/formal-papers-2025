# Quantitative Convergence of Trained Single-Layer Neural Networks to Gaussian Processes

Lean 4 formalization of the mathematical results in Eloy Mosig, Andrea Agazzi, and Dario Trevisan,
*"Quantitative convergence of trained single layer neural networks to Gaussian processes"*,
`arXiv:2509.24544v3` (https://arxiv.org/abs/2509.24544).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and proofs from the paper
(Sections 2–3 and Appendices A–E; Section 4 consists solely of empirical numerical experiments) are
formalized inside `namespace Papers.arxiv_2509_24544` and exported via
`Papers/arxiv_2509_24544.lean`. Every declaration in this formalization depends only on the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and
zero unproved conjecture hypotheses. Mathematical statement adjustments identified during
formalization are documented with compiling counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Main Formalized Results

- **Nonlinear & linearized gradient flows, limiting GP $G_t$, and wide-limit covariance**
  (`Defs.lean`, `MatrixOperator.lean`, `GradientFlow.lean`, `GpCharacterization.lean`):
  Single-hidden-layer network $f(x; \theta) = n_1^{-1/2} \sum_{v=1}^{n_1} \Phi(n_0^{-1/2} \langle x,
  \theta^{(0)}_{\cdot v}\rangle) \theta^{(1)}_v$, exact Fréchet derivative, empirical hidden and
  neural tangent kernels (`empiricalNTKMatrix`, Lemma B.2), NNGP and analytical limiting NTK
  (`nngpKernelMatrix`, `limitingNTKMatrix`), spectral functional-calculus operator `matrixIt`
  ($I_t(B) B = 1 - \exp(-t B)$, Duhamel perturbation `norm_matrixIt_sub_toEuclideanLin_le`,
  Definition 2.2 & Lemma A.1), global nonlinear gradient flow `paramFlow`, linearized flow
  `linParamFlow` (Definition 2.1), finite-dimensional and two-point Gaussian process laws linking
  off-diagonal `gpCov` (`map_gpMultiSample`, `map_gpPairSample`, `cov_gpPairSample_eq_gpCov`), and
  wide-limit mean and two-point covariance convergence of $f^{\mathrm{lin}}$ to $(\mu_t, \Sigma_t)$
  (`tendsto_integral_linearizedNet_gpMean`, `tendsto_cov_linearizedNet_gpCov`, Appendix A.1).
- **Initialization normal approximation, moments, and concentration** (`WassersteinProps.lean`,
  `Concentration.lean`, `InitMoments.lean`, `GpCharacterization.lean`, `KernelMoments.lean`):
  Properties of `TauCeti.wassersteinEDist` on Euclidean spaces (Definition 3.3, Lemma B.1),
  chi-squared sub-Gamma and Gaussian sup-norm concentration, anchored Jacobian Lipschitz bounds
  (`anchoredJacLip_le`, `anchoredDatasetJacLip_le`, Lemmas B.14–B.15), quantitative $p$-Wasserstein
  normal approximation at initialization (`trevisan_init_wasserstein_bound`,
  `trevisan_output_tensorSq_wasserstein_bound`, `trevisan_preact_empirical_cov_wasserstein_bound`,
  Theorem B.3; `trevisan_joint_init_wasserstein_bound`, Proposition B.7), empirical NTK $L^p$
  convergence (`integral_frobenius_empiricalNTKMatrix_sub_pow_le`, Proposition B.4, Remark B.5,
  Proposition B.6), residual moments (Lemma B.8), and eigenvalue concentration
  (`measureReal_empiricalNTKMatrix_eigenvalue_bounds_ge`, Lemma B.16 & Remark B.17).
- **Quenched lazy-training and polynomial-in-time trajectory bounds** (`QuenchedLinearization.lean`,
  `CoordinateTrajectory.lean`, `PolynomialBounds.lean`):
  Uniform-in-time quenched linearization regime `IsQuenchedLinearizationRegime` (Assumption 5) and
  trajectory estimates (`quenched_linearization_bounds`,
  `quenched_norm_paramFlow_sub_linParamFlow_le_six`, `quenched_montanari_display_bounds`,
  Theorem B.9), coordinatewise perturbation bounds (Lemma B.12 & Remark B.13), and unconditional
  polynomial-in-time bounds (`polynomial_time_bounds`, Theorem B.10 & Remark B.11, Appendix E).
- **Quantitative GP convergence along gradient flow** (`LinearConvergence.lean`,
  `QuasiMainConvergence.lean`, `MainConvergence.lean`, `Counterexamples.lean`,
  `AppendixCounterexamples.lean`):
  - **Proposition 3.7 & Appendix D** (`linear_train_wasserstein_two_sq_uniform_le`,
    `linear_train_wasserstein_two_sq_exp_add_tail`, `linear_test_wasserstein_two_sq_le_add_tail`,
    `linear_test_wasserstein_two_sq_poly_time_le`): quantitative $2$-Wasserstein convergence of the
    linearized network $f^{\mathrm{lin}}$ to $G_t$ on training and test points.
  - **Proposition 3.6 & Appendix C** (`quasi_main_convergence`): quantitative $2$-Wasserstein bound
    between $f(x; \theta_t)$ and $f^{\mathrm{lin}}(x; \overline{\theta}_t)$ in the overparametrized
    regime `IsOverparametrizedRegime` (`eventually_isOverparametrizedRegime`, Assumption 4 &
    Remark 3.1).
  - **Theorem 3.4** (`main_convergence`, `main_convergence_euclid`): quantitative $2$-Wasserstein
    bound
    $$\mathcal{W}_2^2\bigl(f(x; \theta_t), G_t(x)\bigr) \le
      r \left(\frac{a_1 \log n_1}{(\lambda_{\min}^\infty)^3 n_1 n_0} +
      \frac{a_2 n_0}{(\lambda_{\min}^\infty)^r n_1^{r / 4}} (1 + t^8)\right).$$
  - **Remark 3.5** (`tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime`): wide-limit convergence
    $\mathcal{W}_2(f(x; \theta_{t(n_1)}), G_{t(n_1)}(x)) \to 0$ as $n_1 \to \infty$ along any
    polynomial training-time horizon $0 \le t(n_1) \le C_t n_1^k$, instantiated on concrete
    non-degenerate trigonometric networks in `cos_two_points_main_convergence_witness`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Network architecture, Fréchet derivatives, empirical & limiting NTK/NNGP kernels, Gaussian initialization (Section 2.1, Assumptions 1 & 3, Lemma B.2) |
| `MatrixOperator.lean` | Symmetric extremal eigenvalues, functional-calculus operator $I_t(B)$, PSD square-root perturbation (Definition 2.2, Assumption 2, Lemma A.1, Remark B.17) |
| `WassersteinProps.lean` | Euclidean $p$-Wasserstein coupling, convolution, conditioning, and joint-law inequalities (Definition 3.3, Lemma B.1) |
| `GradientFlow.lean` | Empirical risk, nonlinear & linearized gradient flows, limiting Gaussian process $G_t$ (Section 2.2, Definition 2.1, Appendix A) |
| `GpCharacterization.lean` | Multi-point & two-point GP laws for $\Sigma_t(x, x')$, wide-limit mean/covariance convergence, and output tensor-square normal approximation (Section 2.2, Appendix A.1, Theorem B.3) |
| `Concentration.lean` | Chi-squared & Gaussian sup-norm concentration, anchored Jacobian Lipschitz bounds (Lemmas B.14–B.15) |
| `InitMoments.lean` | Quantitative initialization normal approximation, preactivation covariance bounds, and residual moments (Theorem B.3, Lemma B.8) |
| `KernelMoments.lean` | Empirical NTK $L^p$ & Wasserstein convergence and eigenvalue tails (Propositions B.4, B.6, B.7, Remark B.5, Lemma B.16, Remark B.17) |
| `QuenchedLinearization.lean` | Quenched lazy-training regime and uniform-in-time linearization bounds (Assumption 5, Theorem B.9, Appendix E) |
| `CoordinateTrajectory.lean` | Static network estimates and coordinatewise parameter trajectory bounds (Lemma B.12, Remark B.13, Appendix E) |
| `PolynomialBounds.lean` | Polynomial-in-time test-vs-train and trajectory-difference bounds (Theorem B.10, Remark B.11, Appendix E) |
| `LinearConvergence.lean` | Quantitative $2$-Wasserstein GP convergence for linearized networks (Proposition 3.7, Appendix D) |
| `QuasiMainConvergence.lean` | Overparametrized regime and nonlinear-to-linear $2$-Wasserstein bound (Assumption 4, Remark 3.1, Proposition 3.6, Appendix C) |
| `Counterexamples.lean` | Smooth trigonometric NTK witnesses and main-text / coordinate-flow counterexamples for `## Formalization Notes` |
| `AppendixCounterexamples.lean` | Positive-definite limiting NTK counterexamples for Appendix B items in `## Formalization Notes` |
| `MainConvergence.lean` | Main GP convergence theorem, polynomial-time wide-limit corollary, and joint witness (Theorem 3.4, Remark 3.5) |

## Formalization Notes

The notes below record mathematical adjustments and clarifications identified while formalizing
Eloy Mosig, Andrea Agazzi, and Dario Trevisan, *"Quantitative convergence of trained single layer
neural networks to Gaussian processes"*, `arXiv:2509.24544v3` (`versione_finale.tex`). Where
applicable, each adjustment is accompanied by a compiling counterexample on the canonical
parameter, network, and Wasserstein carriers in `Papers/arxiv_2509_24544/` together with the
formalized theorem proved under standard Lean axioms. Items 1 and 5 additionally record historical
`arXiv:2509.24544v1` displays that were already corrected in `arXiv:2509.24544v3`.

### 1. Proposition 3.7 and Appendix D (Historical `v1` Remark)

- **Compiled `v3` statement**: In `arXiv:2509.24544v3`, Proposition 3.7 states that under
  Assumptions 1 and 3 (together with standing Assumption 2, $\lambda_{\min}^\infty :=
  \lambda_{\min}(k_\infty(\mathcal{X}, \mathcal{X})) > 0$, used throughout Appendix D), there exist
  constants $C, C' > 0$ independent of $n_1$ and $t$ such that
  $$\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X})) \le
    \frac{C}{n_1}, \qquad
    \mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x)) \le
    \frac{C'}{n_1}(1 + t^2).$$
  The formalization proves these `v3` bounds directly in `linear_train_wasserstein_two_sq_uniform_le`
  and `linear_test_wasserstein_two_sq_poly_time_le` (`LinearConvergence.lean`).
- **Historical `v1` remark and counterexamples**: In the earlier `arXiv:2509.24544v1` preprint
  (commented out in `v3`), Proposition 3.7 stated exponential-decay bounds
  $\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X})) \le
  \frac{1}{n_1} C (t + 1) e^{-\lambda_{\min}^\infty t}$ and
  $\mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x)) \le
  \frac{1}{n_1} (\overline{C} + \overline{D} (t + 1) e^{-\lambda_{\min}^\infty t})$. Because
  $\lambda_{\min}(k_0(\theta_0))$ can fall arbitrarily close to $0$ on events of small positive
  Gaussian probability, those superseded `v1` bounds cannot hold globally without an
  eigenvalue-concentration tail:
  - `Papers.arxiv_2509_24544.prop_main_linear_train_counterexample` (`Counterexamples.lean`): for
    $n_0 = n_1 = n = 1$, $\mathcal{X}_1 = (1)$, $y = (1)$, and $(\Phi, \Phi') = (\sin, \cos)$, one
    has $\lambda_{\min}^\infty = 1 > 0$, yet for every $C > 0$ there exists $t \ge 0$ with
    $\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}_1; \overline{\theta}_t), G_t(\mathcal{X}_1)) >
    C (t + 1) e^{-t}$.
  - `Papers.arxiv_2509_24544.prop_main_linear_test_counterexample` (`Counterexamples.lean`): for
    $n_0 = n_1 = n = 1$, $\mathcal{X}_1 = (1)$, $x = 0$, $y = (1)$, and
    $(\Phi, \Phi') = (\cos, -\sin)$, one has $\lambda_{\min}^\infty = 1 > 0$, yet for every
    $\overline{C}, \overline{D} > 0$ there exists $t \ge 0$ with
    $\mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x)) > \overline{C} +
    \overline{D} (t + 1) e^{-t}$.
- **Formalized statements**: `LinearConvergence.lean` establishes both the compiled `v3` bounds and
  spectral-event refinements:
  - `linear_train_wasserstein_two_sq_uniform_le`: unconditional time-uniform $O(1 / n_1)$ bound
    $\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X})) \le
    C / n_1$ for all $t \ge 0$ and $n_1 \ge 1$.
  - `linear_train_wasserstein_two_sq_exp_add_tail`: exponential decay
    $C (t + 1) e^{-\lambda_{\min}^\infty t} / n_1$ from the good spectral event
    $\{\|k_0 - k_\infty\|_F \le \lambda_{\min}^\infty / 2\}$ plus the eigenvalue-concentration tail
    $C_{\mathrm{tail}} / ((\lambda_{\min}^\infty)^p n_1^{p / 2})$ for any $p \ge 1$.
  - `linear_test_wasserstein_two_sq_le_add_tail` and `linear_test_wasserstein_two_sq_poly_time_le`:
    test-point bound $\overline{C} / n_1 + C_{\mathrm{tail}} (1 + t^2) / ((\lambda_{\min}^\infty)^p
    n_1^{p / 2})$ for any $p \ge 1$ (whose tail is absorbed directly into the $(1 + t^8) /
    ((\lambda_{\min}^\infty)^r n_1^{r / 4})$ term of Theorem 3.4 at $p = \lceil r \rceil$), and
    unconditional finite-time bound $C' (1 + t^2) / n_1$ at $p = 2$.

### 2. Assumption 4 and Proposition 3.6 (Appendix C)

- **Compiled statement and proof step**: In Appendix C (proof of Proposition 3.6), Assumption 4
  $$\frac{4 \|\mathcal{X}\| (\sqrt{5}\|\Phi\|_\infty + \|y\|)}{\sqrt{n_1 n_0}}
    \left(\|\Phi'\|_\infty + \mathrm{Lip}\,\Phi +
      \frac{\|\mathcal{X}\| \mathrm{Lip}\,\Phi' \sqrt{r \log n_1}}{\sqrt{n_0}}\right)
    < \lambda_{\min}^\infty$$
  is asserted to imply Assumption 5 ($4 L(\mathcal{X}) \|f_0 - y\| < \lambda_{\min}(k_0)$) for
  every $\theta_0$ in $S = \{\|\theta_0^{(1)}\|^2 / n_1 \le 5,\; \|\theta_0^{(1)}\|_\infty \le
  \sqrt{r \log n_1},\; \|k_0 - k_\infty\|_F \le \lambda_{\min}^\infty / 2\}$. Two adjustments are
  required: first, since $\lambda_{\min}(k_0) \ge \lambda_{\min}^\infty / 2$ on $S$, ensuring
  $4 L(\mathcal{X}) \|f_0 - y\| < \lambda_{\min}^\infty / 2$ requires prefactor $8$ rather than $4$;
  second, $\|\theta_0^{(1)}\|^2 / n_1 \le 5$ only bounds $\|f_0(\mathcal{X}; \theta_0)\|$ by
  $\sqrt{5 n n_1}\,\|\Phi\|_\infty$ deterministically, whereas conditioning on the inner weights
  yields the high-probability Gaussian bound $\|f_0(\mathcal{X}; \theta_0) - y\| \le
  \sqrt{n r \log n_1}\,\|\Phi\|_\infty + \|y\|$ with tail probability at most $n / n_1^{r / 2}$.
- **Counterexample**: `Papers.arxiv_2509_24544.literal_overparam_goodEvent_counterexample`
  (`Counterexamples.lean`) exhibits width $n_1 \ge 2$ and initialization $\theta_0 \in S$ with
  $(\Phi, \Phi') = (\cos, -\sin)$ and positive-definite limiting NTK satisfying the literal
  inequality of Assumption 4 at $r = 5$ while $\neg\,\mathrm{IsQuenchedLinearizationRegime}$ holds
  at $\theta_0$.
- **Formalized statement**: `IsOverparametrizedRegime` (`QuasiMainConvergence.lean`) incorporates
  prefactor $8$, $n_1 \ge 2$, and residual scale
  $\sqrt{n r \log n_1}\,\|\Phi\|_\infty + \|y\|$; `isQuenchedLinearizationRegime_of_mem_goodInitEvent`
  proves that every $\theta_0 \in \mathrm{goodInitEvent}$ satisfies `IsQuenchedLinearizationRegime`,
  `eventually_isOverparametrizedRegime` verifies Remark 3.1 for all sufficiently large $n_1$, and
  `quasi_main_convergence` and `main_convergence` (`MainConvergence.lean`) establish Proposition
  3.6 and Theorem 3.4 with their exact right-hand sides.

### 3. Lemma B.1, items (4) and (5) (Appendix E)

- **Compiled statement**: Item (4) asserts $\mathcal{W}_p^p((X, Z), (Y, \lambda)) \le
  \mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, \lambda)$ for all $p \in [1, \infty)$ under the
  Euclidean product norm (with an extra $1 / p$ exponent on the integral representation of
  $\mathcal{W}_p^p(Z, \lambda)$), and Item (5) asserts $\mathcal{W}_{2p}^{2p}((X, Z),
  (Y, V)) \le 2^{p / 2 - 1}(\mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, V))$ without assuming
  independence of $(X, Z)$ and of $(Y, V)$ and with exponent $2p$ on the left versus $p$ on the
  right. Under the $\ell^2$ norm on $\mathbb{R}^{n + m}$, $(a^2 + b^2)^{p / 2} \le a^p + b^p$ holds
  for $1 \le p \le 2$, whereas $p > 2$ incurs factor $2^{p / 2 - 1}$.
- **Counterexamples**: `wass_prop_4_counterexample_gt_two`,
  `wass_prop_5_counterexample_exponent_two_mul`, and `wass_prop_5_counterexample_not_indep`
  (`WassersteinProps.lean`).
- **Amended statements**: `wass_prop_4_joint_const_subadd` (for any coupling without independence,
  with $2^{p / 2 - 1}$ for $p \ge 2$ and $1$ for $1 \le p \le 2$ via `wass_prop_4_joint_const_le_two`
  and `wass_prop_4_joint_const_two_le`), and `wass_prop_5_joint_two_le`, `wass_prop_5_joint_le_two`,
  and `wass_prop_5_joint_one` under `IndepFun` (`WassersteinProps.lean`).

### 4. Theorem B.3, second display (Appendix E)

- **Compiled statement**: The second display of Theorem B.3 states that for any Lipschitz
  $\varphi: \mathbb{R} \to \mathbb{R}$,
  $$\mathcal{W}_p\bigl(\varphi(f_0(\mathcal{X}))^{\otimes 2},\;
    \varphi(G_0(\mathcal{X}))^{\otimes 2}\bigr) \le
    c_p \frac{(\mathrm{Lip}\,\varphi + \varphi(0))^2}{\sqrt{n_1}}$$
  with $c_p$ independent of $n_1$. Without absolute value around $\varphi(0)$, choosing
  $\varphi(z) = |z| - 1$ gives $\mathrm{Lip}\,\varphi + \varphi(0) = 0$ so the right-hand side
  vanishes while the left-hand side is strictly positive. In addition, the proof of Proposition B.4
  in Appendix E invokes Theorem B.3 for the empirical preactivation covariance
  $n_1^{-1} \sum_{v=1}^{n_1} \varphi(h_v(x)) \varphi(h_v(x'))$ against the deterministic limit
  $\mathcal{K}_\varphi(x, x')$ rather than the output tensor square.
- **Counterexamples**: `trevisan_preact_cov_missing_abs_counterexample` and
  `trevisan_output_tensorSq_missing_abs_counterexample` (`AppendixCounterexamples.lean`) disprove
  un-absoluted $(\mathrm{Lip}\,\varphi + \varphi(0))^2$ at $\varphi(z) = |z| - 1$ for both the
  empirical preactivation covariance and the output tensor-square map under positive-definite
  limiting NTK.
- **Amended statements**: `trevisan_output_tensorSq_wasserstein_bound` (`GpCharacterization.lean`)
  proves the repaired output tensor-square bound with $(\mathrm{funcLipConst}\,\varphi +
  |\varphi(0)|)^2 / \sqrt{n_1}$, and `trevisan_preact_empirical_cov_wasserstein_bound`
  (`InitMoments.lean`) proves the empirical preactivation covariance bound invoked in Proposition
  B.4.

### 5. Proposition B.4, first display (Historical `v1` Remark)

- **Compiled `v3` statement**: In `arXiv:2509.24544v3`, Proposition B.4 states $\tilde{k}_{11} -
  \tilde{\mathcal{K}} = 0$ using the preactivation inner-product kernel $\tilde{\mathcal{K}}(x, x')
  = n_0^{-1} \langle x, x'\rangle$ from Section 2.1, together with the $L^p$ convergence bound
  $\mathbb{E}[\|k - k_\infty\|^p] \le C / n_1^{p / 2}$. The formalization proves these `v3`
  statements directly in `hiddenEmpiricalKernel_diag_eq_preactKernel`,
  `integral_abs_hiddenEmpiricalKernel_sub_preactKernel_pow_eq_zero`, and
  `integral_abs_empiricalNTK_sub_limitingNTK_pow_le` (`KernelMoments.lean`).
- **Historical `v1` remark and counterexample**: The earlier `arXiv:2509.24544v1` preprint
  (commented out in `v3`) wrote $\mathbb{E}[\lvert\tilde{k}_{11} - \mathcal{K}\rvert^p] = 0$ using
  the NNGP kernel $\mathcal{K}(x, x')$ in place of $\tilde{\mathcal{K}}(x, x')$. For completeness,
  `Papers.arxiv_2509_24544.prop_kernelp_hidden_nngp_counterexample`
  (`AppendixCounterexamples.lean`) verifies that for $(\Phi, \Phi') = (\cos, -\sin)$ with
  positive-definite limiting NTK on $\mathcal{X}_1 = (1)$, at $x = x' = 0$ and $p = 1$,
  $\tilde{k}_{11}(0, 0) = 0$ whereas $\mathcal{K}(0, 0) = 1$, so
  $\mathbb{E}[\lvert\tilde{k}_{11}(0, 0) - \mathcal{K}(0, 0)\rvert] = 1 \ne 0$.

### 6. Proposition B.6 (Appendix E)

- **Compiled statement**: Proposition B.6 states the equality $\mathbb{E}[\lvert k(x, x')\rvert] =
  \|\Phi\|_\infty^2$. In Appendix E, the deterministic preactivation covariance
  $\tilde{k}_{11}(x, x') = \langle x, x'\rangle / n_0$ was treated as having zero expectation and
  $\Phi(h_v(x))\Phi(h_v(x'))$ was bounded above by $\|\Phi\|_\infty^2$.
- **Counterexample**: `Papers.arxiv_2509_24544.prop_kernelbound_l1_counterexample`
  (`AppendixCounterexamples.lean`) shows that for $(\Phi, \Phi') = (\sin, \cos)$ with
  positive-definite limiting NTK on $\mathcal{X}_1 = (1)$, at $x = x' = 0$ one has $k(0, 0) = 0$
  identically so $\mathbb{E}[\lvert k(0, 0)\rvert] = 0 \ne 1 = \|\sin\|_\infty^2$.
- **Formalized statement**: `integral_abs_empiricalNTK_le` (`KernelMoments.lean`) proves the sharp
  $L^1$ bound $\mathbb{E}[\lvert k(x, x')\rvert] \le |\tilde{\mathcal{K}}(x, x')| \|\Phi'\|_\infty^2
  + \|\Phi\|_\infty^2$, alongside exact unbiasedness $\mathbb{E}[k(x, x')] = k_\infty(x, x')$
  (`integral_empiricalNTK_eq_limitingNTK`).

### 7. Theorem B.10 (Appendix E)

- **Compiled statement**: The first display of Theorem B.10 asserts that for $t > 0$,
  $\mathbb{P}$-almost everywhere, $\|y_t - f_t\|^2$ is bounded by
  $\frac{A_0}{n_0} \|\theta_0^{(0)} \theta_0^{(1)}\|^2$ plus $O(t^2 + t^4 + t^6)$ terms, arising
  from pulling $\theta^{(1)}_0$ inside nonlinear $\Phi$ in Appendix E; the third display of Theorem
  B.10 also carries an extra $1 / n_1^2$ prefactor before $L(\mathcal{X})^2$ and omits
  $\|f_0 - y\|$ and $t^2$ factors in intermediate summands. Because the matrix-vector product
  $\theta_0^{(0)} \theta_0^{(1)} \in \mathbb{R}^{n_0}$ can vanish on initializations where
  $\|y_0 - f_0\|^2 > 0$, continuity of gradient flow yields a counterexample to the first display
  for small $t > 0$ on an open set of positive Gaussian measure.
- **Counterexample**: `Papers.arxiv_2509_24544.poly_bounds_testTrainDiff_counterexample`
  (`AppendixCounterexamples.lean`) shows that for $n_0 = 1, n_1 = 2, n = 1$,
  $(\Phi, \Phi') = (\cos, -\sin)$, $\mathcal{X}_1 = (0)$ ($\lambda_{\min}^\infty = 1 > 0$),
  $x = (\pi)$, and $y = 0$, for every $A_0, A_1, A_2, A_3, A_4, A_5 \in \mathbb{R}$ there exists
  $t > 0$ such that the first display of Theorem B.10 fails on a set of strictly positive
  `gaussianInitMeasure 1 2` probability.
- **Amended statements**: `poly_norm_testTrainDiff_paramFlow_sq_le`,
  `poly_norm_testTrainDiff_linParamFlow_sq_le`, `poly_norm_paramFlow_sub_linParamFlow_vec_sq_le`,
  `polynomial_time_bounds`, and the outer-weight-only bad-event bound
  `badEvent_abs_shallowNet_sub_linearizedNet_sq_le` (`PolynomialBounds.lean`).

### 8. Lemma B.12 (Appendix E)

- **Compiled statement**: The displays of Lemma B.12 omit $\sqrt{n}$ when applying Cauchy–Schwarz
  across the $n$ training residuals in $\partial_t \theta^{(1)}_v$, write signed
  $(\theta_v^{(1)})_0$ instead of $\lvert(\theta_v^{(1)})_0\rvert$ in the inner-weight perturbation
  bound, and use $I_t(\lambda_{\min}(k_0))$ along the nonlinear flow where $\lambda_{\min}(k_s)$
  varies with $s$.
- **Counterexamples**: `Papers.arxiv_2509_24544.gronwall_outer_missing_sqrt_n_counterexample`
  (on distinct training inputs $\mathcal{X}_2 = (0, 1)$ with $\lambda_{\min}^\infty > 0$) and
  `Papers.arxiv_2509_24544.gronwall_inner_signed_coord_counterexample` (`Counterexamples.lean`).
- **Amended statements**: `abs_outerWeights_paramFlow_sub_le`, `abs_innerWeights_paramFlow_sub_le`,
  `abs_outerWeights_linParamFlow_sub_le`, and `abs_innerWeights_linParamFlow_sub_le`
  (`CoordinateTrajectory.lean`).

### 9. Lemma B.15 (Appendix E)

- **Compiled statement**: The first display of Lemma B.15 bounds $\|\nabla_\theta f_0(x)\|$ by
  $\|x\| \|\Phi'\|_\infty \sqrt{\gamma} / \sqrt{n_0} + \|\Phi\|_\infty / \sqrt{n_1}$ with
  high probability. Because $\nabla_{\theta^{(1)}} f_0(x) \in \mathbb{R}^{n_1}$ has $n_1$ entries of
  magnitude $\lvert\Phi(h_v(x))\rvert / \sqrt{n_1}$, its Euclidean norm scales as $\|\Phi\|_\infty$
  rather than $\|\Phi\|_\infty / \sqrt{n_1}$, and applying the Laurent–Massart tail at $\gamma n_1$
  introduces $\sqrt{2\gamma + 2\sqrt{\gamma} + 1}$ ($\sqrt{5}$ at $\gamma = 1$).
- **Counterexample**: `Papers.arxiv_2509_24544.jacobian_norm_erratum_counterexample`
  (`Counterexamples.lean`) shows that for $(\Phi, \Phi') = (\cos, -\sin)$, $n_0 = 1$, $n_1 = 4$, and
  test input $x = 0$ (with $\lambda_{\min}^\infty = 1 > 0$ on $\mathcal{X}_1 = (1)$),
  $\|\nabla_\theta f_0(0)\| = 1$ holds identically for every $\theta_0$, whereas the compiled
  right-hand side at $\gamma = 1$ equals $1 / 2$.
- **Formalized statement**: `norm_shallowNetGrad_le` and `measureReal_jacobian_bounds_ge`
  (`Concentration.lean`).

### 10. Theorem 3.4 (Quantifier Order for $a_1, a_2$)

- **Compiled statement**: Theorem 3.4 states that for each test point $x \in \mathbb{R}^{n_0}$,
  there exist positive constants $a_1, a_2$ not depending on $n_0, n_1$, or $t$ satisfying the
  $2$-Wasserstein upper bound.
- **Formalized statement**: In `main_convergence` and `main_convergence_euclid`
  (`MainConvergence.lean`), the constants $a_1, a_2 > 0$ are quantified after
  $n_0, \mathcal{X}, y, x, r$ (remaining independent of the hidden-layer width $n_1$ and training
  time $t$). In particular, the first constant $a_1$ (via its constituent $\beta_1$ scaling in
  $n_0$) absorbs the $n_0$ factor arising when combining Proposition 3.7's $C'(1 + t^2) / n_1$
  linearized-network bound with the $1 / ((\lambda_{\min}^\infty)^3 n_1 n_0)$ term of Theorem 3.4,
  while preserving the exact $O(\log n_1 / n_1)$ convergence rate in width and the polynomial-time
  wide-limit convergence of Remark 3.5 (`tendsto_wasserstein_shallowNet_gpTestLaw_of_polyTime`).

## Source & Attribution

- **Title**: *Quantitative convergence of trained single layer neural networks to Gaussian processes*
- **Author(s)**: Eloy Mosig, Andrea Agazzi, Dario Trevisan
- **Copyright**: Copyright © 2026 Eloy Mosig, Andrea Agazzi, Dario Trevisan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24544 (`arXiv:2509.24544v3`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
