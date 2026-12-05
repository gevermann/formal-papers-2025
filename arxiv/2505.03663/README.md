# Logarithmic Convexity and Impulse Approximate Controllability for Degenerate Parabolic Equations with Robin Boundary Conditions

## Source & Attribution

- **Title**: *Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic Equations with Robin Boundary Conditions*
- **Author(s)**: Hind El Baggari, Ilham Ouelddris
- **Copyright**: Copyright © 2025 Hind El Baggari, Ilham Ouelddris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03663v1 (`arXiv:2505.03663v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all definitions, intermediate lemmas, and main theorems of El Baggari & Ouelddris (`arXiv:2505.03663`, `main.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Standing assumptions, operator theory & semigroup generation (`Section 1` & `Section 2`)**:
  - Degeneracy rate $\alpha \in (0, 1)$ (`IsDegeneracyRate`), control interval $\omega = (0, \kappa)$ with $\kappa \in (0, 1)$ and Robin parameters $\beta_0 \beta_1 \ge 0$, $\beta_1 \ne 0$ (`Hypothesis 1`, `IsRobinControlHypothesis`), and impulse time $0 < \tau < T$ (`IsImpulseHorizon`).
  - Canonical Hilbert spaces $L^2(0, 1)$ (`L2Unit`) and $L^2(\omega)$ (`L2Control`), isometric zero-extension (`extendControl`) and adjoint restriction (`restrictControl`).
  - Weighted Sobolev spaces $H^1_\alpha(0, 1)$ (`MemH1Alpha`), $H^2_\alpha(0, 1)$ (`MemH2Alpha`), and the degenerate Robin operator $\mathcal{A} u = (x^\alpha u_x)_x$ on $D(\mathcal{A})$ (`MemDegenerateRobinDomain`, `degenerateRobinOp`, `degenerateRobinPMap`), with unconditional proofs of graph-norm $L^\infty$ bounds (`exists_canonRep_sup_bound`, `exists_canonFlux_sup_bound`), symmetry (`degenerateRobinPMap_inner_eq`), dissipativity (`degenerateRobinPMap_isDissipative`), density of $D(\mathcal{A})$ (`degenerateRobinPMap_dense`), m-dissipativity via Lax–Milgram on $H^1_\alpha(0, 1)$ (`degenerateRobinPMap_isMDissipative`), and self-adjointness (`degenerateRobinPMap_adjoint_eq`).
  - Unconditional construction of the canonical strongly continuous contraction semigroup $(e^{t\mathcal{A}})_{t \ge 0}$ via the Lumer–Phillips theorem (`Proposition 1`, `degenerateRobinSemigroup`, `proposition_one`), together with generator uniqueness (`degenerateRobinSemigroup_unique`), symmetry of $e^{t\mathcal{A}}$ (`degenerateRobinSemigroup_inner_eq`), backward uniqueness (`degenerateRobinSemigroup_injective`), dense range of $e^{t\mathcal{A}}$ (`degenerateRobinSemigroup_denseRange`), density of iterated domains $D(\mathcal{A}^n)$ (`degenerateRobinPMap_dense_domainPow`), and classical PDE regularity of semigroup orbits for $u_0 \in D(\mathcal{A}^2)$ (`isClassicalDegenerateRobinSol_of_mem_domainPow_two`, with non-zero witness `exists_classicalDegenerateRobinSol_ne_zero`).
  - Mild impulsive state $y(t) = e^{t\mathcal{A}} y_0 + \mathbf{1}_{\{t \ge \tau\}} e^{(t - \tau)\mathcal{A}} (1_\omega h)$ (`impulsiveMildState`), null approximate impulse controllability (`Definition 1.1`, `IsNullApproxImpulseControllable`), admissible control set $\mathcal{R}_{T, \epsilon, y_0}$ (`admissibleImpulseControls`), and control cost $\mathcal{P}(T, \epsilon)$ (`Definition 1.2`, `impulseControlCost`).
- **Carleman commutator & single-time observability (`Section 3`)**:
  - Carleman weight $\phi(x, t) = s \varphi(x) / \theta(t)$ with $\varphi(x) = -\frac{1}{2(2-\alpha)^2} x^{2-\alpha}$ and $\theta(t) = T - t + h$ (`carlemanWeight`, `carlemanPhiSpace`, `carlemanTheta`, `carlemanPot`).
  - Conjugated variable $w = e^{\phi/2} u$ and symmetric/skew-symmetric decomposition $\partial_t w = \mathcal{S} w + \mathcal{A} w$ (`carlemanConjState`, `carlemanSymOp`, `carlemanSkewOp`, `integral_carlemanSkewOp_mul_self`).
  - Exact verification of all four spatial weight identities (`carlemanPhi_identity_one`–`carlemanPhi_identity_four`), energy–Dirichlet differential relations $E_w'(t) = -2 D_w(t)$ (`hasDerivAt_carlemanConjEnergy`) and $D_w'(t) \le -2 S_w^2(t) + \mathcal{Q} w(t)$ (`deriv_carlemanConjDirichlet_le`), and the commutator absorption inequality $\mathcal{Q} w \le \frac{1 + C_0}{\theta} \langle -\mathcal{S} w, w \rangle$ with $C_0 = 1 - s/2 \in (0, 1)$ (`carlemanQuadBound_le`).
  - Global $L^2(0, 1)$ norm dissipation (`Lemma 3.1`, `norm_L2_antitone_of_classical`, `norm_semigroup_antitone`), Rayleigh frequency differential inequalities (`carlemanFrequency_odi`), three-point logarithmic convexity (`three_point_log_convex`), dyadic time-grid optimization (`exists_large_dyadic_param`, `weighted_to_local_bound`), and single-time observability (`Lemma 1.3`, `single_time_observability`, extended unconditionally to all $v_0 \in L^2(0, 1)$ by density of $D(\mathcal{A}^2)$ in `single_time_observability_semigroup`).
- **Null approximate impulse controllability & control cost (`Section 4`)**:
  - Quadratic Young-type observability (`Lemma 4.1`, `young_observability_sq`) with $\beta = (1 - \rho) / \rho > 0$.
  - Hilbert Uniqueness Method (HUM) coercive bilinear form (`humBilinearForm_isCoercive`), quadratic functional (`humFunctional`, `humFunctional_coercive`), Lax–Milgram minimizer (`humMinimizer` via `IsCoercive.solutionOfInner`), Euler–Lagrange optimality (`humMinimizer_euler_lagrange`), and global minimization (`humFunctional_minimized`).
  - Adjoint duality $y(T) = -\epsilon^2 \tilde{v}_0$ (`impulsiveMildState_humImpulseControl`), combined control-and-state energy inequality (`hum_energy_bound`), main controllability and cost bound $\mathcal{P}(T, \epsilon) \le \epsilon^{-\beta} e^{\mathcal{C}(1 + \frac{1}{T - \tau})}$ (`Theorem 4.2`, `null_approx_impulse_controllable_and_cost_le`), and general approximate impulse controllability (`Remark 1`, `approx_impulse_controllable_of_denseRange`, `degenerateRobin_approx_impulse_controllable`).

## Module Structure

| Module | Source correspondence (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_03663` | Top-level re-export module | Re-exports all nine paper modules |
| `Papers.arxiv_2505_03663.Defs` | Section 1 (`Hypothesis 1`, `Definitions 1.1–1.2`) & Section 2 | `L2Unit`, `L2Control`, `extendControl`, `restrictControl`, `MemH1Alpha`, `MemH2Alpha`, `MemDegenerateRobinDomain`, `degenerateRobinOp`, `integral_degenerateRobinOp_mul_eq`, `integral_degenerateRobinOp_mul_self_nonpos`, `exists_memDegenerateRobinDomain_ne_zero`, `impulsiveMildState`, `IsNullApproxImpulseControllable`, `impulseControlCost` |
| `Papers.arxiv_2505_03663.Operator` | Section 2 (`Proposition 1`, operator theory) | `degenerateRobinPMap`, `canonRep`, `canonFlux`, `exists_canonRep_sup_bound`, `exists_canonFlux_sup_bound`, `degenerateRobinPMap_inner_eq`, `degenerateRobinPMap_isDissipative`, `degenerateRobinPMap_dense`, `degenerateRobinPMap_isMDissipative`, `degenerateRobinPMap_adjoint_eq` |
| `Papers.arxiv_2505_03663.Semigroup` | Section 2 (`Proposition 1`) & Section 4 (`Remark 1`) | `degenerateRobinSemigroup`, `degenerateRobinSemigroup_generator`, `degenerateRobinSemigroup_unique`, `proposition_one`, `degenerateRobinSemigroup_inner_eq`, `degenerateRobinSemigroup_injective`, `degenerateRobinSemigroup_denseRange`, `degenerateRobinPMap_dense_domainPow`, `exists_mem_domainPow_two_ne_zero` |
| `Papers.arxiv_2505_03663.ClassicalRegularity` | Section 2 & Section 3 (classical orbit regularity on $D(\mathcal{A}^2)$) | `classicalOrbitRep`, `classicalOrbitRep_ae_eq`, `isClassicalDegenerateRobinSol_of_mem_domainPow_two`, `exists_classicalDegenerateRobinSol_ne_zero` |
| `Papers.arxiv_2505_03663.CarlemanCommutator` | Section 3.1 (Carleman weight) & Section 3.2 (Steps 1, 3, 4) | `carlemanPhiSpace`, `carlemanTheta`, `carlemanWeight`, `carlemanPot`, `carlemanPhi_identity_one`–`four`, `carlemanSymOp`, `carlemanSkewOp`, `integral_carlemanSkewOp_mul_self`, `carlemanQuadBound_le` |
| `Papers.arxiv_2505_03663.CarlemanConjugation` | Section 3.2 (Steps 1–2) | `carlemanConjEnergy`, `carlemanConjDirichlet`, `carlemanSymOpNormSq`, `memDegenerateRobinDomain_carlemanConjState`, `hasDerivAt_carlemanConjEnergy`, `carlemanConjDirichlet_sq_le` |
| `Papers.arxiv_2505_03663.CarlemanCommutatorOdi` | Section 3.2 (Steps 2–4) | `carlemanCommutator_boundary_ge_neg_quadBound`, `deriv_carlemanConjDirichlet_le` |
| `Papers.arxiv_2505_03663.Observability` | Section 3.2 (Steps 5–7), `Lemma 3.1`, & `Lemma 1.3` | `norm_L2_antitone_of_classical`, `norm_semigroup_antitone`, `carlemanFrequency_odi`, `three_point_log_convex`, `exists_large_dyadic_param`, `weighted_to_local_bound`, `single_time_observability`, `single_time_observability_semigroup` |
| `Papers.arxiv_2505_03663.Controllability` | Section 4 (`Lemma 4.1`, `Remark 1`, `Theorem 4.2`) | `young_observability_sq`, `humBilinearForm_isCoercive`, `humMinimizer`, `humFunctional_minimized`, `impulsiveMildState_humImpulseControl`, `hum_energy_bound`, `null_approx_impulse_controllable_and_cost_le`, `approx_impulse_controllable_of_denseRange`, `degenerateRobin_approx_impulse_controllable`, `exists_valid_impulse_control_params` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for four minor discrepancies noted in `main.tex` (`arXiv:2505.03663`).

The following minor discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2505.03663`) during formalization:

### 1. Sign of the Degenerate Robin Operator in Proposition 1 (`main.tex`, line 195)

- **Source statement**: Proposition 1 (`main.tex`, line 195) states that $(\mathcal{A}, D(\mathcal{A}))$ with $\mathcal{A} u = (x^\alpha u_x)_x$ "is self-adjoint, non-negative with dense domain and generates a strongly continuous semigroup $(e^{t\mathcal{A}})_{t \ge 0}$ of contractions on $L^2(0, 1)$."
- **Discrepancy**: Under the standing Robin parameter condition $\beta_0 \beta_1 \ge 0$ and $\beta_1 \ne 0$ (`Hypothesis 1`, line 117), integration by parts gives
  $$\langle \mathcal{A} u, u \rangle_{L^2(0, 1)} = -\frac{\beta_0}{\beta_1} u(0)^2 - \int_0^1 x^\alpha u_x^2\,dx \le 0 \quad \text{for all } u \in D(\mathcal{A}),$$
  with strict inequality for any $u \in D(\mathcal{A})$ having $u(0) \ne 0$ (for example, $u(x) = ((1-\alpha)\beta_1 + \beta_0)(1 - x^{2-\alpha}) - \beta_0(1 - x^{1-\alpha})$ at $\alpha = 1/2$, $\beta_0 = 1$, $\beta_1 = 1$, where $u(0) = 1/2 \ne 0$ and $\langle \mathcal{A} u, u \rangle_{L^2(0,1)} < 0$). Thus $\mathcal{A}$ is **non-positive** (dissipative, matching the contraction semigroup generation) and $-\mathcal{A}$ is non-negative.
- **Formalization**: Proved in `integral_degenerateRobinOp_mul_self`, `integral_degenerateRobinOp_mul_self_nonpos`, and `exists_memDegenerateRobinDomain_ne_zero` (`Papers/arxiv-2505.03663/Defs.lean`), `degenerateRobinPMap_isDissipative` (`Papers/arxiv-2505.03663/Operator.lean`), and `proposition_one` (`Papers/arxiv-2505.03663/Semigroup.lean`).

### 2. Numerator Typo in Step 4, Identity 2 (`main.tex`, line 467)

- **Source statement**: In Section 3.2, Step 4 (`main.tex`, line 467), the second spatial identity for $\varphi(x) = -\frac{1}{2(2-\alpha)^2} x^{2-\alpha}$ prints
  $$x^\alpha \varphi_x \left(\frac{s^2}{2} x^\alpha \varphi_x^2 + \varphi\right) = \frac{(4 - s)}{16(2-\alpha)^3} x^{3-\alpha}.$$
- **Discrepancy**: Direct substitution of $x^\alpha \varphi_x = -\frac{1}{2(2-\alpha)} x$ and $x^\alpha \varphi_x^2 = \frac{1}{4(2-\alpha)^2} x^{2-\alpha}$ gives
  $$x^\alpha \varphi_x \left(\frac{s^2}{2} x^\alpha \varphi_x^2 + \varphi\right) = \left(-\frac{x}{2(2-\alpha)}\right) \left(\frac{s^2 - 4}{8(2-\alpha)^2} x^{2-\alpha}\right) = \frac{4 - s^2}{16(2-\alpha)^3} x^{3-\alpha},$$
  with numerator $(4 - s^2)$ rather than $(4 - s)$ (e.g., at $\alpha = 1/2$, $s = 1/2$, $x = 1$, the exact value is $\frac{5}{72}$ rather than $\frac{7}{108}$). Since $\lim_{x \to 0^+} x^{3-\alpha} w(x)^2 = 0$, the boundary contribution at $x = 0$ still vanishes and the subsequent estimates are unaffected.
- **Formalization**: Proved with the exact coefficient $(4 - s^2)$ in `carlemanPhi_identity_two` (`Papers/arxiv-2505.03663/CarlemanCommutator.lean`).

### 3. Coefficient Typo in Step 4, Identity 4 (`main.tex`, line 469)

- **Source statement**: In Section 3.2, Step 4 (`main.tex`, line 469), the fourth identity prints $\frac{s^2}{4}$ in front of $x^\alpha \varphi_x^2 ((x^\alpha \varphi_x)_x + x^\alpha \varphi_{xx})$, whereas line 456 has $\frac{s^2}{2}$ and the printed right-hand side $-\frac{(4-s)^2}{16(2-\alpha)^2} x^{2-\alpha}$ corresponds to $\frac{s^2}{2}$.
- **Discrepancy**: Using $(x^\alpha \varphi_x)_x + x^\alpha \varphi_{xx} = -\frac{1}{2}$ (line 468),
  $$2\varphi + 2s x^\alpha \varphi_x^2 + \frac{s^2}{2} x^\alpha \varphi_x^2 \left((x^\alpha \varphi_x)_x + x^\alpha \varphi_{xx}\right) = \left(-\frac{1}{(2-\alpha)^2} + \frac{s}{2(2-\alpha)^2} - \frac{s^2}{16(2-\alpha)^2}\right) x^{2-\alpha} = -\frac{(4-s)^2}{16(2-\alpha)^2} x^{2-\alpha}.$$
- **Formalization**: Proved in `carlemanPhi_identity_four` (`Papers/arxiv-2505.03663/CarlemanCommutator.lean`).

### 4. Initial-State Condition in Remark 1 (`main.tex`, line 677)

- **Source statement**: Remark 1 (`main.tex`, line 677) states that dense range of $e^{T\mathcal{A}}$ implies approximate impulse controllability in the form
  $$\forall y_0, y_T \in L^2(0, 1),\; \forall \epsilon > 0,\; \exists h(\cdot, \tau) \in L^2(\omega) \quad \text{such that} \quad \|y(\cdot, T) - y_T\| \le \epsilon \|y_0\|.$$
- **Discrepancy**: When $y_0 = 0$, the right-hand side $\epsilon \|y_0\|$ vanishes, which would require exact reachability $y(T) = y_T$ from $0$ rather than approximate reachability. For $y_0 \ne 0$, the relative error bound $\|y(T) - y_T\| \le \epsilon \|y_0\|$ holds for all $\epsilon > 0$; for arbitrary $y_0, y_T \in L^2(0, 1)$ (including $y_0 = 0$), approximate controllability holds with an absolute tolerance $\delta > 0$, i.e., $\|y(T) - y_T\| \le \delta$.
- **Formalization**: `IsApproxImpulseControllable` (`Papers/arxiv-2505.03663/Defs.lean`) includes the hypothesis $y_0 \ne 0$, and both the $y_0 \ne 0$ relative-tolerance form and the general $\delta > 0$ absolute-tolerance form are proved in `approx_impulse_controllable_of_denseRange` and `degenerateRobin_approx_impulse_controllable` (`Papers/arxiv-2505.03663/Controllability.lean`).
