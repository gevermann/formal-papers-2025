# Continuous-Time Homeostatic Dynamics for Reentrant Inference Models (`arXiv:2512.05158`)

Formalization in Lean 4 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with zero `sorry` or custom axioms) of Byung Gyu Chae, *Continuous-Time Homeostatic Dynamics for Reentrant Inference Models* (`arXiv:2512.05158v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Byung Gyu Chae, *Continuous-Time Homeostatic Dynamics for Reentrant Inference Models* (`arXiv:2512.05158v1`, `arXivpaper_Chae.tex`), together with the corresponding compiling counterexamples and sharp amended theorems.

### 1. Subcritical Sign in the Small-Gain Local Stability Inequality (Section 2.2, Eq. (12))

- **Source location**: `arXivpaper_Chae.tex`, Section 2.2, Eq. (12) (lines 241–246).
- **Printed statement**: At a stationary point $y_\star$, local stability ($\rho(J_y(y_\star)) < 0$) is stated to follow from
  $$\|F(W y_\star; x, A)\, W\|_2 < 1 - \lambda_{\min}(-D g_{\mathrm{h}}(y_\star)).$$
- **Note**: By Eq. (10), $J_y(y_\star) = -I + F(W y_\star; x, A) W + D g_{\mathrm{h}}(y_\star) = -I + F(W y_\star; x, A) W - (-D g_{\mathrm{h}}(y_\star))$, so the quadratic-form upper bound on $J_y(y_\star)$ is
  $$\langle v, J_y(y_\star) v \rangle \le \big(-1 + \|F W\|_2 - \lambda_{\min}(-D g_{\mathrm{h}}(y_\star))\big)\|v\|^2.$$
  The sharp small-gain sufficient condition valid at all stationary points therefore has a plus sign on $\lambda_{\min}(-D g_{\mathrm{h}}(y_\star))$:
  $$\|F(W y_\star; x, A)\, W\|_2 < 1 + \lambda_{\min}(-D g_{\mathrm{h}}(y_\star)).$$
  In the supercritical region $\|y_\star\| \ge 1$ with $\kappa \ge 0$, $\lambda_{\min}(-D g_{\mathrm{h}}(y_\star)) \ge 0$, so the printed inequality is stricter and implies the amended inequality. In the subcritical region $\|y_\star\| < 1$, $\lambda_{\min}(-D g_{\mathrm{h}}(y_\star)) = \kappa(\|y_\star\|^2 - 1) < 0$ (for $d \ge 2$ or $y_\star = 0$), reversing the sign and admitting unstable stationary points satisfying the printed inequality.
- **Formalization**:
  - Amended theorems: `Papers.arxiv_2512_05158.isHurwitzStable_fhrnJacobian_of_small_gain`, `Papers.arxiv_2512_05158.exists_ball_localExpDecay_fhrn_of_small_gain`, and supercritical corollary `Papers.arxiv_2512_05158.isHurwitzStable_fhrnJacobian_of_supercritical_printed_small_gain` (`Papers/arxiv_2512_05158/JacobianStability.lean`).
  - Counterexamples under all standing assumptions:
    - `Papers.arxiv_2512_05158.errata_eq12_subcritical_stationary_counterexample` (`Papers/arxiv_2512_05158/JacobianStability.lean`): on $\mathbb{R}^2$ with $\kappa = 4 > 0$, $W = I$, constant-input smooth drive $f(z; x, A) = x$ at $x = -e_0$, and nonzero stationary point $y_\star = \tfrac{1}{2} e_0$ ($\|y_\star\| = \tfrac{1}{2} < 1$), $\|F W\|_2 = 0 < 1 - (-3) = 4$, yet $\rho(J_y(y_\star)) = 2 > 0$.
    - `Papers.arxiv_2512_05158.errata_eq12_origin_autonomous_counterexample` (`Papers/arxiv_2512_05158/JacobianStability.lean`): on $\mathbb{R}^d$ ($d \ge 1$) with $\kappa = 2 > 0$, $f = 0$, and $y_\star = 0$, $\|F W\|_2 = 0 < 1 - (-2) = 3$, yet $J_y(0) = I$ has $\rho(J_y(0)) = 1 > 0$.

### 2. Subcritical Sign of the Leak Contribution in the Global Lyapunov Derivative Bound (Section 2.3, Eq. (17) and Appendix A (ii), (v), Eqs. (S6), (S15))

- **Source location**: `arXivpaper_Chae.tex`, Section 2.3, Eq. (17) (lines 299–305), Appendix A (ii), Eq. (S6) (lines 683–690), and Appendix A (v), Eq. (S15) (lines 828–851).
- **Printed statement**: Appendix A (ii) Eq. (S6) writes $-(\|y\|^2 - 1)\|y\|^2 \le -(\|y\|^2 - 1)^2$ by noting $\|y\|^2 \ge 1$ when $\|y\|^2 - 1 > 0$, and Section 2.3 Eq. (17) / Appendix A (v) Eq. (S15) apply this bound globally to conclude
  $$\dot{V}(y) \le -(1 + \kappa - c_f)(\|y\|^2 - 1)^2 + c_A\|A\|^2 + c_x\|x\|^2$$
  for all $y$, asserting $\dot{V}(y) < 0$ whenever $\|y\| \ne 1$ for $(A, x) = (0, 0)$ and $\kappa > c_f - 1$.
- **Note**: Because
  $$-(\|y\|^2 - 1)\|y\|^2 - \big(-(\|y\|^2 - 1)^2\big) = 1 - \|y\|^2,$$
  Eq. (S6) holds if and only if $\|y\| \ge 1$. Inside the unit sphere ($0 < \|y\| < 1$), the leak term $-y$ pulls trajectories inward toward the origin and away from the target radius $\|y\| = 1$, which increases $V(y) = \tfrac{1}{4}(\|y\|^2 - 1)^2$ whenever the inward leak dominates the outward homeostatic restoring force ($\sqrt{1 - 1/\kappa} < \|y\| < 1$ for $\kappa > 1$, or $0 < \|y\| < 1$ for $0 < \kappa \le 1$).
- **Formalization**:
  - Exact characterization: `Papers.arxiv_2512_05158.leak_lyapunov_sub_neg_sq` and `Papers.arxiv_2512_05158.leak_lyapunov_le_neg_sq_iff` (`Papers/arxiv_2512_05158/LyapunovISS.lean`).
  - Counterexample under all standing assumptions: `Papers.arxiv_2512_05158.errata_lyapunov_subcritical_counterexample` (`Papers/arxiv_2512_05158/LyapunovISS.lean`): on $\mathbb{R}^2$ with $\kappa = 2 > 0$, $f = 0$ (Lipschitz sector-bounded with $L_y = L_A = L_x = 0$), $A = 0$, $x = 0$, and $y_0 = (\sqrt{3}/2) e_0$ ($y_0 \ne 0$, $\|y_0\| \ne 1$), $\dot{V}(y_0) = +3/32 > 0$, giving a counterexample to $\dot{V}(y) \le -c(\|y\|^2 - 1)^2$ for every $c > 0$; at $y = 0$, $\dot{V}(0) = 0 > -(1 + 2 - 0)(0 - 1)^2 = -3$.
  - Amended theorems (`Papers/arxiv_2512_05158/LyapunovISS.lean`):
    - Supercritical Eq. (S15) on $\|y\| \ge 1$: `lyapunovDeriv_supercritical_le` and `lyapunovDeriv_supercritical_neg`.
    - Unconditional global practical ISS of $V(y)$ and of the coupled $(y, A)$ system on all of $Y$ (removing both $\|y\| \ge 1$ and the a priori boundedness assumption $\|y\| \le R$ in Appendix A (iii), lines 738–762): `lyapunovDeriv_global_practical_iss`, `lyapunovV_global_iss_trajectory_bound`, and `coupled_fhrn_global_iss`.
    - Exact radial asymptotic convergence for autonomous skew-symmetric reentry ($\kappa > 1$, $(A, x) = (0, 0)$) onto the shifted ring manifold $\|y\| = \sqrt{1 - 1/\kappa}$ (`tendsto_norm_intrinsicRingRadius_of_autonomous_skew`), and convergence onto the unit sphere $\|y\| = 1$ when symmetric reentry gain balances the unit leak (`tendsto_norm_one_of_autonomous_id_add_skew`).

### 3. Regime-Dependent Monotonicity of $\|W_r\|_{\mathrm{crit}}$ with Respect to $\beta$ (Section 3, Paragraph 5)

- **Source location**: `arXivpaper_Chae.tex`, Section 3, paragraph 5 (lines 398–400).
- **Printed statement**: For the critical boundary $\|W_r\|_{\mathrm{crit}} = 1 / (\gamma\, g(\|y\|)) = (1 + \beta(\|y\|^2 - 1)) / \gamma$ (Eq. (2) and Fig. 4 caption, lines 117, 396, 434), the text states: *"Increasing either homeostasis ($\beta$) or the reentry gain ($\gamma$) lowers the allowable reentrant strength before instability emerges."*
- **Note**: While $\|W_r\|_{\mathrm{crit}}$ strictly decreases with $\gamma > 0$ whenever $g(\|y\|) > 0$, its monotonicity in $\beta$ depends on whether $\|y\|$ is subcritical or supercritical:
  - For $0 \le \|y\| < 1$, $\|y\|^2 - 1 < 0$, so $g(\|y\|)$ increases with $\beta$ and $\|W_r\|_{\mathrm{crit}}$ strictly *decreases* with $\beta$.
  - For $\|y\| > 1$ (including the fixed slice $\|y\| = 1.1$ of Fig. 4(b), line 403), $\|y\|^2 - 1 > 0$, so $g(\|y\|)$ decreases with $\beta$ and $\|W_r\|_{\mathrm{crit}}$ strictly *increases* with $\beta$ (expanding the stable region below the surface as $\beta$ increases).
- **Formalization**: `Papers.arxiv_2512_05158.strictAntiOn_criticalReentryNorm_gamma`, `Papers.arxiv_2512_05158.strictAntiOn_criticalReentryNorm_beta_of_lt_one`, `Papers.arxiv_2512_05158.strictMonoOn_criticalReentryNorm_beta_of_one_lt`, and `Papers.arxiv_2512_05158.strictMonoOn_criticalReentryNorm_beta_Ici_of_one_lt` (`Papers/arxiv_2512_05158/JacobianStability.lean`).

## Source & Attribution

- **Title**: *Continuous-Time Homeostatic Dynamics for Reentrant Inference Models*
- **Author(s)**: Byung Gyu Chae
- **Copyright**: Copyright © 2025 Byung Gyu Chae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05158 (`arXiv:2512.05158v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized content**: Formalizes all mathematical definitions, equations, and analytical derivations in Sections 2–3 and Appendices A–B of `arXivpaper_Chae.tex`:
  - **Discrete-to-continuous FHRN formulation (Section 2.1, Eqs. (1)–(9))**: low-rank fast associative memory trace $A = U^\top V$ and rank bound, scalar homeostatic gain modulation $g(r) = 1 / (1 + \beta(r^2 - 1))$, discrete reentrant update and first-order Fréchet Taylor approximation with effective operator $W_r^\star = J_H \circ W_r$, radial homeostatic vector field $g_{\mathrm{h}}(y) = -\kappa(\|y\|^2 - 1)y$, and the continuous-time FHRN neural ODE $\dot{y} = -y + f(Wy; x, A) + g_{\mathrm{h}}(y)$ as an Euler relaxation limit.
  - **Jacobian spectral stability & critical surfaces (Section 2.2, Eqs. (10)–(12), and Section 3, Fig. 4)**: Fréchet derivative $D g_{\mathrm{h}}(y) = -\kappa[(\|y\|^2 - 1)I + 2yy^\top]$ and its radial/tangential eigenstructure, spectral abscissa $\rho(J)$ and Poincaré–Lyapunov local exponential attraction, sharp repaired small-gain Hurwitz stability criterion, Lipschitz preactivation trajectory boundedness, and the critical reentry norm surface $\|W_r\|_{\mathrm{crit}} = 1 / (\gamma g(\|y\|))$ and effective reentry gain $r_e = \gamma g_{\mathrm{h}}(\|y\|; \beta)\|W_r\|_2$.
  - **Lyapunov stability, ring attractors & coupled ISS (Section 2.3, Eqs. (13)–(17), Section 3, and Appendix A, Eqs. (S1)–(S16))**: quartic Mexican-hat Lyapunov potential $V(y) = \tfrac{1}{4}(\|y\|^2 - 1)^2$ and gradient-flow relation $g_{\mathrm{h}}(y) = -\kappa \nabla V(y)$, antisymmetric-symmetric matrix splitting $W_r^\star = W_a + W_s$, rotational norm conservation and convergence onto the invariant ring manifold, Lipschitz sector and quadratic Young bounds, supercritical Lyapunov contraction, unconditional global practical input-to-state stability (ISS) of $V(y)$ and of the coupled $(y, A)$ fast-weight dynamics, and concrete planar Euclidean/matrix non-vacuity witnesses.
  - **Synaptic-to-activity correspondence (Appendix B, Eqs. (S17)–(S23))**: scalar and inner-product-space derivation of cubic radial homeostasis from Oja's normalized Hebbian learning rule under $y = Wx$.
- **Figures 1–4**: All analytical formulas, stability surfaces, invariant sets, and spectral/Lyapunov properties illustrated in Figures 1–4 are formalized; the rendered simulation curves and parameter-sweep heatmaps themselves are numerical visualizations rather than mathematical claims.

## Module Map

- [`Papers/arxiv_2512_05158.lean`](Papers/arxiv_2512_05158/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2512_05158/Formulation.lean`](Papers/arxiv_2512_05158/Formulation.lean): Low-rank fast memory trace, homeostatic gain $g(r)$, discrete-to-continuous FHRN neural ODEs, antisymmetric-symmetric splitting, invariant ring-manifold flow, planar periodic orbit witness, and Oja's rule equivalence (Section 2.1, Section 3, Appendix B).
- [`Papers/arxiv_2512_05158/JacobianStability.lean`](Papers/arxiv_2512_05158/JacobianStability.lean): Fréchet derivative of $g_{\mathrm{h}}$ and full Jacobian $J_y$, spectral abscissa and Hurwitz equivalence, Poincaré–Lyapunov local exponential decay, sharp small-gain theorem and Eq. (12) counterexamples, Lipschitz trajectory boundedness, and critical reentry norm / effective reentry gain analysis (Section 2.2, Section 3).
- [`Papers/arxiv_2512_05158/LyapunovISS.lean`](Papers/arxiv_2512_05158/LyapunovISS.lean): Quartic Mexican-hat Lyapunov potential $V(y)$, exact orbital derivative decomposition, Lipschitz sector and Young bounds, supercritical contraction and Eq. (17)/(S6) counterexample, unconditional global practical ISS, shifted and unit ring-attractor convergence, fast-weight trace ODE $\dot{A} = -\lambda A + \Phi(y, x)$, and coupled $(y, A)$ global ISS with planar witness (Section 2.3, Section 3, Appendix A).
- [`Papers/arxiv_2512_05158/AttractorGeometry.lean`](Papers/arxiv_2512_05158/AttractorGeometry.lean): Supremum-norm trajectory boundedness, compact positive annulus trapping under rotational reentry, symmetric reentry principal-axis stretching/compression and saddle instability, zero-spectral-abscissa contour on the invariant ring manifold, and positive stationary-point small-gain witness (Sections 2.2 and 3).
- `## Formalization Notes`: Statement discrepancies in `arXiv:2512.05158v1` with formal counterexamples and amended theorems.
