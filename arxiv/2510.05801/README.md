# Generalized Capillary-Rise Models: Existence and Fast Solvers in Integral Hölder Spaces

Lean 4 formalization of `arXiv:2510.05801v1`, covering nonlinear Volterra integral equations with
modulus-of-continuity kernels and non-Lipschitz nonlinearities in integral-type Hölder spaces
$J_{\alpha, \beta}[0, 1]$, dyadic oscillation and piecewise linear interpolation bounds, piecewise
linear collocation, and Gauss–Legendre spectral collocation.

## Formalization Notes

The items below record mathematical discrepancies encountered while formalizing the compiled source
`main.tex` (`arXiv:2510.05801v1`), together with Lean counterexamples
on the paper's carriers and the corresponding amended statements.

1. **Proposition 1 (Section 2.2, `main.tex` lines 241–265) and Remark 5 (Section 2.2, lines 270–275) — boundary exponent $\alpha = 1$, embedding constant, and ball invariance**:
   - *Source statement*: Proposition 1 allows $0 < \alpha \le 1$ and $\alpha \le \beta < \infty$,
     and line 256 uses $\|x\|_\infty \le \|x\|_{\alpha, \beta}$ with unit constant to deduce
     the operator-norm inequality of Proposition 1,
     $\|T x\|_{\alpha, \beta} \le (\phi(\|x\|_{\alpha, \beta}) + M_f) C_{K_G, M_G, \rho}$, from
     which Remark 5 deduces $T(B_{r_0}^{\alpha, \beta}) \subseteq B_{r_0}^{\alpha, \beta}$ under
     the invariant-ball condition of Remark 5, $(\phi(r_0) + M_f) C_{K_G, M_G, \rho} < r_0$.
   - *Discrepancy*: At $\alpha = 1$, the second integral in line 262 is
     $\int_0^1 \sigma^{-(\beta + 1)} \sigma^{\beta / 1}\, d\sigma = \int_0^1 \sigma^{-1}\, d\sigma = \infty$
     (line 264 treats $\beta(1/\alpha - 1) - 1$ as strictly greater than $-1$, which requires
     $\alpha < 1$). Moreover, even for $0 < \alpha < 1$, $\|x\|_\infty \le \|x\|_{\alpha, \beta}$
     does not hold with constant $1$: for $x(t) = t$ at $\alpha = 1/4$, $\beta = 1$,
     $\|x\|_\infty = 1$ whereas $\|x\|_{1/4, 1} = (1/3)^{1/4} < 19/25 < 1$, so a continuous
     nondecreasing nonlinearity rising between $(1/3)^{1/4}$ and $1$ makes $\|T x\|_{\alpha, \beta}$
     strictly exceed both $(\phi(\|x\|_{\alpha, \beta}) + M_f) C_{K_G, M_G, \rho}$ and $r_0 = 19/25$
     even when the invariant-ball condition of Remark 5 holds strictly.
   - *Counterexamples & repair*: `Papers.arxiv_2510_05801.counterexample_prop1_alpha_eq_one`
     refutes $\alpha = 1$ on $G \equiv 1$, $f \equiv 1$, $\rho(\sigma) = \sigma^2$, $x \equiv 0$
     (where $T x(t) = t \notin J_{1, 1}[0, 1]$);
     `Papers.arxiv_2510_05801.exists_norm_gt_integralHolderNorm` verifies
     $\|t\|_{1/4, 1} < \|t\|_\infty$; and
     `Papers.arxiv_2510_05801.counterexample_prop1_and_rem5_subcritical` directly refutes both
     the operator-norm inequality of Proposition 1 and open/closed ball invariance $T(B_{r_0}^{\alpha, \beta}) \subseteq B_{r_0}^{\alpha, \beta}$
     at $\alpha = 1/4$, $\beta = 1$, $r_0 = 19/25$ under `(H1)`, `(H2)`, the integrability condition on $\rho$ in Proposition 1, and
     the invariant-ball condition of Remark 5. `Papers.arxiv_2510_05801.memIntegralHolder_volterraOp` requires
     $\alpha < 1$, `Papers.arxiv_2510_05801.integralHolderNorm_volterraOp_le_supNorm` retains
     $\phi(\|x\|_\infty)$, and `Papers.arxiv_2510_05801.norm_volterraOpJ_le_exact` (together with
     `norm_volterraOpJ_le`, `mapsTo_ball_volterraOpJ_exact`, and
     `mapsTo_closedBall_volterraOpJ_exact`) inserts `IntegralHolder.embeddingConst α β` inside
     $\phi$. In addition, `Papers.arxiv_2510_05801.exists_integralHolder_solution` establishes
     Theorem 1 for all $0 < \alpha < 1$ and $\alpha \le \beta$ without requiring the ball-radius
     condition of Remark 5.

2. **Remark 3 (`main.tex` lines 159–161) and Section 4.1 logarithmic example (`main.tex` lines 788–792) — direction of the Hölder inclusion**:
   - *Source statement*: Remark 3 states that $J_{\alpha, \beta}[0, 1]$ is strictly larger than
     $H_\gamma[0, 1]$ for $0 < \gamma < 1$, and Section 4.1 states that
     $x(t) = (\ln(e / t))^{-1} = (1 - \ln t)^{-1}$ ($x(0) = 0$) belongs to $J_{\alpha, \beta}[0, 1]$
     while not being Hölder continuous.
   - *Discrepancy*: Monotonicity of $\omega(x, \cdot)$ on $(\sigma/2, \sigma]$ implies
     $\omega(x, \sigma/2) \le \sigma^\alpha (\beta / (2^\beta - 1))^{\alpha/\beta} [x]_{\alpha, \beta}$,
     so $H_\gamma[0, 1] \subsetneq J_{\alpha, \beta}[0, 1] \subsetneq H_\alpha[0, 1]$ whenever
     $0 < \alpha < \gamma \le 1$ and $\alpha \le \beta < \infty$ (every function in
     $J_{\alpha, \beta}[0, 1]$ is $\alpha$-Hölder continuous, whereas $t \mapsto t^\gamma$ lies in
     $H_\gamma[0, 1] \setminus J_{\alpha, \beta}[0, 1]$ for $0 < \gamma \le \alpha$). Consequently,
     $x(t) = (1 - \ln t)^{-1}$ fails to be $\alpha$-Hölder for every $\alpha > 0$ and therefore
     cannot belong to any $J_{\alpha, \beta}[0, 1]$.
   - *Counterexamples & repair*: `Papers.arxiv_2510_05801.holderScale_strict_inclusion`,
     `Papers.arxiv_2510_05801.integralHolder_strict_subset_holderAlpha`, and
     `Papers.arxiv_2510_05801.counterexample_remark3_subcritical` (building on
     `IntegralHolder.holderWith_of_memIntegralHolder`,
     `IntegralHolder.exists_holderWith_not_memIntegralHolder`, and
     `IntegralHolder.exists_memIntegralHolder_not_holderWith`) establish the exact strict-inclusion
     chain for $0 < \alpha < \gamma \le 1$ and the subcritical counterexample for
     $0 < \gamma \le \alpha < 1$, while `Papers.arxiv_2510_05801.not_holder_logTestFun` and
     `Papers.arxiv_2510_05801.not_memIntegralHolder_logTestFun` prove that `logTestFun` lies
     outside $J_{\alpha, \beta}[0, 1]$ for all $0 < \alpha \le 1$ and $\alpha \le \beta$.

3. **Remark 4 (`main.tex` line 268) — power-modulus exponent direction**:
   - *Source statement*: Remark 4 states that
     $\int_0^1 \sigma^{-(\beta + 1)} \rho(\sigma)^{\beta / \alpha}\, d\sigma < \infty$ holds for
     $\rho(\sigma) = C \sigma^\gamma$ when $0 < \gamma < \alpha$.
   - *Discrepancy*: Substituting $\rho(\sigma) = C \sigma^\gamma$ gives integrand exponent
     $\beta(\gamma / \alpha - 1) - 1$, which is integrable on $(0, 1]$ if and only if
     $\gamma > \alpha$.
   - *Counterexample & repair*: `Papers.arxiv_2510_05801.counterexample_remark4_literal` shows
     divergence in the subcritical regime $0 < \gamma < \alpha$, and
     `Papers.arxiv_2510_05801.hasIntegrableModulus_rpow_iff` proves the equivalence
     $\text{HasIntegrableModulus}(\alpha, \beta, C \sigma^\gamma) \iff \alpha < \gamma$.

4. **Proposition 2 (`main.tex` lines 286–295, citing Appell et al. 2021) — homogeneity exponent on $\chi(X)$**:
   - *Source statement*: Line 293 writes
     $2^{-\beta / \alpha} \chi(X) \le c(X) \le 2^{\beta / \alpha} \chi(X)$, where
     $c(X) = \limsup_{s \to 0^+} \sup_{x \in X} \int_0^s \sigma^{-(\beta + 1)} \omega(x, \sigma)^{\beta / \alpha}\, d\sigma$.
   - *Discrepancy*: Under scalar dilation $\lambda X$ ($\lambda > 0$),
     $\chi(\lambda X) = \lambda \chi(X)$ scales of degree $1$ whereas
     $c(\lambda X) = \lambda^{\beta / \alpha} c(X)$ scales of degree $\beta / \alpha$ (in Appell
     et al., $c(X)$ carries an outer $(\cdot)^{\alpha / \beta}$ root).
   - *Counterexample & repair*: For $0 < \alpha < 1$ and $\alpha < \beta$,
     `Papers.arxiv_2510_05801.counterexample_prop2_literal_scaling` exhibits small and large
     closed balls in $J_{\alpha, \beta}[0, 1]$ violating the literal lower and upper linear-$\chi(X)$
     bounds, and `IntegralHolder.hausdorffNoncompactness_rpow_bounds_tailModulusSupReal` proves the
     sharp homogeneous comparison
     $2^{-\beta / \alpha} \chi(X)^{\beta / \alpha} \le c(X) \le \chi(X)^{\beta / \alpha}$.

5. **Section 2.2 Capillary-Rise Example (`main.tex` line 54 and lines 362–375)**:
   - *Source statement*: The capillary-rise equation (Section 1, `main.tex` line 54) prints $\int_0^1$ in place of
     $\int_0^t$, and line 374 states that for any $0 < \alpha \le \beta$ there exists a unique
     $r_0 > 0$ satisfying
     $\frac{1}{\sqrt{2 r_0}} + \frac{1}{r_0} < \frac{1}{2} (\beta(1/\alpha - 1))^{\alpha / \beta}$.
   - *Discrepancy*: Strict positivity of $\beta(1/\alpha - 1)$ requires $\alpha < 1$, and because
     $r_0 \mapsto (2 r_0)^{-1/2} + r_0^{-1}$ decreases strictly from $+\infty$ to $0$, equality
     $=$ has a unique root $r_* > 0$ whereas the strict inequality $<$ holds on the entire open ray
     $(r_*, \infty)$.
   - *Counterexample & repair*:
     `Papers.arxiv_2510_05801.not_existsUnique_capillaryRise_threshold_lt`,
     `Papers.arxiv_2510_05801.existsUnique_capillaryRise_threshold_eq`, and
     `Papers.arxiv_2510_05801.eventually_capillaryRise_threshold_lt` establish unique solvability
     of $=$ and ray solvability of $<$, while
     `Papers.arxiv_2510_05801.exists_capillaryRise_solution` proves existence of a solution
     $x \in J_{\alpha, \beta}[0, 1]$ with $0 \le x(t) \le 1/2$ for the Volterra capillary-rise
     equation.

6. **Lemma 2 (Section 3.1, `main.tex` lines 399–447) and Corollary 1 (Section 3.1, lines 449–473) — basepoint condition $x(a) = 0$, integration domain $(0, b - a]$, and $\alpha < \beta$**:
   - *Source statement*: Lemma 2 states
     $\|x\|_\infty \le C_{\gamma, \delta} (b - a)^{(\gamma - 1)/\delta} (\int_a^b \sigma^{-\gamma} \omega(x, \sigma)^\delta\, d\sigma)^{1/\delta}$
     for every $x \in C[a, b]$ without $x(a) = 0$, and Corollary 1 states
     $\|x\|_\infty \le \widetilde{C}_{\alpha, \beta} T^\alpha \|x\|_{\alpha, \beta}$
     (the finite-$\beta$ $L^\infty$ bound of Corollary 1) for $0 < \alpha \le \beta$ as well as the $\beta \to \infty$ bound
     $\|x\|_\infty \le T^\alpha (2^\alpha - 1)^{-1} \sup_{0 < \sigma \le T} \sigma^{-\alpha} \omega(x, \sigma)$
     (the $\beta \to \infty$ $L^\infty$ bound of Corollary 1).
   - *Discrepancy*: In the proof of Lemma 2, line 417 writes
     $x(t) = \sum_{k=1}^\infty (x(t_k) - x(t_{k-1}))$, which telescopes to $x(t) - x(a)$ rather
     than $x(t)$, and line 444 integrates over $(0, t] \subseteq (0, b - a]$ rather than $[a, b]$.
     For $x \equiv 1$ on $[0, 1]$ or $[0, T]$, $\|x\|_\infty = 1$ while $\omega(x, \sigma) = 0$ (so
     the right-hand sides of both the Lemma 2 estimate and the $\beta \to \infty$ bound of Corollary 1 vanish). In Corollary 1, $\delta = \beta / \alpha > 1$ requires
     $\alpha < \beta$ (at $\beta = \alpha$, $\beta / \alpha - 1 = 0$ in the denominator of the
     exponent of $2$), and even when $\|x\|_{\alpha, \beta}$ includes $|x(0)|$, multiplying $|x(0)|$
     by $\widetilde{C}_{\alpha, \beta} T^\alpha$ fails for small $T$ (e.g. $T = 1/4$,
     $\alpha = 1/2$, $\beta = 1$, $x \equiv 1$ gives $\sqrt{2}/2 < 1$).
   - *Counterexamples & repair*:
     `Papers.arxiv_2510_05801.counterexample_lem2_nonzero_basepoint` and
     `Papers.arxiv_2510_05801.counterexample_cor1_nonzero_basepoint` verify these counterexamples
     (including the $\beta \to \infty$ bound of Corollary 1);
     `Papers.arxiv_2510_05801.abs_sub_eval_left_le_dyadic`,
     `Papers.arxiv_2510_05801.norm_le_dyadic_of_eval_left_eq_zero`,
     `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_eval_zero`,
     `Papers.arxiv_2510_05801.norm_le_holderInfty_of_eval_zero`,
     `Papers.arxiv_2510_05801.norm_sub_const_zero_le_holderDyadic`, and
     `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_apply_zero` prove the amended bounds (with
     the $\beta = \alpha$ boundary case proved in `Papers.arxiv_2510_05801.abs_sub_le_dyadic_delta_one`,
     `Papers.arxiv_2510_05801.norm_sub_linearInterp_le_delta_one`, and
     `Papers.arxiv_2510_05801.norm_sub_linearInterp_integralHolderSpace_eq_le`).

7. **Theorem 2 (Section 3.2, `main.tex` lines 582–618, plus the collocation system coefficients at line 566) — step-size condition for coarse grids**:
   - *Source statement*: The collocation system coefficient formula (`main.tex` line 566) writes $x(t_i)$ in
     place of $x_h(t_i)$ inside $F_n$, and Theorem 2 bounds $\|x - x_h\|_\infty$ in terms of the
     exact solution modulus $\omega(x, \sigma)$ for arbitrary $N \ge 1$ without a step-size
     restriction (its proof bounds $\rho_h = |T x_h - I_h T x_h|$ and substitutes
     $\omega(x, \sigma)$ at the final step).
   - *Discrepancy*: On coarse grids where $\|G\|_\infty L h \ge 2$, the collocation equation
     $x_h = I_h(T x_h)$ need not have a unique solution: at $N = 1$ ($h = 1$) with $G \equiv 1$,
     $f(s, u) = 2 \max(0, \min(1, u))$, $\phi(d) = 2 \min(1, d)$, and $L = 2$, all standing
     assumptions (including the invariant-ball condition of Remark 5 at $r_0 = 5$) hold with unique exact solution
     $x \equiv 0$, yet $x_h(t) = t$ is an exact collocation solution with $\|x - x_h\|_\infty = 1$
     while the right-hand side of the Theorem 2 error bound vanishes.
   - *Counterexample & repair*: `Papers.arxiv_2510_05801.counterexample_thm2_coarse_grid`
     formalizes this $N = 1$ counterexample;
     `Papers.arxiv_2510_05801.existsUnique_isLinearCollocationSol` proves unique solvability for
     $\|G\|_\infty L < 2N$; `Papers.arxiv_2510_05801.linearCollocation_error_le_aposteriori`
     proves the unrestricted a posteriori bound in terms of $T x_h - I_h T x_h$; and
     `Papers.arxiv_2510_05801.linearCollocation_convergence_of_admissible` (together with
     `linearCollocation_convergence` for $\alpha < \beta$ and `linearCollocation_convergence_eq` for
     $\alpha = \beta$) proves the Theorem 2 error bound in terms of $\omega(x, \sigma)$
     whenever $M_G L \le N$.

8. **Section 3.3 Weak-to-Nodal Equivalence (`main.tex` lines 669–709) and Theorem 3 (Section 3.3, lines 725–754) — test-space boundary condition and kernel/nonlinearity quadrature derivatives**:
   - *Source statement*: Lines 669–709 define the trial/test subspace
     $V_N = \{v \in \mathbb{P}_N : v(0) = 0\}$ (line 670), state that the Gauss–Legendre Lagrange
     basis $\{L_n^N\}_{n=0}^N$ spans $V_N$ (line 702), and substitute $L_n^N$ as test functions
     $v \in V_N$ in the weak spectral collocation equation (`main.tex` lines 707–709) to deduce pointwise
     nodal collocation $x^N(t_j) = (T^N x^N)(t_j)$. Theorem 3 then bounds $\|x - x^N\|_2$ and
     $\|x - x^N\|_\infty$ solely by $C_{G, f} N^{-m} \|x^{(m)}\|_2$ and
     $C_{G, f} N^{1/2 - m} \|x^{(m)}\|_\infty$.
   - *Discrepancy*: Because Gauss–Legendre nodes lie strictly in $(0, 1)$, every Lagrange basis
     polynomial satisfies $L_j^N(0) \ne 0$
     (`Papers.arxiv_2510_05801.lagrangeBasis_eval_zero_ne_zero`,
     `Papers.arxiv_2510_05801.not_forall_lagrangeBasis_mem_zeroSubspace`), so $L_j^N \notin V_N$
     and weak collocation on $V_N$ differs from nodal collocation on $\mathbb{P}_N$ by a rank-one
     boundary projection. Furthermore, even when the exact solution is $x \equiv 0$ (so
     $x^{(m)} \equiv 0$ for all $m \ge 0$), the rescaled $(N + 1)$-point Gauss–Legendre quadrature
     operator $T^N$ is exact up to polynomial degree $2N + 1$ in $s$; a smooth polynomial kernel
     $G(t, s)$ of degree $2N + 2$ in $s$ with $\int_0^t G(t, s)\, ds = 0$ produces a nonzero
     discrete forcing $T^N x^N$ and hence $x^N \ne 0$.
   - *Counterexamples & repair*: Using $G(t, s) = 4 t s^3 - 5 s^4$, $f \equiv 1$, and $x \equiv 0$
     at $N = 1$, `Papers.arxiv_2510_05801.counterexample_spectralCollocation_literal_thm3` (on
     $\mathbb{P}_1$) and
     `Papers.arxiv_2510_05801.counterexample_spectralCollocation_zero_literal_thm3` (on $V_1$)
     exhibit collocation solutions with strictly positive $L^2$ and $L^\infty$ errors while
     $x^{(m)} \equiv 0$ for every $m$. Weak-to-nodal equivalence on $\mathbb{P}_N$ is proved in
     `Papers.arxiv_2510_05801.isSpectralCollocationSol_iff_nodal`, and the repaired Grönwall
     convergence estimates — in terms of the $(N + 1)$-st derivative of $T x^N$ and the
     $(2N + 2)$-nd derivative of $s \mapsto G(t_j, s) f(s, x^N(s))$ — are established both on
     $\mathbb{P}_N$ (`Papers.arxiv_2510_05801.spectralCollocation_smooth_error_bounds`,
     `Papers.arxiv_2510_05801.spectralCollocation_smooth_error_bounds_of_isVolterraSolution`) and
     on $V_N$ (`Papers.arxiv_2510_05801.spectralCollocation_zero_error_bounds_of_residual`,
     `Papers.arxiv_2510_05801.spectralCollocation_zero_smooth_error_bounds`).

9. **Section 4.1 Hölder Test Forcing (`main.tex` lines 770–786)**:
   - *Source statement*: For $x(t) = \sqrt{1/2 - |t - 1/2|}$, $G \equiv 1$, and
     $\widetilde{f}(s, x) = 1 + \sqrt{x}$, lines 776 and 781 print $\sqrt{1/2 - t}$ on $[0, 1/2]$
     and $\sqrt{t - 1/2}$ on $[1/2, 1]$ as the leading term of
     $g(t) = x(t) - \int_0^t \widetilde{f}(s, x(s))\, ds$.
   - *Discrepancy*: On $[0, 1/2]$, $1/2 - |t - 1/2| = t$ so $x(t) = \sqrt{t}$ (at $t = 0$,
     $x(0) = 0$ whereas $\sqrt{1/2 - 0} = 1/\sqrt{2} \ne 0$); on $[1/2, 1]$,
     $1/2 - |t - 1/2| = 1 - t$ so $x(t) = \sqrt{1 - t}$.
   - *Counterexample & repair*: `Papers.arxiv_2510_05801.counterexample_holder_forcing_literal`
     verifies the mismatch at $t = 0$, and `Papers.arxiv_2510_05801.holder_example_eq_sol` proves
     the exact integral identity on $[0, 1]$ with $\sqrt{t}$ and $\sqrt{1 - t}$.

## Source & Attribution

- **Title**: *Generalized capillary-rise models: existence and fast solvers in integral Hölder
  spaces*
- **Authors**: Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani
- **Source**: https://arxiv.org/abs/2510.05801 (formalized version: `arXiv:2510.05801v1`,
  submitted 2025-10-07)
- **Copyright**: Copyright © 2025 Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani
  (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" and without warranties of
  any kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2510_05801/`,
  `Papers/arxiv_2510_05801.lean`, and the accompanying documentation in `README.md` (including
  `## Formalization Notes`) constitute an AI-generated formalization adapted from `arXiv:2510.05801v1`,
  translating mathematical definitions, statements, and proofs into Lean 4 and recording statement
  repairs in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.

## Scope

- **Formalized mathematical content**:
  - All function-space constructions in Section 2.1 ($C_\rho[0, 1]$ and $J_{\alpha, \beta}[0, 1]$,
    automatic continuity from finite $\rho$-difference-quotient suprema, Banach completeness,
    uniform and classical `HolderWith` embeddings, strict separation between $J_{\alpha, \beta}[0, 1]$
    and $C^\gamma[0, 1]$, constancy at $\alpha = 1$, and power-law membership criteria).
  - All existence results in Section 2.2 (modulus estimates for the Volterra operator $T$, mapping
    into $J_{\alpha, \beta}[0, 1]$, two-sided Hausdorff measure-of-noncompactness comparison for the
    tail modulus $c_{\alpha, \beta}$, relative compactness, continuity of $T$, Schauder existence in
    an invariant ball, global existence via linear growth and Grönwall's inequality without an a
    priori ball-radius hypothesis, and physically bounded solutions $0 \le x(t) \le 1/2$ to the
    capillary-rise equation).
  - All dyadic oscillation and piecewise linear interpolation results in Section 3.1 (including the
    $\beta \to \infty$ Hölder limit, both $\alpha < \beta$ and boundary $\alpha = \beta$ cases, and
    the explicit $\gamma$-Hölder interpolation constant).
  - The piecewise linear collocation scheme in Section 3.2 (equivalence with $x_h = I_h(T x_h)$ and
    with the finite-dimensional triangular nonlinear system, unique solvability for
    $\|G\|_\infty L < 2N$, a posteriori Grönwall residual bounds, and step-size-guarded a priori
    convergence bounds in $J_{\alpha, \beta}[0, 1]$ for $\|G\|_\infty L \le N$ across both
    $\alpha < \beta$ and $\alpha = \beta$).
  - The Gauss–Legendre spectral collocation scheme in Section 3.3 (discrete inner product exactness
    up to degree $2N + 1$, discrete Lagrange orthogonality, sharp $L^2$ interpolation stability
    without Lebesgue-constant growth, weak-to-nodal equivalence on $\mathbb{P}_N$, bridge to
    `volterraOp`, and smooth $L^2$ / $L^\infty$ convergence bounds separating interpolation and
    quadrature residuals on both $\mathbb{P}_N$ and $V_N = \{v \in \mathbb{P}_N : v(0) = 0\}$).
  - Exact analytical verification of the Section 4 smooth and non-smooth Hölder test problems and
    regularity analysis of the logarithmic test function.
- **Computational experiments**: Empirical Julia timings and numerical convergence plots in
  Section 4 are computational illustrations rather than mathematical theorems and are not part of
  the formalization. Statement adjustments relative to `arXiv:2510.05801v1` are documented with
  counterexamples in `## Formalization Notes`.

## Module Mapping

| Source section (`arXiv:2510.05801v1`) | Module | Key contents |
|:--- |:--- |:--- |
| Section 2.1 (moduli & $C_\rho[0, 1]$) | `PaperLib.Analysis.Holder.Integral.ModulusSpace` | `IsModulusOfContinuity`, `MemModulusSpace`, `ModulusSpace`, `continuous_of_iSup_div_modulus_ne_top` |
| Section 2.1 ($J_{\alpha, \beta}[0, 1]$ & embeddings) | `PaperLib.Analysis.Holder.Integral.Spaces`, `PaperLib.Analysis.Holder.Integral.Embedding` | `IsIntegralHolderExponent`, `IntegralHolderSpace`, `holderWith_of_memIntegralHolder`, `exists_holderWith_not_memIntegralHolder`, `exists_memIntegralHolder_not_holderWith`, `eq_const_of_memIntegralHolder_one` |
| Section 2.2 (measure of noncompactness) | `PaperLib.Analysis.Holder.Integral.Noncompactness` | `tailModulusSup`, `hausdorffNoncompactness_rpow_bounds_tailModulusSupReal`, `isCompact_closure_iff_tailModulusSup_eq_zero`, `exists_isFixedPt_closedBall_of_tailModulusSup_eq_zero` |
| Section 2.1 & Section 4.1 (Remarks 2–3, Hölder scale, log test) | `Papers.arxiv_2510_05801.HolderScale` | `tendsto_integralHolderSemiNorm_atTop`, `holderScale_strict_inclusion`, `integralHolder_strict_subset_holderAlpha`, `counterexample_remark3_subcritical`, `not_memIntegralHolder_logTestFun` |
| Section 2.1–2.2 (`(H1)`, `(H2)`, Lemma 1) | `Papers.arxiv_2510_05801.Defs` | `IsAdmissibleKernel`, `IsAdmissibleNonlinearity`, `volterraOp`, `IsVolterraSolution`, `modulusOfContinuity_volterraOp_le` |
| Section 2.2 (Proposition 1, Remarks 4–5) | `Papers.arxiv_2510_05801.OperatorNorm` | `HasIntegrableModulus`, `hasIntegrableModulus_rpow_iff`, `memIntegralHolder_volterraOp`, `volterraOpJ`, `norm_volterraOpJ_le_exact`, `mapsTo_closedBall_volterraOpJ_exact` |
| Section 2.2 (Propositions 2–3, Theorem 1) | `Papers.arxiv_2510_05801.Existence` | `tailModulusSup_volterraOpJ_image_eq_zero`, `continuous_volterraOpJ`, `exists_integralHolder_solution_closedBall_exact`, `exists_integralHolder_solution` |
| Section 2.2 (capillary-rise equation) | `Papers.arxiv_2510_05801.CapillaryRise` | `capillaryKernel`, `capillaryNonlinearity`, `exists_capillaryRise_solution`, `existsUnique_capillaryRise_threshold_eq`, `eventually_capillaryRise_threshold_lt` |
| Section 3.1 (Lemma 2, Corollary 1, Remark 2 `[0, T]`) | `Papers.arxiv_2510_05801.DyadicBound` | `dyadicConst`, `holderDyadicConst`, `abs_sub_le_dyadicConst_mul`, `norm_le_dyadic_of_eval_left_eq_zero`, `norm_le_holderDyadic_of_eval_zero`, `norm_le_holderInfty_of_eval_zero`, `tendsto_integralHolderSemiNormOn_atTop` |
| Section 3.1 (hat basis, Proposition 4, Hölder example) | `Papers.arxiv_2510_05801.LinearInterpolation` | `uniformNode`, `hatBasis`, `linearInterp`, `norm_sub_linearInterp_integralHolderSpace_le`, `norm_sub_linearInterp_integralHolderSpace_eq_le`, `norm_sub_linearInterp_le_holderInfty`, `norm_sub_linearInterp_le_of_holder` |
| Section 3.2 (linear collocation, Theorem 2) | `Papers.arxiv_2510_05801.LinearCollocation` | `IsLinearCollocationSol`, `linearCollocationSystemMap`, `existsUnique_isLinearCollocationSol`, `linearCollocation_error_le_aposteriori`, `linearCollocation_convergence_of_admissible`, `linearCollocation_convergence_eq` |
| Section 3.3 & Section 4 (Gauss–Legendre quadrature, spectral collocation, Theorem 3, smooth & Hölder tests) | `Papers.arxiv_2510_05801.SpectralQuadrature`, `Papers.arxiv_2510_05801.SpectralCollocation` | `discInner_eq_contInner_of_degree_le`, `l2Norm_spectralInterp_le`, `IsSpectralCollocationSol`, `spectralCollocation_smooth_error_bounds_of_isVolterraSolution`, `spectralCollocation_zero_smooth_error_bounds`, `smooth_example_eq_sol`, `holder_example_eq_sol` |
