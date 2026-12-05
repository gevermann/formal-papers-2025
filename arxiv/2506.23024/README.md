# Formalization of `arXiv:2506.23024v1` (BWLer)

## Source & Attribution

- **Title**: *BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs*
- **Author(s)**: Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, Chris Ré
- **Copyright**: Copyright © 2025 Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, Chris Ré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23024 (`arXiv:2506.23024v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, algorithmic constructions, and theoretical convergence results in `arXiv:2506.23024v1`,
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms. All declarations live strictly inside `namespace Papers.arxiv_2506_23024` and are
exported through [`Papers/arxiv_2506_23024.lean`](Papers/arxiv_2506_23024/).

Empirical training benchmarks, Adam/NNCG optimizer runs, and experimental tables/plots in Sections
3–5 and Appendix C are outside the scope of mathematical theorem proving; the exact analytical
solutions and domain specifications of the benchmark PDEs (convection, reaction, wave, Burgers'
initial condition, and the 4-hole punctured-square Poisson domain) are formalized in
`Architecture.lean`. Where compiled mathematical claims in `arXiv:2506.23024v1` require adjustment,
both compiling counterexamples to the original statements and proofs of the sharp repaired theorems
are included (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Source correspondence (`arXiv:2506.23024v1`) | Main formalized content |
| --- | --- | --- |
| [`Spectral.lean`](Papers/arxiv_2506_23024/Spectral.lean) | Sec. 2.2, Sec. 4.1, App. B.1.1 (Definition 2.1 / Eq. (3), Algorithms 2–3) | CGL nodes, Salzer weights, second-form barycentric Lagrange interpolation, Lebesgue constant bounds, discrete Fourier transform and Chebyshev FFT/DCT spectral differentiation exactness. |
| [`FourierAndDomain.lean`](Papers/arxiv_2506_23024/FourierAndDomain.lean) | App. B.1.2–B.1.4 (Algorithms 4–6, Eq. (6)) | Equispaced trigonometric interpolation, skew-symmetric cotangent Fourier differentiation matrix (exactness for even $N$ and counterexample at $N = 3$), banded Fornberg stencil representation, and affine coordinate maps to $[a, b]$. |
| [`Architecture.lean`](Papers/arxiv_2506_23024/Architecture.lean) | Sec. 2.1, Sec. 4.1, App. B.1.5, App. B.2, App. C.2 (Eqs. (2a)–(2c), Algorithm 1, Eq. (7)) | Explicit BWLer and implicit BWLer-hatted MLP architectures, PINN composite loss, discrete $\ell^2$ relative error, multivariate tensor-product BWLer interpolation and mixed partial differentiation, benchmark PDE exact solutions, punctured-square Poisson domain, and concrete $N = 3$ witnesses. |
| [`SpectralConvergence.lean`](Papers/arxiv_2506_23024/SpectralConvergence.lean) | Sec. 2.2 (Theorem 2.2) | Bernstein-ellipse Chebyshev spectral convergence for values and $k$-th derivatives (repaired with $n^{2k}$ factor, Note 4), necessity counterexamples, and quadratic least-squares gradient descent contraction. |
| [`InterpolationTheory.lean`](Papers/arxiv_2506_23024/InterpolationTheory.lean) | Sec. 4.2, App. D.1 (Theorem 4.1, Definitions D.1–D.2, Lemma D.3, Theorem D.4, Corollary D.5) | Interpolation and empirical/population Gram matrices, whitened Matrix Chernoff and intrinsic Matrix Bernstein concentration (i.i.d. and without-replacement), repaired expressivity–bias–optimization interpolation bounds, uniform sampling corollary, and concrete $N = 2$ non-vacuity witnesses. |
| [`PDETheory.lean`](Papers/arxiv_2506_23024/PDETheory.lean) | Sec. 5.2, App. D.2 (Theorem 5.1, Definitions D.6–D.7, Theorem D.8, Corollary D.9) | Linear differential operators, CGL collocation matrices, operator mis-specification $\varepsilon_{\mathrm{op}}(N)$, repaired PDE collocation error decomposition (Notes 3–5), unconditional CGL local Fornberg stencil mesh-ratio and weight stability bounds, $O(N^{-k})$ nodal truncation error, repaired Corollary D.9 (Note 6), and Theorem 5.1. |
| [`Errata.lean`](Papers/arxiv_2506_23024/Errata.lean) | App. D.1 (Definition D.2, Lemma D.3, Theorem D.4) | Almost-sure spectral-norm convergence `empiricalGram N M → populationGram N` under i.i.d. uniform sampling and compiling counterexamples for Notes 1, 2, and 3. |
| [`PDEErrata.lean`](Papers/arxiv_2506_23024/PDEErrata.lean) | App. D.2 (Theorem D.8, Corollary D.9) | Concrete $N = 2$ linear ODE collocation witnesses for `bwler_pde_formal_nodalSurrogate` and `cor_fd_pde_repaired`, plus compiling counterexamples for Notes 5 and 6. |

## Verification

Build and verify the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_23024'
lake exe axioms --module 'Papers.arxiv_2506_23024'
```

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source of Jerry
Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré, *"BWLer:
Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs"*
(`arXiv:2506.23024v1`), together with compiling counterexamples and repaired theorems formalized
under standard Lean axioms inside `namespace Papers.arxiv_2506_23024`.

---

### Note 1: Non-diagonality and condition number of the population value Gram matrix (Definition D.2)

- **Compiled location**: `sections/appendix/theory/interpolation.tex`, Definition D.2 (Appendix D.1,
  lines 46–70 of `arXiv:2506.23024v1`).
- **Source claim**: The population Gram matrix
  $$G_{\mathrm{pop}} = \left[\int_{-1}^1 \ell_j(x)\,\ell_k(x)\,\frac{dx}{2}\right]_{j,k=0}^N$$
  is asserted to equal $\mathrm{diag}(w_0^{\mathrm{CC}}, \dots, w_N^{\mathrm{CC}})$ with
  $w_j^{\mathrm{CC}} = \pi/(2N)$ for $j \in \{0, N\}$ and $\pi/N$ otherwise, giving
  $\kappa^2(G_{\mathrm{pop}}) = 2$.
- **Mathematical discrepancy**: Clenshaw–Curtis quadrature is exact for polynomials of degree
  $\le N$, whereas the integrand $\ell_j \ell_k$ has degree $2N$ (and the listed weights $\pi/N$
  are Chebyshev-weighted trapezoidal weights for $\int_{-1}^1 \cdot\,(1-x^2)^{-1/2}\,dx$, not
  uniform $dx/2$ weights). Consequently, $G_{\mathrm{pop}}$ is neither diagonal nor of squared
  condition number $2$.
- **Compiling counterexample**: `Papers.arxiv_2506_23024.populationGram_one_entries`,
  `populationGram_one_eigenvalues`, and `populationGram_one_not_diagonal_and_condNumSq`
  (`Papers/arxiv_2506_23024/Errata.lean`) compute at $N = 1$ that
  $$G_{\mathrm{pop}} = \begin{pmatrix} 1/3 & 1/6 \\ 1/6 & 1/3 \end{pmatrix},$$
  with off-diagonal entry $1/6 \neq 0$, diagonal entry $1/3 \neq \pi/2$, eigenvalues $1/2$ and
  $1/6$, and $\kappa^2(G_{\mathrm{pop}}) = 3 \neq 2$.
- **Repaired formalization**: `populationGram_posDef` and
  `tendsto_empiricalGram_populationGram_ae` establish positive definiteness and almost-sure
  spectral-norm convergence directly for the true continuous Gram matrix $G_{\mathrm{pop}}$, and
  all concentration and condition-number bounds carry the actual factor $\kappa^2(G_{\mathrm{pop}})$
  and $\lambda_{\min}(G_{\mathrm{pop}})^{-1}$.

---

### Note 2: Unwhitened additive spectral-norm bound does not imply multiplicative Loewner sandwich (Lemma D.3)

- **Compiled location**: `sections/appendix/theory/interpolation.tex`, Lemma D.3 and its proof
  (Appendix D.1, lines 79–129 of `arXiv:2506.23024v1`).
- **Source claim**: The proof applies matrix Bernstein to obtain
  $\|G_{\mathrm{emp}} - G_{\mathrm{pop}}\|_{\mathrm{op}} \le \varepsilon$ and deduces
  $(1 - \varepsilon) G_{\mathrm{pop}} \preceq G_{\mathrm{emp}} \preceq (1 + \varepsilon) G_{\mathrm{pop}}$
  and $\kappa^2(G_{\mathrm{emp}}) \le 2(1+\varepsilon)/(1-\varepsilon)$ for all $0 < \varepsilon < 1$.
- **Mathematical discrepancy**: An additive operator-norm bound
  $\|G_{\mathrm{emp}} - G_{\mathrm{pop}}\|_{\mathrm{op}} \le \varepsilon$ only implies the
  multiplicative Loewner sandwich when $\varepsilon$ is scaled by $\lambda_{\min}(G_{\mathrm{pop}})$
  (or equivalently, when concentration is applied to the whitened matrix
  $G_{\mathrm{pop}}^{-1/2} G_{\mathrm{emp}} G_{\mathrm{pop}}^{-1/2}$). Without whitening,
  $\|G_{\mathrm{emp}} - G_{\mathrm{pop}}\|_{\mathrm{op}} \le \varepsilon$ does not even preserve
  positive definiteness. Moreover, the condition-number factor is $\kappa^2(G_{\mathrm{pop}})$
  rather than $2$ (see Note 1).
- **Compiling counterexample**: `Papers.arxiv_2506_23024.not_loewner_sandwich_of_opNorm_sub_le`
  (`Papers/arxiv_2506_23024/Errata.lean`) exhibits $N = 1$, $M = 2$, $\tilde{x} = (0, 0) \subset [-1, 1]$,
  and $\varepsilon = 1/4 \in (0, 1/2)$, where $G_{\mathrm{emp}}$ is the rank-1 all-$1/4$ matrix
  satisfying $\|G_{\mathrm{emp}} - G_{\mathrm{pop}}\|_{\mathrm{op}} = 1/6 \le 1/4$, yet
  $G_{\mathrm{emp}}$ is singular (`¬ G.PosDef`) and fails $(1 - \varepsilon) G_{\mathrm{pop}} \preceq G_{\mathrm{emp}}$.
- **Repaired formalization**: `Papers/arxiv_2506_23024/InterpolationTheory.lean` proves both
  whitened Matrix Chernoff (`empiricalGram_uniformIcc_chernoff_sample_complexity`,
  `empiricalGram_withoutReplacement_chernoff_loewner`) and intrinsic Matrix Bernstein
  (`empiricalGram_withoutReplacement_bernstein_tail`) bounds yielding the exact Loewner sandwich
  $(1-\varepsilon) S \preceq G_{\mathrm{emp}} \preceq (1+\varepsilon) S$ and
  $\kappa^2(G_{\mathrm{emp}}) \le \frac{1+\varepsilon}{1-\varepsilon} \kappa^2(S)$ with explicit
  dependence on $\lambda_{\min}(S)^{-1} \Lambda_N^2$.

---

### Note 3: Omitted least-squares bias term and unscaled GD step size (Theorem 4.1, Theorem D.4, Corollary D.5)

- **Compiled location**: `sections/interpolation_bwler.tex`, Theorem 4.1 (Eq. (4), Section 4.2,
  lines 7–21); `sections/appendix/theory/interpolation.tex`, Theorem D.4 (Eq. ($\dagger$),
  Appendix D.1, lines 136–189) and Corollary D.5 (lines 194–216 of `arXiv:2506.23024v1`).
- **Source claim**: Running gradient descent on $\mathcal{L}(\theta) = M^{-1}\|L\theta - f_{\tilde X}\|_2^2$
  with step size $\eta = 1 / \lambda_{\max}(L^\top L)$ is asserted to satisfy
  $\|\theta^{(t)} - \theta^\star\|_2 \le e^{-t/\kappa^2(L)} \|\theta^\star\|_2$ and
  $$\|f - p_N^{(t)}\|_\infty \le \frac{2M_f}{\rho^N - 1} + \|\theta^\star\|_2 \Lambda_N e^{-t/\kappa^2(L)}$$
  for *any* training set $\tilde{X} \subset [-1, 1]$, where $\theta^\star = (f(x_0), \dots, f(x_N))^\top$.
- **Mathematical discrepancy**:
  1. **Least-squares bias**: Gradient descent minimizes $\mathcal{L}(\theta)$ toward the
     normal-equation minimizer $\hat{\theta} = (L^\top L)^{-1} L^\top f_{\tilde{X}}$, not toward
     the CGL nodal vector $\theta^\star$. When $f$ is not a polynomial of degree $\le N$ and
     $\tilde{X}$ does not coincide with the CGL grid, $\hat{\theta} \neq \theta^\star$, introducing
     an additional bias term $\Lambda_N \|\hat{\theta} - \theta^\star\|_2$ (which can be bounded by
     $\Lambda_N \cdot \frac{4M_f \rho^{-N}}{(\rho - 1)\sqrt{\lambda_{\min}(G_{\mathrm{emp}})}}$).
  2. **Unscaled step size**: Because $\nabla \mathcal{L}(\theta) = \frac{2}{M} L^\top(L\theta - f_{\tilde{X}})$,
     the Hessian is $\frac{2}{M} L^\top L$ with largest eigenvalue $\frac{2}{M} \lambda_{\max}(L^\top L)$.
     The step size $\eta = 1/\lambda_{\max}(L^\top L)$ differs from the optimal step size
     $\eta_{\mathrm{opt}} = M / (2\lambda_{\max}(L^\top L))$ by a factor of $M/2$: for $M = 1$
     the iteration oscillates without contracting, and for $M = 4$ it contracts slower than
     $e^{-t/\kappa^2(L)}$.
  3. **Bernstein-ellipse prefactor**: For the CGL interpolant (as opposed to truncated Chebyshev
     series), the standard aliasing bound carries factor $4M_f \rho^{-N} / (\rho - 1)$
     (Theorem 2.2) rather than $2M_f / (\rho^N - 1)$ (which holds for truncation
     when $\rho > 1$ up to $\rho - 1$ vs $\rho^N - 1$).
- **Compiling counterexamples**:
  - `not_bwler_interpolation_formal_unrepaired` (`Papers/arxiv_2506_23024/Errata.lean`): at
    $N = 1$, $M = 2$, $\tilde{x} = (9/10, 1)$, $f(x) = 2x^2 - 1 = T_2(x)$, $\rho = 2$, $M_f = 17/8$,
    where $L^\top L \succ 0$ and the paper's $\eta$ equals $\eta_{\mathrm{opt}}$, the residual
    $|f(-1) - p_1^{(t)}(-1)|$ strictly exceeds the two-term bound for sufficiently large $t$.
  - `not_leastSquaresGD_unscaled_eta_contraction` and
    `not_bwler_interpolation_formal_unscaled_eta_zero_bias` (`Papers/arxiv_2506_23024/Errata.lean`):
    even with zero bias ($L\theta^\star = y$), the unscaled step size $\eta = 1/\lambda_{\max}(L^\top L)$
    violates the claimed contraction at $M = 1$ and $M = 4$.
- **Repaired formalization**: `bwler_interpolation_formal_repaired`,
  `bwler_interpolation_formal_interpolatory`, `norm_normalEqMinimizer_sub_cgl_le`,
  `bwler_interpolation_informal`, and `bwler_interpolation_uniform_cor`
  (`Papers/arxiv_2506_23024/InterpolationTheory.lean`).

---

### Note 4: Missing polynomial degree factor $n^{2k}$ in derivative spectral convergence (Theorem 2.2)

- **Compiled location**: `sections/background.tex`, Theorem 2.2 (Section 2.2, lines 46–54 of
  `arXiv:2506.23024v1`).
- **Source claim**: For $f$ analytic on $E_\rho$ ($\rho > 1$) bounded by $M$, the degree-$n$
  Chebyshev interpolant $p_n$ is asserted to satisfy
  $$\|f^{(k)} - p_n^{(k)}\|_\infty \le \frac{C_k M \rho^{-n}}{(\rho - 1)^{k+1}}$$
  with $C_k$ depending only on $k$ and $\rho$ (independent of $n$).
- **Mathematical discrepancy**: On $[-1, 1]$, the Markov-type derivative growth of Chebyshev
  polynomials gives $\|T_m^{(k)}\|_\infty = T_m^{(k)}(1) = \Theta(m^{2k})$, so differentiating the
  aliasing tail $f - p_n$ introduces an unavoidable factor of $n^{2k}$ (for $k = 1$, taking
  $f = T_{n+1}$ gives $|f'(1) - p_n'(1)| = (n+1)^2 - (n-1)^2 = 4n$ while $M \rho^{-n} \approx \rho/2$
  stays bounded as $n \to \infty$). Furthermore, if $C_k$ is required to depend only on $k$
  (independent of $\rho$), the denominator requires $(\rho - 1)^{2k+1}$ rather than $(\rho - 1)^{k+1}$.
- **Compiling counterexamples**: `not_spectral_convergence_deriv_unrepaired` and
  `not_spectral_convergence_deriv_const_k_only_denom_succ`
  (`Papers/arxiv_2506_23024/SpectralConvergence.lean`).
- **Repaired formalization**: `iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le` (explicit
  $k$-only constant with $n^{2k} \rho^{2k} / (\rho - 1)^{2k+1}$) and
  `exists_iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le` (explicit $(k,\rho)$-dependent constant
  with $n^{2k} \rho^{-n} / (\rho - 1)^{k+1}$) in `Papers/arxiv_2506_23024/SpectralConvergence.lean`.

---

### Note 5: Omitted collocation-matrix inverse factor $\|\widetilde{A}^{-1}\|$ and derivative interpolation residual in PDE error decomposition (Theorem 5.1, Theorem D.8)

- **Compiled location**: `sections/baselines.tex`, Theorem 5.1 (Eq. (5), Section 5.2, lines
  83–103); `sections/appendix/theory/pde.tex`, Theorem D.8 (Eq. (9), Appendix D.2, lines 54–144 of
  `arXiv:2506.23024v1`).
- **Source claim**: For a linear differential operator $L$ and numerical surrogate $\widetilde{L}$ on
  the CGL grid, the bias term in $\|u - u_N^{(t)}\|_\infty$ is bounded by
  $M_u \Lambda_N \varepsilon_{\mathrm{op}}(N)$, via
  $\|\widetilde{u} - u^*\|_\infty \le \Lambda_N \max_i |r_i|$ where
  $r_i = (\widetilde{L} - L) u^*(x_i)$.
- **Mathematical discrepancy**:
  1. **Missing $\|\widetilde{A}^{-1}\|$**: The vector of nodal errors
     $\hat{\theta} - \theta^\star$ satisfies $\widetilde{A}(\hat{\theta} - \theta^\star) = \widetilde{b} - \widetilde{A}\theta^\star$,
     not $\hat{\theta} - \theta^\star = r$. Passing from nodal residuals to nodal solution error
     requires multiplying by $\widetilde{A}^{-1}$, contributing a factor $\|\widetilde{A}^{-1}\| \sqrt{N+1}$
     (which can be arbitrarily large even when $\kappa(\widetilde{A}) = 1$).
  2. **Omitted derivative interpolation residual**: At the CGL nodes,
     $\widetilde{b}_i = (L u)(x_i)$ while $(\widetilde{A}\theta^\star)_i = (\widetilde{L} u^*)(x_i)$,
     so the residual splits as $(\widetilde{L} - L) u^*(x_i) + L(u^* - u)(x_i)$, requiring an
     expressivity term for $L(u^* - u)$ as well as $\|u^*\|_\infty \le M_u + E_0$ (rather than
     $M_u$).
  3. **Step-size scaling**: As in Note 3, $\mathcal{L}(\theta) = \frac{1}{N+1}\|\widetilde{A}\theta - \widetilde{b}\|_2^2$
     requires $\eta = (N+1)/(2\lambda_{\max}(\widetilde{A}^\top\widetilde{A}))$.
- **Compiling counterexample**: `Papers.arxiv_2506_23024.not_bwler_pde_formal_unrepaired`
  (`Papers/arxiv_2506_23024/PDEErrata.lean`): for $N = 1$, $d = 1$,
  $L u = \frac{1}{10} u + \frac{1}{10} u'$, $\widetilde{L} u = \frac{1}{20} u + \frac{1}{10} u'$,
  $u(x) = 1$ ($\rho = 100$, $M_u = 1$), $g(x) = 1/10$, we have $\widetilde{A}^\top \widetilde{A} \succ 0$,
  $\eta = 1/\lambda_{\max}(\widetilde{A}^\top\widetilde{A}) = (N+1)/(2\lambda_{\max}(\widetilde{A}^\top\widetilde{A}))$,
  and $\varepsilon_{\mathrm{op}}(1) = 1/20$, yet $|u(1) - u_1^{(t)}(1)| \to 1$ while the paper's
  unrepaired right-hand side converges to $2/99 + 1/20 < 1/10$.
- **Repaired formalization**: `bwler_pde_formal_repaired` and `bwler_pde_formal_nodalSurrogate`
  (`Papers/arxiv_2506_23024/PDETheory.lean`).

---

### Note 6: Unboundedness of uniform polynomial operator bias $\varepsilon_{\mathrm{op}}(N)$ for finite-difference surrogates (Corollary D.9)

- **Compiled location**: `sections/appendix/theory/pde.tex`, Corollary D.9 (Appendix D.2,
  lines 171–191 of `arXiv:2506.23024v1`).
- **Source claim**: Replacing each $d$-th derivative in $L$ by a $k$-th-order finite-difference
  stencil on the CGL grid is asserted to satisfy
  $\varepsilon_{\mathrm{op}}(N) = \sup_{\deg(v) \le N,\; \|v\|_\infty \le 1} \|(L - \widetilde{L}) v\|_\infty = O(N^{-(k+1-d)})$.
- **Mathematical discrepancy**: Because $\varepsilon_{\mathrm{op}}(N)$ takes a supremum over *all*
  degree-$N$ polynomials with $\|v\|_\infty \le 1$, high-frequency polynomials such as $v = T_N$
  have derivatives growing as $T_N^{(d)}(1) = \Theta(N^{2d})$, so the worst-case operator bias
  $\varepsilon_{\mathrm{op}}(N)$ diverges as $\Omega(N^{2d})$ rather than decaying as
  $O(N^{-(k+1-d)})$. What actually decays algebraically is the *pointwise nodal truncation error*
  $|\widetilde{L} u(x_i) - L u(x_i)| = O(N^{-k})$ applied to the fixed analytic solution $u$
  (whose derivatives on $[-1, 1]$ are uniformly bounded by Cauchy's integral formula on $E_\rho$).
- **Compiling counterexample**: `opBias_cglFornberg_deriv_quadratic_lower_bound` and
  `not_opBias_cglFornberg_isBigO_inv` (`Papers/arxiv_2506_23024/PDEErrata.lean`) prove that for
  $L u = u'$ ($d = 1$) and the $k = 1$ local Fornberg CGL surrogate, testing $v = T_N$ at $x = 1$
  yields $\varepsilon_{\mathrm{op}}(N) \ge N^2 / 2$ for every $N \ge 2$, disproving
  $\varepsilon_{\mathrm{op}}(N) = O(N^{-1})$.
- **Repaired formalization**: `abs_cglFornbergSurrogate_sub_apply_le`, `cor_fd_pde_repaired`,
  `bwler_pde_informal_inhomogeneous`, and `bwler_pde_informal`
  (`Papers/arxiv_2506_23024/PDETheory.lean`) bypass the divergent supremum $\varepsilon_{\mathrm{op}}(N)$
  by proving unconditional CGL stencil mesh-ratio and Fornberg weight-sum stability bounds and
  directly bounding the nodal truncation error $|\widetilde{L} u^*(x_i) - L u(x_i)| = O(N^{-k})$.

---

### Note 7: Cotangent Fourier differentiation matrix requires even $N$ (Eq. (6), Algorithm 5)

- **Compiled location**: `sections/appendix/method.tex`, Eq. (6) and Algorithm 5 (Appendix B.1.2,
  lines 160–198 of `arXiv:2506.23024v1`).
- **Source claim**: The periodic differentiation matrix on $N$ equispaced nodes is given for general
  $N$ by $(D_N)_{ij} = \frac{(-1)^{i-j}}{2} \cot\!\bigl(\frac{\pi(i-j)}{N}\bigr)$ for $i \neq j$
  and $0$ for $i = j$.
- **Mathematical discrepancy**: The cotangent formula is exact for *even* $N$ (for odd $N$, the
  trigonometric differentiation matrix uses $\csc$ rather than $\cot$); for odd $N$, $D_N$ does not
  even annihilate constant vectors ($D_N \mathbf{1} \neq 0$).
- **Compiling counterexample**: `Papers.arxiv_2506_23024.fourierDiffMatrix_three_mulVec_const_ne_zero`
  (`Papers/arxiv_2506_23024/FourierAndDomain.lean`) proves that at $N = 3$,
  $(D_3 \mathbf{1})_0 \neq 0$.
- **Repaired formalization**: `fourierDiffMatrix_skewSymm` holds for all $N$, while
  `fourierDiffMatrix_mulVec_const` and `fourierDiffMatrix_mulVec_trigPoly`
  (`Papers/arxiv_2506_23024/FourierAndDomain.lean`) prove exactness for even $N$.
