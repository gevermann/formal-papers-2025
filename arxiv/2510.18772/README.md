# Adaptive Hyperviscosity Stabilisation for the RBF-FD Method (`arXiv:2510.18772`)

Lean 4 formalization of the mathematical definitions, polyharmonic spline RBF-FD discretisations,
spectral stability criteria, log-scale bisection optimisation algorithm, continuous and discrete
hyperviscosity consistency and order-preservation estimates, analytical transport benchmark
solutions, and Appendix A Proposition 1 error bounds of:

> Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, Gregor Kosec,
> *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving advection-dominated transport equations*,
> `arXiv:2510.18772`, *Journal of Computational Physics* 557 (2026) 114828,
> DOI: https://doi.org/10.1016/j.jcp.2026.114828.

## Verification Scope

- **Mathematical vs. empirical scope**: All mathematical definitions, algebraic and analytical
  identities, spectral and operator-norm inequalities, Algorithm 1 (`stabilisationBisection`)
  invariants and relative-accuracy guarantees, continuous and discrete hyperviscosity consistency
  and order-preservation theorems, closed-form benchmark PDE solutions (2D periodic linear
  advection with compactly supported $C^\infty$ bump data and the 2D viscous Burgers Fletcher–Zhu
  solution), and Appendix A Proposition 1 proofs and repairs in `adaptiveHyperviscosity.tex` are
  formalized. Empirical C++ simulation plots and timing observations (`Figures 1–17` and the
  Medusa/Spectra/Eigen implementation notes) are numerical experiments rather than theorem
  statements and are outside formal proof scope.
- **Formalization notes**: Two mathematical clarifications for the local Voronoi PHS error bound
  in Subsection 3.2, Eq. (26), and Appendix A, Proposition 1 (stencil-ball neighborhood vs. single
  Voronoi cell $K_i$, and the companion $O(h)|u|_{W^{2\alpha+1,\infty}(\Omega)}$ term when
  $m < 2\alpha$ with $u$-independent constants) are documented with compiling counterexamples and
  repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Formalization (`Papers/arxiv-2510.18772/`, `namespace Papers.arxiv_2510_18772`)

- [`EvolutionSchemes.lean`](Papers/arxiv_2510_18772/EvolutionSchemes.lean) (Section 3, Subsection 3.1.1): hyperviscosity
  sign $(-1)^{\alpha+1}$ and Fourier symbol $-\gamma |\xi|^{2\alpha}$, mesh scaling
  $\gamma(c) = c h^{2\alpha}$ and Flyer–Shankar Nyquist scaling $\gamma = 2^{-2\alpha} h^{2\alpha}$,
  stabilised operator $\hat{D}_h = -D_h + (-1)^{\alpha+1} \gamma D_h^{\mathrm{hip}}$, discrete
  $L^2_h$ norm and induced operator norm identity $\|A\|_h = \|A\|_2$, implicit Euler evolution
  matrix $(I - \Delta t \hat{D}_h)^{-1}$ and stability region $\{z \in \mathbb{C} : 1 \le |1 - \Delta t z|\}$,
  polynomial one-step / explicit Runge–Kutta evolution matrices, and lifted companion matrices for
  $k$-step linear multistep schemes.
- [`SpectralStability.lean`](Papers/arxiv_2510_18772/SpectralStability.lean) (Subsections 3.1.1–3.1.2): spectral radius
  $\rho(G)$ on real matrices and its continuity, spurious eigenvalue count, power boundedness and
  Lax stability, diagonalizable stability bound $\|G^n u_0\|_h \le \kappa_2(U) \rho(G)^n \|u_0\|_h$,
  Jordan/similarity Frobenius bound, Gelfand power decay and power boundedness when $\rho(G) < 1$,
  and $2 \times 2$ unit Jordan block and non-normal transient-growth sharpness examples.
- [`SpatialDiscretization.lean`](Papers/arxiv_2510_18772/SpatialDiscretization.lean) (Section 2, Subsection 3.3):
  first-neighbor spacing $h = \max_i \min_{j \ne i} \|X_i - X_j\|$, polynomial basis dimension
  $q = \binom{m+d}{m}$ and 2D recommended stencil size $n = 2q$, odd-PHS unisolvency threshold
  $m \ge \lceil k / 2 \rceil - 1$, mass-matrix-free semidiscrete and implicit Euler RBF-FD systems,
  symmetric Dirichlet row/column identity replacement and Schur determinant formula, sharp odd-PHS
  $C^{2\alpha}$ regularity threshold $k = 2\alpha + 1$, and hybrid advection/hyperviscosity RBF-FD
  discretisation ($k_{\mathrm{adv}} = 3$, $k_{\mathrm{hip}} = 2\alpha + 1$).
- [`BisectionOptimization.lean`](Papers/arxiv_2510_18772/BisectionOptimization.lean) (Subsection 3.1.3, Algorithm 1):
  closedness of $\{c \ge 0 : \rho(G(c)) \le 1\}$, existence and boundary characterization
  $\rho(G(c_{\mathrm{opt}})) = 1$ of $c_{\mathrm{opt}}$, affine decomposition $S + \gamma(c) H$,
  and termination, bracket invariant preservation, stability $\rho(G(c_{\mathrm{out}})) \le 1$, and
  relative-accuracy guarantee $c_{\mathrm{out}} / c_* \le e^\Delta$ (with $e^{10^{-2}} - 1 < 0.0101$)
  for log-scale `stabilisationBisection`.
- [`VoronoiErrorEstimates.lean`](Papers/arxiv_2510_18772/VoronoiErrorEstimates.lean) (Section 2.1, Subsection 3.2,
  Appendix A Proposition 1): global Voronoi-blended RBF-FD trial space $V_h$ and interpolation
  operator $I_h$, projector idempotence on $V_h$, open-Voronoi $C^{k-1}$ smoothness and local PHS
  agreement, nodal $\Delta^\alpha$ matrix-vector identities, canonical higher-augmentation
  splitting, and full- and reduced-augmentation local Voronoi $\Delta^\alpha(I_h u - u)$ bounds.
- [`PropositionOneCounterexamples.lean`](Papers/arxiv_2510_18772/PropositionOneCounterexamples.lean) (Appendix A
  Proposition 1): compiling counterexamples `prop1_voronoiCell_locality_counterexample` and
  `prop1_uniform_single_seminorm_counterexample` on canonical PHS and Sobolev carriers.
- [`HyperviscosityConsistency.lean`](Papers/arxiv_2510_18772/HyperviscosityConsistency.lean) (Section 3, Subsection 3.2):
  continuous hyperviscosity operator and $O(h^{2\alpha})$ PDE defect, exact damped Fourier advection
  modes and $O(h^{2\alpha})$ convergence as $h \to 0$, discrete $L^2_h$-to-$L^\infty(\Omega)$ norm
  conversion, Lebesgue nullity of bisector hyperplanes and Voronoi cell boundaries, and closed/open
  Voronoi $L^\infty$ decompositions.
- [`DiscreteInverseScaling.lean`](Papers/arxiv_2510_18772/DiscreteInverseScaling.lean) (Subsection 3.2): local and global
  $h^{-2\alpha}$ homothetic scaling of $D_h^{\mathrm{hip}}$, scattered-stencil Schur operator-norm
  and discrete inverse bounds, and $O(h^{-2\alpha})$ / $\Omega(h^{-2\alpha})$ condition-number
  bounds on fixed domains.
- [`StabilisationConsistency.lean`](Papers/arxiv_2510_18772/StabilisationConsistency.lean) (Subsection 3.2): pointwise
  $W^{2\alpha,\infty}(\Omega)$ control of $\Delta^\alpha f$, three-way triangle splitting, wired
  end-to-end discrete RBF-FD hyperviscosity $O(h^p + h^{m+1} + h^{2\alpha})$ bounds under reduced
  and full augmentation, order-preservation conditions $\alpha \ge p / 2$ and $m \ge p - 1$,
  sharpness of the $2\alpha$ accuracy ceiling, and reduced-augmentation non-vacuity witness.
- [`TransportBenchmarks.lean`](Papers/arxiv_2510_18772/TransportBenchmarks.lean) (Section 4, Subsections 4.1–4.2): relative
  $L^2$ error and discrete energy metrics, 2D linear advection exact profile, integer-time periodic
  return on $\mathbb{T}^2$, $L^2([0, 1]^2)$ energy conservation, compactly supported $C^\infty$
  bump initial condition, 2D viscous Burgers equation, exact verification and $\propto \mathrm{Re}$
  shock-gradient scaling of the Fletcher–Zhu solution, and lagged linearised implicit Euler
  timestepping with periodic $\chi$-step parameter recomputation.

### Reusable Polyharmonic Spline Foundations (`PaperLib/NumericalAnalysis/Approximation/PolyharmonicSpline/`)

- `OddRegularity.lean`: global $C^{k-1}$ regularity and $C^k$ non-smoothness of odd-order
  polyharmonic kernels $\|x - y\|^k$ on $\mathbb{R}^d$, nodal PHS interpolants, and homothetic
  translation/scaling invariance of PHS saddle systems.
- `VoronoiCardinal.lean`: nodal bridges, global $C^{k-1}$ regularity, and homothetic scale
  invariance for `RadialBasis.phsCardinalBasis`, nearest-node Voronoi selector $\sigma$, global
  Voronoi-blended cardinal functions $\Psi_i$, and RBF-FD differentiation matrices.
- `ErrorBounds.lean`: $\Delta^\alpha$ annihilation of polynomials of degree $< 2\alpha$, homothetic
  finite-dimensional $C^{2\alpha}$ inverse inequalities, Sobolev–Taylor remainder bounds in
  $W^{r+1,\infty}(\Omega) \cap C^r(\Omega)$, and scale-invariant local PHS $\Delta^\alpha$ bounds
  for both $2\alpha \le m$ and $m < 2\alpha$.

## Source & Attribution

- **Title**: *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving advection-dominated transport equations*
- **Author(s)**: Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, Gregor Kosec
- **Copyright**: Copyright © 2026 Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, Gregor Kosec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18772 (`arXiv:2510.18772`); DOI: https://doi.org/10.1016/j.jcp.2026.114828; J. Comput. Phys. 557 (2026) 114828
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Notes on mathematical statements in Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and Gregor Kosec,
*Adaptive hyperviscosity stabilisation for the RBF-FD method in solving advection-dominated
transport equations*, `arXiv:2510.18772` (*Journal of Computational Physics* 557 (2026) 114828,
DOI: `10.1016/j.jcp.2026.114828`; compiled TeX source
`adaptiveHyperviscosity.tex`).

### 1. Stencil-ball Sobolev neighborhood vs. single Voronoi cell $K_i$ in Eq. (26) and Proposition 1

- **Location**: Subsection 3.2, Eq. (26) (`adaptiveHyperviscosity.tex`, lines 399–406) and
  Appendix A, Proposition 1 (`adaptiveHyperviscosity.tex`, lines 682–688 and 701–718).
- **Statement in source**: On each Voronoi cell $K_i$ around node $\boldsymbol{x}_i \in X$, the
  local polyharmonic spline interpolation error is written solely in terms of the single-cell
  Sobolev seminorm $|u|_{W^{m+1}_\infty(K_i)}$:
  $$
  \|\Delta^\alpha(I_h u - u)\|_{L^\infty(K_i)} \le C_i h^{m + 1 - 2\alpha} |u|_{W^{m+1}_\infty(K_i)}.
  $$
- **Mathematical clarification**: On the interior of $K_i$, $I_h u$ equals the local polyharmonic
  spline interpolant constructed from nodal values on the stencil $X^{(i)}$ around
  $\boldsymbol{x}_i$, whose support nodes lie outside $K_i$. A smooth function $u$ can vanish
  identically (together with all derivatives) on the closed Voronoi cell $K_i$ while taking a
  nonzero value at an adjacent stencil node $\boldsymbol{x}_j \in X^{(i)} \setminus K_i$, yielding
  $|u|_{W^{m+1}_\infty(K_i)} = 0$ while $\|\Delta^\alpha(I_h u - u)\|_{L^\infty(K_i)} > 0$.
  Control of the Taylor remainder across all stencil evaluations therefore requires the Sobolev
  seminorm on a convex neighborhood enclosing both $K_i$ and the stencil $X^{(i)}$, such as an
  enclosing ball $B(\boldsymbol{x}_i, h R) \subseteq \Omega$ (bounded above by the global domain
  seminorm $|u|_{W^{m+1}_\infty(\Omega)}$).
- **Counterexample and formal repair**:
  - Counterexample: `Papers.arxiv_2510_18772.prop1_voronoiCell_locality_counterexample`
    (`Papers/arxiv-2510.18772/PropositionOneCounterexamples.lean`) constructs, for $d = 1$,
    $\alpha = 1$, $k = 3$, $m = 1$ on $\Omega = B(0, 2)$ and every $0 < h < 1 / 2$ with spacing-$h$
    nodes $X_h = \{-3h/2, -h/2, h/2\}$, a $C^\infty$ function $f$ representing
    $u \in W^{3,\infty}(\Omega)$ that vanishes with all derivatives on
    $K_1 = \mathrm{Vor}(X_h, X_{h,1}) \subseteq (-\infty, 0]$ while
    $|\Delta^1(I_h f - f)(X_{h,1})| > 0$.
  - Formalized repairs: `Papers.arxiv_2510_18772.abs_iteratedLaplacian_globalPhsInterp_sub_le_of_le`
    and `Papers.arxiv_2510_18772.abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt`
    (`Papers/arxiv-2510.18772/VoronoiErrorEstimates.lean`) establish the local Voronoi bounds under
    $B(X_{h,i}, h R) \subseteq \Omega$ in terms of the domain Sobolev seminorms on $\Omega$.

### 2. Companion $O(h)|u|_{W^{2\alpha+1}_\infty}$ term vs. $u$-dependent constant when $m < 2\alpha$

- **Location**: Appendix A, Proposition 1 and proof (`adaptiveHyperviscosity.tex`, lines 682–719,
  specifically lines 702–717).
- **Statement in source**: For reduced polynomial augmentation $m < 2\alpha < k$ and
  $u \in W^{2\alpha+1}_\infty(\Omega) \cap C^{2\alpha}(\Omega)$, using auxiliary augmentation
  $m' = 2\alpha$, the proof bounds
  $\|I_h u - I_h' u\|_{L^\infty(K_i)} \le C_2 h^{m+1}|u|_{W^{m+1}_\infty} + C_3 h^{2\alpha+1}|u|_{W^{2\alpha+1}_\infty}$
  and $\|\Delta^\alpha I_h' u - \Delta^\alpha u\|_{L^\infty(K_i)} \le C_5 h |u|_{W^{2\alpha+1}_\infty}$,
  notes that $h^{m+1 - 2\alpha}$ dominates $h$ as $h \to 0$, and writes the combined inequality as
  $\|\Delta^\alpha(I_h u - u)\|_{L^\infty(K_i)} \le C_6 h^{m+1-2\alpha}|u|_{W^{m+1}_\infty}$.
- **Mathematical clarification**: Because $|u|_{W^{2\alpha+1}_\infty}$ and $|u|_{W^{m+1}_\infty}$
  are independent seminorms as $u$ varies (for instance, a high-wavenumber mode oscillating at
  period $h / \ell$ can satisfy $|u|_{W^{m+1}_\infty(\Omega)} \le 1$ while having arbitrarily large
  $|u|_{W^{2\alpha+1}_\infty(\Omega)}$), absorbing the $O(h)|u|_{W^{2\alpha+1}_\infty(\Omega)}$
  term into $h^{m+1-2\alpha}|u|_{W^{m+1}_\infty(\Omega)}$ holds in two distinct senses:
  1. **With a $u$-independent constant**: both seminorm terms are retained explicitly,
     $$
     |\Delta^\alpha(I_h u - u)(x)| \le C_1 h^{m+1-2\alpha}|u|_{W^{m+1}_\infty(\Omega)}
       + C_2 h |u|_{W^{2\alpha+1}_\infty(\Omega)}.
     $$
  2. **For a fixed function $u$ with $|u|_{W^{m+1}_\infty(\Omega)} > 0$ and $0 < h \le 1$**: using
     $h \le h^{m+1-2\alpha}$ yields the single-seminorm form with a $u$-dependent constant
     $C_u = C_1 + C_2 |u|_{W^{2\alpha+1}_\infty(\Omega)} / |u|_{W^{m+1}_\infty(\Omega)}$.

  Crucially, in the paper's discrete hyperviscosity consistency estimate, Eq. (30)
  (`adaptiveHyperviscosity.tex`, lines 427–436), multiplying the
  two-seminorm bound by $\gamma(c) = c h^{2\alpha}$ scales $C_2 h |u|_{W^{2\alpha+1}_\infty(\Omega)}$
  to $C_2 |c| h^{2\alpha+1}|u|_{W^{2\alpha+1}_\infty(\Omega)} \le C_2 |c| h^{2\alpha}|u|_{W^{2\alpha+1}_\infty(\Omega)}$
  for $0 < h \le 1$, so it merges directly into the $O(h^{2\alpha})$ term without altering the
  paper's $O(h^p + h^{m+1} + h^{2\alpha})$ scaling law or the order-preservation conditions
  $\alpha \ge p / 2$ and $m \ge p - 1$.
- **Counterexample and formal repairs**:
  - Counterexample to a $u$-independent single-seminorm bound:
    `Papers.arxiv_2510_18772.prop1_uniform_single_seminorm_counterexample`
    (`Papers/arxiv-2510.18772/PropositionOneCounterexamples.lean`) shows for $d = 1$, $\alpha = 2$,
    $k = 5$, $m = 2$ on $\Omega = B(0, 4)$ and every $0 < h \le 1$ that no $u$-independent constant
    $C$ can bound $|\Delta^2(I_h f - f)(X_{h,1})|$ by $C h^{-1} |u|_{W^{3,\infty}(\Omega)}$ across
    all $u \in W^{5,\infty}(\Omega) \cap C^\infty(\overline{\Omega})$.
  - Formalized $u$-independent two-seminorm repair:
    `Papers.arxiv_2510_18772.abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt`
    (`Papers/arxiv-2510.18772/VoronoiErrorEstimates.lean`, built on
    `RadialBasis.abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_lt`).
  - Formalized fixed-$u$ asymptotic single-seminorm repair:
    `Papers.arxiv_2510_18772.exists_const_iteratedLaplacian_globalPhsInterp_sub_le_of_ne_zero`
    (`Papers/arxiv-2510.18772/VoronoiErrorEstimates.lean`).
  - Downstream consistency and order-preservation verification:
    `Papers.arxiv_2510_18772.rbffd_hyperviscosity_stabilisation_le_of_lt` and
    `Papers.arxiv_2510_18772.rbffd_hyperviscosity_order_preservation_of_lt`
    (`Papers/arxiv-2510.18772/StabilisationConsistency.lean`).
