# Physics-Informed Low-Rank Neural Operators with Application to Parametric Elliptic PDEs (`arXiv:2509.07687v1`)

Lean 4 formalization of the mathematical framework, operator factorizations, B-spline sampling
bounds, single-pass variance recurrences, physics-informed penalty losses, and parametric elliptic
PDE formulations in Sebastian Schaffer and Lukas Exl, *Physics-informed low-rank neural operators
with application to parametric elliptic PDEs* (`arXiv:2509.07687v1`).

## Source & Attribution

- **Title**: *Physics-informed low-rank neural operators with application to parametric elliptic
  PDEs*
- **Authors**: Sebastian Schaffer and Lukas Exl
- **Source**: https://arxiv.org/abs/2509.07687 (`arXiv:2509.07687v1`, submitted September 9, 2025,
  `math.NA`)
- **Copyright**: Copyright © 2025 Sebastian Schaffer and Lukas Exl. Retained open-access statement
  from the source preprint (`main_arxiv.tex`, Acknowledgements): *"For the purpose of Open Access,
  the authors have applied a CC BY public copyright license to any Author Accepted Manuscript
  (AAM) version arising from this submission."*
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Consistent with Section 5 of `CC BY 4.0`, the original work is
  licensed "as-is" and without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: `Papers/arxiv_2509_07687.lean`, the Lean 4 modules under
  `Papers/arxiv_2509_07687/`, `Papers/arxiv_2509_07687/README.md`, and
  `Papers/arxiv_2509_07687/formalization.yaml` (together with the reusable Welford variance
  module `PaperLib/Probability/Distributions/WelfordVariance.lean`) constitute an
  AI-generated formal adaptation of the mathematical definitions and statements of
  `arXiv:2509.07687v1` in Lean 4.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission, assertion,
  or endorsement by the original authors or licensors.

## Mathematical Scope

All formalized definitions and theorems are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external-pillar axioms:

- **Formalized mathematical content (Sections 1–4)**:
  - Continuous kernel integral operators, iterative neural operator updates, rank-$R$ kernel
    factorizations $k_t(x, y) = \psi_t(x)^\top \phi_t(y)$, symmetry and positive semidefiniteness
    of shared-factor Gram matrices ($\psi_t = \phi_t$) versus strict expressivity of asymmetric
    factors ($\psi_t \neq \phi_t$), affine layer normalization (`LayerNormAffine`), Monte Carlo
    low-rank matrix factorization and uniform-measure unbiasedness, the full PILNO encoder–decoder
    architecture with pointwise-to-matrix kernel equivalence, $C^\infty$ target-point smoothness
    (`Real.tanh` hidden activations with linear output layers), target-point derivative decoupling
    through the decoder alone, linear $\mathcal{O}(NRST)$ / $\mathcal{O}(MRS)$ kernel
    multiplication counts, and exact trainable parameter counts.
  - Univariate and $d$-dimensional clamped uniform Cox–de Boor tensor-product B-spline bases,
    active-support sparsity ($\le K$ and $\le K^d$), convex-hull $L^\infty(\Omega) \le
    \max(|a|, |b|)$ bounds, strict positivity and $(0.2, 1)$ coefficient bounds, sensor
    standardization via canonical coordinate mean/variance, Welford's (1962) single-pass and
    Chan–Golub–LeVeque batch-incremental variance recurrences, physics-informed Dirichlet penalty
    losses $J_{\mathrm{PI}} = J_{\mathrm{PDE}} + \lambda J_{\mathrm{B}}$ with penalty-doubling
    schedules, supervised MSE/RMSE, and empirical $L^2(\mathcal{F}, \Omega; p)$ operator errors.
  - Classical and Lax–Milgram Sobolev $H^1_0((-0.5, 0.5)^2)$ formulations of the 2D Poisson
    equation ($-\Delta u = f$), parametric screened Poisson equation ($-\Delta u + s u = f$,
    $s \ge 0$, including $(1 / s^2)$ $L^2$-damping for $s > 0$), and parametric divergence-form
    Darcy flow ($-\nabla \cdot (c \nabla u) = f$, both for 64-mode B-spline conductivities with
    $\beta_i \in (0.2, 1)$ and for the structured Gaussian/affine benchmark), together with the
    exact analytical eigenfunction solutions $u_k(x_1, x_2) = \frac{1}{2 k^2 \pi^2}\sin(k\pi x_1)
    \sin(k\pi x_2)$ and $u_{k,s}(x_1, x_2) = \frac{1}{2 k^2 \pi^2 + s}\sin(k\pi x_1)\sin(k\pi x_2)$
    for even $k \neq 0$ ($k \in \{2, 4, 6\}$) and classical–weak identification.
- **Out-of-scope empirical computations (Section 4)**:
  - Numerical stochastic-gradient and Muon optimization runs ($10^6$–$2 \times 10^6$ training
    steps), finite-difference $250 \times 250$ grid error curves, Sobol point-set sampling
    experiments, and GPU/CPU prediction wall-clock timings (Table 1 and Figures 2–8) are
    numerical experiments and are not modeled as formal theorems.

## Section-to-Module Mapping

| Paper Section (`main_arxiv.tex`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 1 (`\eqref{eq:conv}`–`\eqref{eq:encdec}`, lines 119–153) | `Papers/arxiv_2509_07687/Architecture.lean` | `scalarKernelOp`, `featureKernelOp`, `neuralOpStep`, `neuralOpIter`, `lowRankKernel`, `featureKernelOp_lowRankKernel` |
| Section 2 (`\eqref{eq:iter-scheme2}`–`\eqref{eq:decoder}`, lines 195–236) | `Papers/arxiv_2509_07687/Architecture.lean` | `symmLowRankKernel`, `posSemidef_symmLowRankKernel_matrix`, `unitLayerNorm`, `layerNormAffine_add_const`, `mcLowRank_sum_eq_mulVec`, `mcLatentUpdateMatrix_evalCloud_apply`, `integral_mcLowRankSample`, `PILNOArch`, `encodePILNO`, `decodePointPILNO`, `evalPILNO`, `evalPILNO_eq_decoder_kernel_sum`, `contDiff_evalPILNOScalar_tanh`, `fderiv_evalPILNO_eq_fderiv_decodePoint`, `lowRankConvMulCount_lt_denseConvMulCount_iff` |
| Section 3.1 (`\label{fig:B-spline}`, lines 242–258) | `Papers/arxiv_2509_07687/Training.lean` | `univariateBSpline`, `card_support_univariateBSpline_le`, `tensorBSplineBasis`, `evalBSplineAnsatz`, `card_tensorBSpline_index`, `card_support_tensorBSplineBasis_le`, `eLpNorm_top_evalBSplineAnsatz_le`, `evalBSplineAnsatz_mem_Ioo_darcy` |
| Section 3.2 (lines 259–261) | `Papers/arxiv_2509_07687/Training.lean`, `PaperLib/Probability/Distributions/WelfordVariance.lean` | `sensorMean`, `sensorVar`, `standardizeSensor`, `WelfordState`, `welfordList_m2`, `welfordFin_m2_div`, `welfordList_append_eq_merge` |
| Section 3.3 & Section 4.1 (`\eqref{eq:loss-fn-fitting}`, lines 262–331) | `Papers/arxiv_2509_07687/{Training,Architecture}.lean` | `batchPDELoss`, `batchBoundaryLoss`, `batchPILoss`, `batchPILoss_eq_zero_iff`, `penaltySchedule`, `batchFittingMSE`, `batchFittingRMSE`, `funcFittingPILNOArch`, `funcFittingPILNO_symmParamCount_eq` |
| Section 4.2 (`\eqref{eq:sin-source}`, lines 332–391) | `Papers/arxiv_2509_07687/{EllipticPDE,Architecture,Training}.lean` | `openUnitBox2D`, `poissonOp`, `poissonSolutionOp`, `existsUnique_weakPoisson_openUnitBox2D`, `sinModalSource`, `sinPoissonSol`, `forall_mem_boundaryUnitBox2D_sinPoissonSol_eq_zero_iff`, `eqOn_closedUnitBox2D_of_isClassicalPoissonDirichlet`, `poissonSolutionOp_sinModalSource_ae_eq`, `empiricalOperatorL2Error`, `poissonPILNO_symmParamCount_eq`, `poissonPILNO_symmParamCount_ne_printed` |
| Section 4.3 (lines 393–414) | `Papers/arxiv_2509_07687/{EllipticPDE,ConditionalOperators}.lean` | `screenedPoissonOp`, `screenedPoissonSolutionOp`, `setIntegral_screenedPoissonSolutionOp_sq_le`, `sinScreenedPoissonSol`, `screenedPoissonSolutionOp_sinModalSource_ae_eq`, `scaleScreening`, `screenedCondKernel`, `evalScreenedPILNOScalar`, `screenedPoissonPILNOArch`, `screenedPoissonTestBatch_zero_loss` |
| Section 4.4 (lines 416–455) | `Papers/arxiv_2509_07687/{EllipticPDE,ConditionalOperators}.lean` | `darcyOp`, `darcySolutionOp`, `darcyStructuredSource`, `darcyAffineConductivity`, `existsUnique_weakDarcy_structuredBenchmark`, `darcyCondKernel`, `exists_darcyCondKernel_ne_symm`, `evalDarcyPILNOScalar`, `darcyPILNOArch`, `DarcyBSplineIdx`, `darcyBSplineConductivity`, `existsUnique_weakDarcy_bspline`, `pilno_paper_joint_nonvacuity` |

## Formalization Notes

1. **Section 4.2 trainable parameter count (`main_arxiv.tex`, line 342, `arXiv:2509.07687v1`)**:
   - **Statement in `arXiv:2509.07687v1`**: For spatial dimension $d = 2$ ($\Omega = [-0.5, 0.5]^2$),
     scalar source input $f(x_i) \in \mathbb{R}$, embedding dimension $S = 50$, low-rank dimension
     $R = 200$, depth $T = 7$, symmetric kernel ($\psi_t = \phi_t$), kernel factor subnetworks
     $\phi_t$ ($t = 1, \dots, 7$) with layer widths $[50, 50, 50, 200]$, embedding network
     $\mathcal{N}_0$ with layer widths $[50, 50, 50]$, latent update networks $\mathcal{N}_t$
     ($t = 1, \dots, 6$) with layer widths $[50, 50]$ preceded by affine layer normalization
     $\mathrm{LN}_t$ on $\mathbb{R}^{50}$, and decoder $\mathcal{N}_7$ with layer widths
     $[50, 10, 1]$ (with biases in every linear layer per line 288), line 342 reports
     `"resulting in 147623 trainable parameters"`.
   - **Exact parameter count and reconciliation**: Summing weights and biases across every
     explicitly listed subnetwork gives:
     - $\mathcal{N}_0$ (`[1, 50, 50, 50]`): $50 \times 2 + 50 \times 51 + 50 \times 51 = 5200$,
     - $\mathrm{LN}_t$ and $\mathcal{N}_t$ for $t = 1, \dots, 6$ ($2 \times 50$ affine layer-norm
       parameters plus `[50, 50, 50]` MLP): $6 \times (100 + 2550 + 2550) = 31200$ (or $6 \times
       5100 = 30600$ if affine layer-normalization parameters are omitted),
     - shared symmetric kernel networks $\phi_t$ for $t = 1, \dots, 7$ (`[2, 50, 50, 50, 200]`):
       $7 \times (50 \times 3 + 50 \times 51 + 50 \times 51 + 200 \times 51) = 7 \times 15450 =
       108150$,
     - decoder $\mathcal{N}_7$ (`[50, 50, 10, 1]`): $50 \times 51 + 10 \times 51 + 1 \times 11 =
       3071$,
     whose exact sum is $147621$ ($147021$ without affine layer-normalization parameters), congruent
     to $1 \pmod{10}$ and differing by $2$ from $147623$. Including one scalar affine input or
     output normalization layer ($w \cdot z + b$ on $\mathbb{R}^1$, `AffineLayer 1 1`, $2$
     parameters) reconciles the total to $147621 + 2 = 147623$.
   - **Lean verification** (`Papers/arxiv_2509_07687/Architecture.lean`):
     - Counterexample / inequality proofs on `PILNOArch 2 1 1 50 200 7`:
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_ne_printed`,
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_withoutLN_ne_printed`,
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_mod_ten`, and
       `Papers.arxiv_2509_07687.poissonPILNOArch_spec`.
     - Exact counts and `2`-parameter scalar-affine reconciliation:
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_eq` (`= 147621`),
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_withoutLN_eq` (`= 147021`), and
       `Papers.arxiv_2509_07687.poissonPILNO_symmParamCount_add_scalarAffine`
       (`arch.symmParamCount + L_scale.paramCount = 147623`).
2. **Routine notational clarifications in `arXiv:2509.07687v1`**:
   - **Collocation variable in $J_{\mathrm{PDE}}$ (`main_arxiv.tex`, Section 3.3, line 274)**: The
     displayed PDE residual loss sums over $y \in \vec{Y}_i$ while printing $f_i(\vec{x})$ with an
     unbound variable $\vec{x}$; matching $\mathcal{L}(u) = f$ on $\Omega$ (line 266) and
     Equation `\eqref{eq:loss-fn-fitting}` (line 297), `batchPDELoss` evaluates $f_i$ at $y$.
   - **Anisotropic vs. isotropic B-spline basis counts (`main_arxiv.tex`, Section 3.1, lines
     251–254)**: Line 251 writes $(r_i + K)^d$ as shorthand for equal per-axis knot counts while
     line 253 sums over $(r_1 + K) \times \cdots \times (r_d + K)$; `Training.lean` formalizes
     both $\prod_{j=1}^d (r_j + K)$ (`card_tensorBSpline_index`) and $(r_0 + K)^d$
     (`card_tensorBSpline_index_isotropic`).
   - **Open interior vs. closed box $\Omega = [-0.5, 0.5]^2$ (`main_arxiv.tex`, Section 4,
     line 286)**: Interior PDE equations and Sobolev spaces $H^1_0(\Omega)$ are posed on the open
     square `openUnitBox2D` $= (-1/2, 1/2)^2$, with closure `closedUnitBox2D` $= [-1/2, 1/2]^2$
     and boundary `boundaryUnitBox2D` $= \partial(-1/2, 1/2)^2$.
