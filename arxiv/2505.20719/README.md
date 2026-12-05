# A Nested Krylov Method Using Half-Precision Arithmetic (`arXiv:2505.20719v1`)

Lean 4 formalization of the nested Krylov linear solver **F3R**
$(F_{m_1}, F_{m_2}, F_{m_3}, R_{m_4}, M)$, its memory-access cost analysis, adaptive weight-updating
Richardson algorithm, IEEE-754 mixed-precision rounding error bounds, 27-point stencil matrix
families, and multi-level convergence guarantees.

## Source & Attribution

- **Title**: *A Nested Krylov Method Using Half-Precision Arithmetic*
- **Authors**: Kengo Suzuki and Takeshi Iwashita
- **Copyright**: Copyright © 2025 Kengo Suzuki and Takeshi Iwashita (retained under the source
  license)
- **Source**: <https://arxiv.org/abs/2505.20719> (`arXiv:2505.20719v1`, submitted 2025-05-27,
  category `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2505_20719.lean`,
  `Papers/arxiv_2505_20719/*.lean`) and its accompanying documentation (`README.md`)
  are an AI-generated adaptation translating and formalizing the mathematical definitions,
  algorithms, cost formulas, rounding bounds, and convergence arguments from the source preprint
  into Lean 4.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

- **Covered mathematics**:
  - Nested solver tuple notation $(S^{(1)}, \dots, S^{(D)}, M)$ and associativity
    $(S^{(1)}, (S^{(2)}, M)) = (S^{(1)}, S^{(2)}, M)$, plus primary preconditioner call counts
    $m_2 m_3 m_4 = 64$ per outermost step and $m_1 m_2 m_3 m_4 = 6400$ per cycle.
  - Memory-access cost model (Section 4.1, Eqs. (1)–(3)): exact comparison identities, the
    $c_A = 45, m = 64$ optimizer ($\bar{m} = 10$ over integers $[1, 64]$ and $\bar{m} = 8$ over
    divisors of $64$), small-$m$ FGMRES nesting overhead ($m \le 3$ and $m = 8, c_A = 45$), and the
    universal FGMRES–Richardson gain inequality (sharpened from $m \ge 3$ to all $m \ge 2$ with
    $0 < \bar{m} < m$, plus boundary equality at $\bar{m} = m, \dbar{m} = 1$).
  - Preconditioned Richardson iteration, error/residual propagation, Oldenburger–Householder spectral
    radius characterization $\rho(I - \omega M A) < 1$, $m_4 = 1$ reduction to $M$, locally optimal
    weight $\omega'_k = (r_{k-1}, A M r_{k-1}) / \|A M r_{k-1}\|_2^2$ and its 1-step GMRES /
    FGMRES equivalence, Algorithm 1 (`adaptiveRichardsonCall` / `adaptiveRichardsonRun`) cumulative
    average invariant, symmetric positive-definite and non-symmetric contraction stability, and
    multi-level weight separation.
  - IEEE-754 `fp64`/`fp32`/`fp16` (`p = 53, 24, 11`) constants and lossless upcasting, Table 1
    precision hierarchy, mixed-precision `fp16`-matrix × `fp32`-vector SpMV error bounds, and
    `fp16` preconditioned Richardson forward rounding error bounds.
  - Explicit Classical Gram-Schmidt flexible Arnoldi realization (`isFlexibleArnoldi_cgsFlex`),
    unconditional residual monotonicity of F3R under nonlinear adaptive weights and mixed-precision
    inner perturbations, geometric contraction across nested levels to the $10^{-8}$ relative
    residual stopping criterion and condition-number forward error bound, diagonal scaling,
    $\alpha$-shifted diagonal $\mathrm{ILU}(0)$ stabilization, and full non-degenerate
    instantiations on 3D 27-point HPCG (SPD) and HPGMP ($\beta = 1/2$, nonsymmetric) stencil
    matrices.
- **Experimental sections outside formal scope**: Wall-clock execution times, hardware speedups, and
  SuiteSparse matrix runtime measurements on CPU/GPU nodes in Sections 5–6 (`Figures 1–5`,
  `Tables 2–3`) are empirical benchmarks rather than formal theorems and are not formalized.

## Module Map

| Source section | Lean module | Key contents |
|:--- |:--- |:--- |
| Section 4.1, Section 4.2 | [`MemoryModel.lean`](Papers/arxiv_2505_20719/MemoryModel.lean) | Eqs. (1)–(3), $c_A = 45, m = 64$ optimality, small-$m$ overhead, Richardson gain, `f3rMemAccess`, `f3rInnerPrecondCalls` |
| Section 4.3 (`fxr.tex:299–316`), Section 6.1 | [`RichardsonAdaptive.lean`](Papers/arxiv_2505_20719/RichardsonAdaptive.lean) | Preconditioned Richardson iteration, spectral radius characterization, `localOptimalWeight` = GMRES(1) / FGMRES(1) |
| Section 4.3, Algorithm 1 | [`AdaptiveWeights.lean`](Papers/arxiv_2505_20719/AdaptiveWeights.lean) | `AdaptiveWeights`, Algorithm 1 cumulative average invariant, Rayleigh-quotient spectral enclosure, multi-level weight separation |
| Section 4.2 (`Table \ref{tab:precision}`) | [`MixedPrecision.lean`](Papers/arxiv_2505_20719/MixedPrecision.lean) | IEEE-754 `fp32`/`fp16` precision hierarchy, lossless upcasting, mixed-precision SpMV error bounds |
| Section 4.2 (`fxr.tex:237–240`), Section 4.3 (`fxr.tex:333`) | [`RichardsonError.lean`](Papers/arxiv_2505_20719/RichardsonError.lean) | Innermost `fp16` preconditioned Richardson forward rounding error bounds with `fp32` adaptive weights |
| Section 5 | [`StencilMatrices.lean`](Papers/arxiv_2505_20719/StencilMatrices.lean) | $10^{-8}$ relative residual stopping criterion, diagonal scaling, $\alpha$-shifted diagonal ILU, HPCG/HPGMP 27-point stencils |
| Section 3, Section 4.2 | [`FlexibleArnoldi.lean`](Papers/arxiv_2505_20719/FlexibleArnoldi.lean) | CGS flexible Arnoldi, breakdown-safe `fgmresStageOp`, recursive tuple nesting, primary preconditioner call counts |
| Section 4.2, Section 5 | [`F3RSolver.lean`](Papers/arxiv_2505_20719/F3RSolver.lean) | Four-level F3R solver, outer restarts, residual monotonicity, multi-level geometric contraction, stopping criterion |
| Section 4.2, Section 5 | [`StencilConvergence.lean`](Papers/arxiv_2505_20719/StencilConvergence.lean) | Non-symmetric adaptive stability and full `2 × 2 × 2` HPGMP ($\beta = 1/2$) / HPCG F3R convergence instantiations |
| Root umbrella | [`../arxiv-2505.20719.lean`](Papers/arxiv_2505_20719/) | Public re-export of all nine modules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_20719'
lake exe axioms --module 'Papers.arxiv_2505_20719'
```
