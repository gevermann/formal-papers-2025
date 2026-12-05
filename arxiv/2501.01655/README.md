# Krylov Iterative Methods for Linear Least Squares Problems with Linear Equality Constraints

Lean 4 formalization of **Haibo Li**, *"Krylov iterative methods for linear least squares problems with linear equality constraints"*, `arXiv:2501.01655v1` (2025-01-03).

## Source & Attribution

- **Title**: *Krylov iterative methods for linear least squares problems with linear equality constraints*
- **Author(s)**: Haibo Li (School of Mathematics and Statistics, The University of Melbourne)
- **Copyright**: Copyright © 2025 Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01655 (`arXiv:2501.01655v1`, submitted 2025-01-03); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2501.01655.lean` and `Papers/arxiv-2501.01655/*.lean`) and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the `arXiv:2501.01655v1` preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, classical reductions, Krylov subspace iterative methods (`gLSQR`, `NSR-GKB`, `NSR-LSQR`, `KIDS-I`, `KIDS-II`), and the seven-step synthetic test-problem generation procedure across Sections 1–5 of `arXiv:2501.01655v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture or conditional hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2501_01655`.

In Section 5, the theoretical seven-step test-problem synthesis (Eq. (5.1)) and the discrete first- and second-order differential benchmark matrices $D_1$ and $D_2$ are formalized and proved exact, whereas the double-precision MATLAB convergence plots on external SuiteSparse matrices (`lp_bnl2`, `r05`, `cage9`, `pf2177`) in Figures 5.1–5.4 are empirical numerical experiments outside mathematical theorem scope. One typographical slip in the second displayed identity of Proposition 3.1 (`\mathcal{P}_{\mathcal{R}(C)}` printed in place of `\mathcal{P}_{\mathcal{R}(G)}`) is documented with a counterexample and repaired proof in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.01655v1`) | Lean Module | Mathematical Highlights |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv-2501.01655.lean` | Public re-export of all paper modules |
| Sections 1 & 2.1–2.2: Strict LSE & elimination | `Papers/arxiv-2501.01655/ClassicalElimination.lean` | Strict equality-constrained least squares (`IsStrictLSESol`), consistency existence (`exists_isStrictLSESol_iff`), full-column-rank uniqueness (`existsUnique_isStrictLSESol_iff`), null-space substitution & pivoted QR particular solution (`isStrictLSESol_add_iff_isLeastSquaresSol`, `pivotedQRParticularSol`), and direct block elimination (`directElimMatrix`, `isStrictLSESol_directElimVec_iff_isLeastSquaresSol`) |
| Section 2.3: Augmented KKT system | `Papers/arxiv-2501.01655/AugmentedSystem.lean` | Quadratic Lagrangian & Fréchet gradient (`lseLagrangian`, `hasGradientAt_lseLagrangian`), symmetric indefinite $3 \times 3$ block KKT matrix (`lseAugmentedMatrix`, `isStrictLSESol_iff_kkt`), nonsingularity characterization (`isUnit_lseAugmentedMatrix_iff`), and `Fin 3` witnesses |
| Section 3 (Part 1): Generalized LSE & first decomposition | `Papers/arxiv-2501.01655/GeneralizedLSE.lean` | Generalized LSE problem (`IsLSESol`), GLS solvability & Eldén's weighted pseudoinverse $K_L^\dagger$ on `Matrix.GramRangeSpace` (`gls_solv_properties`), and first decomposed-form minimum 2-norm solution $x^\dagger = C_A^\dagger d + (\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger b$ with coset $x^\dagger + \mathcal{N}(G)$ (`lseMinNormSol`, `setOf_isLSESol_eq`, `eq_lseMinNormSol_iff_isLSESol_and_forall_norm_le`) |
| Section 3 (Part 2): Null-space LS & second decomposition | `Papers/arxiv-2501.01655/NullSpaceDecomposed.lean` | Null-space restricted LS optimality and $A_{\mathcal{N}(C)}^\dagger$ (`IsNullSpaceLSSol`, `nullSpaceOp`, `isNullSpaceLSSol_and_forall_norm_le_iff_starProjection`, `eq_lseSecondComp_iff_isNullSpaceLSSol_and_forall_norm_le`, `nullSpaceRestrictedPinv`), dual pseudoinverse identities (`prop_two_pseudoinverse_identities`, `exists_prop_2pi_printed_rangeProj_counterexample`), and second decomposed-form solution $x^\dagger = C^\dagger d + A_{\mathcal{N}(C)}^\dagger (b - A C^\dagger d)$ (`lseMinNormSol_eq_pinv_add_nullSpaceRestrictedPinv`) |
| Section 4 (Part 1): `gLSQR` & `NSR-GKB` | `Papers/arxiv-2501.01655/NullSpaceGKB.lean` | Operator GKB & `gLSQR` for $C_A^\dagger d$ (`glsqrIterate_glsqrTerminateStep`) with stacked inner LS solve (`pinv_fromRows_inl_eq_pinv_add_mul_transpose`), 2-orthonormal null-space basis invariance (`IsOrthonormalNullBasis`), `NSR-GKB` operator equivalence (`nsrGkbQ_eq_coe_gkbV`), and Krylov subspace 2-orthonormal basis generation (`span_nsrGkbQ_eq_krylovSubspace`, `span_nsrGkbP_eq_krylovSubspace`) |
| Section 4 (Part 2): `NSR-LSQR`, `KIDS-I`, `KIDS-II` | `Papers/arxiv-2501.01655/KrylovSolvers.lean` | Bidiagonal subproblem & stopping residual identity (`norm_nullSpaceProj_transpose_residual_nsrGkbApprox`), exactness at termination (`nsrGkbApprox_nsrGkbTerminateStep`), `NSR-LSQR` Givens QR update (`nsrLsqrIterate_nsrGkbTerminateStep`), singular-value operator norm formula $\|\mathcal{A}\| = \sigma_{\max}(A W_t)$ (`IsOrthonormalNullBasis.norm_nullSpaceCLM_eq_singularValues_zero`), and exact finite-step convergence of `KIDS-I` and `KIDS-II` (`kidsOneSol_eq_lseMinNormSol`, `kidsTwoSol_eq_lseMinNormSol`) |
| Section 5 (Part 1): Synthetic test problems | `Papers/arxiv-2501.01655/TestProblems.lean` | Seven-step synthetic LSE test-problem procedure (`testProblemX1`, `testProblemX2`, `testProblemSol`), nonsingularity characterization $B^{\mathsf{T}} G B \in \mathrm{GL}_t(\mathbb{R}) \iff \ker(A) \cap \ker(C) = \{0\}$ (`isUnit_transpose_mul_jointGram_mul_iff`), and exactness of synthesized components (`testProblemSol_eq_lseMinNormSol`) |
| Section 5 (Part 2): Discrete differential operators $D_1, D_2$ | `Papers/arxiv-2501.01655/DifferentialBenchmarks.lean` | Full-row-rank and kernel characterizations of $D_1$ (`firstOrderDiffMatrix`) and $D_2$ (`secondOrderDiffMatrix`), uniform-grid ramp membership (`uniformGrid_mem_ker_secondOrderDiffMatrix`), and concrete `Fin 3` synthetic test-problem witnesses |

### Supporting General Infrastructure

General reusable Hilbert-space and matrix theory developed alongside this formalization resides in `PaperLib/NumericalAnalysis/LinearAlgebra/`:

- `PaperLib/NumericalAnalysis/LinearAlgebra/WeightedPinv.lean`: orthogonal range projectors (`Matrix.rangeProj`), joint Gram matrices (`Matrix.jointGram`), and Eldén's weighted pseudoinverse (`Matrix.weightedPinv`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/GeneralizedLeastSquares.lean`: generalized linear least squares (`Matrix.IsGLSSol`), the joint Gram range inner-product space (`Matrix.GramRangeSpace`, `Matrix.gramRangeOp`), adjoint and stacked least-squares formulas, and operator Moore–Penrose equivalence.
- `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/OperatorGKB.lean`: transpose rectangular `(k + 1) × k` lower bidiagonal properties (`(Matrix.rectUpperBidiag γ δSub)ᵀ`), finite-dimensional Hilbert-space operator Golub–Kahan bidiagonalization (`LinearMap.gkbState`), isometric equivariance, Krylov subspace orthonormal bases, and finite termination (`LinearMap.gkbTerminateStep`).
- `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/OperatorLSQR.lean`: bidiagonal least-squares subproblem (`LinearMap.gkbApprox`), exactness at termination (`LinearMap.gkbApprox_gkbTerminateStep`), and Paige–Saunders Givens QR update equivalence (`LinearMap.lsqrIterate_eq_gkbApprox`).

## Verification

Build and verify from the repository root with:

```bash
lake build --no-ansi -q \
  PaperLib.NumericalAnalysis.LinearAlgebra.WeightedPinv \
  PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedLeastSquares \
  PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorGKB \
  PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorLSQR \
  'Papers.arxiv_2501_01655'
lake exe runLinter --no-build \
  PaperLib.NumericalAnalysis.LinearAlgebra.WeightedPinv \
  PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedLeastSquares \
  PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorGKB \
  PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorLSQR \
  'Papers.arxiv_2501_01655'
lake exe axioms --module 'Papers.arxiv_2501_01655'
```

## Formalization Notes

Source paper: Haibo Li, *"Krylov iterative methods for linear least squares problems with linear equality constraints"*, `arXiv:2501.01655v1` (2025-01-03), https://arxiv.org/abs/2501.01655.

### 1. Proposition 3.1 (`manuscript.tex` line 456)

### Compiled Statement in `arXiv:2501.01655v1`

In Section 3, Proposition 3.1 (`manuscript.tex` lines 451–458), the second displayed equality is printed as

$$(\mathcal{P}_{\mathcal{R}(C)} - C_A^\dagger C) A^\dagger = A_{\mathcal{N}(C)}^\dagger.$$

### Explanation

As noted in the first sentence of the accompanying proof (`manuscript.tex` line 461, observing that the second equality follows directly from Theorem 3.3), $\mathcal{P}_{\mathcal{R}(C)}$ on line 456 is a typographical slip for $\mathcal{P}_{\mathcal{R}(G)}$, where $G = A^{\mathsf{T}} A + C^{\mathsf{T}} C$ (matching Theorem 3.3, line 382: $x_2^\dagger = (\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger b$).

1. For general rectangular $C \in \mathbb{R}^{p \times n}$ with $p \neq n$, $\mathcal{P}_{\mathcal{R}(C)} \in \mathbb{R}^{p \times p}$ and $C_A^\dagger C \in \mathbb{R}^{n \times n}$ have distinct matrix dimensions.
2. Even when $p = n$ (so $\mathcal{P}_{\mathcal{R}(C)} = C C^\dagger \in \mathbb{R}^{n \times n}$ is well-defined, and similarly if $\mathcal{R}(C)$ were read as the row space $\mathcal{R}(C^{\mathsf{T}}) \subseteq \mathbb{R}^n$ with projector $C^\dagger C \in \mathbb{R}^{n \times n}$), the printed equality does not hold in general.

### Counterexample on Non-Degenerate Matrices

Take $m = n = p = 2$, $A = I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$, and $C = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$. Here $A \neq 0$, $C \neq 0$, $G = A^{\mathsf{T}} A + C^{\mathsf{T}} C = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ is symmetric positive definite (so $(A^{\mathsf{T}}, C^{\mathsf{T}})^{\mathsf{T}}$ has full column rank), and $\mathcal{N}(C) = \mathrm{span}\{e_2\} \neq \{0\}$. Direct computation gives $C^\dagger = C_A^\dagger = C_A^\dagger C = \mathcal{P}_{\mathcal{R}(C)} = \mathcal{P}_{\mathcal{R}(C^{\mathsf{T}})} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $A^\dagger = I_2$, so

$$(\mathcal{P}_{\mathcal{R}(C)} - C_A^\dagger C) A^\dagger = \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} \neq \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} = A_{\mathcal{N}(C)}^\dagger,$$

and likewise $(\mathcal{P}_{\mathcal{R}(C^{\mathsf{T}})} - C_A^\dagger C) A^\dagger = 0 \neq A_{\mathcal{N}(C)}^\dagger$. This counterexample is proved under standard Lean axioms in `Papers.arxiv_2501_01655.exists_prop_2pi_printed_rangeProj_counterexample` (`Papers/arxiv-2501.01655/NullSpaceDecomposed.lean`).

### Repaired Statement Formalized

Replacing $\mathcal{P}_{\mathcal{R}(C)}$ with $\mathcal{P}_{\mathcal{R}(G)}$ yields the identity

$$(\mathcal{P}_{\mathcal{R}(G)} - C_A^\dagger C) A^\dagger = A_{\mathcal{N}(C)}^\dagger,$$

which holds unconditionally for all $A \in \mathbb{R}^{m \times n}$ and $C \in \mathbb{R}^{p \times n}$ and is proved under standard Lean axioms in `Papers.arxiv_2501_01655.rangeProj_jointGram_sub_weightedPinv_mul_pinv` and `Papers.arxiv_2501_01655.prop_two_pseudoinverse_identities` (`Papers/arxiv-2501.01655/NullSpaceDecomposed.lean`).
