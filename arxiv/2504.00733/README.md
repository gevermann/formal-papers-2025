# Weak Convergence of Stochastic Integrals

Lean 4 formalization of Xavier Bardina and Salim Boukfal, *Weak convergence of stochastic integrals* (`arXiv:2504.00733v1`).

## Source & Attribution

- **Title**: Weak convergence of stochastic integrals
- **Authors**: Xavier Bardina, Salim Boukfal
- **Source**: `arXiv:2504.00733v1` (<https://arxiv.org/abs/2504.00733>)
- **Original Copyright & License**: Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, and appendix results in the compiled LaTeX source (`weak_convergence_integrals.tex`, `arXiv:2504.00733v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2504_00733` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module & Theorem Map

| Source Location (`arXiv:2504.00733v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 (Brownian sheet & Wiener integral) | `Papers/arxiv_2504_00733/Defs.lean` | `paramBox`, `openClosedRect`, `rectIncrement`, `IsBrownianSheet`, `IsWienerIntegralProcess` |
| Section 2, Lemma 2.1 (density convergence in law) | `Papers/arxiv_2504_00733/DensityConvergence.lean` | `tendstoInDistribution_of_tendsto_integral_abs_sub`, `tendstoInDistribution_of_dense_of_bound`, `tendstoInDistribution_seq_of_dense_of_bound` |
| Section 2, Theorem 2.1 (tightness in $\mathcal{C}([0, T], \mathbb{R})$) | `Papers/arxiv_2504_00733/BickelWichura.lean`, `Papers/arxiv_2504_00733/Tightness.lean` | `bickelWichura_max_ineq_1d`, `bickelWichura_max_ineq`, `extendBox`, `isTightMeasureSet_of_rectIncrement_moment_le` |
| Section 3, Definitions 2.2–2.4 & Theorem 3.1 (weak convergence of stochastic integrals) | `Papers/arxiv_2504_00733/Defs.lean`, `Papers/arxiv_2504_00733/RectangleStepDensity.lean`, `Papers/arxiv_2504_00733/MainTheorem.lean` | `donskerKernel`, `donskerWalk`, `IsMultiparameterPoissonProcess`, `kacStroockKernel`, `dense_rectStepSubmodule`, `tendstoInDistribution_integral_kernel_of_moment_le`, `tendstoInDistribution_integral_kernel_const` |
| Section 3.1, Proposition 3.1 (Donsker kernel moment bounds) | `Papers/arxiv_2504_00733/Donsker.lean` | `donskerKernel_integral_eq_sum`, `donskerKernel_integral_moment_le` |
| Section 3.2, Lemma 3.1 (local-to-global increment moments) | `Papers/arxiv_2504_00733/KacStroock.lean` | `localToGlobalMomentConst`, `rectIncrement_moment_le_of_local_process`, `rectIncrement_moment_le_of_local` |
| Section 3.2, Lemma 3.2 (density extension from simple functions) | `Papers/arxiv_2504_00733/KernelMomentDensity.lean` | `integral_kernel_moment_le_of_dense`, `integral_kernel_moment_le_of_simpleFunc` |
| Section 3.2, Propositions 3.2 & 3.3 (Kac–Stroock kernel moment bounds) | `Papers/arxiv_2504_00733/PoissonParity.lean`, `Papers/arxiv_2504_00733/KacStroockKernelBounds.lean`, `Papers/arxiv_2504_00733/KacStroockMoments.lean` | `multiparameterPoisson_alternating_parity_le`, `lintegral_mFold_multiCoord_le`, `kacStroockKernel_integral_moment_le`, `kacStroockKernel_integral_moment_le_one_dim` |
| Appendix A, Theorem A.1 (Donsker random walk convergence) | `Papers/arxiv_2504_00733/DonskerConvergence.lean` | `donskerPartialSum`, `donskerRemainder`, `donskerRemainder_integral_sq_tendsto_zero`, `tendstoInDistribution_donskerWalk` |
