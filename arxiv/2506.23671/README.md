# Remarks on the intersection of two quadrics (`arXiv:2506.23671`)

## Source & Attribution

- **Author:** Nigel Hitchin
- **Title:** *Remarks on the intersection of two quadrics*
- **Source:** `arXiv:2506.23671` (posted 2025-06-30; single compiled LaTeX file `laumon12.tex`), https://arxiv.org/abs/2506.23671
- **License & Attribution:** This directory is an adapted work (AI-generated Lean 4 formalization) based on Nigel Hitchin, *Remarks on the intersection of two quadrics* (`arXiv:2506.23671`), copyright © 2025 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Pursuant to Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adaptation are provided as-is without warranties of any kind. Modifications consist of translating and formalizing the mathematical definitions, statements, and proofs in Lean 4; no endorsement by the original author is implied.

## Scope

The formalizable definitions, algebraic constructions, propositions, theorems, and corollaries across Sections 1–7 of `arXiv:2506.23671` are formalized inside `namespace Papers.arxiv_2506_23671` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom declarations.

- **Exact scope notes:** The formalization models the projective geometry, cotangent spaces, parabolic Higgs fields, separation of variables, very stable locus, commuting half-canonical differential operators, and the moduli-space quotient bundle `W / U \cong \mathcal{O} \oplus \mathcal{O}(-1)` over a general field `K` (and `[IsAlgClosed K]` / `ℂ` where root splitting or properness is used). The Section 1 quotient `X / \mathbb{Z}_2^{n+2} \simeq \mathbb{P}(K[z]_{\le n}) \simeq \mathrm{Sym}^n(\mathbb{P}^1)` is proved as a canonical bijection on projective points sending very stable points precisely onto `n`-tuples of distinct points of `\mathbb{P}^1` (rather than a scheme-theoretic quotient isomorphism), and the Section 6 half-canonical differential operators `\Delta_i` are formalized algebraically on affine principal opens `D_+(x_{i_0})` (rather than via global `C^\infty` sections or an `L^2` inner product). Higher-genus moduli-space background cited only in passing remarks (e.g. Ramanan, Bhosle–Desale, and Hausel) is outside the algebraic results proved in the paper.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Main Results Formalized |
| --- | --- | --- |
| Section 1 (Quotient & overview) | `Papers/arxiv_2506_23671/QuotientMap.lean` | `effectiveSignActProj`, `card_effectiveSignGroup`, `quadricQuotEquivProjPoly`, `finrank_degreeLE_eq`, `projPolyEquivSymP1`, `quadricQuotEquivSymP1`, `isVeryStable_iff_symP1_nodup` |
| Section 2 (The symplectic quotient) | `Papers/arxiv_2506_23671/SymplecticQuotient.lean` | `sympForm`, `symSquareToSl`, `momentMap`, `OnQuadricIntersection`, `quadricIntersectionLocus`, `tangentSubspace`, `cotangentAmbient`, `conormalSubspace`, `cotangentSpace`, `finrank_cotangentSpace` |
| Section 3 (Parabolic Higgs bundles) | `Papers/arxiv_2506_23671/ParabolicHiggs.lean` | `higgsField`, `integrableFn`, `integrableFn_conormal_invariant`, `trace_higgsField_sq_eq_sum_integrableFn`, `higgsPhi0`, `higgsPhi1`, `trace_higgsPhi0_mul_higgsPhi1` |
| Section 4 (Polynomials & eigenvalues) | `Papers/arxiv_2506_23671/Polynomials.lean` | `polePoly`, `auxPoly`, `higgsBPoly`, `higgsAPoly`, `integrablePoly`, `higgsPoly_sq_add_mul`, `eigenLinearForm`, `higgsField_mulVec_sympE2_at_root`, `trace_higgsField_sq_at_root`, `det_higgsField_at_root`, `eigenLinearForm_conormal_invariant` |
| Section 4 (Separation matrix & independence) | `Papers/arxiv_2506_23671/SeparationMatrix.lean` | `cauchyVandermonde`, `det_cauchyVandermonde`, `paperMatrix`, `augmentedMatrix`, `det_augmentedMatrix`, `det_augmentedMatrix_in_terms_of_auxPoly`, `eigenCotangentMap_bijective`, `eigenLinearForm_linearIndependent`, `eigenLinearForm_span_eq_top`, `errata_trace_counterexample`, `errata_matrix_counterexample` |
| Section 5 (Very stable points) | `Papers/arxiv_2506_23671/VeryStable.lean` | `IsVeryStable`, `isVeryStable_iff_cotangentSpace`, `HasDistinctProjectiveRoots`, `isVeryStable_iff_hasDistinctProjectiveRoots`, `hitchinSeparationMap`, `isProperMap_hitchinSeparationMap`, `homogDiscriminant`, `isVeryStable_iff_homogDiscriminant_ne_zero`, `veryStable_and_wobbly_witness_fin5` |
| Section 6 (Differential operators) | `Papers/arxiv_2506_23671/DifferentialOperators.lean` | `kohno_drinfeld_commute`, `deltaOpGen`, `deltaOpGen_commute`, `deltaOpGen_preserves_quadricIdeal_halfCanonical`, `deltaOp`, `deltaOpLoc`, `halfCanonical_benchmark_fin6` |
| Section 7 (Moduli space interpretation) | `Papers/arxiv_2506_23671/ModuliSpace.lean` | `pencilBilinForm`, `orthBundleFiber`, `trivialSubbundleFiber`, `kernelSubbundleU`, `wQuotU`, `moduliMatrix`, `psiHiggs`, `wQuotUEquivV`, `psiHiggs_equiv_higgsField`, `hitchinFrameMap_bijective_iff` |

## Formalization Notes

Two minor algebraic typos in Section 4 of `laumon12.tex` (the factor on `\mathrm{tr}(\Phi^2)` at a root `z = a_k`, and the row count / leading-coefficient factor in the separation determinant) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

The following two minor algebraic discrepancies were identified in the compiled LaTeX source `laumon12.tex` of Nigel Hitchin, *Remarks on the intersection of two quadrics* (`arXiv:2506.23671`, posted 2025-06-30). Neither affects the validity of the paper's main theorems.

---

### 1. Normalization of `\mathrm{tr}(\Phi^2)` at a root `z = a_k` (Section 4, line 162)

- **Source location:** `laumon12.tex`, Section 4, line 162 (`arXiv:2506.23671`).
- **Source statement:** At a root `z = a_k` of `p(z)` where `\Phi(v_0) = \lambda_k v_0`, the text states `\mathrm{tr}\,\Phi^2 = -\lambda_k^2`.
- **Discrepancy:** Since `\Phi(z)` is a `2 \times 2` traceless matrix (`\Phi \in \mathfrak{sl}(2, K)`) with eigenvalue `\lambda_k`, its other eigenvalue is `-\lambda_k`. Consequently, `\det \Phi(a_k) = -\lambda_k^2`, whereas `\mathrm{tr}(\Phi(a_k)^2) = \lambda_k^2 + (-\lambda_k)^2 = 2\lambda_k^2`. (Over any field of characteristic `\ne 3`, `2\lambda_k^2 \ne -\lambda_k^2` whenever `\lambda_k \ne 0`.)
- **Lean counterexample:** `Papers.arxiv_2506_23671.errata_trace_counterexample` in `Papers/arxiv_2506_23671/SeparationMatrix.lean` constructs an explicit smooth point on `Q \cap Q_1` over `\mathbb{C}` (`N = 4`, `\mu = (0, 1, 2, 3)`, `x = (1, i, i, 1)`, `y = (1, 0, 0, -1)`, `a = 3/2`) satisfying all standing and local hypotheses of Section 4 where `\ell_a(y) = 4/3`, `\mathrm{tr}(\Phi(a)^2) = 2\ell_a(y)^2 = 32/9`, and `\mathrm{tr}(\Phi(a)^2) \ne -\ell_a(y)^2`.
- **Repaired statements:** `Papers.arxiv_2506_23671.trace_higgsField_sq_at_root` (`\mathrm{tr}(\Phi(a)^2) = 2 \ell_a(y)^2`) and `Papers.arxiv_2506_23671.det_higgsField_at_root` (`\det(\Phi(a)) = -\ell_a(y)^2`) in `Papers/arxiv_2506_23671/Polynomials.lean`.

---

### 2. Row count and leading-coefficient factor in the separation matrix determinant (Section 4, lines 167–176)

- **Source location:** `laumon12.tex`, Section 4, equation `\eqref{matrix}` and the unnumbered determinant display immediately following it, lines 167–176 (`arXiv:2506.23671`).
- **Source statement:** The displayed matrix in `\eqref{matrix}` has `n = N - 3` Cauchy rows `(x_j (a_k - \mu_j)^{-1})` together with the two rows `(x_j)` and `(\mu_j x_j)`, and the following display evaluates its determinant as
  $$\pm \prod_{i=1}^N \frac{x_i}{p(\mu_i)} \prod_{j<k} (a_j - a_k) \prod_{\ell<m} (\mu_\ell - \mu_m).$$
- **Discrepancy:**
  1. Because `n = N - 3`, the displayed matrix has `n + 2 = N - 1` rows and `N` columns, so it is rectangular rather than square. Its right kernel always contains the 1-dimensional subspace `K \cdot x` (corresponding to the Euler/conormal scaling `y \mapsto y + t x` in `T^*_x X`), since `\sum_j x_j^2 (a_k - \mu_j)^{-1} = 0` at every root `a_k` of `p(z)` and `\sum_j x_j^2 = \sum_j \mu_j x_j^2 = 0` on `Q \cap Q_1`.
  2. Augmenting the matrix with one additional row `(\mu_j^2 x_j)` produces an `N \times N` square Cauchy–Vandermonde matrix whose nonvanishing implies that the only solutions `y \in K^N` of `\ell_k(y) = 0`, `\sum x_j y_j = 0`, `\sum \mu_j x_j y_j = 0` lie in the conormal subspace `\mathrm{span}(x, \mu x)` (and hence vanish in `T^*_x X`). However, rewriting `\prod_{k=1}^n \prod_{j=1}^N (a_k - \mu_j)` in terms of `\prod_{j=1}^N p(\mu_j)` introduces a factor of `c_0^N`, where `c_0 = \sum_{i=1}^N \mu_i^2 x_i^2` is the leading coefficient of `p(z)` (of degree `n`), because `p(z) = c_0 \prod_{k=1}^n (z - a_k)`. When `c_0^N \ne \pm 1`, the determinant of the augmented `N \times N` matrix differs from the displayed formula by this factor `c_0^N`.
- **Lean counterexample:** `Papers.arxiv_2506_23671.errata_matrix_counterexample` in `Papers/arxiv_2506_23671/SeparationMatrix.lean` verifies on the smooth complex point `N = 4`, `n = 1`, `\mu = (0, 1, 2, 3)`, `x = (1, i, i, 1)`, `a = (3/2)` that the `(N - 1) \times N` matrix `paperMatrix μ x a` annihilates `x \ne 0`, while the square `N \times N` augmentation `augmentedMatrix μ x a` has determinant `64 / 3`, differing from `\pm (1 / 12)` produced by the displayed formula by `c_0^4 = 4^4 = 256`.
- **Repaired statements:** `Papers.arxiv_2506_23671.paperMatrix_mulVec_x`, `Papers.arxiv_2506_23671.det_augmentedMatrix`, `Papers.arxiv_2506_23671.det_augmentedMatrix_in_terms_of_auxPoly`, and `Papers.arxiv_2506_23671.eigenLinearForm_linearIndependent` in `Papers/arxiv_2506_23671/SeparationMatrix.lean`.
