# On affine homogeneous polynomial centrosymmetric matrices (`arXiv:2503.20141`)

Lean 4 formalization of Miriam Manoel and Leandro Nery, *On affine homogeneous polynomial centrosymmetric matrices* (`arXiv:2503.20141`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes comparing `centrosymetric_matrices.tex` (`arXiv:2503.20141`, Miriam Manoel and Leandro Nery) with the Lean 4 formalization in `Papers/arxiv_2503_20141/`.

### 1. Omitted $\beta \neq 0$ ($\theta \neq 0$) Boundary Hypothesis in Proposition 4.2 and Theorem 4.3

- **Source location**: `centrosymetric_matrices.tex`, Section 4, Proposition 4.2 (lines 497–503) and Theorem 4.3 (lines 511–518).
- **Note**: Section 4 introduces the class $\alpha = \cosh \theta$, $\beta = \sinh \theta$ with the standing hypothesis $\theta \neq 0$ (line 457, and line 474: "But $\theta$ is a hyperbolic nonzero rotation"). However, the standalone statements of Proposition 4.2 and Theorem 4.3 state only $\alpha^2 - \beta^2 = 1$ without excluding $\beta = 0$. When $(\alpha, \beta) = (1, 0)$ (corresponding to $\theta = 0$), $\alpha^2 - \beta^2 = 1$ holds while $A_n(1, 0) = 0$ for every $n \ge 1$:
  - For odd $n = 1$, $\det A_1(1, 0) = 0$, contradicting $\det A_n \neq 0$.
  - For even $n = 2$, $\ker A_2(1, 0) = \mathbb{R}^3$ has dimension $3 \neq 1$, so it is not spanned by $(1, 0, -1)$.
  (Similarly, at $(\alpha, \beta) = (-1, 0)$, $\alpha^2 - \beta^2 = 1$ holds while $A_n(-1, 0) = 0$ for all even $n \ge 2$.)
- **Formalization & Counterexamples**: `dnaMatrix_det_ne_zero_of_odd`, `ker_dnaMatrix_eq_span_dnaNullVec`, and `finrank_ker_dnaMatrix_eq_one` include `hβ : β ≠ 0` (which holds automatically for $\alpha = \cosh \theta, \beta = \sinh \theta$ with $\theta \neq 0$). The boundary counterexamples at $(\alpha, \beta) = (1, 0)$ are proved in `counterexample_detpar_odd_one_zero` and `counterexample_nullspace_even_one_zero` (`Papers/arxiv_2503_20141/NullSpaceAndExamples.lean`).

### 2. Nonsingularity Rationale for $A_1$ in Section 2

- **Source location**: `centrosymetric_matrices.tex`, Section 2 (line 141).
- **Note**: Line 141 states that for $\alpha = \cosh \theta$ and $\beta = \sinh \theta$, "we have that $\alpha \neq 0$, so it is straightforward that this is a nonsingular matrix." Since $\det A_1 = (\alpha - 1)^2 - \beta^2 = 2 - 2\cosh \theta$, invertibility uses the standing section hypothesis $\theta \neq 0$ (line 124, yielding $\cosh \theta > 1$), whereas $\alpha = \cosh \theta \neq 0$ holds even at $\theta = 0$ where $\det A_1 = 0$.
- **Formalization**: `sampleA1_det_ne_zero_of_hyperbolic` (`Papers/arxiv_2503_20141/SampleMatrices.lean`) assumes `hθ : θ ≠ 0`.

### 3. Omitted Zero Coordinates in Table 1 Null Vectors for $A_8$ and $A_{10}$

- **Source location**: `centrosymetric_matrices.tex`, Section 4.3 (Table 1, lines 552 and 556).
- **Note**: In Table 1, the null vector for degree $8$ ($A_8$, order $9$) is printed as `(1, -4, 0, 6, 0, -4, 1)` (7 entries) and for degree $10$ ($A_{10}$, order $11$) as `(1, -5, 0, 10, 0, -10, 0, 5, -1)` (9 entries). By Theorem 4.3, every even-indexed entry $x_{2k}$ vanishes, so the $9$-component and $11$-component null vectors are `(1, 0, -4, 0, 6, 0, -4, 0, 1)` and `(1, 0, -5, 0, 10, 0, -10, 0, 5, 0, -1)`, respectively.
- **Formalization**: Verified in `dnaNullVec_eight` and `dnaNullVec_ten` (`Papers/arxiv_2503_20141/NullSpaceAndExamples.lean`).

### 4. Sign of $\det A_9$ at $\theta = \ln 2$ in Table 1

- **Source location**: `centrosymetric_matrices.tex`, Section 4.3 (Table 1, line 554).
- **Note**: Table 1 prints $\det A_9 = \frac{198321002857201}{33554432}$ without a minus sign. Evaluating $\det A_9 = \prod_{k=0}^9 (2^{9 - 2k} - 1)$ yields $5$ positive factors ($k = 0, \dots, 4$) and $5$ negative factors ($k = 5, \dots, 9$), so $\det A_9 = -\frac{198321002857201}{33554432}$.
- **Formalization**: Verified in `dnaMatrix_nine_det_log_two` (`Papers/arxiv_2503_20141/NullSpaceAndExamples.lean`).

## Source & Attribution

- **Title**: *On affine homogeneous polynomial centrosymmetric matrices*
- **Author(s)**: Miriam Manoel, Leandro Nery
- **Copyright**: Copyright © 2025 Miriam Manoel, Leandro Nery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20141 (`arXiv:2503.20141`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For any commutative ring $R$, integer $n \ge 0$, and parameters $\alpha, \beta \in R$, the $(n + 1) \times (n + 1)$ **DNA matrix** $A_n(\alpha, \beta)$ has entries
$$a_{i,j} = \sum_{s=0}^{j-1} \binom{j-1}{s}\binom{n-j+1}{i-j+s}\alpha^{n-(i-j+2s)}\beta^{i-j+2s} + \sum_{r=0}^{j-1} (-1)^{r+1}\binom{j-r}{i}\binom{j}{r}$$
(for $1 \le i, j \le n + 1$), representing the linear operator $f(x, y) \mapsto f(\alpha x + \beta y, \beta x + \alpha y) - f(x, y)$ in the ordered monomial basis $\{x^{n-j} y^j\}_{j=0}^n$.

All definitions, lemmas, propositions, theorems, sample matrices, and numerical specializations in `centrosymetric_matrices.tex` are formalized under standard Lean axioms on shared canonical types (`Matrix`, `Matrix.IsCentrosymmetric`, `MvPolynomial`, `MvPolynomial.IsHomogeneous`, `SplitComplex ℝ`, `Real.cosh`, and `Real.sinh`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_20141.lean` | Top-level module re-exporting all submodules. |
| `Papers/arxiv_2503_20141/Defs.lean` | Integer-index binomials (`zBinom`), DNA matrix definition (`dnaMatrix`), `2 × 2` linear action (`linAction2x2`), homogeneous polynomial parameterization (`homogPolyOfVec`), and real Lorentz boost (`lorentzRotReal`). |
| `Papers/arxiv_2503_20141/CombinatoricsCentrosymmetry.lean` | $p$-Stifel identity (`pStifel_relation`), alternating binomial sum (`alternating_choose_sum_*`), polynomial action identity (`linAction2x2_sub_self_homogPolyOfVec`), column-sum theorem (`dnaMatrix_col_sum`), and centrosymmetry (`dnaMatrix_isCentrosymmetric`). |
| `Papers/arxiv_2503_20141/SampleMatrices.lean` | Explicit matrices $A_1, \dots, A_6$ (`sampleA1`–`sampleA6`), agreement with `dnaMatrix 1`–`dnaMatrix 6`, centrosymmetry, and determinant identities. |
| `Papers/arxiv_2503_20141/HyperbolicInvariants.lean` | Split-complex (`SplitComplex ℝ`) model of $\mathbb{R}^{1+1}$, hyperbolic exponential action, and Hilbert basis $\{x^2 - y^2\}$ for the invariant polynomial ring (`invariant_subalgebra_eq_adjoin_minkowskiNormPoly`). |
| `Papers/arxiv_2503_20141/NullSpaceAndExamples.lean` | Exact determinant product formula (`dnaMatrix_det_eq_prod`), parity singularity criterion (`dnaMatrix_det_ne_zero_of_odd`, `dnaMatrix_det_eq_zero_of_even`), explicit null-space generator (`dnaNullVec`, `ker_dnaMatrix_eq_span_dnaNullVec`), Table 1 computations at $\theta = \ln 2$, and formalization notes counterexamples. |

## Source Correspondence

| Source Item (`centrosymetric_matrices.tex`) | Lean Declaration (`Papers.arxiv_2503_20141.*`) |
|:--- |:--- |
| Definition 1.1, Eq. (3) | `dnaMatrix`, `dnaFirstSum`, `dnaSecondSum`, `zBinom` |
| Section 2, $A_1$–$A_6$ | `sampleA1`–`sampleA6`, `dnaMatrix_one_eq_sampleA1`–`dnaMatrix_six_eq_sampleA6` |
| Section 2, Eq. (4) | `linAction2x2_sub_self_homogPolyOfVec` |
| Lemma 3.1, Eq. (5) | `pStifel_relation` |
| Lemma 3.2 | `alternating_choose_sum_eq_neg_one`, `alternating_choose_sum_eq_zero`, `dnaSecondSum_eq_ite` |
| Theorem 3.3 (column sum $(\alpha + \beta)^n - 1$) | `dnaMatrix_col_sum` |
| Theorem 3.4 | `dnaMatrix_isCentrosymmetric` |
| Section 4.1, Eq. (6) | `minkowskiToSplitComplex`, `norm_minkowskiToSplitComplex`, `hyperbolicExp`, `norm_hyperbolicExp_mul` |
| Proposition 4.1 | `invariant_subalgebra_eq_adjoin_minkowskiNormPoly`, `lorentz_invariant_subalgebra_eq_adjoin` |
| Proposition 4.2 | `dnaMatrix_det_ne_zero_of_odd`, `dnaMatrix_det_eq_zero_of_even` |
| Theorem 4.3 | `dnaNullVec`, `dnaMatrix_mulVec_dnaNullVec`, `ker_dnaMatrix_eq_span_dnaNullVec`, `finrank_ker_dnaMatrix_eq_one` |
| Section 4.3, Table 1 | `cosh_log_two`, `sinh_log_two`, `dnaMatrix_one_det_log_two`–`dnaMatrix_ten_det_log_two`, `dnaNullVec_two`–`dnaNullVec_ten` |
