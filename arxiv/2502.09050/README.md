# Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group Recommendation (`arXiv:2502.09050v1`)

## Formalization Notes

All notes below refer to Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, and Won-Yong Shin,
*Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group
Recommendation* (`arXiv:2502.09050v1`).

### 1. Simplex Condition $\alpha + \beta < 1$ in Theorem 1 (Section 3.3, Eq. (12))

- **Source statement**: Theorem 1 states that $\mathbf{s}_g$ is an approximate minimizer of
  $$
    \|\mathbf{s} - \mathbf{r}_g\|^2 + \lambda \mathbf{s}^\top \bigl((1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}\bigr) \mathbf{s},
  $$
  "where $\lambda > 0$ is a regularization parameter and $0 < \alpha, \beta < 1$ are balancing
  parameters."
- **Note**: Without the simplex constraint $\alpha + \beta < 1$ (or $\alpha + \beta \le 1$),
  the weight $1 - \alpha - \beta$ on $L_u$ can be negative even when $0 < \alpha, \beta < 1$. In
  that regime $(1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$ need not be positive
  semidefinite, and for sufficiently large $\lambda > 0$ the objective function is unbounded below
  and has no minimizer.
- **Formalization & counterexample**:
  - `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique` and
    `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer` assume $0 < \alpha$, $0 < \beta$,
    and $\alpha + \beta < 1$.
  - `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one` exhibits a
    concrete $1 \times 1$ witness with $\alpha = \beta = 4/5 \in (0, 1)$ ($\alpha + \beta = 8/5 > 1$),
    $R_g = I_1$, $R_u = 0$, $M = 0$, $s = 1$, and $\lambda = 2$, showing that the smoothness
    objective takes arbitrarily large negative values below every bound $B \in \mathbb{R}$.

### 2. Quantitative Neumann Specification and Hadamard Exponent in Theorem 1 (Section 3.3, Eq. (12))

- **Source statement**: Theorem 1 writes $\mathbf{s}_g \approx \arg\min_{\mathbf{s}}\{\dots\}$
  for arbitrary polynomial filter coefficients $a_k, b_k, c_k$ in Eq. (10) and real
  adjustment parameter $s$ in Eqs. (6) and (9), and the discussion following Theorem 1 notes
  that at $\lambda = 0$ the predicted score vector equals $\mathbf{r}_g$.
- **Formalization notes**:
  - To guarantee $0 \preceq \bar{P}_* \preceq I$ (and hence $0 \preceq L_* = I - \bar{P}_* \preceq I$)
    via the Schur product theorem, our positive-semidefiniteness and global-optimality theorems
    specialize the adjustment parameter to natural numbers $s = k \in \mathbb{N}_{\ge 1}$
    (`adjMemberItemSimNat`, `adjGroupItemSimNat`, `adjUnifiedItemSimNat`), while entrywise
    $[0, 1]$ bounds (`adjMemberItemSim_mem_Icc`, `adjGroupItemSim_mem_Icc`,
    `adjUnifiedItemSim_mem_Icc`) are proved for all real $s \ge 0$.
  - Truncating the resolvent identity
    $(I + \lambda(I - \bar{P}_*))^{-1} = \frac{1}{1+\lambda} I + \sum_{k=1}^\infty \frac{1}{1+\lambda}\bigl(\frac{\lambda}{1+\lambda}\bigr)^k \bar{P}_*^k$
    gives the explicit polynomial coefficients
    $a_k = b_k = c_k = (1 + \lambda)^{-1}(\lambda / (1 + \lambda))^k$ (`neumannPolyCoeff`) together
    with the zero-order reference baseline $(1 + \lambda)^{-1}\mathbf{r}_g$ (`neumannGroupGFScore`).
    `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer` establishes an explicit $\ell^2$
    error bound of order $O(\lambda^2 + (\lambda / (1 + \lambda))^{K+1})$, while
    `Papers.arxiv_2502_09050.neumannGroupGFScore_eq_baseline_add_groupGFScore` records that Eq. (11)
    differs from `neumannGroupGFScore` solely by the uniform scalar multiple
    $(1 + \lambda)^{-1}\mathbf{r}_g$.
  - `Papers.arxiv_2502_09050.groupSmoothnessMinimizer_zero_lam` and
    `Papers.arxiv_2502_09050.tendsto_groupSmoothnessMinimizer_zero` formalize the exact recovery
    $\mathbf{s}_g^*(0) = \mathbf{r}_g$ and limit $\lim_{\lambda \to 0^+} \mathbf{s}_g^*(\lambda) = \mathbf{r}_g$.

### 3. Factor of $2$ in the Dirichlet Smoothness Quadratic Form (Section 2.1, Eq. (1))

- **Source statement**: Eq. (1) writes
  $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2 = \mathbf{x}^\top L \mathbf{x}$ where
  $L = D - A$ and $D = \mathrm{diag}(A \mathbf{1})$.
- **Note**: For a symmetric adjacency matrix $A$, expanding the sum of squares gives
  $\sum_{i, j} A_{i, j}(x_i - x_j)^2 = 2\,\mathbf{x}^\top (D - A)\mathbf{x}$ rather than
  $\mathbf{x}^\top (D - A)\mathbf{x}$.
- **Formalization**: `Papers.arxiv_2502_09050.dotProduct_graphLaplacian_mulVec_eq_half_signalSmoothness`
  proves $\mathbf{x}^\top L \mathbf{x} = \tfrac{1}{2} S(\mathbf{x})$ for every symmetric matrix $A$
  (and `Matrix.two_mul_dotProduct_outLaplacian_mulVec_eq_dirichletSmoothness` establishes the general
  identity $2\,\mathbf{x}^\top L_{\mathrm{out}}(A)\mathbf{x} = S(\mathbf{x}) + \sum_i (d_i^+ - d_i^-) x_i^2$).

### 4. Matrix Concatenation Notation in Eq. (3) (Section 3.1)

- **Source note**: Immediately after Eq. (3) ($\tilde{P} = \tilde{R}^\top \tilde{R};\, \tilde{R} = D_{\mathcal{U}}^{-1/2} R D_{\mathcal{I}}^{-1/2}$), the text states "where the operator | | denotes the concatenation of matrices", which refers to the matrix concatenation operator `||` used in Eq. (4).

## Source & Attribution

- **Title**: *Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group Recommendation*
- **Author(s)**: Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, Won-Yong Shin
- **Copyright**: Copyright © 2025 Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, and Won-Yong Shin (retained under Creative Commons Attribution 4.0 International)
- **Source**: https://arxiv.org/abs/2502.09050 (`arXiv:2502.09050v1`); *Companion Proceedings of the ACM Web Conference 2025 (WWW Companion '25)*, DOI `10.1145/3701716.3715482`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, constructions, and theoretical analysis of **Sections 2.1, 2.2, 3.1, 3.2, and 3.3** (including **Theorem 1**) of `arXiv:2502.09050v1`, proved completely in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph filtering preliminaries (`Papers.arxiv_2502_09050.GraphConstruction`, Section 2.1)**:
  weighted graph Laplacian $L = D - A$, Dirichlet smoothness energy
  $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2$, graph Fourier transform, and spectral graph
  convolution via continuous functional calculus on real Hermitian matrices.
- **Multi-view item similarity graph construction (`Papers.arxiv_2502_09050.GraphConstruction`, Sections 2.2, 3.1, and 3.2)**:
  - Canonical individual item similarity graph $\tilde{P} = \tilde{R}^\top \tilde{R}$.
  - Augmented member-level and group-level interaction matrices
    $\hat{R}_u = R_u \,\|\, M^\top$ and $\hat{R}_g = R_g \,\|\, M$, symmetric bi-normalization
    $\tilde{R}_u, \tilde{R}_g$, principal item-block extraction
    $\tilde{P}_u^\dagger, \tilde{P}_g^\dagger$, and Hadamard-power adjusted graphs
    $\bar{P}_u, \bar{P}_g$.
  - Unified interaction matrix $R_{\mathrm{uni}} = [R_g;\, R_u]$, bi-normalized matrix
    $\tilde{R}_{\mathrm{uni}}$, unadjusted similarity graph $\tilde{P}_{\mathrm{uni}}$, and
    Hadamard-power adjusted unified graph $\bar{P}_{\mathrm{uni}}$.
  - Entrywise $[0, 1]$ bounds (for real exponents $s \ge 0$) and Loewner-interval
    $0 \preceq \bar{P}_* \preceq I$ bounds (for natural exponents $s \ge 1$) across all three views.
- **Polynomial graph filters and smoothness regularization (`Papers.arxiv_2502_09050.MultiViewFilter`, Section 3.3 and Theorem 1)**:
  - Distinct polynomial graph filters $f_1(\bar{P}_u), f_2(\bar{P}_g), f_3(\bar{P}_{\mathrm{uni}})$,
    verification that $f_2(\bar{P}_g) = 2\bar{P}_g - \bar{P}_g^2$ realizes the spectral filter
    $h(\lambda) = 1 - \lambda^2$ on $L_g = I - \bar{P}_g$, and multi-view score aggregation
    $\mathbf{s}_g = \mathbf{r}_g\bigl((1-\alpha-\beta)f_1(\bar{P}_u) + \alpha f_2(\bar{P}_g) + \beta f_3(\bar{P}_{\mathrm{uni}})\bigr)$.
  - Existence, uniqueness, and closed-form characterization
    $\mathbf{s}_g^* = \bigl(I + \lambda((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}})\bigr)^{-1}\mathbf{r}_g$
    of the global minimizer of the Tikhonov smoothness-regularized objective
    $\|\mathbf{s} - \mathbf{r}_g\|_2^2 + \lambda \mathbf{s}^\top\bigl((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}}\bigr)\mathbf{s}$
    for $0 < \alpha, \beta$ with $\alpha + \beta < 1$, $\lambda > 0$, and $s \in \mathbb{N}_{\ge 1}$.
  - Quantitative $\ell^2$ approximation bound showing that under truncated Neumann polynomial
    coefficients $a_k = b_k = c_k = (1 + \lambda)^{-1}(\lambda/(1+\lambda))^k$, the
    $(1 + \lambda)^{-1}\mathbf{r}_g$-shifted multi-view polynomial filter approximates $\mathbf{s}_g^*$
    within $\bigl(2\lambda^2 + (1-\alpha-\beta)(\lambda/(1+\lambda))^{K_u+1} + \alpha(\lambda/(1+\lambda))^{K_g+1} + \beta(\lambda/(1+\lambda))^{K_{\mathrm{uni}}+1}\bigr)\|\mathbf{r}_g\|_2$.
  - Exact $\lambda = 0$ identity and $\lambda \to 0^+$ convergence to $\mathbf{r}_g$, together with
    sharpness counterexamples and end-to-end `Fin 2` witnesses.

Experimental runtime and recommendation accuracy evaluations in Section 4 (on the CAMRa2011,
Mafengwo, and Douban datasets) are empirical benchmarks and are not formalized.

## Module Layout

- `Papers/arxiv_2502_09050.lean`: root export module importing both paper modules.
- `Papers/arxiv_2502_09050/GraphConstruction.lean`: graph filtering preliminaries, augmented
  graphs $\bar{P}_u, \bar{P}_g$, unified graph $\bar{P}_{\mathrm{uni}}$, and Loewner bounds.
- `Papers/arxiv_2502_09050/MultiViewFilter.lean`: polynomial graph filters, multi-view score
  aggregation, Theorem 1 optimality and Neumann approximation bounds, and witnesses.
- `## Formalization Notes`: statement discrepancies and formalization notes for
  `arXiv:2502.09050v1`.
