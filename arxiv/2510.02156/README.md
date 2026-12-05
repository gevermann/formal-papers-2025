# A Fast Solver for Ill-Conditioned Linear Systems Using Randomized Stable Solutions of Its Blocks

Lean 4 formalization of `arXiv:2510.02156v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source formalized: Suvendu Kar and Murugesan Venkatapathi, *"A fast solver for ill-conditioned linear systems using randomized stable solutions of its blocks"*, `arXiv:2510.02156v2` (`manuscript.tex`).

All counterexamples below are proved under standard Lean axioms on genuine Euclidean and matrix carriers satisfying the paper's standing assumptions.

---

### 1. Introductory Kaczmarz and Block-Kaczmarz Sign Conventions (`manuscript.tex`, Section 2, lines 160 & 166)

- **Source location**: Section 2 (Methods), Equation (2) (line 160) and Equation (3) (line 166) of `arXiv:2510.02156v2`.
- **Mathematical note**: In `arXiv:2510.02156v2`, Equation (2) (line 160) writes the classical single-row Kaczmarz step with the standard projection sign
  $$x_{k+1} = x_k + \frac{b_{i_k} - \langle A_{(i_k)}, x_k \rangle}{\|A_{(i_k)}\|_2^2} A_{(i_k)}$$
  and Equation (3) (line 166) writes the unregularized block-Kaczmarz step as $x_{k+1} = x_k + B^\dagger (b_B - B x_k)$, matching Algorithm 1 (lines 199 and 203), Equation (10) (line 254), and line 310 ($x_t + A_\tau^\dagger (b_\tau - A_\tau x_t)$). The formalization verifies both the standard orthogonal-projection steps (`kaczmarzProjStep`, `blockKaczmarzProjStep`) and, for completeness, includes `Fin 2` counterexamples showing that negating the residual sign (`kaczmarzLiteralStep`, `blockKaczmarzLiteralStep`) moves $x_k$ away from the constraint affine subspace rather than projecting onto it.
- **Lean counterexamples (negated-sign variants)**: `Papers.arxiv_2510_02156.not_hyperplane_kaczmarzLiteralStep_fin_two` and `Papers.arxiv_2510_02156.not_constraint_blockKaczmarzLiteralStep_fin_two` (`Papers/arxiv-2510.02156/BlockRegularization.lean`), evaluated on the consistent nonsingular system $A = I_2$, $b = (1, 1)^\top$, $x_0 = (0, 0)^\top \in \mathrm{range}(A^\top)$.
- **Formalized projection statements**: `Papers.arxiv_2510_02156.inner_rowVec_kaczmarzProjStep`, `Papers.arxiv_2510_02156.isLeast_norm_sub_kaczmarzProjStep`, `Papers.arxiv_2510_02156.toEuclideanLin_blockKaczmarzProjStep`, and `Papers.arxiv_2510_02156.isLeast_norm_sub_blockKaczmarzProjStep` (`Papers/arxiv-2510.02156/BlockRegularization.lean`).

---

### 2. Intermediate Woodbury Displays in the Proof of Lemma 2.1 (`manuscript.tex`, Section 2, lines 224–231)

- **Source location**: Section 2, proof of Lemma 2.1, Equations (6) and (7) (lines 224–231) of `arXiv:2510.02156v2`.
- **Mathematical note**: While the statement of Lemma 2.1, $M^\top (M M^\top + \tilde{\lambda} I_r)^{-1} = (M^\top M + \tilde{\lambda} I_n)^{-1} M^\top$ for $\tilde{\lambda} > 0$, holds unconditionally, the intermediate Woodbury expansions in lines 224–231 omit the matrix inverse exponent ${}^{-1}$ on the capacitance factor $\{M^\top (\tilde{\lambda} I_r)^{-1} M + I_n^{-1}\}$ and its dual, writing $(\tilde{\lambda} I_r + M M^\top)^{-1} = \tilde{\lambda}^{-1} I_r - \tilde{\lambda}^{-3} M \{M^\top M + \tilde{\lambda} I_n\} M^\top$.
- **Lean counterexample**: `Papers.arxiv_2510_02156.not_woodbury_uninverted_formula_fin_two` (`Papers/arxiv-2510.02156/BlockRegularization.lean`) for $M = I_2$ and $\tilde{\lambda} = 1 > 0$.
- **Unconditional lemma and repaired intermediate identities**: `Papers.arxiv_2510_02156.woodbury_push_through` proves Lemma 2.1 unconditionally for all $M \in \mathbb{R}^{r \times n}$ and $\tilde{\lambda} > 0$, and `Papers.arxiv_2510_02156.inv_smul_one_add_mul_transpose_eq` and `Papers.arxiv_2510_02156.inv_transpose_mul_add_smul_one_eq` establish the exact Woodbury inverse formulas with $(M^\top M + \tilde{\lambda} I_n)^{-1}$ and $(M M^\top + \tilde{\lambda} I_r)^{-1}$.

---

### 3. Block-Kernel Modes in Theorem 2.3 (`manuscript.tex`, Section 2, lines 261–302)

- **Source location**: Section 2, Theorem 2.3 and Equation (14) (lines 261–302) of `arXiv:2510.02156v2`.
- **Mathematical note**: For $x_\star = A^\dagger b$ on a consistent system $A x = b$, the error after a regularized block update satisfies $x_{t+1} - x_\star = \tilde{\lambda} (A_\tau^\top A_\tau + \tilde{\lambda} I_n)^{-1} (x_t - x_\star)$. Theorem 2.3 bounds the operator norm on $\mathbb{R}^n$ by $\tilde{\lambda} / (\lambda_{\min}^+(A_\tau^\top A_\tau) + \tilde{\lambda})$, where $\lambda_{\min}^+(A_\tau^\top A_\tau)$ is the smallest *nonzero* eigenvalue of $A_\tau^\top A_\tau$, and concludes $\mathbb{E}[\|x_t - x_\star\|_2] \le (\tilde{\lambda} / (\lambda_{\min}^{\mathrm{block}} + \tilde{\lambda}))^t \mathbb{E}[\|x_0 - x_\star\|_2]$. When a row block $A_\tau \in \mathbb{R}^{r \times n}$ has nontrivial nullspace $\ker(A_\tau) \neq \{0\}$ (in particular whenever block row count $r < n$), $\tilde{\lambda} (A_\tau^\top A_\tau + \tilde{\lambda} I_n)^{-1}$ acts as the identity on $\ker(A_\tau)$ with eigenvalue $1$ rather than $\tilde{\lambda} / (\lambda_{\min}^+(A_\tau^\top A_\tau) + \tilde{\lambda})$.
- **Lean counterexamples**: `Papers.arxiv_2510_02156.not_err_bound_rank_deficient_fin_two` (deterministic bound) and `Papers.arxiv_2510_02156.not_expected_err_bound_rank_deficient_fin_two` (one-step expectation bound under `orthogonalityPMF`) in `Papers/arxiv-2510.02156/ErrorBounds.lean`, on the consistent nonsingular ill-conditioned system $A = \mathrm{diag}(1, 10^{-3}) \in \mathbb{R}^{2 \times 2}$, $b = (1, 1)^\top$, $x_0 = 0 \in \mathrm{range}(A^\top)$, partitioned into $k = 2$ contiguous 1-row blocks with $\tilde{\lambda} = 1/2 > 0$.
- **Amended statements**:
  1. *Row-space / full-column-rank block regime*: `Papers.arxiv_2510_02156.norm_regBlockStep_sub_le_of_mem_range_transpose`, `Papers.arxiv_2510_02156.norm_regBlockStep_sub_le_of_injective`, and `Papers.arxiv_2510_02156.expected_norm_regBlockIter_sub_le_of_injective` prove the exact deterministic and expected bounds of Theorem 2.3 whenever $x_t - x_\star \in \mathrm{range}(A_\tau^\top)$ or every block $A_\tau$ has full column rank.
  2. *General arbitrary-rank blocks*: `Papers.arxiv_2510_02156.norm_proj_range_regBlockStep_sub_le` and `Papers.arxiv_2510_02156.norm_regBlockStep_sub_sq_le_pythagorean` establish the exact subspace contraction on $\mathrm{range}(A_\tau^\top)$ and Pythagorean squared-error decrease, while `Papers.arxiv_2510_02156.expected_norm_sq_regBlockIter_sub_le` and `Papers.arxiv_2510_02156.expected_norm_regBlockIter_sub_le` prove unconditional expected exponential convergence on $\mathrm{range}(A^\top)$ with strictly positive rate `expectedContractionRate` under `orthogonalityPMF` (`Papers/arxiv-2510.02156/ErrorBounds.lean`).

---

### 4. Modified Gram–Schmidt Subscripts in Flexible AB-GMRES (`manuscript.tex`, Appendix Section 5, line 684)

- **Source location**: Appendix Section 5, Algorithm 3 (Flexible AB-GMRES with ROR-BK as a preconditioner), line 684 of `arXiv:2510.02156v2`.
- **Mathematical note**: Line 684 writes the inner Arnoldi orthogonalization coefficients as $h_{i,k} = w_i^\top v_k$ instead of $h_{i,k} = v_i^\top w_k$ (equivalently $w_k^\top v_i$). At outer step $k = 2$, using $w_1^\top v_2$ fails to orthogonalize $w_2$ against $v_1$.
- **Lean counterexample**: `Papers.arxiv_2510_02156.not_orthogonal_literal_mgs_subscripts_fin_three` (`Papers/arxiv-2510.02156/FlexibleGMRESAndInit.lean`).
- **Formalized statement**: `Papers.arxiv_2510_02156.inner_sub_sum_inner_smul_eq_zero`, `Papers.arxiv_2510_02156.IsRectFlexibleArnoldi`, and `Papers.arxiv_2510_02156.IsRectFlexibleArnoldi.transpose_mul_mul` (`Vᵀ * (A * Z) = H`, `Papers/arxiv-2510.02156/FlexibleGMRESAndInit.lean`).

---

### 5. Randomized Inner Loop vs. Greedy Residual Step in Theorem 5.2 (`manuscript.tex`, Appendix Subsection 5.2, lines 661–672)

- **Source location**: Appendix Subsection 5.2, Theorem 5.2 (lines 661–672) of `arXiv:2510.02156v2`.
- **Mathematical note**: Theorem 5.2 states $\|\mathbb{E}[x_T] - x^{(\mu)}\| \le (1 - \alpha)^T \|x_0 - x^{(\mu)}\|$ with $\alpha = \sigma_{\min}^+(\bar{P})$ and $x^{(\mu)} = \arg\min_x \|A x - b\|_{\bar{W}}^2$ for $x_0 \in \mathrm{range}(A^\top)$, citing Theorem 4.1 of Goldshlager, Hu, and Lin (`arXiv:2502.00882v1`). This bound holds unconditionally for the i.i.d. $\mu$-sampled regularized block-Kaczmarz updates (including $\mu = \mathcal{P}$ from lines 192–195 and uniform block sampling) and on all consistent systems where $x^{(\mu)} = A^\dagger b$; however, on inconsistent least-squares systems ($r^{(\mu)} = b - A x^{(\mu)} \neq 0$), appending the state-dependent deterministic top-residual update of lines 201–203 introduces a nonlinear selection bias so that $x^{(\mu)}$ is no longer a fixed point of $\mathbb{E}[x_T]$.
- **Lean counterexample**: `Papers.arxiv_2510_02156.not_expected_rorBkAlgoStep_sub_le_inconsistent` (`Papers/arxiv-2510.02156/WeightedLeastSquares.lean`), on the $3 \times 1$ least-squares system $A = (1, 1, 1)^\top$, $b = (2, -1, -1)^\top$, $k = 3$ contiguous blocks, $\tilde{\lambda} = 1$, $x_0 = x^{(\mathcal{P})} = 0 \in \mathrm{range}(A^\top)$, where $\|\mathbb{E}[x_1] - x^{(\mathcal{P})}\|_2 = 1/2 > 0$.
- **Amended theorems**: `Papers.arxiv_2510_02156.norm_expected_regBlockIter_sub_weightedMinNormLS_le` and `Papers.arxiv_2510_02156.norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le` (`Papers/arxiv-2510.02156/WeightedLeastSquares.lean`) prove Theorem 5.2 in full generality for $\mu$-sampled regularized block-Kaczmarz iterations, and `Papers.arxiv_2510_02156.weightedMinNormLS_eq_minNormSol_of_consistent` establishes $x^{(\mu)} = A^\dagger b$ on consistent systems.

## Source & Attribution

- **Title**: *A fast solver for ill-conditioned linear systems using randomized stable solutions of its blocks*
- **Author(s)**: Suvendu Kar, Murugesan Venkatapathi
- **Copyright**: Copyright © 2026 Suvendu Kar, Murugesan Venkatapathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02156 (`arXiv:2510.02156v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All mathematical definitions, algorithmic update operators, lemmas, remarks, and theorems in Section 1, Section 2, and Appendix Section 5 of `arXiv:2510.02156v2` (as well as the relative error, relative residual norm, problem condition number, and dual Gram-inverse update formulas in Section 3) are formalized on Euclidean spaces (`EuclideanSpace ℝ n`), real matrices (`Matrix m n ℝ`), Moore–Penrose pseudoinverses (`Matrix.pinv`), Hermitian/singular-value spectra, and discrete probability mass functions (`PMF`). Section 3 otherwise reports empirical MATLAB timing and iteration tables on sparse and random dense benchmark matrices, and Section 4 contains concluding prose.
- **Statement notes**: See `## Formalization Notes` for documented statement and display discrepancies in `arXiv:2510.02156v2`, together with their Lean counterexamples and amended theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| §1, §1.1, §2 (lines 133–258), §3 (lines 378, 414, 466) | [`BlockRegularization.lean`](Papers/arxiv_2510_02156/BlockRegularization.lean) | Row/column extractors, minimum-norm solution $x_\star = A^\dagger b$, conditioning diagnostics, classical and block-Kaczmarz projections, uniform contiguous row-block partitions, centroid cosine matrix $C$, effective-orthogonality distribution $\mathcal{P}$ (`orthogonalityPMF`), regularized block step `regBlockStep`, top-$\lfloor m/k \rfloor$ residual selector `topResidualBlock`, ROR-BK Algorithm 2.1 (`rorBkOuterStep`, `rorBkAlgoStep`, `rorBkIter`), Lemma 2.1 (`woodbury_push_through`), and Lemma 2.2 (`rorBkIter_mem_range_transpose`). |
| §2 (lines 261–332, spectral core) | [`SpectralErrorCore.lean`](Papers/arxiv_2510_02156/SpectralErrorCore.lean) | Smallest and largest nonzero eigenvalues $\lambda_{\min}^+$ (`minPosEigenvalue`) and $\lambda_{\max}^+$ (`maxPosEigenvalue`), minimum block eigenvalue $\lambda_{\min}^{\mathrm{block}}$ (`minBlockEigenvalue`), singular-value and operator-norm identities, and damped resolvent error propagation. |
| §2, Theorem 2.3 (lines 261–302) | [`ErrorBounds.lean`](Papers/arxiv_2510_02156/ErrorBounds.lean) | Rank-deficient block counterexamples (`not_err_bound_rank_deficient_fin_two`, `not_expected_err_bound_rank_deficient_fin_two`), exact full-column-rank and row-space contraction bounds (`norm_regBlockStep_sub_le_of_injective`, `expected_norm_regBlockIter_sub_le_of_injective`), orthogonal subspace decomposition (`norm_regBlockStep_sub_sq_le_pythagorean`), and unconditional expected exponential decay on $\mathrm{range}(A^\top)$ under `orthogonalityPMF` (`expected_norm_sq_regBlockIter_sub_le`, `expected_norm_regBlockIter_sub_le`). |
| §2, Theorem 2.4 (lines 304–332) | [`GreedyAcceleration.lean`](Papers/arxiv_2510_02156/GreedyAcceleration.lean) | Zero-damping limit `tendsto_regBlockStep_nhdsWithin_zero` to $x_t + B^\dagger (b_B - B x_t)$, unregularized and finite-$\tilde{\lambda}$ two-sided spectral error sandwiches (`norm_blockKaczmarzProjStep_sub_sq_sandwich`, `norm_regBlockStep_sub_sq_sandwich`), simultaneous minimization of upper and lower error bounds by top-residual blocks (`isLeast_projStep_errBounds_of_isTopResidualBlock`, `isLeast_regStep_errBounds_of_isTopResidualBlock`), and strict outer-step contraction (`norm_rorBkOuterStep_sub_minNormSol_lt`). |
| §2, Algorithm 2.2 & Remark (lines 333–368); Appendix §5.1, Algorithm 5.1 & Remark 5.1 (lines 614–650) | [`FlexibleGMRESAndInit.lean`](Papers/arxiv_2510_02156/FlexibleGMRESAndInit.lean) | Rectangular flexible AB-GMRES preconditioned by inner ROR-BK iterations (`IsRectFlexibleArnoldi`, `fabgmresSol`), row-space invariance `fabgmresSol_mem_range_transpose`, affine minimal-residual optimality `IsRectFlexibleArnoldi.isLeast_norm_linearResidual_fabgmresSol`, recovery of $x_\star = A^\dagger b$ (`fabgmresSol_eq_minNormSol_of_isLeastSquaresSol`), row-sum initialization `initialSolution`, relative residual bound `relResidualNorm_initialSolution_le_one`, and strict singleton existence `exists_singleton_initialSolution_lt_one_of_consistent`. |
| Appendix §5.2, Theorem 5.2 (lines 651–672) | [`WeightedLeastSquares.lean`](Papers/arxiv_2510_02156/WeightedLeastSquares.lean) | Block and expected weight/projection operators $M(A_S), W(S), P(S), \bar{W}, \bar{P}$, positive definiteness of $\bar{W}$ under row-covering sampling laws (`posDef_expectedWeightMatrix`), weighted minimum-norm least-squares solution $x^{(\mu)}$ (`weightedMinNormLS`), exponential mean-error decay $\|\mathbb{E}[x_T] - x^{(\mu)}\|_2 \le (1 - \sigma_{\min}^+(\bar{P}))^T \|x_0 - x^{(\mu)}\|_2$ (`norm_expected_regBlockIter_sub_weightedMinNormLS_le`, `norm_expected_orthogonalityPMF_sub_weightedMinNormLS_le`), inconsistent greedy-step bias counterexample (`not_expected_rorBkAlgoStep_sub_le_inconsistent`), and joint overdetermined ill-conditioned benchmark (`intended_domain_ill_conditioned_benchmark`). |
