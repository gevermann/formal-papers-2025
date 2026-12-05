# Interference Minimization in Beyond-Diagonal RIS-assisted MIMO Interference Channels

Lean 4 formalization of Ignacio Santamaria, Mohammad Soleymani, Eduard Jorswieck, and Jesus Gutierrez, *Interference Minimization in Beyond-Diagonal RIS-assisted MIMO Interference Channels* (`arXiv:2503.19547v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Ignacio Santamaria, Mohammad Soleymani, Eduard Jorswieck, and Jesus Gutierrez, *Interference Minimization in Beyond-Diagonal RIS-assisted MIMO Interference Channels* (`arXiv:2503.19547v1`, `main_2column.tex`), together with formalized counterexamples and amended statements.

### 1. Unconstrained BD-RIS Rank Bound in Lemma 1 and Section V-A

- **Source location**: Section III-B, Lemma 1 (`main_2column.tex` lines 289–305) and Section V-A (line 662).
- **Statement in source**: Lemma 1 states that for a generic $K$-user MIMO-IC $(N_{T_k} \times N_{R_k}, d_k)^K$ assisted by an unconstrained $M$-element BD-RIS satisfying $M \ge \max_k(N_{T_k}, N_{R_k})$ and $M^2 \ge \sum_{l \neq k} N_{R_k} N_{T_l}$, the matrix $\boldsymbol{\Sigma} = \sum_{l \neq k} (\mathbf{G}_l^T \mathbf{G}_l^*) \otimes (\mathbf{F}_k^H \mathbf{F}_k)$ has rank $\min(M^2, \sum_{l \neq k} N_{R_k} N_{T_l})$ and an unconstrained BD-RIS $\boldsymbol{\Theta}$ can achieve $\mathrm{IL}(\boldsymbol{\Theta}) = 0$. Section V-A (line 662) applies this to a $(3 \times 3, 2)^3$ MIMO-IC with $M = 8$ ($M^2 = 64 \ge 54$), stating that $\boldsymbol{\Sigma}$ has rank $54$ and $M = 8$ suffices for $\mathrm{IL} = 0$.
- **Mathematical issue**: The operator $\boldsymbol{\Theta} \mapsto (\mathbf{F}_k \boldsymbol{\Theta} \mathbf{G}_l^H)_{l \neq k}$ factors through $\mathbf{F}_k : \mathbb{C}^M \to \mathbb{C}^{N_{R_k}}$ ($k = 1, \dots, K$) and $\mathbf{G}_l^H : \mathbb{C}^{N_{T_l}} \to \mathbb{C}^M$ ($l = 1, \dots, K$). Whenever $M < \sum_{k=1}^K N_{R_k}$ or $M < \sum_{l=1}^K N_{T_l}$, the stacked map $(a_1, \dots, a_K) \mapsto \sum_k \mathbf{F}_k^T a_k \in \mathbb{C}^M$ or $(b_1, \dots, b_K) \mapsto \sum_l \mathbf{G}_l^H b_l \in \mathbb{C}^M$ has a nontrivial kernel, producing a nonzero cross-link tuple $(\mathbf{Y}_{lk})_{l \neq k}$ satisfying $\sum_{l \neq k} \mathbf{G}_l^H \mathbf{Y}_{lk} \mathbf{F}_k = \mathbf{0}$. Consequently, $\operatorname{rank}(\boldsymbol{\Sigma}) < \sum_{l \neq k} N_{R_k} N_{T_l}$ for *every* choice of channel matrices $(\mathbf{F}_k, \mathbf{G}_l)$ when $M < \max(\sum_k N_{R_k}, \sum_l N_{T_l})$. For $(3 \times 3, 2)^3$ with $M = 8$, $\sum_{k=1}^3 N_{R_k} = 9 > 8 = M$, so $\operatorname{rank}(\boldsymbol{\Sigma}) < 54$ unconditionally.
- **Formalized counterexamples and repairs** (`Papers/arxiv_2503_19547/Unconstrained.lean`):
  - `not_surjective_stackedChannelOp_three_user_eight_elem` and `rank_bdrisGram_lt_three_user_eight_elem`: prove that for $K = 3$, $N_T = N_R = 3$, $M = 8$, and *every* $(\mathbf{F}, \mathbf{G})$, the stacked channel operator is not surjective, $\operatorname{rank}(\boldsymbol{\Sigma}) < 54$, and there exists a direct-link family $\mathbf{H}$ for which no unconstrained $\boldsymbol{\Theta} \in \mathbb{C}^{8 \times 8}$ achieves $\mathrm{IL}(\boldsymbol{\Theta}) = 0$.
  - `exists_unconstrained_bdris_zero_il_of_surjective` and `exists_unconstrained_bdris_zero_il_of_rank_eq`: state the exact sufficient condition $\operatorname{rank}(\boldsymbol{\Sigma}) = \sum_{l \neq k} N_{R_k} N_{T_l}$ (equivalently surjectivity of the stacked cross-channel operator).
  - `exists_realizable_zero_il_three_user_nine_elem` and `exists_realizable_zero_il_three_user_eight_elem_streams`: exhibit explicit full-rank realizations achieving $\mathrm{IL}(\boldsymbol{\Theta}) = 0$ for every $\mathbf{H}$ when $M = 9 = \sum_{k=1}^3 N_{R_k}$ pre-precoding, and when $M = 8 \ge 6 = \sum_{k=1}^3 d_k$ post-precoding/decoding with $d = 2$ streams ($\sum_{l \neq k} d_k d_l = 24 \le 64$).

### 2. Missing Transpose Term in the Wirtinger Gradient (Equation (7))

- **Source location**: Section III-C, Equation (7) (`main_2column.tex` line 322).
- **Statement in source**: For $J(\mathbf{Q}) = \mathrm{IL}(\mathbf{Q}\mathbf{Q}^T)$, Equation (7) writes
  $$\nabla_{\mathbf{Q}^*} J = \sum_{l \neq k} \mathbf{F}_k^H (\mathbf{F}_k \mathbf{Q}\mathbf{Q}^T \mathbf{G}_l^H + \mathbf{H}_{lk}) \mathbf{G}_l \mathbf{Q}^* = \mathbf{G}(\mathbf{Q}\mathbf{Q}^T)\mathbf{Q}^*.$$
- **Mathematical issue**: Because $\boldsymbol{\Theta}(\mathbf{Q}) = \mathbf{Q}\mathbf{Q}^T$ depends on $\mathbf{Q}$ through both $\mathbf{Q}$ and $\mathbf{Q}^T$, differentiating $J(\mathbf{Q})$ with respect to $\mathbf{Q}^*$ via the product rule yields a transposed gradient contribution:
  $$\nabla_{\mathbf{Q}^*} J = \left(\mathbf{G}(\mathbf{Q}\mathbf{Q}^T) + \mathbf{G}(\mathbf{Q}\mathbf{Q}^T)^T\right)\mathbf{Q}^*.$$
  Whenever $\mathbf{G}(\mathbf{Q}\mathbf{Q}^T)$ is not symmetric, the literal expression in Equation (7) omits $\mathbf{G}(\mathbf{Q}\mathbf{Q}^T)^T \mathbf{Q}^*$ and disagrees with the differential $dJ(\mathbf{Q})[\Delta\mathbf{Q}] = 2\,\mathrm{Re}\,\mathrm{tr}(\Delta\mathbf{Q}^H \nabla_{\mathbf{Q}^*} J)$.
- **Formalized counterexample and repair** (`Papers/arxiv_2503_19547/ManifoldAndProjection.lean`):
  - `exists_wirtingerGradPaper_fderiv_ne`: constructs a 2-user SISO channel with $M = 2$ at $\mathbf{Q} = \mathbf{I}_2$ and perturbation $\Delta\mathbf{Q} = \bigl(\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\bigr)$ where the true directional derivative `unitaryIlCostFDeriv ch 1 ΔQ` equals $2$, whereas the literal expression `wirtingerGradPaper` yields $0$.
  - `wirtingerGrad` and `hasFDerivAt_unitaryIlCost`: define the symmetrized Wirtinger gradient $(\mathbf{G}(\mathbf{Q}\mathbf{Q}^T) + \mathbf{G}(\mathbf{Q}\mathbf{Q}^T)^T)\mathbf{Q}^*$ and prove the exact real Fréchet derivative identity.

### 3. Inverse Covariance Typo in Lemma 2 (Equation (26))

- **Source location**: Section IV, Lemma 2, Equation (26) (`main_2column.tex` lines 546–568).
- **Statement in source**: The first term on the right-hand side of Equation (26) (line 550) is printed as $\ln \det(\mathbf{I}_N + \mathbf{\Upsilon}^{-1} \bar{\mathbf{\Lambda}}\bar{\mathbf{\Lambda}}^H)$, using $\mathbf{\Upsilon}^{-1}$ instead of $\bar{\mathbf{\Upsilon}}^{-1}$.
- **Mathematical issue**: With $\mathbf{\Upsilon}^{-1}$ in place of $\bar{\mathbf{\Upsilon}}^{-1}$, the inequality fails whenever $\mathbf{\Upsilon} \prec \bar{\mathbf{\Upsilon}}$ and $\mathbf{\Lambda} = \bar{\mathbf{\Lambda}} \neq \mathbf{0}$.
- **Formalized counterexample and repair** (`Papers/arxiv_2503_19547/PrecoderBoundsAndAO.lean`):
  - `logDet_quadFrac_lower_bound_counterexample_literal`: for $N = 1$, $\mathbf{\Lambda} = \bar{\mathbf{\Lambda}} = 1$, $\mathbf{\Upsilon} = 1/2$, and $\bar{\mathbf{\Upsilon}} = 1$, the left-hand side equals $\ln 3$, whereas the literal right-hand side evaluates to $\ln 3 + 1/4 > \ln 3$.
  - `logDet_quadFrac_lower_bound` and `logDet_quadFrac_lower_bound_rect`: replace $\mathbf{\Upsilon}^{-1}$ with $\bar{\mathbf{\Upsilon}}^{-1}$ in the leading right-hand side term and prove the inequality for arbitrary positive definite $\mathbf{\Upsilon}, \bar{\mathbf{\Upsilon}}$ and rectangular $\mathbf{\Lambda}, \bar{\mathbf{\Lambda}} \in \mathbb{C}^{N \times d}$, with equality at $(\mathbf{\Lambda}, \mathbf{\Upsilon}) = (\bar{\mathbf{\Lambda}}, \bar{\mathbf{\Upsilon}})$ (`logDet_quadFrac_lower_bound_self`).

### 4. Spurious User Summation and Unbound Index in Lemma 3 (Equation (27))

- **Source location**: Section IV, Lemma 3, Equation (27) (`main_2column.tex` lines 570–605).
- **Statement in source**: Equation (27) writes the linear term of the concave surrogate $\bar{r}_k$ as $2 \sum_l \mathfrak{R}\{\mathrm{tr}(\mathbf{A}_{lk} \mathbf{V}_l^H \widetilde{\mathbf{H}}_{lk}^H)\}$ with $\mathbf{A}_{lk} = \mathbf{R}_k(\bar{\mathbf{V}})\widetilde{\mathbf{H}}_{kk}\bar{\mathbf{V}}_k$ (independent of $l$), and defines $a_k$ (lines 586, 590) using $\widetilde{\mathbf{H}}_{lk}$ with an unbound index $l$ instead of $\widetilde{\mathbf{H}}_{kk}$.
- **Mathematical issue**: Applying Lemma 2 with $\mathbf{\Lambda} = \widetilde{\mathbf{H}}_{kk}\mathbf{V}_k$ and $\bar{\mathbf{\Lambda}} = \widetilde{\mathbf{H}}_{kk}\bar{\mathbf{V}}_k$ produces only the single $l = k$ linear term $2\,\mathfrak{R}\{\mathrm{tr}(\mathbf{A}_k \mathbf{V}_k^H \widetilde{\mathbf{H}}_{kk}^H)\}$ and $\widetilde{\mathbf{H}}_{kk}$ in $a_k$. Summing over all $l = 1, \dots, K$ adds spurious cross-link terms that violate $r_k \ge \bar{r}_k$ even at $\mathbf{V} = \bar{\mathbf{V}}$.
- **Formalized counterexample and repair** (`Papers/arxiv_2503_19547/PrecoderBoundsAndAO.lean`):
  - `userRateSurrogate_counterexample_literal`: for $K = 2$, $N = 1$, $\sigma^2 = 1$, $\boldsymbol{\Theta} = 0$, $\widetilde{\mathbf{H}}_{lk} = 1$, and $\mathbf{V}_l = \bar{\mathbf{V}}_l = 1$, the literal right-hand side of Equation (27) evaluates to $r_0 + 1 > r_0$.
  - `userRateSurrogate`, `userRateSurrogate_le_userRate`, `userRateSurrogate_self`, and `concaveOn_userRateSurrogate`: restrict the linear term to $l = k$ and use $\widetilde{\mathbf{H}}_{kk}$ in $a_k$, proving that $\bar{r}_k(\mathbf{V} \mid \bar{\mathbf{V}})$ is a concave lower bound on $r_k(\mathbf{V})$ satisfying $\bar{r}_k(\bar{\mathbf{V}} \mid \bar{\mathbf{V}}) = r_k(\bar{\mathbf{V}})$.

## Source & Attribution

- **Title**: *Interference Minimization in Beyond-Diagonal RIS-assisted MIMO Interference Channels*
- **Author(s)**: Ignacio Santamaria, Mohammad Soleymani, Eduard Jorswieck, Jesus Gutierrez
- **Copyright**: Copyright © 2025 Ignacio Santamaria, Mohammad Soleymani, Eduard Jorswieck, Jesus Gutierrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19547 (`arXiv:2503.19547v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical models, optimization formulations, structural decompositions, gradient and descent guarantees, closed-form projections, rate lower bounds, and alternating optimization convergence proofs in Sections II–V of `arXiv:2503.19547v1` (numerical Monte Carlo simulation plots in Section V-B–V-E are empirical experiments and outside formal theorem scope). All declarations reside in `namespace Papers.arxiv_2503_19547` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Guide

- **`Papers/arxiv_2503_19547.lean`**: Root umbrella module re-exporting all five formalization files.
- **`Papers/arxiv_2503_19547/Defs.lean`** (Section II, Section III-A, Section IV, Section V-A):
  - `sqFrobeniusNorm`: squared Frobenius norm $\|\mathbf{A}\|_F^2 = \mathrm{Re}\,\mathrm{tr}(\mathbf{A}^H\mathbf{A})$ with unitary invariance and polarization identities.
  - `IsPassiveLosslessBDRIS` and `IsSemiUnitary`: reciprocal passive lossless BD-RIS constraints $\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$, $\boldsymbol{\Theta}^H\boldsymbol{\Theta} = \mathbf{I}_M$ (Equation (4b)) and semi-unitary precoder/decoder constraints $\mathbf{U}^H\mathbf{U} = \mathbf{I}_d$.
  - `BDRISChannel`: $K$-user MIMO interference channel $(N_{T_k} \times N_{R_k}, d_k)^K$ assisted by an $M$-element BD-RIS, together with `effChannel` (Equation (1)), `postChannel` and `projectedChannel` (Equation (3)), `ilCost` (Equation (4a)), `precodedIlCost` (Equations (23) and (29)), and `deltaINR` (Equation (30)).
- **`Papers/arxiv_2503_19547/Unconstrained.lean`** (Section III-B, Lemma 1 & Remark 1):
  - `vecMat`, `unvecMat`, `vecMat_mul_mul_conjTranspose`: column-major vectorization and Roth's Kronecker identity.
  - `ilCost_eq_quadratic`: quadratic reformulation $\mathrm{IL}(\boldsymbol{\Theta}) = \mathrm{Re}\,\mathrm{tr}(\mathbf{T}) + \mathrm{Re}(\mathbf{r}^H\boldsymbol{\Sigma}\mathbf{r}) + 2\,\mathrm{Re}(\mathbf{r}^H\mathbf{s})$ (Equation (5)).
  - `stackedChannelOp`, `bdrisLinVec_mem_range`, `rank_bdrisGram_le`, `exists_unconstrained_bdris_zero_il_of_surjective`, `exists_symm_unconstrained_bdris_zero_il_of_surjective`, `exists_unconstrained_bdris_zero_il_const_antennas`, and `exists_unconstrained_bdris_zero_precoded_il_of_surjective`: exact algebraic characterization of zero interference leakage for unconstrained and symmetric unconstrained BD-RIS (Lemma 1 and Remark 1).
  - `not_surjective_stackedChannelOp_three_user_eight_elem`, `rank_bdrisGram_lt_three_user_eight_elem`, `exists_realizable_zero_il_three_user_nine_elem`, and `exists_realizable_zero_il_three_user_eight_elem_streams`: rank-deficiency analysis and sharp realizability bounds for $(3 \times 3, 2)^3$ channels.
- **`Papers/arxiv_2503_19547/ManifoldAndProjection.lean`** (Section III-C & Section III-D, Algorithms 1 & 2, Remark 2):
  - `isPassiveLosslessBDRIS_iff_exists_unitaryGroup` and `exists_unitaryGroup_ilCost_eq`: Autonne–Takagi factorization characterization $\boldsymbol{\Theta} = \mathbf{Q}\mathbf{Q}^T$ with $\mathbf{Q} \in \mathcal{U}(M)$ (Equation (6)).
  - `wirtingerGrad`, `hasFDerivAt_unitaryIlCost`, `skewTangentDir`, `riemannian_inner_eq`, `geodesicStep`, and `exists_geodesicStep_lt_of_skewTangentDir_ne_zero`: exact Wirtinger gradient, skew-Hermitian Riemannian projection (Equation (8)), unitary geodesic update (Equation (9)), and strict descent guarantee for Algorithm 1.
  - `commutationMatrix`, `symmBasisMatrix`, `regularizedSymmSol`, `regularizedSymmSol_isMin`, `unitarySymmProj`, and `sqFrobeniusNorm_sub_unitarySymmProj_le`: commutation-matrix symmetry characterization (Equations (11)–(12)), closed-form regularized QCQP solution (Equation (15)), and global Frobenius-norm optimality of the Takagi unitary projection (Remark 2, Algorithm 2).
- **`Papers/arxiv_2503_19547/GroupConnectedAndDiagonal.lean`** (Section III-E & Section III-F, Algorithm 3):
  - `groupBlockDiag`, `isPassiveLosslessBDRIS_groupBlockDiag_iff`, `ilCost_groupBlockDiag_eq_subChannel`, `groupBlockUpdate_monotone`, and `algorithm3_ilCost_converges`: group-connected block-diagonal decomposition (Equations (16)–(17)) and monotone convergence of sequential group optimization (Algorithm 3).
  - `IsUnitModulusVec`, `ilCost_diagonal_eq_quadratic`, `ilCost_diagonal_update_eq`, `diagRisOptimalCoeff`, and `ilCost_diagonal_optimal_update_le`: Hadamard-product quadratic reformulation (Equation (18)) and optimal closed-form phase update (Equations (19)–(22)) for diagonal RIS block coordinate descent.
- **`Papers/arxiv_2503_19547/PrecoderBoundsAndAO.lean`** (Section IV & Section IV-A, Lemmas 2 & 3, Algorithm 4):
  - `rxInterfCov`, `txInterfCov`, `precodedIlCost_eq_sum_rxInterfCov`, `precodedIlCost_eq_sum_txInterfCov`, `exists_min_rxInterfCov_decoders`, and `exists_min_txInterfCov_precoders`: reciprocity duality and bottom-eigenvector optimality for min-IL precoders and decoders (Equation (23)).
  - `userRate`, `logDet_quadFrac_lower_bound_rect`, `logDet_quadFrac_lower_bound`, `userRateSurrogate`, `userRateSurrogate_le_userRate`, `userRateSurrogate_self`, `concaveOn_userRateSurrogate`, and `mm_surrogate_monotone`: achievable TIN rate (Equation (24)), matrix log-determinant lower bound (Lemma 2, Equation (26)), concave MM surrogate (Lemma 3, Equation (27)), and MM sum-rate monotonicity (Equation (28)).
  - `jointMinIL_three_step_monotone` and `algorithm4_precodedIlCost_converges`: three-step descent and convergence of joint min-IL alternating optimization (Equation (29), Algorithm 4).
