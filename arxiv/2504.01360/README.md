# A Persistent-Homology-Based Bayesian Prior for Potential Coefficient Reconstruction in an Elliptic PDE (`arXiv:2504.01360v3`)

Formalization in Lean 4 of the mathematical definitions, constructions, propositions, algorithms, and numerical test coefficient specifications in Zhiliang Deng, Haiyang Liu, Xiaofei Guan, Zhiyuan Wang, and Xiaomei Yang, *"A persistent-homology-based Bayesian prior for potential coefficient reconstruction in an elliptic PDE"* (`arXiv:2504.01360v3`, `Stat Comput 36, 147 (2026)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Zhiliang Deng, Haiyang Liu, Xiaofei Guan, Zhiyuan Wang, and Xiaomei Yang, *"A persistent-homology-based Bayesian prior for potential coefficient reconstruction in an elliptic PDE"* (`arXiv:2504.01360v3`, `sn-article.tex`), together with machine-checked counterexamples and corrected theorems.

### 1. Trace-Class Condition $s > d / 2$ Omitted in Fractional Laplacian Prior (Eq. (14))

- **Source location**: `sn-article.tex`, Section 3 (lines 1100–1103, Eq. (14)).
- **Note**: The paper defines the fractional inverse Dirichlet Laplacian covariance operator on $L^2(\Omega)$ by
  \[
    C_0^{-\Delta} = (-\Delta)^{-s}, \quad s > 0,
  \]
  without restricting the exponent $s$. On a bounded open domain $\Omega \subset \mathbb{R}^d$, Weyl asymptotics give Dirichlet eigenvalues $\kappa_k \asymp k^{2/d}$, so $(-\Delta)^{-s}$ is of trace class on $L^2(\Omega)$ (the necessary and sufficient condition for a centered Gaussian Borel probability measure $\mathcal{N}(0, (-\Delta)^{-s})$ to exist on $L^2(\Omega)$) if and only if $s > d / 2$. In particular, for $d = 1$ and $\Omega = (a, b)$ where $\kappa_k = \bigl((k + 1)\pi / (b - a)\bigr)^2$, the operator $(-\Delta)^{-s}$ fails to be trace class whenever $0 \le s \le 1 / 2$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_01360.not_mem_traceClass_invNegLaplacianOp_of_le_half`, `Papers.arxiv_2504_01360.not_exists_isGaussian_centeredCovarianceOperator_eq_invNegLaplacianOp`, and `Papers.arxiv_2504_01360.not_exists_isGaussian_cov_invNegLaplacianOp_unitInterval` in [FractionalLaplacian.lean](Papers/arxiv_2504_01360/FractionalLaplacian.lean) prove that for $0 \le s \le 1 / 2$ on $(a, b)$ (and specifically at $s = 1 / 2$ on $(0, 1)$), `invNegLaplacianOp` has infinite nuclear norm and no Gaussian measure on $L^2(a, b)$ has covariance $(-\Delta)^{-s}$.
  - Repair: `Papers.arxiv_2504_01360.invNegLaplacianOp_intervalDomain_mem_traceClass` and `Papers.arxiv_2504_01360.invNegLaplacianGaussian` in [FractionalLaplacian.lean](Papers/arxiv_2504_01360/FractionalLaplacian.lean) establish trace-class membership and construct the centered full-support Gaussian measure on $L^2(a, b)$ under the sharp condition $s > 1 / 2$ (covering the paper's numerical choices $s = 1.5$ and $s = 1.6$).

### 2. Two-Stage Acceptance Product Inequality vs. Equality (Eq. (28))

- **Source location**: `sn-article.tex`, Section 5 (lines 1296–1299, Eq. (28)).
- **Note**: With $\varphi_a(q) = \Phi(q) + (1 - a) R(q)$, $\upsilon_1(q, q') = \min\{1, \exp(-a(R(q') - R(q)))\}$, and $\upsilon_2(q, q') = \min\{1, \exp(-\varphi_a(q') + \varphi_a(q))\}$, Eq. (28) states that the product of the two stage-wise acceptance probabilities equals the single-stage Metropolis–Hastings acceptance probability:
  \[
    \upsilon_1(q, q') \cdot \upsilon_2(q, q') = \min\left\{1, \exp\bigl(-[\Phi(q') + R(q')] + [\Phi(q) + R(q)]\bigr)\right\}.
  \]
  Because $\min(1, e^{-x}) \min(1, e^{-y}) = e^{-\max(0, x) - \max(0, y)} \le e^{-\max(0, x + y)} = \min(1, e^{-(x + y)})$, equality holds if and only if $a(R(q') - R(q))$ and $\varphi_a(q') - \varphi_a(q)$ have the same sign (both $\ge 0$ or both $\le 0$). When they have opposite signs—for example when Stage 1 penalizes an increase in $R$ while Stage 2 would accept due to a larger decrease in $\Phi$—the product $\upsilon_1 \upsilon_2$ is strictly smaller than the single-stage MH acceptance probability. Note that the two-stage delayed-acceptance kernel still satisfies detailed balance with respect to $\mu_{\mathrm{post}}$ (Christen–Fox, 2005) because $\upsilon_1$ is already symmetric/reversible with respect to $\exp(-aR)\,\mathrm{d}\mu_0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_01360.not_daStageOneAccept_mul_daStageTwoAccept_eq_standardMH` in [DelayedAcceptanceErrata.lean](Papers/arxiv_2504_01360/DelayedAcceptanceErrata.lean) exhibits $R(q) = 2|q|$, $\Phi(q) = 2(q - 1)^2$, $a = 1/2$, $q = 0$, $q' = 1$, where $\upsilon_1(0, 1)\,\upsilon_2(0, 1) = e^{-1} \ne 1 = \upsilon(0, 1)$.
  - Repair: `Papers.arxiv_2504_01360.daStageOneAccept_mul_daStageTwoAccept_le_standardMH` and `Papers.arxiv_2504_01360.daStageOneAccept_mul_daStageTwoAccept_eq_standardMH_iff` in [DelayedAcceptance.lean](Papers/arxiv_2504_01360/DelayedAcceptance.lean) establish the sharp unconditional inequality $\upsilon_1 \upsilon_2 \le \upsilon$ and exact sign-agreement equality criterion, while `Papers.arxiv_2504_01360.isReversible_daPcnKernel_gibbsPosterior` proves detailed balance of the resulting delayed-acceptance pCN kernel for all $a \in \mathbb{R}$.

### 3. Dependence of Delayed-Acceptance Screening Cost and Acceptance Rate on $a \in (0, 1]$

- **Source location**: `sn-article.tex`, Section 5 (lines 1301–1302).
- **Note**: The text states that *"for all values of $a$ in the interval $0 < a \le 1$, the computational cost and effectiveness are identical. This implies that it is sufficient to consider $a = 0$ or $a = 1$."* Whenever $R$ is non-constant, larger $a \in (0, 1]$ strictly decreases the Stage-1 acceptance probability $\upsilon_1(q, q') = \min\{1, \exp(-a(R(q') - R(q)))\}$ on uphill moves $R(q') > R(q)$, thereby strictly lowering the expected Stage-1 pass rate (which governs how frequently the expensive Stage-2 evaluation of $\Phi$ is triggered), lowering the two-stage acceptance product $\upsilon_1 \upsilon_2$, and changing the Markov transition kernel `daPcnKernel`.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_01360.not_da_cost_and_effectiveness_independent_of_a` in [DelayedAcceptanceErrata.lean](Papers/arxiv_2504_01360/DelayedAcceptanceErrata.lean) proves on $(\mathbb{R}, \mathcal{N}(0, 1))$ with $\Phi(q) = 2(q - 1)^2$ and $R(q) = 2|q|$ that $a = 1/2$ and $a = 1$ yield strictly different pointwise Stage-1 acceptance probabilities, expected Stage-1 pass probabilities under the pCN proposal, two-stage acceptance probabilities, and Markov transition kernels (extended to infinite-dimensional $L^2$ spaces in `Papers.arxiv_2504_01360.daPcnKernel_Lp_witness`).
  - Repair: `Papers.arxiv_2504_01360.daStageOneAccept_antitone_of_le` and `Papers.arxiv_2504_01360.daStageOneAccept_mul_daStageTwoAccept_antitone` in [DelayedAcceptance.lean](Papers/arxiv_2504_01360/DelayedAcceptance.lean) establish exact antitonicity in $a \ge 0$, while `Papers.arxiv_2504_01360.invariant_daPcnKernel_gibbsPosterior` proves that the target posterior $\mu_{\mathrm{post}}$ remains stationary for every $a \in \mathbb{R}$.

### 4. Rejection-Resampling Loop vs. Metropolis–Hastings Self-Stay in Algorithm 1 Step 4

- **Source location**: `sn-article.tex`, Section 5 (Algorithm 1, lines 1317–1318).
- **Note**: Steps 3–4 of Algorithm 1 read:
  > 3. Accept $\hat{q}^{(n)}$ with probability $\upsilon_1(q^{(n)}, \hat{q}^{(n)})$.
  > 4. If $\hat{q}^{(n)}$ is accepted in the last step, we accept this sample with probability $\upsilon_2(q^{(n)}, \hat{q}^{(n)})$. Otherwise, return step 2.

  In a Metropolis–Hastings kernel, rejecting a proposal at either stage must set $q^{(n)} := q^{(n-1)}$ (retaining the current state so the rejection probability mass stays on the diagonal $\delta_{q^{(n-1)}}$). Returning to Step 2 and repeatedly drawing fresh proposals until acceptance instead realizes the normalized conditional proposal kernel $q' \mapsto \upsilon_1(q, q') \upsilon_2(q, q') P(q, \mathrm{d}q') / \int \upsilon_1(q, z)\upsilon_2(q, z)\,P(q, \mathrm{d}z)$, which divides each row by a state-dependent normalization constant and alters the stationary distribution. (Also note the minor index typo $q^{(n)}$ for $q^{(n-1)}$ in Steps 3–4 when evaluating $\upsilon_1, \upsilon_2$ against the previous state.)
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2504_01360.not_invariant_alg1_resampling_twoPoint` and `Papers.arxiv_2504_01360.invariant_alg1ResamplingKernel_iff` in [DelayedAcceptanceErrata.lean](Papers/arxiv_2504_01360/DelayedAcceptanceErrata.lean) prove on a two-point state space $\{0, 1\}$ with fair prior $\mu_0 = (\frac{1}{2}, \frac{1}{2})$, $R \equiv 0$, and $\Phi = (0, \ln 2)$ that the target posterior has weights $(\frac{2}{3}, \frac{1}{3})$, whereas the literal Step 4 rejection-resampling kernel has unique stationary distribution $(\frac{3}{5}, \frac{2}{5}) \ne (\frac{2}{3}, \frac{1}{3})$.
  - Repair: `Papers.arxiv_2504_01360.alg1CorrectedKernel_reversible_and_invariant` in [DelayedAcceptanceErrata.lean](Papers/arxiv_2504_01360/DelayedAcceptanceErrata.lean) and `Papers.arxiv_2504_01360.isReversible_daPcnKernel_gibbsPosterior` in [DelayedAcceptance.lean](Papers/arxiv_2504_01360/DelayedAcceptance.lean) formalize the standard Metropolis–Hastings transition kernel setting $q^{(n)} := q^{(n-1)}$ on rejection at either stage and prove detailed balance and stationarity for $\mu_{\mathrm{post}}$.

### 5. Additional Formalization Notes

- **Omitted normalization factor $1 / Z$ in posterior Radon–Nikodym displays (Eqs. (17), (23), and (24))**: While Eq. (15) (line 1138) writes $\mathrm{d}\mu_{\mathrm{post}}/\mathrm{d}\mu_0 \propto \exp(-\Phi(q; u^\eta) - R(q))$, Eqs. (17), (23), and (24) (lines 1155, 1223, and 1227) write equality `=` without the normalizing constant $1 / Z$. All Radon–Nikodym theorems (`Papers.arxiv_2504_01360.rnDeriv_gibbsPosterior_hybrid`, `Papers.arxiv_2504_01360.hybridRegularized_wellPosed`) include the exact normalizing factor `gibbsDensity μ₀ (fun q ↦ Φ q + R q)`.
- **Outer factor $\lambda$ in 2D slice PH prior (Eq. (21), line 1201)**: Eq. (21) defines $R_{2\mathrm{d}}(q) = \lambda \bigl(\sum_i R_{1\mathrm{d}}(q^i) + \sum_j R_{1\mathrm{d}}(q_j)\bigr)$ where each $R_{1\mathrm{d}}$ already carries a factor of $\lambda$ (Eq. (19)), yielding $\lambda^2\,\mathrm{TV}_{2\mathrm{d}}(Q)$ at $\alpha \equiv 1$ (`Papers.arxiv_2504_01360.ph2DPotential_const_one_eq_mul_discreteTV2D`).
- **Endpoint overlap in Example 4 (`sn-article.tex` lines 1529–1530)**: The piecewise formula in Example 4 lists both $1.0 \le x \le 1.5$ (value $0.5$) and $1.5 \le x < 2.0$ (value $1.5$). Because $\{1.5\}$ has Lebesgue measure zero, `Papers.arxiv_2504_01360.example4Potential` agrees a.e. in $L^\infty(0, 2.5)$, and `Papers.arxiv_2504_01360.example4_overlap_point_discrepancy` records the two branch values at $x = 1.5$.
- **Mesh RMSE denominator $\sqrt{m - 1}$ (Eq. (30), line 1341)**: `Papers.arxiv_2504_01360.discreteMeshError` requires $1 < m$ for positivity of $\sqrt{m - 1}$.

## Source & Attribution

- **Title**: *A persistent-homology-based Bayesian prior for potential coefficient reconstruction in an elliptic PDE*
- **Author(s)**: Zhiliang Deng, Haiyang Liu, Xiaofei Guan, Zhiyuan Wang, Xiaomei Yang
- **Copyright**: Copyright © 2025 Zhiliang Deng, Haiyang Liu, Xiaofei Guan, Zhiyuan Wang, Xiaomei Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01360 (`arXiv:2504.01360v3`); DOI: https://doi.org/10.1007/s11222-026-10890-0; Stat Comput 36, 147 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical structures, theorems, algorithm kernels, and exact test coefficients across Sections 1–6 of `sn-article.tex`:

1. **Elliptic Forward Operator (Section 1)**: admissible potential class $K$ (Eq. (2)), clamping onto $[c_0, c_1]$, weak Dirichlet solutions of $-\Delta u + q u = f$ (Eq. (1)) on bounded open $\Omega \subset \mathbb{R}^d$ ($d \le 3$), uniform $L^\infty(\Omega)$ solution bounds, interior continuity of the precise representative, and global $L^2(\Omega) \to H^1_0(\Omega)$ and pointwise observation (Eq. (3)) Lipschitz stability.
2. **1D Path Persistence & Spline Bridge (Section 2)**: tie-broken Elder-rule vertex pairing, the degree-$0$ Betti/barcode identity, the unconditional persistence–total variation identity $\|q\|_{\mathrm{per}} + \mathrm{range}(q) = \mathrm{TV}_{\mathrm{disc}}(q)$, equivalence between piecewise-linear spline sublevel filtrations and max-extension path filtrations (Section 2 Remark), and a discontinuous $L^\infty(0, 1)$ witness.
3. **Bayesian Formulation & Gaussian Priors (Section 3)**: Mahalanobis data misfit $\Phi(q; u^\eta)$, whitened Euclidean norm identity, Stuart Bayesian well-posedness, multivariate Gaussian regular conditional distributions, trace-class squared exponential ($C_0^{\exp}$, Eq. (12)) and 1D periodic squared exponential ($C_0^{\mathrm{per}}$, Eq. (13)) covariance operators, Dirichlet Laplacian spectral decomposition, and fractional inverse Laplacian covariance $C_0^{-\Delta} = (-\Delta)^{-s}$ (Eq. (14)) for $s > d / 2$ (alongside a counterexample for $0 \le s \le 1 / 2$ in 1D; see `## Formalization Notes`).
4. **TV-Gaussian and PH-Gaussian Hybrid Priors (Section 4)**: hybrid Gibbs prior chaining (Eq. (15)), normalized Radon–Nikodym derivatives, $H^1(\Omega)$ multi-index sum norm equivalence, TV-Gaussian well-posedness (Eqs. (16)–(17)), 1D and 2D slice persistent-homology regularizers $R_{1\mathrm{d}}$ and $R_{2\mathrm{d}}$ (Eqs. (19)–(21)), uniform Strategy II bounds, exact TV reductions at $\alpha \equiv 1$, Borel measurability, continuum $H^1(a, b)$ node-evaluation and $L^2(a, b)$ cell-average sampling, and end-to-end elliptic PDE posterior well-posedness (Eqs. (23)–(24)).
5. **Delayed-Acceptance pCN MCMC (Section 5, Algorithm 1)**: two-stage acceptance probabilities (Eqs. (25)–(27)), sharp Eq. (28) upper bound and sign-agreement equality criterion, $a$-monotonicity, $a = 0$ reduction to single-stage pCN, detailed balance, stationarity, and shift invariance of the Markov chain law, plus counterexamples and repairs for the Eq. (28) equality claim, $a$-independence claim, and Algorithm 1 Step 4 rejection-resampling loop (see `## Formalization Notes`).
6. **Numerical Experiment Setup & Test Potentials (Section 6)**: relative Gaussian noise model (Eq. (29)), discrete mesh RMSE error (Eq. (30)), burn-in and lag-$5$ thinning schedule, truncated Weierstrass/$\arctan$ construction (`example5`), positive exponential transform $q = \exp(g)$, and exact $L^\infty(\Omega)$ admissibility proofs for all seven 1D and 2D test potentials (Examples 1–7). Empirical Monte Carlo runtime tables and numerical trajectory/reconstruction figures (Table 1, Figures 1–5) are simulation outputs rather than mathematical statements and lie outside the formalization scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2504.01360.lean](Papers/arxiv_2504_01360/) | Top-level umbrella re-exporting all formalization modules |
| [EllipticForward.lean](Papers/arxiv_2504_01360/EllipticForward.lean) | Admissible set $K$, weak Dirichlet problem $-\Delta u + q u = f$, $L^\infty$ bounds, and Lipschitz stability |
| [MahalanobisMisfit.lean](Papers/arxiv_2504_01360/MahalanobisMisfit.lean) | Mahalanobis misfit $\Phi$, Stuart well-posedness, and regular conditional posterior kernels |
| [SqExpGaussian.lean](Papers/arxiv_2504_01360/SqExpGaussian.lean) | Compact-closure integral bridge and trace-class $C_0^{\exp}$ / $C_0^{\mathrm{per}}$ Gaussian priors |
| [FractionalLaplacian.lean](Papers/arxiv_2504_01360/FractionalLaplacian.lean) | Dirichlet Laplacian spectrum, $(-\Delta)^{-s}$ Gaussian prior ($s > 1 / 2$), and $0 \le s \le 1 / 2$ refutation |
| [TVPrior.lean](Papers/arxiv_2504_01360/TVPrior.lean) | Hybrid Gibbs chaining, $H^1(\Omega)$ norm equivalence, and TV-Gaussian Bayesian well-posedness |
| [DelayedAcceptance.lean](Papers/arxiv_2504_01360/DelayedAcceptance.lean) | Two-stage Delayed-Acceptance pCN kernel, sharp Eq. (28) bounds, reversibility, and shift invariance |
| [DelayedAcceptanceErrata.lean](Papers/arxiv_2504_01360/DelayedAcceptanceErrata.lean) | Continuum/$L^2$ witnesses and counterexamples/repairs for Section 5 formalization notes 2–4 |
| [PHRegularizer.lean](Papers/arxiv_2504_01360/PHRegularizer.lean) | 1D/2D PH regularizers $R_{1\mathrm{d}}$, $R_{2\mathrm{d}}$, Strategy II bounds, TV reductions, and measurability |
| [HybridPosterior.lean](Papers/arxiv_2504_01360/HybridPosterior.lean) | Continuum sampling maps, hybrid posterior well-posedness, DA-pCN stationarity, and $L^2(0, 1)$ PDE witness |
| [InversePotentialExamples.lean](Papers/arxiv_2504_01360/InversePotentialExamples.lean) | Section 2 Remark filtration equivalence, discontinuous witness, Section 6 setup, and Examples 1–7 |
