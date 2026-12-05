# Canonical Correlation Regression with Noisy Data (`arXiv:2512.22697v1`)

Formalization in Lean 4 of Isaac Meza and Rahul Singh, *"Canonical correlation regression with
noisy data"* (`arXiv:2512.22697v1`).

## Formalization Notes

The notes below record the discrepancies identified while formalizing Isaac Meza and Rahul Singh,
*"Canonical correlation regression with noisy data"* (`arXiv:2512.22697v1`), together with the
formalized repairs and machine-checked counterexamples establishing necessity under all standing
and local hypotheses of the source preprint.

---

### 1. Conditional Disturbance Mean Under Endogeneity (`ass:var_bounded`, Lemma 3, Theorem 1)

- **Source location (`arXiv:2512.22697v1`)**: `2_model.tex:39-42`,
  `A_proofs.tex:128-134` (Lemma: Decomposition of projected mean square error), and
  `4_upper.tex:63-72`.
- **Note**: Assumption `\label{ass:var_bounded}` assumes conditional on
  $(X, W, H_X, H_W)$ that $\varepsilon_1^*, \dots, \varepsilon_n^*$ are independent with
  $\mathbb{E}[\varepsilon_i^* \mid W_i] = 0$ and
  $\mathbb{E}[(\varepsilon_i^*)^2 \mid X, W, H_X, H_W] \le \bar\sigma^2$. Because the model
  explicitly allows endogeneity ($\mathbb{E}[\varepsilon^* \mid X] \neq 0$), the marginal
  instrument-validity condition $\mathbb{E}[\varepsilon_i^* \mid W_i] = 0$ does not imply
  $\mathbb{E}[\varepsilon_i^* \mid X, W, H_X, H_W] = 0$. Consequently, the centered variance step
  in `A_proofs.tex:180-186` omits the additive conditional-mean contribution
  $\sigma_{\min}(\Delta)^{-2} \|\widetilde{U}_\ell^\top \mathbb{E}[\varepsilon^* \mid X, W, H_X, H_W]\|_2^2$.
- **Counterexample**:
  [`counterexample_nonzero_cond_mean_projected_mse`](Papers/arxiv_2512_22697/CounterexamplesUpper.lean) constructs an
  endogenous joint probability model on $\{ \pm 1 \}^{2m}$ (for every candidate constant $C > 0$)
  with fixed $W$, unconditional mean $\mathbb{E}[\varepsilon^* \mid W] = 0$, and positive-probability
  conditioning event $\{X_{\mathrm{joint}} = X\}$ under which all hypotheses of Lemma 3 and
  Theorem 1 hold (including independent bounded disturbances with positive conditional variance),
  yet the conditional projected MSE strictly exceeds $C$ times both uncentered bounds.
- **Formalized resolution**: `projected_mse_decomposition_general_mean` and
  `projected_mse_upper_bound_general_mean` (in
  [`ProjectedUpperBound.lean`](Papers/arxiv_2512_22697/ProjectedUpperBound.lean)) retain the exact projected conditional
  mean term $\|\widetilde{U}_\ell^\top \mu\|_2^2$ unconditionally, while
  `projected_mse_decomposition` and `projected_mse_upper_bound` establish the stated bounds under
  the explicit hypothesis `HasZeroMeanDisturbance` ($\mathbb{E}[\varepsilon^*] = 0$ under the
  conditional law).

---

### 2. Omitted Target Norm Radius $B^2$ in Theorems 1 and 2 (`thm:pub`, `thm:2s-ub`)

- **Source location (`arXiv:2512.22697v1`)**: `4_upper.tex:63-72` and
  `4_upper.tex:84-90` (`\label{thm:2s-ub}`; proof at `A_proofs.tex:301-338`).
- **Note**: Assumption `\label{ass:bounded_beta}` (`2_model.tex:27`) gives
  $\|\beta^*\|_2 \le B$, and the intermediate decomposition lemma (`A_proofs.tex:131`) retains the
  factor $\|\beta^*\|_2^2$ on the bias terms. However, the displayed statements of Theorem 1 and Theorem 2 omit the multiplicative factor $B^2$ from
  the bias terms of Theorem 1 and from the right-hand side of Theorem 2.
- **Counterexample**:
  [`counterexample_missing_radius_sq_projected_and_remaining_mse`](Papers/arxiv_2512_22697/CounterexamplesUpper.lean)
  exhibits an explicit $(40, 9, 41)$ PCA-2SLS perturbation satisfying `HasZeroMeanDisturbance`,
  unit-variance Rademacher disturbances, and all standing and local assumptions of Theorems 1 and 2,
  refuting every universal constant $C > 0$ simultaneously on both the unscaled Theorem 1 and
  unscaled Theorem 2 displays as $B$ grows.
- **Formalized resolution**: `projectedMSEBound`, `projected_mse_upper_bound`,
  `projected_mse_upper_bound_general_mean`
  ([`ProjectedUpperBound.lean`](Papers/arxiv_2512_22697/ProjectedUpperBound.lean)), and `remaining_mse_upper_bound`
  ([`RemainingAndComparison.lean`](Papers/arxiv_2512_22697/RemainingAndComparison.lean)) restore the homogeneous factor $B^2$
  on all $\beta^*$-dependent bias and remaining-error terms.

---

### 3. Row Truncation Dimension in Assumption `\label{ass:full-column-rank}`

- **Source location (`arXiv:2512.22697v1`)**: `A_proofs.tex:5-9` and `A_proofs.tex:217-220`.
- **Note**: `A_proofs.tex:5-9` writes the full or thin SVD $M = \widetilde{U}^\top U = Q S R^\top$
  of the untruncated empirical singular-vector overlap and defines row truncations
  $Q_\ell = E_\ell^\top Q$ and $R_k = F_k^\top R$. When ambient dimensions satisfy $n, p, q > k$
  and noise perturbs the tail singular values so that $m = \mathrm{rank}(M) > k$ (whether $M$ is
  $n \times n$ in full SVD or $\min(n, q) \times \min(n, p)$ in thin SVD), $R_k \in \mathbb{R}^{k \times m}$
  has $m > k$ columns and cannot have full column rank ($\lambda_{\min}(R_k^\top R_k) = 0$
  identically).
- **Counterexample**:
  [`counterexample_restricted_eigenvalue_high_dim_zero`](Papers/arxiv_2512_22697/CounterexamplesUpper.lean) constructs an
  explicit low-noise system in dimensions $(n, p, q, k, \ell) = (4, 3, 3, 1, 2)$ satisfying all
  standing assumptions and $\sigma_1(\widetilde{U}_\ell^\top U_k) = 1$, where both the full overlap
  ($m = 4$) and the thin overlap ($m = 3$) have $\lambda_{\min}(R_k^\top R_k) = 0$, refuting
  `HasRestrictedEigenvalue` under both ambient SVD conventions.
- **Formalized resolution**: `HasRestrictedEigenvalue` ([`Defs.lean`](Papers/arxiv_2512_22697/Defs.lean)),
  `restricted_eigenvalue_interpretation`, `variance_bound_of_restricted_eigenvalue`, and
  `projected_mse_upper_bound_of_restricted_eigenvalue`
  ([`ProjectedUpperBound.lean`](Papers/arxiv_2512_22697/ProjectedUpperBound.lean)) parameterize the inner factorization
  dimensions $q' \ge \ell$ and $p' \ge k$ of the ambient overlap matrix $Q \Sigma_M R^\top$ whose
  truncation yields $\widetilde{U}_\ell^\top U_k$, and `projected_mse_upper_bound` also holds
  directly from $0 < \sigma_k(\widetilde{U}_\ell^\top U_k)$ and $c_\ell, c_k \in (0, 1]$.

---

### 4. Conditioning Direction in Assumption `\label{ass:tilting-spectrum}` for Corollary A.1

- **Source location (`arXiv:2512.22697v1`)**: `4_upper.tex:101-105`
  and `A_proofs.tex:342-368`.
- **Note**: Assumption `\label{ass:tilting-spectrum}` states the upper-order condition
  $\kappa(A_L) / \sigma_{\min}(A_R) = O(\kappa(W) / \sigma_{\min}(X))$. In the proof of
  Corollary A.1 (`A_proofs.tex:359, 365`), however, bounding the remaining error of Theorem 2 below
  the weighting bias of Theorem 1 requires the opposite lower-order inequality
  $\kappa(W) / \sigma_{\min}(X) \lesssim \kappa(A_L) / (c \, \sigma_{\min}(A_R))$ (together with
  control of the empirical-to-oracle overlap ratio $\sigma_k(\widetilde{U}_\ell^\top U_k) /
  \sigma_k(\widetilde{U}_*^\top U_*)$).
- **Counterexample**:
  [`counterexample_well_conditioned_weights_upper_vs_lower`](Papers/arxiv_2512_22697/CounterexamplesComparison.lean) provides
  an explicit $(4, 2, 2, 1, 2)$ family with $A_L = I_2$ and $A_R = \frac{1}{2} \Sigma_* = I_1$
  satisfying `HasWellConditionedWeights X W A_L A_R 1` as $\kappa(W) \to \infty$, giving a counterexample to both
  dominance inequalities of Corollary A.1.
- **Formalized resolution**: `HasDominantWeightConditioning` ([`Defs.lean`](Papers/arxiv_2512_22697/Defs.lean)) records
  the lower-order conditioning direction, under which `projected_dominates_remaining` and
  `projected_dominates_remaining_of_subspace_gap`
  ([`RemainingAndComparison.lean`](Papers/arxiv_2512_22697/RemainingAndComparison.lean)) prove both dominance inequalities
  of Corollary A.1.

---

### 5. Left-Weight Normalization in the $\kappa(X, W)^2$ Phase Diagram (Corollary 1)

- **Source location (`arXiv:2512.22697v1`)**: `4_upper.tex:127-133`,
  `4_upper.tex:138-169`, and `A_proofs.tex:399-415`.
- **Note**: Corollary 1 displays the bias-dominated and variance-dominated threshold in terms
  of $\kappa(X, W)^2 = \sigma_{\max}(X)^2 / \sigma_{\min}(W)^2$. As noted inside the proof at
  `A_proofs.tex:411`, substituting $\kappa(X, W)^2$ for $\|A_L\|_2^2 \sigma_{\max}(X)^2$ relies on
  the CCA-scale left-weight normalization $\|A_L\|_2 \asymp \sigma_{\min}(W)^{-1}$ and does not
  hold for unnormalized weights such as PCA-2SLS or Whiten-2SLS ($A_L = I$).
- **Counterexample**:
  [`counterexample_bias_var_kappa_without_cca_scale`](Papers/arxiv_2512_22697/CounterexamplesComparison.lean) exhibits
  PCA-2SLS systems ($A_L = I_1, A_R = \Sigma_1$) satisfying all standing assumptions and Assumptions
  6--8 (`HasWellConditionedWeights`, `HasDominantWeightConditioning`, `HasLowCovariateNoiseRatio`,
  `HasLimitedWeightingBias`) that refute both the $\kappa(X, W)^2$ bias-dominated inequality and the
  $\kappa(X, W)^2$ variance-dominated inequality of Corollary 1.
- **Formalized resolution**: `bias_vs_variance_general`
  ([`RemainingAndComparison.lean`](Papers/arxiv_2512_22697/RemainingAndComparison.lean)) gives the exact general-weight
  threshold $\|A_L\|_2^2 \sigma_{\max}(X)^2$, while `bias_vs_variance_cca_scale` and
  `bias_vs_variance_exact_cca` derive the $\kappa(X, W)^2$ phase-diagram curves under explicit
  two-sided CCA normalization bounds on $\|A_L\|_2 \, \sigma_\ell(W)$.

---

### 6. Target Norm Cap and Numerator Scale Factor $\sigma_{\min}(W)^2$ in Theorem 3 (`thm:minimax-lb`)

- **Source location (`arXiv:2512.22697v1`)**: `5_lower.tex:20-36` and
  `A_proofs.tex:550-582`.
- **Note**:
  1. Over the bounded parameter set $\|\beta\|_2 \le B$, the constant
     zero estimator trivially achieves squared $\ell_2$ risk at most $B^2$, whereas the displayed
     formula in Theorem 3 omits the $\min(B^2, \cdot)$ truncation when $\sigma_\varepsilon$ is large.
  2. In the general unnormalized model (`5_lower.tex:20-36`), `A_proofs.tex:551-553` multiplies
     $W^{(0)\top} X^{(0)} \beta^{(\omega)}$ using the unweighted overlap singular values of
     $W^{(0)\top} X^{(0)}$ rather than the oracle weighted correlation $\Delta_* = \widetilde{U}_*^\top
     U_* \Sigma_*$, producing a spurious $\sigma_{\min}(W)^2$ factor in the numerator. Rescaling $W$
     in the Gaussian observation model cannot increase minimax risk when $(Y, Z_X)$ is unchanged and
     even OLS on $(Y, Z_X)$ attains MSE $r_* \sigma_\varepsilon^2 / \sigma_{\max}(X)^2$ when
     $\sigma_{\min}(X) = \sigma_{\max}(X) > 0$.
- **Counterexample**:
  [`counterexample_minimax_lb_printed_scale_and_cap`](Papers/arxiv_2512_22697/CounterexamplesComparison.lean) establishes both
  counterexamples on the exact Gaussian product observation model (`A_proofs.tex:467-472`) for every
  universal constant $C > 0$: (i) over $\|\beta\|_2 \le B$ with $r_* = 8$, `minimaxRisk` is at most
  $B^2$ while $C$ times the printed lower bound exceeds $B^2$; and (ii) over unbounded
  $\beta \in \mathbb{R}^r$ ($r \ge 1$), `minimaxRisk` is at most $r \sigma_\varepsilon^2 /
  \sigma_1(X)^2$ while rescaling $W$ makes $C$ times the printed lower bound strictly larger.
- **Formalized resolution**: `minimax_lower_bound_all_rank` and `minimax_lower_bound_rank8`
  ([`MinimaxLowerBound.lean`](Papers/arxiv_2512_22697/MinimaxLowerBound.lean)) establish the minimax lower bound with both
  `min (B ^ 2) (...)` and the exact oracle weighted correlation rate `minimaxRate r_* s₁(Δ_*) σ_ε
  σ_X`, together with the overlap reformulation `minimax_lower_bound_overlap` and the unit-scaled
  display `minimax_lower_bound_unit_scaled` under $\sigma_{\max}(X_0) = \sigma_{\min}(W_0) = 1$.

## Source & Attribution

- **Title**: *Canonical correlation regression with noisy data*
- **Author(s)**: Isaac Meza, Rahul Singh
- **Copyright**: Copyright © 2025 Isaac Meza, Rahul Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22697 (`arXiv:2512.22697v1`); arXiv econ.EM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, upper bounds, minimax lower bounds, estimator comparisons,
and counterexamples in [`Papers.arxiv_2512_22697`](Papers/arxiv_2512_22697/) are verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero external `megatheorem` axioms.

- **Formalized theory**: All mathematical assumptions, definitions, examples, lemmas, theorems,
  corollaries, remarks, and TikZ phase-diagram region characterizations in Sections 2--5 and
  Appendix A of `arXiv:2512.22697v1` (`2_model.tex`, `3_algo.tex`, `4_upper.tex`, `5_lower.tex`,
  `A_proofs.tex`), with six statement discrepancies repaired and documented alongside explicit
  counterexamples in `## Formalization Notes`.
- **Outside scope**: Section 6 (`6_simulations.tex`) and Appendix B (`B_simulations.tex`) report
  empirical Monte Carlo simulation experiments and quantile plots rather than mathematical
  theorems, and are not formalized.

## Module Map (`namespace Papers.arxiv_2512_22697`)

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2512_22697.lean`](Papers/arxiv_2512_22697/) | Root export module re-exporting all paper modules |
| [`SubspaceAndSVD.lean`](Papers/arxiv_2512_22697/SubspaceAndSVD.lean) | Moore-Penrose projectors (`colProj`, `rowProj`), `IsRankCompactSVD`, `IsTruncatedCompactSVD`, Eckart-Young & top-$r$ subspace characterizations |
| [`Defs.lean`](Papers/arxiv_2512_22697/Defs.lean) | Model assumptions (`IsBoundedMinNormTarget`, `IsIndepBoundedDisturbance`, `HasZeroMeanDisturbance`, `IsLowRankIVPair`, `HasFullSubspaceOverlap`, `HasLowNoiseToSignal`, `HasWellConditionedWeights`, `HasDominantWeightConditioning`, `HasLowCovariateNoiseRatio`, `HasLimitedWeightingBias`, `HasRestrictedEigenvalue`, `HasRankAtLeastEight`), CCR estimators (`ccrRegressor`, `ccrEstimator`), and Oracle/PCA/Whiten/CCA-2SLS identifications |
| [`DecompositionAndAlignment.lean`](Papers/arxiv_2512_22697/DecompositionAndAlignment.lean) | Lemma 1 (`lem:decomposition`), orthogonal range & Pythagorean MSE decomposition, gauge invariance, Procrustes alignment, and Lemma 2 (`lem:Vk_Ul`) |
| [`ProjectedUpperBound.lean`](Papers/arxiv_2512_22697/ProjectedUpperBound.lean) | Lemma 3, Lemma 4, Remark (`restricted_eigenvalue_interpretation`), Lemma 5, Theorem 1 (`projected_mse_upper_bound_general_mean`, `projected_mse_upper_bound`, `projected_mse_upper_bound_of_restricted_eigenvalue`), and joint non-vacuity witness (`projected_mse_upper_bound_nonvacuous`) |
| [`RemainingAndComparison.lean`](Papers/arxiv_2512_22697/RemainingAndComparison.lean) | Theorem 2 (`remaining_mse_upper_bound`), Corollary A.1 (`projected_dominates_remaining`, `projected_dominates_remaining_of_subspace_gap`), Corollary A.2 (`comparing_bias_terms`), Corollary 1 & Figure 1 (`bias_vs_variance_general`, `bias_vs_variance_cca_scale`, `bias_vs_variance_exact_cca`), Corollary 2 & Figures 2--3 (`estimator_variance_dominance_regions`, `estimator_bias_dominance_regions`) |
| [`FanoAndPacking.lean`](Papers/arxiv_2512_22697/FanoAndPacking.lean) | Squared Hilbert-norm Fano inequality with sharp $d^2/2$ constant (`lem:fano`), Gilbert-Varshamov packing for $r \ge 1$, rank-1 KL minimization (`eq:KL-foc`), and rank-bounded KL covariate bounds |
| [`GaussianIVModel.lean`](Papers/arxiv_2512_22697/GaussianIVModel.lean) | Gaussian product IV observation laws, exogenous & endogenous reduced-form Markov kernels, exact Frobenius-Euclidean KL formulas, and Mahalanobis metric triangle inequality |
| [`MinimaxPacking.lean`](Papers/arxiv_2512_22697/MinimaxPacking.lean) | `oraclePackingBeta`, `isoPackingBeta`, Parseval separation, pairwise KL bounds, and `minimax_lower_bound_of_scale` covering all $r \ge 1$ |
| [`MinimaxLowerBound.lean`](Papers/arxiv_2512_22697/MinimaxLowerBound.lean) | Theorem 3 (`minimax_lower_bound_all_rank`, `minimax_lower_bound_rank8`, `minimax_lower_bound_all_rank_unbounded`, `minimax_lower_bound_overlap`, `minimax_lower_bound_unit_scaled`), weak-alignment breakdown, and Remarks 1--2 (`minimax_rate_low_rank_simplification`, `minimax_matches_pca_variance_balanced`, `minimax_matches_cca_variance_balanced`) |
| [`CounterexampleModels.lean`](Papers/arxiv_2512_22697/CounterexampleModels.lean) | Explicit coordinate-frame, diagonal-SVD, and Boolean-product disturbance models used across counterexamples |
| [`CounterexamplesUpper.lean`](Papers/arxiv_2512_22697/CounterexamplesUpper.lean) | Counterexamples 1--3 (`counterexample_nonzero_cond_mean_projected_mse`, `counterexample_missing_radius_sq_projected_and_remaining_mse`, `counterexample_restricted_eigenvalue_high_dim_zero`) |
| [`CounterexamplesComparison.lean`](Papers/arxiv_2512_22697/CounterexamplesComparison.lean) | Counterexamples 4--6 (`counterexample_well_conditioned_weights_upper_vs_lower`, `counterexample_bias_var_kappa_without_cca_scale`, `counterexample_minimax_lb_printed_scale_and_cap`) |

## Source Correspondence

| Source Item (`arXiv:2512.22697v1`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| `ass:bounded_beta` (`2_model.tex:27`) | `IsBoundedMinNormTarget` | Formalized |
| `ass:var_bounded` (`2_model.tex:39-42`) | `IsIndepBoundedDisturbance`, `HasZeroMeanDisturbance`, `counterexample_nonzero_cond_mean_projected_mse` | Discrepancy documented & repaired in `## Formalization Notes` |
| `ass:rank` (`2_model.tex:58-61`) | `IsLowRankIVPair`, `IsRankCompactSVD` | Formalized |
| `ass:full-overlap` (`2_model.tex:85-87`) | `HasFullSubspaceOverlap` | Formalized |
| `ass:small-noise` (`2_model.tex:96-99`) | `HasLowNoiseToSignal` | Formalized |
| `ex:oracle`, `ex:pca`, `ex:whiten`, `ex:cca`, Definition (`3_algo.tex:40-100`) | `oracle_twoSLS_regressor_eq`, `pca_twoSLS_regressor_eq`, `whiten_twoSLS_regressor_eq`, `cca_twoSLS_regressor_eq`, `ccrRegressor`, `ccrEstimator` | Formalized |
| `lem:decomposition` (`A_proofs.tex:16-82`) | `piRow_add_piNull_add_piPerp`, `piNull_minNormLeastSquares_eq_zero`, `piPerp_minNormLeastSquares_eq_zero`, `mse_pythagorean_decomposition`, `ccrEstimator_mse_pythagorean_decomposition` | Formalized |
| Procrustes & `lem:Vk_Ul` (`A_proofs.tex:87-120`) | `exists_procrustes_alignment`, `procrustes_perturbation_low_noise`, `procrustes_perturbation_unconditional` | Formalized |
| Lemma: Projected MSE decomposition (`A_proofs.tex:128-188`) | `projected_mse_decomposition_general_mean`, `projected_mse_decomposition` | Centered/general forms separated (`## Formalization Notes` §1) |
| Lemma: Weighting bias bound (`A_proofs.tex:192-211`) | `weighting_bias_bound_direct`, `weighting_bias_bound_aligned`, `weighting_bias_bound_procrustes` | Formalized |
| `ass:full-column-rank`, Remark, Variance Lemma (`A_proofs.tex:217-292`) | `HasRestrictedEigenvalue`, `restricted_eigenvalue_interpretation`, `variance_bound_of_restricted_eigenvalue`, `counterexample_restricted_eigenvalue_high_dim_zero` | Factor dimensions generalized (`## Formalization Notes` §3) |
| `thm:pub` (`4_upper.tex:63-72`) | `projected_mse_upper_bound_general_mean`, `projected_mse_upper_bound`, `projected_mse_upper_bound_of_restricted_eigenvalue`, `projected_mse_upper_bound_nonvacuous` | Conditional mean & $B^2$ restored (`## Formalization Notes` §§1--3) |
| `thm:2s-ub` (`4_upper.tex:84-90`, `A_proofs.tex:299-338`) | `remaining_mse_upper_bound` | $B^2$ restored (`## Formalization Notes` §2) |
| `ass:tilting-spectrum` & `cor:projected-dominated` (`4_upper.tex:101-105`, `A_proofs.tex:342-368`) | `HasWellConditionedWeights`, `HasDominantWeightConditioning`, `projected_dominates_remaining`, `projected_dominates_remaining_of_subspace_gap`, `counterexample_well_conditioned_weights_upper_vs_lower` | Conditioning direction repaired (`## Formalization Notes` §4) |
| `ass:dominance-noise-A` & `cor:bias-AB-dominance` (`4_upper.tex:109-113`, `A_proofs.tex:372-397`) | `HasLowCovariateNoiseRatio`, `comparing_bias_terms` | Formalized |
| `ass:tilting-constant`, `cor:bias-var-dominated`, `fig:dominates` (`4_upper.tex:118-169`) | `HasLimitedWeightingBias`, `bias_vs_variance_general`, `bias_vs_variance_cca_scale`, `bias_vs_variance_exact_cca`, `counterexample_bias_var_kappa_without_cca_scale` | CCA scaling hypothesis added (`## Formalization Notes` §5) |
| `cor:estimator-dominance-region`, `fig:bias`, `fig:var` (`4_upper.tex:177-293`) | `estimator_variance_scale_identities`, `estimator_bias_scale_identities`, `estimator_variance_dominance_regions`, `estimator_bias_dominance_regions` | Formalized |
| `lem:fano`, `eq:KL-foc` (`A_proofs.tex:446-529`) | `fano_hilbert_sq_minimax_lower_bound`, `exists_gilbertVarshamov_hypercube`, `klOptCovariate_foc`, `klOptCovariate_le_of_any` | Formalized |
| `thm:minimax-lb`, `ass:rank8`, Remark (`5_lower.tex:20-36`, `A_proofs.tex:459-593`) | `minimax_lower_bound_all_rank`, `minimax_lower_bound_rank8`, `minimax_lower_bound_all_rank_unbounded`, `minimax_lower_bound_overlap`, `minimax_lower_bound_unit_scaled`, `counterexample_minimax_lb_printed_scale_and_cap` | Norm cap $B^2$ & oracle/unit scale repaired (`## Formalization Notes` §6) |
| `rem:lb-low-rank-regime`, `rem:lb-ub-match`, Weak alignment (`5_lower.tex:38-96`) | `minimax_rate_low_rank_simplification`, `minimax_matches_pca_variance_balanced`, `minimax_matches_cca_variance_balanced`, `minimax_lower_bound_weak_alignment_bounded`, `minimax_lower_bound_weak_alignment_unbounded` | Formalized |
