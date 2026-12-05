# Total Variation Bounds in the Lindeberg Central Limit Theorem

Lean 4 formalization of N. T. Dung and H. T. P. Thao, *Total variation bounds in the Lindeberg central limit theorem* (`arXiv:2511.02391`, compiled from `EntTV.tex`).

Every definition, lemma, theorem, and corollary in the compiled source is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations inside `namespace Papers.arxiv_2511_02391`.

## Source & Attribution

- **Title**: *Total variation bounds in the Lindeberg central limit theorem*
- **Author(s)**: N. T. Dung, H. T. P. Thao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.02391 (`arXiv:2511.02391`); arXiv math.PR (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2511_02391.lean`](Papers/arxiv_2511_02391/) — Root export module re-exporting all submodules below.
- [`Papers/arxiv_2511_02391/SteinAndScore.lean`](Papers/arxiv_2511_02391/SteinAndScore.lean) — Normalized partial sums (`partialNormStd`, `partialNormSum`), leave-one-out normalized sums (`leaveOneOutStd`, `leaveOneOutSum`), total variation distance (`totalVariationDist`), Fisher information index (`fisherInfoIndex`, `standardizedFisherInfo`), uniform bounds on the normal Stein equation solution (`abs_normalSteinSol_le_sqrt_two_mul_pi`, `abs_deriv_normalSteinSol_le_four`), univariate Stein kernels (`steinKernelOfDensity`) and integration by parts on order-connected supports (`integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected`), and the leave-one-out score representation (`leaveOneOutSum_law_and_score`, `integral_sq_leaveOneOutSteinWeight_le`).
- [`Papers/arxiv_2511_02391/ConnectedSupportBound.lean`](Papers/arxiv_2511_02391/ConnectedSupportBound.lean) — Stein-solution increment bound (`abs_normalSteinSol_shift_sub_le`), truncation estimates (`integral_min_abs_mul_steinKernel_le`, `integral_min_abs_mul_integral_sq_le`), and Step 1 of Theorem 1.1 establishing the total variation bound when each density is supported on an order-connected subset of `ℝ` (`totalVariationDist_partialNormSum_le_of_ordConnected`).
- [`Papers/arxiv_2511_02391/TotalVariationBound.lean`](Papers/arxiv_2511_02391/TotalVariationBound.lean) — Step 2 of Theorem 1.1 removing the connected-support hypothesis via independent Gaussian perturbations $X_k + \delta N_k$, score-convergence passage as $\delta \to 0$, and continuous-test duality (`totalVariationDist_partialNormSum_le`).
- [`Papers/arxiv_2511_02391/LindebergEquivalence.lean`](Papers/arxiv_2511_02391/LindebergEquivalence.lean) — Equivalence between Lindeberg's condition and total variation convergence together with the Feller–Lévy condition (`lindeberg_iff_tendsto_totalVariationDist_and_feller`, Corollary 1.1).
- [`Papers/arxiv_2511_02391/ClassicalCLT.lean`](Papers/arxiv_2511_02391/ClassicalCLT.lean) — Recovery of the classical Lindeberg central limit theorem without Fisher information assumptions via Gaussian smoothing and Lévy's continuity theorem (`lindeberg_clt_of_totalVariationBound`, Corollary 1.2).
- [`Papers/arxiv_2511_02391/MainTheorems.lean`](Papers/arxiv_2511_02391/MainTheorems.lean) — Re-exports Corollaries 1.1 and 1.2 together with an explicit joint non-vacuity witness on i.i.d. Gaussian-smoothed Rademacher random variables (`exists_nonvacuous_totalVariationBound_witness`).

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2511_02391`:

| Source (`EntTV.tex`) | Lean Declaration |
|:--- |:--- |
| Eq. `(1.1)`, $b_n$ and $S_n$ | `partialNormStd`, `partialNormSum` |
| Section 1, $d_{TV}(S_n, N)$ | `totalVariationDist` |
| Section 1, $J_{st}(X)$ and $J(X)$ | `standardizedFisherInfo`, `fisherInfoIndex` |
| Theorem 1.1, Eq. `(1.6)` | `totalVariationDist_partialNormSum_le` |
| Corollary 1.1 | `lindeberg_iff_tendsto_totalVariationDist_and_feller` |
| Corollary 1.2 | `lindeberg_clt_of_totalVariationBound` |
| Lemma 2.1 | `abs_normalSteinSol_le_sqrt_two_mul_pi`, `abs_deriv_normalSteinSol_le_four`, `normalSteinSol_uniform_bounds` |
| Lemma 2.2, Eq. `(2.3)` | `leaveOneOutStd`, `leaveOneOutSum`, `leaveOneOutScoreWeight`, `leaveOneOutSteinWeight`, `leaveOneOutSum_law_and_score` |
| Definition 2.1 and Eq. `(2.5)` | `steinKernelOfDensity`, `steinKernelOfDensity_nonneg`, `integral_steinKernelOfDensity_mul_eq_variance`, `integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected` |
| Eq. `(2.6)` (Step 1 of Theorem 1.1) | `totalVariationDist_partialNormSum_le_of_ordConnected` |

## Formalization Notes

### Divergences

- **Implicit `2 ≤ n` well-definedness condition (Theorem 1.1 and Lemma 2.2)**: In the preprint, Theorem 1.1 and Lemma 2.2 are stated for $n \ge 1$, but at $n = 1$ the denominator $1 - \max_{1 \le k \le n} (\sigma_k^2 / b_n^2) = 0$ in Eq. `(1.6)` and $b_{k,n} = \sqrt{b_n^2 - \sigma_k^2} = 0$ in Lemma 2.2. The Lean formalization (`totalVariationDist_partialNormSum_le`, `totalVariationDist_partialNormSum_le_of_ordConnected`, `leaveOneOutSum_law_and_score`, and companion lemmas) makes this implicit hypothesis explicit as `hn : 2 ≤ n`.
- **Density regularity (`IsLocallyAC`)**: Where the paper assumes each $X_k$ admits an absolutely continuous density $p_k$ with finite Fisher information, the Lean formalization expresses absolute continuity via `InformationTheory.IsLocallyAC (p k)` alongside nonnegativity (`0 ≤ p k x`), unit total mass (`∫ x, p k x = 1`), and finite Fisher information (`Integrable (fun x ↦ (deriv (p k) x) ^ 2 / p k x) volume`).
- **0-based indexing**: The sequence $(X_k)$ is indexed over `ℕ` (`0, 1, 2, ...`) rather than 1-based indexing.
- **Proof adaptations**: Step 1 (`totalVariationDist_partialNormSum_le_of_ordConnected`) avoids differentiating Stein solutions for arbitrary measurable test functions by working through continuous test-function duality (Lusin's theorem), and Step 2 (`totalVariationDist_partialNormSum_le`) establishes Fisher information monotonicity under Gaussian convolution directly (`locationFisherInfo_conv_le_left`) rather than appealing to an external score-convergence theorem.
