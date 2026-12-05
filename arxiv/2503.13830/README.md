# Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo

Lean 4 formalization of Sohail Reddy, *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential Equation and The Karhunen–Loève Decomposition* (`arXiv:2503.13830v1`).

## Formalization Notes

1. **Exponent sign in the Matérn $\nu = 1/2$ specialization (Section 2.2, Eq. (12) in `arXiv:2503.13830v1`, `formulation.tex`, line 84)**
   - **Note**: Following the definition of the Matérn covariance kernel
     $$\mathcal{C}_M(x, y) = \frac{\sigma^2}{2^{\nu - 1}\Gamma(\nu)} (\kappa \|x - y\|)^\nu K_\nu(\kappa \|x - y\|)$$
     (Section 2.2, Eq. (11), `formulation.tex`, line 80), Eq. (12) (`formulation.tex`, line 84) states that setting $\nu = 1/2$ yields $\mathcal{C}_E(x, y) \propto \sigma^2 \exp(\kappa \|x - y\|)$ with a positive sign in the exponent. Using the identity $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}}\,e^{-z}$ and $\Gamma(1/2) = \sqrt{\pi}$, the $\nu = 1/2$ specialization is instead the decaying exponential kernel $\sigma^2 \exp(-\kappa \|x - y\|)$. When $\sigma^2 > 0$, $\kappa > 0$, and $x \neq y$, the positive-sign formula disagrees with $\mathcal{C}_M(x, y)$ and fails positive semidefiniteness on the two-point configuration $\{x, y\}$.
   - **Formalized counterexamples (`Papers/arxiv_2503_13830/Samplers.lean`)**:
     - `Papers.arxiv_2503_13830.maternCov_half_ne_source_expCov`: proves `maternCov σSq κ (1 / 2) x y ≠ σSq * Real.exp (κ * ‖x - y‖)` for any $d \in \mathbb{N}$, $\sigma^2 > 0$, $\kappa > 0$, and $x \neq y$ in `EuclideanSpace ℝ (Fin d)`.
     - `Papers.arxiv_2503_13830.expCov_positive_sign_not_posSemidef`: proves that the $2 \times 2$ Gram matrix with entries $\sigma^2 \exp(\kappa \|x_i - x_j\|)$ on two distinct points $x_0 \neq x_1$ is not `Matrix.PosSemidef`.
   - **Amended statement (`Papers/arxiv_2503_13830/Samplers.lean`)**:
     - `Papers.arxiv_2503_13830.besselK_half`: proves $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}}\,e^{-z}$ via the hyperbolic substitution $u = \sinh(t/2)$ and the half-line Gaussian integral.
     - `Papers.arxiv_2503_13830.maternCov_half`: proves `maternCov σSq κ (1 / 2) x y = σSq * Real.exp (-κ * ‖x - y‖)` for all $\sigma^2 \in \mathbb{R}$, $\kappa > 0$, and $x, y \in \text{EuclideanSpace } \mathbb{R}\ (\text{Fin } d)$.

## Source & Attribution

- **Title**: *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential Equation and The Karhunen-Loève Decomposition*
- **Author(s)**: Sohail Reddy
- **Copyright**: Copyright © 2025 Sohail Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13830 (`arXiv:2503.13830v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: Finite-dimensional Galerkin hierarchies, Karhunen–Loève and discrete SPDE Gaussian random field realizations on `EuclideanSpace ℝ ι`, Lemma 1 (coarse-level covariance law and spectral equivalence), Theorem 1 (hierarchical two-level Gaussian decomposition and covariance identity), multigrid white-noise coupling, coupled Karhunen–Loève / SPDE white-noise representations, multilevel Monte Carlo telescoping and Cauchy–Schwarz optimal sample allocation, preconditioned Crank–Nicolson (pCN) prior invariance and detailed balance (Remark 1), multilevel delayed acceptance (MLDA) two-stage detailed balance (Algorithm 1 and Remark 2), and the mixed finite element Darcy saddle-point system with a concrete two-level non-vacuity check.
- **Outside formal scope**: Infinite-dimensional Banach/Hilbert trace-class PDE regularity theory and the numerical simulation experiments in Section 5 (`results.tex`).

## Section-to-Module Mapping

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2–3 preliminaries (`formulation.tex`) | `Papers/arxiv_2503_13830/Basic.lean` | `SpectralEquiv`, `hasLaw_toEuclideanLin_multivariateGaussian`, `hasLaw_add_toEuclideanLin_of_indepFun`, `galerkinRestriction`, `galerkinProjection`, `galerkin_orthogonality`, `galerkinProjection_mul_inv_mul_transpose` |
| Section 2 (`formulation.tex`, lines 1–125) | `Papers/arxiv_2503_13830/Samplers.lean` | `hasLaw_stdCovSample`, `hasLaw_cfcSqrt_sample`, `klContinuousSample_covariance`, `hasLaw_klDiscreteSample`, `besselK_half`, `maternCov_half`, `hasLaw_spdeDiscreteSample`, `spde_kl_cov_eq` |
| Section 3 (`formulation.tex`, lines 126–334) | `Papers/arxiv_2503_13830/MultilevelDecomp.lean` | `lemma_coarse_cov_hasLaw`, `lemma_coarse_cov_spectralEquiv`, `theorem_decomp_cov_identity`, `theorem_decomp`, `theorem_decomp_of_galerkin`, `hasLaw_multigridWhiteNoise`, `hasLaw_multigridSPDESample`, `coupledKLProjection_cov_identities`, `coupledKLWhiteNoiseComplete_eq_alt`, `hasLaw_coupledKLWhiteNoise`, `hasLaw_coupledKLSPDESample` |
| Sections 4–5 (`bayes.tex`, `problem.tex`, `results.tex`) | `Papers/arxiv_2503_13830/MCMCAndDarcy.lean` | `mlmcTelescopingExpectation_eq`, `mlmcTotalCost_ge_optimal`, `hasLaw_pcnProposal_stationary`, `pcn_detailed_balance`, `mldaAcceptanceRatio_level_zero`, `mlda_two_stage_detailed_balance`, `darcySaddleMatrix_isUnit`, `darcySaddle_solve`, `twoLevel_concrete_nonvacuity` |
