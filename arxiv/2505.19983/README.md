# ICDM: Interference Cancellation Diffusion Models for Wireless Semantic Communications

Lean 4 formalization of the mathematical theory and analytical derivations of Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang, Meixia Tao, Xiaodong Xu, Wenjun Zhang, and Ping Zhang, *ICDM: Interference Cancellation Diffusion Models for Wireless Semantic Communications* (`arXiv:2505.19983v1`).

## Formalization Notes

- **Canonical carriers**: Complex baseband vectors in $\mathbb{C}^k$ and their real-imaginary embeddings in $\mathbb{R}^{2k}$ are represented using `TauCeti.complexToRealEuclidean ι : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι)`. Multivariate Gaussian laws and densities use `ProbabilityTheory.multivariateGaussian` and `TauCeti.Probability.multivariateGaussianPDFReal`.
- **Notation clarifications**:
  - In Lemma 1 (`ICDM-v1.tex:168`), the desired-signal equalizer matrix is printed as $\mathbf{W}_s$, whereas Eq. (3) and the surrounding text denote it by $\mathbf{W}_x$; both refer to `rayleighWx`.
  - In Assumption 2 and the proof of Theorem 1 (`ICDM-v1.tex:188,233`), the log-priors $\log p_{\mathbf{x}}(\mathbf{x})$ and $\log p_{\mathbf{z}}(\mathbf{z})$ around their local maxima $(\mathbf{x}^*, \mathbf{z}^*)$ are formalized via Mathlib's `StrongConcaveOn` ($-\log p$ strongly convex), matching the stationarity conditions $\nabla \log p_{\mathbf{x}}(\mathbf{x}^*) = \nabla \log p_{\mathbf{z}}(\mathbf{z}^*) = 0$ and the sign of the MAP optimality equation (Eqs. (7)–(10)).
  - In Eqs. (41) and (49) (`ICDM-v1.tex:510,608`), the leading gradient term of the $\bar{\mathbf{z}}_t$ and $\mathbf{z}_t$ updates is printed with $\mathbf{r}_\theta$, whereas Eq. (47) (`ICDM-v1.tex:547`) and Algorithm 3 (`ICDM-v1.tex:595`) specify $\mathbf{r}_\phi$; the formalization uses `jointCondGradPhi` ($\mathbf{r}_\phi$) consistently with Eq. (47) and Algorithm 3.
- **Explicit regularity and distributional details**:
  - For Proposition 1 (`posSemidef_precisionWeightMatrix_mul_W_rayleigh` and `isUnit_rayleighWn`), non-deep-fade desired channel gains (`∀ i, h_x i ≠ 0`) and nonzero noise scale (`σ ≠ 0`) are assumed explicitly so that $\mathbf{W}_n$ is invertible.
  - For Lemma 1, `lemma1_rayleigh_noise_law` equates the pushforward laws of `rayleighWz` and `rayleighWn` on isotropic Gaussian noise $\mathcal{N}(0, (\sigma^2/2)\mathbf{I}_{2k})$ directly, without separately proving that `phaseRotatedNoise` preserves the Gaussian law.

## Source & Attribution

- **Title**: *ICDM: Interference Cancellation Diffusion Models for Wireless Semantic Communications*
- **Author(s)**: Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang, Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang
- **Copyright**: Copyright © 2025 Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang, Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19983 (`arXiv:2505.19983v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, assumptions, theorems, propositions, and analytical derivations in Sections I–III of `arXiv:2505.19983v1` (Section IV evaluates neural network experiments on image datasets and contains no mathematical theorems). All proofs are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Source Section (`ICDM-v1.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A–B, Eq. (1), Lemma 1 (Eqs. (3)–(4)), Section III.B (`W_x W_xᵀ + W_z W_zᵀ`) | `Papers/arxiv_2505_19983/ChannelModel.lean` | `complexReceivedSignal`, `mmseEqualizedReal`, `rayleighWx`, `rayleighWz`, `rayleighWn`, `lemma1_rayleigh_pathwise`, `lemma1_rayleigh_noise_law`, `lemma1_awgn`, `rayleigh_gram_sum_apply` |
| Section II.B, Eq. (2), Assumptions 1–2, Theorem 1 (Eq. (5)), Proposition 1 (Eq. (18)) | `Papers/arxiv_2505_19983/MAPErrorBound.lean` | `jointChannelMatrix`, `precisionWeightMatrix`, `noiseSensitivityMatrix`, `minEigenvalue`, `posSemidef_precisionWeightMatrix_mul_W`, `map_joint_estimation_error_bound`, `map_joint_estimation_sq_error_bound`, `joint_hypotheses_inhabited_rayleigh` |
| Section III.A–B, Eqs. (24)–(38) | `Papers/arxiv_2505_19983/GuidanceGradient.lean` | `forwardDiffused`, `gradient_forward_diffusion_logPDF`, `tweedie_denoising_identity`, `jointGuidanceCov`, `marginalGuidanceCov`, `posDef_marginalGuidanceCov`, `hasGradientAt_logMarginalGuidanceLikelihood`, `surrogateGradX`, `surrogateGradZ`, `concatVec_surrogateGrad_eq_rescaled_marginalGrad` |
| Section III.C, Eqs. (39)–(49), Algorithms 2–3 | `Papers/arxiv_2505_19983/ConJPCSampler.lean` | `jointCondGradTheta`, `jointCondGradPhi`, `logSNR`, `conjpcGammaMatrix`, `isUnit_conjpcGammaMatrix_of_injective`, `isUnit_conjpcGammaMatrix_of_strictAnti`, `conjpcOptimalCoeffs`, `conjpcPredict`, `conjpcCorrect`, `conjpcStep`, `conjpcTrajectory` |
