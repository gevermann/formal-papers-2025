# RDD: Pareto Analysis of the Rate-Distortion-Distinguishability Trade-off

Lean 4 formalization of the mathematical framework and theoretical results of **Andriy Enttsel, Alex Marchioni, Andrea Zanellini, Mauro Mangia, Gianluca Setti, and Riccardo Rovatti**, *RDD: Pareto Analysis of the Rate-Distortion-Distinguishability Trade-off*, `arXiv:2509.24805v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in `arxiv.tex` (`arXiv:2509.24805v1`, *RDD: Pareto Analysis of the Rate-Distortion-Distinguishability Trade-off*) during Lean 4 formalization, together with their exact repairs and compiling counterexamples.

### 1. Missing factor of `1 / 2` in the rate-offset identity of Footnote 1 (`arxiv.tex:720-724`)

- **Source location**: Section V-B (*Random Component Selection*), Footnote 1 (`arxiv.tex`, lines 720–724).
- **Compiled statement**: Following the RCS rate equation (`arxiv.tex:715-716`), which defines the Random Component Selection mutual information rate at total quantization distortion $\epsilon$ across $m$ selected components ($\theta_\epsilon = \epsilon / m$) as
  $$I_\epsilon(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) = \frac{1}{2} \sum_{j \in \mathbf{m}} \log_2 \frac{\lambda^{\mathrm{ok}}_j}{\theta_\epsilon},$$
  Footnote 1 states:
  $$I_{\epsilon_2}(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) = I_{\epsilon_1}(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) - m \left( \log \frac{1}{\epsilon_1} - \log \frac{1}{\epsilon_2} \right),$$
  and writes the intermediate differential-entropy expansion (`arxiv.tex:722`) with $\epsilon^2$ in the denominator inside the logarithm ($\frac{m}{2}\log\frac{m}{2\epsilon^2\pi e} + h(\mathbf{z}^{\mathrm{ok}}) + o(1)$) and $\log$ without base subscript for base-$2$ logarithms.
- **Note**: Substituting $\theta_\epsilon = \epsilon / m$ into the RCS rate equation (`arxiv.tex:715-716`) gives
  $$I_\epsilon(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) = \frac{1}{2} \sum_{j \in \mathbf{m}} \log_2 \frac{m \lambda^{\mathrm{ok}}_j}{\epsilon} = \frac{m}{2} \log_2 \frac{m}{2 \epsilon \pi e} + h_2(\mathbf{z}^{\mathrm{ok}}),$$
  where $h_2(\mathbf{z}^{\mathrm{ok}}) = \frac{1}{2} \log_2\!\left((2 \pi e)^m \prod_{j \in \mathbf{m}} \lambda^{\mathrm{ok}}_j\right)$ is the base-$2$ differential entropy of $\mathbf{z}^{\mathrm{ok}}$. Subtracting $I_{\epsilon_1}$ from $I_{\epsilon_2}$ therefore yields a prefactor of $\frac{m}{2}$, not $m$:
  $$I_{\epsilon_2}(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) = I_{\epsilon_1}(\hat{\mathbf{x}}^{\mathrm{ok}}; \mathbf{x}^{\mathrm{ok}}) - \frac{m}{2} \left( \log_2 \frac{1}{\epsilon_1} - \log_2 \frac{1}{\epsilon_2} \right).$$
  The unhalved prefactor $m$ arises from the $\epsilon^2$ factor in the preceding display line (`arxiv.tex:722`).
- **Counterexample (`Papers.arxiv_2509_24805.footnote1_unhalved_counterexample`)**: Take $n = 1$, $m = 1$, $\lambda^{\mathrm{ok}}_0 = 1$, $\epsilon_1 = 1/4$, and $\epsilon_2 = 1/16$ (satisfying $0 < \epsilon_k$ and $\theta_{\epsilon_k} = \epsilon_k / m < \lambda^{\mathrm{ok}}_0$). By the RCS rate formula (`arxiv.tex:715-716`),
  $$I_{\epsilon_1} = \frac{1}{2}\log_2(4) = 1 \text{ bit}, \qquad I_{\epsilon_2} = \frac{1}{2}\log_2(16) = 2 \text{ bits},$$
  so $I_{\epsilon_2} - I_{\epsilon_1} = 1$. The unhalved formula gives $-(1) \cdot (\log_2 4 - \log_2 16) = 2 \ne 1$ (and in natural logarithms, $-(\ln 4 - \ln 16) = 2 \ln 2 \ne 1$).
- **Formalization**:
  - Repaired closed-form and measure-theoretic identities: `Papers.arxiv_2509_24805.rcsRateBits_sub_eq` and `Papers.arxiv_2509_24805.rateBits_rcsJointLaw_sub_eq` in [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean).
  - Compiling counterexample: `Papers.arxiv_2509_24805.footnote1_unhalved_counterexample` in [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean).

### 2. Half-open feasibility domain `[0, 1)` for normalized rate optimization (`arxiv.tex:548`)

- **Source location**: Section IV-A, constraint `0 <= xi_j <= 1` in the normalized RDD optimization problem (`arxiv.tex:548`).
- **Formalization adjustment**: While `domainHZ` and `domainHJ` in [`Defs.lean`](Papers/arxiv_2509_24805/Defs.lean) use the closed interval `Set.Icc (0 : ℝ) 1` (`0 <= xi_j <= 1`), the optimization feasible sets `rdFeasible`, `rddFeasibleZ`, `rddFeasibleJ`, `rddFeasibleZPos`, and `rddFeasibleZNeg` in [`ParetoOptimization.lean`](Papers/arxiv_2509_24805/ParetoOptimization.lean) restrict each coordinate to the half-open interval `Set.Ico (0 : ℝ) 1` (`0 <= xi_j < 1`). This keeps `Real.log (1 - xi_j)` finite and avoids the Lean `Real.log 0 = 0` junk-value convention at `xi_j = 1`, where the true information-theoretic rate diverges to `+\infty`.

### 3. Denominator index typo in softmax quantization relaxation (`arxiv.tex:816`)

- **Source location**: Section V-D (*End-to-end image compression and detection*), backward-pass softmax quantization relaxation (`arxiv.tex:816`).
- **Formalization adjustment**: In `arxiv.tex:816`, the denominator of the softmax weight for component `j` and level `k` is printed with `z_t` (`\sum_{t=0}^{L-1} e^{-|\tanh(z_t) - l_t|}`), which is a typographical index error for `z_j` (and `l_k` / `l_t`). In [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean), `softQuantizeWeight L z k` uses the scalar pre-activation `z` in both numerator and denominator (`Real.exp (-|Real.tanh z - quantizationLevel L k.1|) / ∑ t : Fin L, Real.exp (-|Real.tanh z - quantizationLevel L t.1|)`), ensuring that the weights sum to `1` (`sum_softQuantizeWeight`) and `softQuantize L z` lies in `[-1, 1]` (`softQuantize_mem_Icc`).

### 4. Unnormalized empirical DCT moment sums (`arxiv.tex:749-751`)

- **Source location**: Section V-C (*JPEG Compression and detection*), empirical DCT coefficient moment estimators (`arxiv.tex:749-751`).
- **Clarification**: In `arxiv.tex:749-751`, the empirical mean `μ_j^{ok}` and variance `λ_j^{ok}` across `N` training images of `B` blocks are written as unnormalized double sums without a `1 / (N * B)` prefactor. `empiricalMean` and `empiricalVar` in [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean) reproduce these unnormalized double sums verbatim.

## Source & Attribution

- **Title**: *RDD: Pareto Analysis of the Rate-Distortion-Distinguishability Trade-off*
- **Author(s)**: Andriy Enttsel, Alex Marchioni, Andrea Zanellini, Mauro Mangia, Gianluca Setti, Riccardo Rovatti
- **Copyright**: Copyright © 2025 Andriy Enttsel, Alex Marchioni, Andrea Zanellini, Mauro Mangia, Gianluca Setti, Riccardo Rovatti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24805 (`arXiv:2509.24805v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and analytical identities in `arxiv.tex` (`arXiv:2509.24805v1`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_24805` on canonical `EuclideanSpace ℝ (Fin n)`, `Matrix`, `ProbabilityTheory.multivariateGaussian`, and `InformationTheory` carriers.

- **Formalized mathematical content**:
  - **Section II (*Rate vs. distortion vs. distinguishability*, `arxiv.tex:137-305`)**: conditional transition density encoder operator (`encodedDensity`), mean-squared distortion (`mseDistortion`), bit-valued mutual information rate (`rateBits`, `rateBitsENN`), anomaly-agnostic distinguishability `Z` (`distinguishabilityZDensity`), anomaly-aware Jeffreys distinguishability `J` (`distinguishabilityJDensity`, `distinguishabilityJMeasure`), ROC-based detection probability `P_det` (`pDet`), and the joint rate-distortion-distinguishability optimization formulation (`arxiv.tex:286-301`).
  - **Section IV (*Gaussian framework*, `arxiv.tex:387-603`)**: Gaussian-additive channel triad and joint covariance matrices (`gaussianAdditiveTriadCov`, `gaussianAdditiveJointCov`, `gaussianAdditiveLaw`), **Lemma 1** (`arxiv.tex:425-462`) achievability and information-theoretic converse rate lower bound via Gaussian reference projection and Hadamard's determinant inequality, **Lemma 2** (`arxiv.tex:464-517`) closed-form distortion (`distortionOfXi`) and distinguishability functionals (`distinguishabilityZ`, `distinguishabilityJ`) and convexity of `Z` and `J`, white-anomaly Jensen lower bounds (`arxiv.tex:400`), optimality of Gaussian-additive encoders on `H_Z` and `H_J` (`domainHZ`, `domainHJ`), compactness of `H_Z` and `H_J`, normalized RDD optimization problems (`rdFeasible`, `rddFeasibleZ`, `rddFeasibleJ`, `rdRate`, `rddRateZ`, `rddRateJ`), Pareto monotonicity in distortion and distinguishability, and the Section IV-A disjunction decomposition into two convex branches (`rddFeasibleZPos`, `rddFeasibleZNeg`).
  - **Section V (*Numerical Evidence*, `arxiv.tex:605-840`)**: likelihood-based (LD) and Neyman–Pearson (NPD) Gaussian anomaly scores (`arxiv.tex:659`), Random Component Selection (RCS) projected covariances, zero-padded decoder, closed-form distortion (`rcsDistortion_eq`), mutual information rate invariance (`rcsRateBits_eq`), repaired rate-offset identity (`rcsRateBits_sub_eq`) and counterexample to Footnote 1 (`arxiv.tex:724`), JPEG empirical DCT moment estimators (`empiricalMean`, `empiricalVar`) and Shannon entropy rate (`empiricalShannonEntropy`), and autoencoder uniform quantization levels (`quantizationLevel`), softmax relaxation (`softQuantize`), and volume-regularized loss (`aeRegularizedLoss`).
- **Numerical experiments**: The Section V simulation curves, Pareto surface visualizations, Monte Carlo AUC plots, and MNIST/CIFAR-10 neural-network training figures are empirical numerical illustrations rather than mathematical theorems; their underlying mathematical definitions and properties are formalized in [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2509.24805.lean`](Papers/arxiv_2509_24805/) | Umbrella module re-exporting all formalization components |
| [`Defs.lean`](Papers/arxiv_2509_24805/Defs.lean) | Covariance definitions, encoder integral operator, `D`, `rateBits`, `Z`, `J`, `pDet`, Gaussian-additive laws, normalized functionals, and `domainHZ` / `domainHJ` |
| [`GaussianChannel.lean`](Papers/arxiv_2509_24805/GaussianChannel.lean) | Lemma 1 achievability and converse rate bound, Lemma 2 closed forms and convexity, and white-anomaly Jensen inequalities |
| [`ParetoOptimization.lean`](Papers/arxiv_2509_24805/ParetoOptimization.lean) | Optimality on `H_Z` and `H_J`, compactness of attainable regions, normalized RDD optimization problems, Pareto monotonicity, disjunction decomposition, and `n = 2` non-vacuity witness |
| [`Applications.lean`](Papers/arxiv_2509_24805/Applications.lean) | LD and NPD Gaussian scores, Random Component Selection distortion and rate, Footnote 1 repair and counterexample, JPEG empirical moments and Shannon entropy, and AE quantization and loss |
