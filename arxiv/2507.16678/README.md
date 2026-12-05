# Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography (`arXiv:2507.16678v1`)

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, variational formulations, algorithm iterations, neural operators, reconstruction metrics, and proofs in Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Luca Ratti, and Matteo Santacesaria, *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography* (`arXiv:2507.16678v1`, `arxiv_submission.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Covered**: All mathematical constructions, variational objectives, algorithms, and proofs in Sections 2–5 and the Appendix of `arXiv:2507.16678v1`:
  - Discrete tissue-fraction model, row-stochastic simplex constraint set $\Gamma$, tissue conductivity spectra matrix $\mathbf{E}$, finite-element stiffness integral averaging (`Remark 1`), and concrete `Overlap` / `No-Overlap` spectral matrices (Sections 2.1 and 5.2).
  - Complete Electrode Model (CEM) PDE weak formulation, Lax–Milgram coercivity and well-posedness, Galerkin finite-element forward map $v(\sigma)$, affine stiffness decomposition, and $C^\infty$ Fréchet differentiability (Section 2.2).
  - Frequency-difference forward operator $\Phi(F)$, perturbed measurement model $y = \Phi(F^\dagger) + \eta$, existence of constrained nonlinear least-squares minimizers on $\Gamma$, and explicit block Jacobian chain rule (Section 2.3).
  - Negative-entropy potential $\psi$ on $\Gamma$, sharp $1/N$-strong convexity with respect to the $\ell^1$ norm, Fenchel conjugate $\psi^\star$ and row-softmax inverse (`Lemma 1` and Appendix), and Kullback–Leibler proximal characterization of Entropic Mirror Descent (EMDA) steps (Section 3.1).
  - Regularized variational objective $\mathcal{J}(F)$, unconstrained indicator reformulation, existence of constrained minimizers, Gauss–Newton metric $H_k = J_\Phi(F^{(k)})^T J_\Phi(F^{(k)}) + \alpha I$, scaled proximal subproblem existence/uniqueness, EMDA sub-iterations, and Algorithm 1 (`FR-PRGN`) (Section 3.1).
  - Linear regularized Fraction Estimate (`F-EST`), trace-corrected quadratic expansion, normal equations, and unique closed-form global minimizer (Section 3.2).
  - Graph U-Net (`GU-Net`) encoder–decoder denoiser (`GCN`, ReLU, `gPool`, `gUnpool`, continuity, Lipschitz bounds), `mf-Net` unrolled iterative blocks (`Algorithm 2`), simplex-interior invariance, empirical MSE training loss, ADAM parameter rollout, relative error metrics ($\mathrm{Err}_{\sigma_i}$, $\mathrm{Err}_{f_j}$, $\overline{\mathrm{Err}}_F^K$), and end-to-end 2D unit-disk + graph witnesses (Sections 4 and 5).
- **Non-theorem empirical content**: Experimental timing/GPU benchmarks and qualitative visual comparisons on synthetic datasets in Section 5.3–5.4 are empirical numerical evaluations rather than mathematical theorems; their underlying spectral matrices, noise model, baseline hyperparameters, and error metrics are formalized.
- **Formalization notes**: Minor typographical/algebraic discrepancies and convention clarifications in `arXiv:2507.16678v1` (the omitted matrix trace in the quadratic expansion of $\mathcal{J}_{\bar{\mathbf{F}}}(\bar{\mathbf{F}})$ and the tissue-indexing / background-subtraction convention for $\bar{\mathbf{E}}$ in Section 3.2, the boundary-initialization behavior of Algorithm 1 under Lean's `Real.log 0 = 0` convention in Section 3.1, and the duplicate $+\alpha I$ term in line 2 of Algorithm 2) are documented with constructive counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_16678.lean`](Papers/arxiv_2507_16678/) | Umbrella | Re-exports all 9 formalization modules |
| [`FractionModel.lean`](Papers/arxiv_2507_16678/FractionModel.lean) | Sec. 2.1, Rem. 1, Sec. 5.2 | Measurable partitions, `fracSet`, discrete conductivity `F * E`, FE integral averaging (`Remark 1`), `Overlap` & `No-Overlap` spectra, half-disk witness |
| [`CompleteElectrodeModel.lean`](Papers/arxiv_2507_16678/CompleteElectrodeModel.lean) | Sec. 2.2 | Zero-mean electrode space $\mathcal{E}_P$, CEM weak bilinear form, Lax–Milgram well-posedness, Galerkin FEM forward map $v(\sigma)$, $C^\infty$ differentiability |
| [`FrequencyDifference.lean`](Papers/arxiv_2507_16678/FrequencyDifference.lean) | Sec. 2.2–2.3 | Frequency-difference map $\Phi(F)$, noisy model $y = \Phi(F^\dagger) + \eta$, constrained LS minimizer existence, block Jacobian chain rule, 2D unit-disk witnesses |
| [`EntropyDuality.lean`](Papers/arxiv_2507_16678/EntropyDuality.lean) | Sec. 3.1, Lem. 1, Appendix | Entropy potential $\psi$, sharp $1/N$-strong convexity wrt $\ell^1$ norm, Fenchel conjugate $\psi^\star$, row-softmax inverse (`Lemma 1`), KL proximal optimality |
| [`VariationalObjective.lean`](Papers/arxiv_2507_16678/VariationalObjective.lean) | Sec. 3.1 (Eqs. (15)–(21)) | Vectorization equivalences, regularized objective $\mathcal{J}(F)$, indicator reformulation, minimizer existence, Gauss–Newton Hessian $H_k$, scaled proximal subproblem |
| [`VariationalPRGN.lean`](Papers/arxiv_2507_16678/VariationalPRGN.lean) | Sec. 3.1, Alg. 1 | Strong/strict convexity & unique proximal minimizer, EMDA step sizes $t_\ell$, EMDA inner loop, Algorithm 1 (`FR-PRGN`), 2D unit-disk witnesses |
| [`FractionEstimate.lean`](Papers/arxiv_2507_16678/FractionEstimate.lean) | Sec. 3.2 (Eqs. (27)–(28)) | Reduced fraction assembly, trace-repaired quadratic expansion + counterexample, normal equations, unique closed-form `F-EST` minimizer |
| [`GraphUNet.lean`](Papers/arxiv_2507_16678/GraphUNet.lean) | Sec. 4.2 | Normalized adjacency $B^{-1/2} A B^{-1/2}$, `GCN`, ReLU, `gPool`, `gUnpool`, encoder–decoder `GU-Net`, continuity/Lipschitz bounds, $C_4$ witness |
| [`DeepUnfolding.lean`](Papers/arxiv_2507_16678/DeepUnfolding.lean) | Sec. 4.1, Alg. 2, Sec. 5 | Row-softmax non-idempotence & $1$-Lipschitzness, Algorithm 2 (`mf-Net`) block & $K$-block rollout, MSE loss, ADAM rollout, error metrics $\mathrm{Err}_{\sigma_i}, \mathrm{Err}_{f_j}, \overline{\mathrm{Err}}_F^K$, end-to-end 2D unit-disk witness |

## Formalization Notes

The following discrepancies and conventions were identified when formalizing Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Luca Ratti, and Matteo Santacesaria, *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography* (`arXiv:2507.16678v1`, `arxiv_submission.tex`), together with constructive counterexamples and proved repairs under standard Lean axioms.

### 1. Omitted Matrix Trace in the Quadratic Expansion of the F-EST Objective (Section 3.2, lines 520–522)

- **Source statement (`arxiv_submission.tex`, Section 3.2, lines 520–522)**: For $\bar{\mathbf{F}} \in \mathbb{R}^{N \times (T-1)}$, $\bar{\mathbf{E}} \in \mathbb{R}^{(T-1) \times M}$, $\Sigma \in \mathbb{R}^{N \times M}$, and $\lambda > 0$, the scalar objective in Eq. (27),
  $$\mathcal{J}_{\bar{\mathbf{F}}}(\bar{\mathbf{F}}) := \frac{1}{2}\|\bar{\mathbf{F}}\bar{\mathbf{E}} - \Sigma\|_2^2 + \frac{\lambda}{2}\|\bar{\mathbf{F}}\|_2^2,$$
  is expanded as
  $$\mathcal{J}_{\bar{\mathbf{F}}}(\bar{\mathbf{F}}) = \frac{1}{2}\big(\bar{\mathbf{E}}^T\bar{\mathbf{F}}^T\bar{\mathbf{F}}\bar{\mathbf{E}} - 2\Sigma^T\bar{\mathbf{F}}\bar{\mathbf{E}} + \Sigma^T\Sigma\big) + \frac{\lambda}{2}\bar{\mathbf{F}}^T\bar{\mathbf{F}}.$$
- **Note**: The matrix trace operator $\mathrm{tr}(\cdot)$ is omitted from both terms. The first parenthesized expression is an $M \times M$ matrix whereas $\bar{\mathbf{F}}^T\bar{\mathbf{F}}$ is a $(T - 1) \times (T - 1)$ matrix, so the two summands do not even have matching dimensions whenever $T - 1 \neq M$ (for example, $T = 4, M = 2$ in the paper's `No-Overlap` dataset). Even when $T - 1 = M = 2$ (as in the paper's `Overlap` dataset), the un-traced matrix expression evaluates to a non-scalar $2 \times 2$ matrix with nonzero off-diagonal entries rather than a scalar multiple of the identity.
- **Counterexample (`Papers.arxiv_2507_16678.festUntracedMatrix_overlap_ne_smul_one`)**: Taking $N = 2$, $T - 1 = M = 2$, $\lambda = 1$, $\bar{\mathbf{E}} = \mathrm{festDiffSpectra}(\mathbf{E}_{\mathrm{overlap}})$ from Section 5.2 (`overlapSpectraMatrix`), $\bar{\mathbf{F}} = I_2$, and $\Sigma = I_2$, the $(0, 1)$ off-diagonal entry of the un-traced matrix expression is $-1/2 \neq 0$, so it is not equal to $\mathcal{J}_{\bar{\mathbf{F}}}(\bar{\mathbf{F}}) I_2$.
- **Adjusted formulation (`Papers.arxiv_2507_16678.festFunctional_eq_trace`)**: Applying $\mathrm{tr}(\cdot)$ to each matrix quadratic form yields the exact scalar identity
  $$\mathcal{J}_{\bar{\mathbf{F}}}(\bar{\mathbf{F}}) = \frac{1}{2}\mathrm{tr}\big(\bar{\mathbf{E}}^T\bar{\mathbf{F}}^T\bar{\mathbf{F}}\bar{\mathbf{E}} - 2\Sigma^T\bar{\mathbf{F}}\bar{\mathbf{E}} + \Sigma^T\Sigma\big) + \frac{\lambda}{2}\mathrm{tr}(\bar{\mathbf{F}}^T\bar{\mathbf{F}}).$$

### 2. Tissue Indexing and Background Subtraction in $\bar{\mathbf{E}}$ for F-EST (Section 3.2, line 517)

- **Source statement (`arxiv_submission.tex`, Section 3.2, line 517)**: In Eq. (27), the reduced spectra matrix is written as $\bar{\mathbf{E}} = [\epsilon_2, \dots, \epsilon_M] \in \mathbb{R}^{(T-1) \times M}$, while $\Sigma \in \mathbb{R}^{N \times M}$ collects the background-shifted columns $\sigma_i - \epsilon_{i,1}$ ($i = 1, \dots, M$) and $\hat{\mathbf{F}} = [\mathbf{1}_N - \sum_{j=2}^T f_j, \bar{\mathbf{F}}]$.
- **Note**: Dimensionally, the $T - 1$ rows of $\bar{\mathbf{E}} \in \mathbb{R}^{(T-1) \times M}$ index the non-background inclusion tissues $j = 2, \dots, T$ across the $M$ frequencies $i = 1, \dots, M$ (rather than $2, \dots, M$). Moreover, substituting $f_1 = \mathbf{1}_N - \sum_{j=2}^T f_j$ into $\hat{\mathbf{F}}\mathbf{E}$ yields
  $$(\hat{\mathbf{F}}\mathbf{E})_{ni} - \epsilon_{1,i} = \sum_{j=2}^T f_{nj}(\epsilon_{j,i} - \epsilon_{1,i}),$$
  so fitting the background-shifted conductivity matrix $\Sigma_{ni} = \sigma_{ni} - \epsilon_{1,i}$ corresponds to taking the background-subtracted inclusion spectra $\bar{\mathbf{E}}_{j,i} = \epsilon_{j,i} - \epsilon_{1,i}$.
- **Formalization (`Papers.arxiv_2507_16678.festReducedSpectra`, `Papers.arxiv_2507_16678.festDiffSpectra`, `Papers.arxiv_2507_16678.festAssemble_mul_spectra_sub_bg`)**: Both the raw inclusion submatrix `festReducedSpectra` and the background-subtracted spectra matrix `festDiffSpectra` are formalized in `FractionEstimate.lean`, together with the exact elimination identity `festAssemble_mul_spectra_sub_bg`. All F-EST optimality results (`existsUnique_isMinOn_festFunctional`, etc.) are proved for an arbitrary matrix $\bar{\mathbf{E}} \in \mathbb{R}^{(T-1) \times M}$.

### 3. Boundary Initialization (`bgInitFrac`) and `Real.log 0 = 0` in Algorithm 1 (Section 3.1, Eq. (22) and Algorithm 1)

- **Source statement (`arxiv_submission.tex`, Section 3.1)**: Eq. (22) formulates the EMDA inner iteration starting from an interior point $F^{(k,0)} \in \operatorname{int}(\Gamma)$, where the log-space update $F^{(k,\ell)} = \operatorname{softmax}_r(\ln(F^{(k,\ell-1)}) - t_\ell \nabla \tilde{\mathcal{J}}(F^{(k,\ell-1)}))$ coincides with the explicit multiplicative update in Eq. (26). Immediately after Algorithm 1, the text specifies initializing the outer PRGN loop at the pure-background matrix $F^{(0)}$ with $f_1 = \mathbf{1}_N$ and $[f_2, \dots, f_T] = 0$ (which lies on the boundary $\Gamma \setminus \operatorname{int}(\Gamma)$; Section 5.2 adds a Gaussian perturbation in the numerical experiments).
- **Note**: On `fracSetInterior`, the log-space update (`emdaDualStep` / `emdaLoop`) and the explicit multiplicative update (`emdaExplicitStep` / `emdaExplicitLoop`) are identical (`Papers.arxiv_2507_16678.emdaDualStep_eq_emdaExplicitStep`) and uniquely solve the KL-proximal subproblem (`Papers.arxiv_2507_16678.emdaExplicitStep_unique_klProximal_minimizer`). At the unperturbed boundary point `bgInitFrac`, however, the two formulas diverge: the multiplicative form `emdaExplicitLoop` preserves zeros on the boundary face, whereas the log-space form `emdaLoop` evaluates $\ln(0)$, which under Lean's total `Real.log 0 = 0` convention maps the iterate into `fracSetInterior` (`Papers.arxiv_2507_16678.frPrgnIter_mem_fracSetInterior`). Both forms are formalized in `VariationalPRGN.lean` with their exact relationship on `fracSetInterior` proved explicitly.

### 4. Duplicate $+\alpha I$ Regularization Term in the Metric Update of Algorithm 2 (Section 4.2, line 602)

- **Source statement (`arxiv_submission.tex`, Algorithm 2, line 602)**: In iteration $k$ of `mf-Net`, the Gauss–Newton metric matrix is written as
  $$H_{k-1} = J_{r_\alpha}(F^{(k-1)})^T J_{r_\alpha}(F^{(k-1)}) + \alpha I,$$
  where $r_\alpha(F) = \begin{bmatrix} r(F) \\ \sqrt{\alpha}(F - \hat{F}) \end{bmatrix}$ is the augmented residual defined in Section 3.1 (line 365).
- **Note**: In Eq. (18) (Section 3.1, line 387), the paper defines
  $$H_k = J_{r_\alpha}(F^{(k)})^T J_{r_\alpha}(F^{(k)}) = J_\Phi(F^{(k)})^T J_\Phi(F^{(k)}) + \alpha I,$$
  because $J_{r_\alpha}(F) = \begin{bmatrix} J_\Phi(F) \\ \sqrt{\alpha} I \end{bmatrix}$ already contributes $J_{r_\alpha}(F)^T J_{r_\alpha}(F) = J_\Phi(F)^T J_\Phi(F) + \alpha I$. Adding a second $+\alpha I$ in line 602 of Algorithm 2 yields $J_\Phi(F^{(k-1)})^T J_\Phi(F^{(k-1)}) + 2\alpha I$, which differs from Eq. (18) whenever $\alpha \neq 0$.
- **Counterexample (`Papers.arxiv_2507_16678.alg2MetricMatrix_ne_gnMetricMatrix`)**: For any $d_{\mathrm{meas}} \ge 0$, $d_{\mathrm{param}} \ge 1$, $J \in \mathbb{R}^{d_{\mathrm{meas}} \times d_{\mathrm{param}}}$, and $\alpha \neq 0$,
  $$J_{r_\alpha}^T J_{r_\alpha} + \alpha I = J^T J + 2\alpha I \neq J^T J + \alpha I.$$
- **Adjusted formulation (`Papers.arxiv_2507_16678.augmentedJacobian_transpose_mul_self`, `Papers.arxiv_2507_16678.alg2MetricMatrix_eq_gnMetricMatrix_two_mul`)**: Omitting the extra $+\alpha I$ in Algorithm 2 recovers $H_{k-1} = J_{r_\alpha}(F^{(k-1)})^T J_{r_\alpha}(F^{(k-1)}) = J_\Phi(F^{(k-1)})^T J_\Phi(F^{(k-1)}) + \alpha I$, matching Eq. (18) and Figure 1.

## Source & Attribution

- **Title**: *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance Tomography*
- **Author(s)**: Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Luca Ratti, Matteo Santacesaria
- **Copyright**: Copyright © 2025 Giovanni S. Alberti, Damiana Lazzaro, Serena Morigi, Luca Ratti, Matteo Santacesaria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16678 (`arXiv:2507.16678v1`); DOI: https://doi.org/10.1016/j.jcp.2026.115293; Journal of Computational Physics, Volume 567, 2026, 115293
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
