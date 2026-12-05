# On Approximate Representation of Fractional Brownian Motion (`arXiv:2503.04575v3`)

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Konstantin A. Rybakov's paper *On Approximate Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`, `Rybakov_arXiv_v3.tex`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`, Konstantin A. Rybakov, *On Approximate Representation of Fractional Brownian Motion*) during formalization in Lean 4.

### 1. Missing $1 / \Gamma(H + 1/2)$ Prefactor in the Formula for $k_H(t, \tau)$

- **Source location**: `Rybakov_arXiv_v3.tex`, Section 2 (*The Problem Statement*), display equation at line 106.
- **Note**: Line 106 writes the Decreusefond–Üstünel Volterra kernel as
  $$k_H(t, \tau) = a_H (t - \tau)^{H - 1/2} \, {}_2F_1\!\left(\frac{1}{2} - H, H - \frac{1}{2}, H + \frac{1}{2}, 1 - \frac{t}{\tau}\right) 1(t - \tau),$$
  omitting the normalizing factor $1 / \Gamma(H + 1/2)$. Without this factor, the formula disagrees with the operator factorization in Section 3 (Equation (7), lines 155–160, where $\mathcal{J}_{0+}^{2H}$ and $\mathcal{J}_{0+}^{1/2-H}$ supply $1 / (\Gamma(2H)\Gamma(1/2-H))$, which reduces via Pfaff's transformation to $1 / \Gamma(H + 1/2)$), as well as with the covariance identity $R_H(t, \tau) = \int_0^T k_H(t, \theta) k_H(\tau, \theta)\,d\theta$ (line 125) and the squared $L^2(\mathds{T}^2)$ norm $\|k_H\|_{L^2(\mathds{T}^2)}^2 = T^{2H+1}/(2H+1)$ (Equation (4), line 133).
- **Counterexample**: Defining $k_H^{\mathrm{lit}}(t, \tau)$ literally without $1 / \Gamma(H + 1/2)$ (`fbmKernelLiteral` in [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean)), for $H = 1/4$ and $T = 1$ we have
  $$\iint_{[0, 1]^2} k_{1/4}^{\mathrm{lit}}(t, \tau)^2 \, dt \, d\tau = \Gamma(3/4)^2 \cdot \frac{2}{3} \neq \frac{2}{3} = \frac{1^{2(1/4)+1}}{2(1/4)+1},$$
  formalized in `integral_sq_fbmKernelLiteral_ne` ([`KernelNorm.lean`](Papers/arxiv_2503_04575/KernelNorm.lean)).
- **Resolution**: [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean) defines `fbmKernel` with the required $1 / \Gamma(H + 1/2)$ prefactor:
  $$k_H(t, \tau) = \frac{a_H}{\Gamma(H + 1/2)} (t - \tau)^{H - 1/2} \, {}_2F_1\!\left(\frac{1}{2} - H, H - \frac{1}{2}, H + \frac{1}{2}, 1 - \frac{t}{\tau}\right) 1(t - \tau),$$
  under which the operator factorization (`fbmKernelOp_eq_fbmFactoredOp`), covariance identity (`integral_Icc_fbmKernel_mul_eq_fbmCov`), squared norm (`integral_sq_fbmKernel_Icc_prod`), and Theorem 1 (`fbmKernelMatrix_eq_sum`, `fbmKernelMatrix_eq_expanded`) hold identically.

### 2. Repeated Time Variable in the 2D Legendre Series Expansion of $k_H(t, \tau)$

- **Source location**: `Rybakov_arXiv_v3.tex`, Section 4 (*The Main Result*), Remark 2, line 403.
- **Note**: In the inline display for the 2D $L^2(\mathds{T}^2)$ expansion of $k_H(t, \tau)$, the second basis function is printed as $\hat{P}(j, t)$ instead of $\hat{P}(j, \tau)$. Evaluating both basis factors at $t$ omits the $\tau$-dependence of the kernel.
- **Resolution**: In accordance with Equation (5) (Section 2, line 138), [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) formalizes the 2D expansion (`hasSum_fbmKernelProdLp`) using the tensor-product Hilbert basis `hatLegendreProdHilbertBasis T hT (i, j)`, whose representative is $(t, \tau) \mapsto \hat{P}(i, t)\,\hat{P}(j, \tau)$.

## Source & Attribution

- **Title**: *On Approximate Representation of Fractional Brownian Motion*
- **Author(s)**: Konstantin A. Rybakov
- **Copyright**: Copyright © 2026 Konstantin A. Rybakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04575 (`arXiv:2503.04575v3`); DOI: https://doi.org/10.1007/s11009-025-10219-w; Methodol. Comput. Appl. Probab. 2025, 27(4), 88
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2503_04575` and are re-exported by [`Papers/arxiv-2503.04575.lean`](Papers/arxiv_2503_04575/):

- [`LegendreBasis.lean`](Papers/arxiv_2503_04575/LegendreBasis.lean) — Rising and falling factorials, normalized Legendre polynomials $\hat{P}(i, t)$ on $[0, T]$, and 1D/2D $L^2$ Hilbert bases (`hatLegendreHilbertBasis`, `hatLegendreTimeHilbertBasis`, `hatLegendreProdHilbertBasis`).
- [`PowerLegendre.lean`](Papers/arxiv_2503_04575/PowerLegendre.lean) — Legendre expansion coefficients $F_i^\alpha$ of $t^\alpha$, index and degree recurrences, Parseval identity, and Raabe–Duhamel convergence test ($\lim_{i \to \infty} i ((F_i^\alpha)^2 / (F_{i+1}^\alpha)^2 - 1) = 4\alpha + 3$).
- [`FractionalKernel.lean`](Papers/arxiv_2503_04575/FractionalKernel.lean) — Decreusefond–Üstünel kernel $k_H(t, \tau)$, $H = 1/2$ specialization, self-similarity scaling, singularity bound, and the operator factorization $\mathcal{K}_H = a_H \mathcal{J}_{0+}^{2H} \circ \mathcal{A}_{f_{1/2-H}} \circ \mathcal{J}_{0+}^{1/2-H} \circ \mathcal{A}_{f_{H-1/2}}$ ($H < 1/2$) and $\mathcal{K}_H = a_H \mathcal{J}_{0+}^1 \circ \mathcal{A}_{f_{H-1/2}} \circ \mathcal{J}_{0+}^{H-1/2} \circ \mathcal{A}_{f_{1/2-H}}$ ($H > 1/2$).
- [`SpectralMatrices.lean`](Papers/arxiv_2503_04575/SpectralMatrices.lean) — Explicit matrix representations $A^\alpha$ (multiplication by $t^\alpha$), $P^{-\beta}$ (left-sided Riemann–Liouville fractional integration, including $\beta \in (-1/2, 0)$ and $\beta = 1$), and **Theorem 1** (`fbmKernelMatrix_eq_sum`, `fbmKernelMatrix_eq_expanded`) giving explicit closed forms for $K_{ij}^H$, together with the $H = 1/2$ reduction and $T^{H+1/2}$ scaling.
- [`KernelCovariance.lean`](Papers/arxiv_2503_04575/KernelCovariance.lean) — Exact covariance identity $\int_0^T k_H(t, \theta) k_H(\tau, \theta)\,d\theta = R_H(t, \tau) = \frac{1}{2}(t^{2H} + \tau^{2H} - |t - \tau|^{2H})$ for all $H \in (0, 1)$ and $t, \tau \in [0, T]$.
- [`KernelNorm.lean`](Papers/arxiv_2503_04575/KernelNorm.lean) — Square-integrability $k_H \in L^2([0, T]^2)$ and exact squared norm $\|k_H\|_{L^2([0, T]^2)}^2 = T^{2H + 1} / (2H + 1)$, plus a counterexample showing failure without the $1/\Gamma(H + 1/2)$ prefactor.
- [`MatrixFactorization.lean`](Papers/arxiv_2503_04575/MatrixFactorization.lean) — Infinite-matrix product identities $K^H = a_H P^{-2H} A^{1/2-H} P^{-(1/2-H)} A^{H-1/2}$ ($H < 1/2$) and $K^H = a_H P^{-1} A^{H-1/2} P^{-(H-1/2)} A^{1/2-H}$ ($H > 1/2$), and $\beta = 0$ identity matrix specialization.
- [`TruncatedMatrices.lean`](Papers/arxiv_2503_04575/TruncatedMatrices.lean) — Finite $L \times L$ truncations $\bar{K}^H$ and approximate matrix products $\tilde{K}^H$ (both piecewise and extended forms for all $H \in (0, 1)$), $H = 1/2$ equality, $H = 1/4$ strict inequality witness, and $T^{2H+1}$ Frobenius norm scaling.
- [`ApproxFBM.lean`](Papers/arxiv_2503_04575/ApproxFBM.lean) — 2D $L^2([0, T]^2)$ kernel expansion and Parseval identity, orthonormal Wiener–Legendre Gaussian atoms in $L^2(\Omega, P; L^2([0, T]))$, finite-rank approximations $\tilde{B}_H$ and $\tilde{B}_H^*$, **Theorem 2** (`fbmApproxMSE_eq`, `fbmApproxMSEStar_eq`), error comparison $\varepsilon^* = \varepsilon + \|\bar{K}^H - \tilde{K}^H\|^2 \ge \varepsilon$, $T^{2H+1}$ error scaling, and canonical `Measure.infinitePi` instantiation (`exists_canonical_wienerLegendre_seq`).

Supporting reusable hypergeometric identities (${}_2F_1$, Pfaff transformations, and Euler integral representations) were added in [`PaperLib/Analysis/SpecialFunctions/Hypergeometric/Pfaff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/Pfaff.lean).

## Scope

- Every theorem and lemma is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.
- All mathematical definitions, equations, remarks, and theorems (Theorem 1 and Theorem 2) of `arXiv:2503.04575v3` are formalized. Numerical floating-point benchmark tables (Tables 1–3, generated externally via C++ `Boost.Multiprecision`) are non-theorem numerical illustrations and are not formalized.
- Two minor typographical omissions in the source LaTeX are documented with counterexamples and amended formulations in `## Formalization Notes`.
