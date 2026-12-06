# Formalization of *Riemannian curvature of gaussian distribution in dual coordinate system* (`arXiv:2507.08141v1`)

This directory contains a Lean 4 formalization of `arXiv:2507.08141v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All Section 2 coordinate transition diffeomorphisms, Jacobians, degree-$\le 2$ polynomial score
representations, centered Gaussian moment identities, and Section 3 dual Fisher information metric,
determinant, positive-definiteness, and inverse matrix theorems (Theorems 2 and 3) are
formalized verbatim. An untransposed inverse-Jacobian typo in the printed dual score basis of
Section 2.2 (Theorem 1, `Manuscript.tex:468–475`) is documented with both a compiled refutation of
the literal printed pair and the exact chain-rule dual score basis. In Section 4, the nonzero
torsion claim (Theorem 4, `Manuscript.tex:876–884`) and the printed rational
curvature and scalar-curvature formulas (Theorem 5, `Manuscript.tex:986–1008`) do not hold on the
Gaussian statistical manifold; we formalize compiled disproofs of those literal statements under
all standing hypotheses alongside the exact dual $\alpha = 1$ connection $\nabla^{(1)}$ (torsion
$0$, curvature $0$, non-zero Amari–Chentsov cubic form) and the Fisher Levi-Civita connection
$\nabla^{(0)}$ (constant scalar curvature $-1$ and normalized Gaussian/scalar curvature $-1/2$).
See `## Formalization Notes` below for detailed derivations.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2507.08141v1`)

This document records mathematical statement discrepancies encountered while formalizing
Prosper Rosaire Mama Assandje, Joseph Dongho, and Thomas Bouetou Bouetou,
*"Riemannian curvature of gaussian distribution in dual coordinate system"* (`arXiv:2507.08141v1`,
`Manuscript.tex`) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All Section 2 coordinate transition maps, Jacobians, polynomial score representations, natural
Fisher metric entries, and Section 3 dual Fisher metric, determinant, and inverse Fisher matrix
formulas (Theorems 2 and 3) hold verbatim as stated in `Manuscript.tex`. Items 1–3 below
document one chain-rule transpose typo in Section 2.2 and two Section 4 tensor-index
discrepancies, each paired with a compiled Lean 4 counterexample/refutation theorem on the
intended Gaussian parameter domain (`0 < σ`, `ξ₁² < ξ₂`) and the corresponding exact theorems;
item 4 documents the benign sample-space notation cleanup and verifies Theorem 3's determinant
directly against `Manuscript.tex`.

---

### 1. Dual Score Basis Formula (`Manuscript.tex:468–475`, Theorem 1)

- **Source statement (`Manuscript.tex:468–475`, `arXiv:2507.08141v1`)**: States that the score basis
  of $T_\theta S$ in the dual coordinate system $\xi = (\mu, \mu^2 + \sigma^2)$ is
  $$\left\{\frac{x - \mu}{\sigma^2},\; \frac{(x - \mu)^2}{2\sigma^4} - \frac{\mu(x - \mu)}{\sigma^3} - \frac{1}{2\sigma^2}\right\}.$$
- **Derivation note (`Manuscript.tex:489–508`)**: On line 495, the inverse Jacobian matrix
  $$J_M^{-1} = (\bar{\mathcal{B}}^i_\alpha) = \begin{pmatrix} 1 & 0 \\ -\mu/\sigma & 1/(2\sigma) \end{pmatrix}$$
  is multiplied on the left of the column vector $(\partial_\mu l, \partial_\sigma l)^\top$ without
  transposition. By the coordinate chain rule
  $\partial_{\xi_\alpha} l = \sum_i \bar{\mathcal{B}}^i_\alpha \partial_{\theta_i} l$ (used on
  `Manuscript.tex:758` in the proof of Theorem 2), the columns of $J_M^{-1}$ give
  $$\partial_{\xi_1} l(x, \xi) = \frac{x - \mu}{\sigma^2} + \frac{\mu}{\sigma^2} - \frac{\mu(x - \mu)^2}{\sigma^4}, \qquad \partial_{\xi_2} l(x, \xi) = \frac{(x - \mu)^2}{2\sigma^4} - \frac{1}{2\sigma^2}.$$
  At $(\mu, \sigma) = (1, 1)$ (`Papers.arxiv_2507_08141.shiftedGaussianTheta`) and $x = 1$,
  $\{\partial_{\xi_1} l, \partial_{\xi_2} l\} = \{1, -1/2\}$, whereas the printed pair evaluates to
  $\{0, -1/2\}$.
- **Lean 4 declarations**:
  - Compiled refutation: `Papers.arxiv_2507_08141.not_literal_dualScoreBasis`
  - Exact chain-rule and component theorems:
    `Papers.arxiv_2507_08141.partialDualLogLikelihood_eq_sum_invJacobian`,
    `Papers.arxiv_2507_08141.partialDualLogLikelihood_zero`,
    `Papers.arxiv_2507_08141.partialDualLogLikelihood_one`

---

### 2. Torsion of the Dual $\alpha = 1$ Connection (`Manuscript.tex:876–884`, Theorem 4)

- **Source statement (`Manuscript.tex:876–884`, `arXiv:2507.08141v1`)**: Asserts that the torsion
  tensor $T^\gamma_{\alpha\beta}(\xi)$ of Amari's $\alpha = 1$ affine connection $\nabla^{(1)}$ in
  the dual coordinate system $\xi = (\mu, \mu^2 + \sigma^2)$ is non-zero.
- **Mathematical analysis (`Manuscript.tex:584–606`, `895–982`)**:
  1. By Eq. (6) (`Manuscript.tex:584`), the covariant Christoffel symbols of $\nabla^{(1)}$
     in $\xi$-coordinates are
     $\Gamma^{(1)}_{\alpha\beta\gamma}(\xi) = \mathbb{E}[\partial_{\xi_\alpha}\partial_{\xi_\beta} l(x, \xi) \cdot \partial_{\xi_\gamma} l(x, \xi)]$.
     Because mixed second partial derivatives of $l(x, \xi)$ commute on $\Xi = \{\xi_1^2 < \xi_2\}$
     (`Papers.arxiv_2507_08141.secondPartialDualLogLikelihood_symm`), $\Gamma^{(1)}_{\alpha\beta\gamma}(\xi)$
     is symmetric in $(\alpha, \beta)$, so the torsion tensor
     $T^{(1)\gamma}_{\alpha\beta}(\xi) = \Gamma^{(1)\gamma}_{\alpha\beta}(\xi) - \Gamma^{(1)\gamma}_{\beta\alpha}(\xi)$
     defined by Eq. (7) (`Manuscript.tex:604`) vanishes identically across $\Xi$.
  2. In `Manuscript.tex:895–982`, the calculation evaluates the purely tensorial contraction
     $\tilde{\Gamma}_{\alpha\beta\gamma}(\xi) = \sum_{i,j,k} \bar{\mathcal{B}}^i_\alpha \bar{\mathcal{B}}^j_\beta \bar{\mathcal{B}}^k_\gamma \Gamma^{(1)}_{ijk}(\theta)$
     (omitting the coordinate-transformation derivative term
     $\sum_{i,k} (\partial_{\xi_\alpha}\bar{\mathcal{B}}^i_\beta)\bar{\mathcal{B}}^k_\gamma g_{ik}(\theta)$).
     Even $\tilde{\Gamma}_{\alpha\beta\gamma}(\xi)$ is symmetric in $(\alpha, \beta)$ because
     $\Gamma^{(1)}_{ijk}(\theta)$ is symmetric in $(i, j)$
     (`Papers.arxiv_2507_08141.paperTensorialChristoffelSum_symm_first_two`). The inequality
     $\tilde{\Gamma}_{112}(\xi) = -\frac{3\mu^2}{\sigma^6} \neq -\frac{1}{\sigma^4} - \frac{3\mu^2}{\sigma^6} = \tilde{\Gamma}_{121}(\xi)$
     computed on lines 909–961 compares the second and third indices $(\beta, \gamma)$ (reflecting
     non-metricity of $\nabla^{(1)}$ with respect to $G_d$), rather than the first two indices
     $(\alpha, \beta)$ that define torsion.
- **Lean 4 declarations**:
  - Compiled refutations:
    `Papers.arxiv_2507_08141.not_literal_theorem4_dualTorsion_nonzero`,
    `Papers.arxiv_2507_08141.not_literal_theorem4_dualAlphaOneConnection_torsion_nonzero`
  - Non-vacuity and non-metricity witnesses at $\xi = (1, 2)$ ($\mu = 1, \sigma = 1$):
    `Papers.arxiv_2507_08141.shiftedGaussianDual`,
    `Papers.arxiv_2507_08141.paperTensorialChristoffelSum_asymm_last_two`,
    `Papers.arxiv_2507_08141.cubicForm_dualFisher_shiftedGaussianDual_ne_zero`,
    `Papers.arxiv_2507_08141.dualMixtureConnection_ne_dualAlphaOneConnection`
  - Exact dual $\nabla^{(1)}$ Christoffel symbols and zero-torsion theorems:
    `Papers.arxiv_2507_08141.dualAlphaOneChristoffelFirstKind_zero_zero_zero` through
    `Papers.arxiv_2507_08141.dualAlphaOneChristoffelFirstKind_one_one_one`,
    `Papers.arxiv_2507_08141.dualAlphaOneChristoffel_zero_zero_zero` through
    `Papers.arxiv_2507_08141.dualAlphaOneChristoffel_one_one_one`,
    `Papers.arxiv_2507_08141.dualAlphaOneConnection_covariantComponent_eq`,
    `Papers.arxiv_2507_08141.dualAlphaOneTorsion_eq_zero`,
    `Papers.arxiv_2507_08141.dualAlphaOneConnection_torsion_eq_zero`

---

### 3. Dual Riemann Curvature and Scalar Curvature (`Manuscript.tex:986–1008`, Theorem 5)

- **Source statement (`Manuscript.tex:986–1008`, `arXiv:2507.08141v1`)**: States non-zero rational
  expressions in $(\mu, \sigma)$ for $R_{1221}(\xi) = \frac{\mu}{\sigma^6}$,
  $R_{2112}(\xi) = \frac{6\sigma^8 + 3\mu\sigma^6 + 6\mu^2\sigma^6 + 6\mu^2}{4\sigma^{14}}$,
  $R_{1212}(\xi) = \frac{1}{2\sigma^6}$, $R_{2111}(\xi)$, and the normalized scalar curvature
  $\mathcal{K}$ (lines 1005–1007).
- **Mathematical analysis (`Manuscript.tex:1013–1315`)**:
  1. On lines 1013–1017, the Christoffel symbol formula writes
     $\frac{1}{2} g^{\gamma\lambda}(\partial_\alpha g_{\beta\lambda} + \partial_\beta g_{\gamma\alpha} - \partial_\gamma g_{\alpha\beta})$
     (with index $\gamma$ instead of the summation index $\lambda$ in the second and third metric
     derivatives) and combines those expressions with $\tilde{\Gamma}_{\alpha\beta\gamma}$ in
     Eq. (9) (`Manuscript.tex:636`).
  2. For **Amari's $\alpha = 1$ connection $\nabla^{(1)}$** (`dualAlphaOneConnection`, conjugate to
     the flat expectation connection $\nabla^{(-1)}$ on $\Xi$), the Gaussian statistical manifold is
     dually flat: all $16$ covariant curvature components $R^{(1)}_{\alpha\beta\gamma\eta}(\xi)$ and
     the normalized scalar curvature $\mathcal{K}^{(1)}(\xi)$ vanish identically. At
     $(\mu, \sigma) = (1, 1)$, the printed $R_{1212}$ evaluates to $1/2 \neq 0$ and the printed
     $\mathcal{K}$ evaluates to $211/4 \neq 0$.
  3. For the **Levi-Civita connection $\nabla^{(0)}$** of the dual Fisher metric $G_d$
     (`dualLeviCivitaConnection`), the $4$ non-zero covariant Riemann curvature components are
     $$R^{(0)}_{1212}(\xi) = R^{(0)}_{2121}(\xi) = \frac{1}{4\sigma^6}, \qquad R^{(0)}_{1221}(\xi) = R^{(0)}_{2112}(\xi) = -\frac{1}{4\sigma^6},$$
     the remaining $12$ components vanish, the trace scalar curvature is $\mathrm{Scal}(G_d) = -1$,
     and the normalized Gaussian/scalar curvature defined by Eq. (11) (`Manuscript.tex:649`,
     $\mathcal{K} = \frac{1}{2} R_{\alpha\beta\gamma\eta} g^{\alpha\eta} g^{\beta\gamma}$) equals
     $-\frac{1}{2}$ identically. At $(\mu, \sigma) = (1, 1)$, $1/4 \neq 1/2$ and $-1/2 \neq 211/4$.
- **Lean 4 declarations**:
  - Compiled refutations:
    `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_R1212`,
    `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_scalarCurvature`,
    `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_R1212`,
    `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_scalarCurvature`
  - Exact curvature and scalar-curvature theorems for $\nabla^{(1)}$ and $\nabla^{(0)}$:
    `Papers.arxiv_2507_08141.curvatureTensor_dualAlphaOneConnection_eq_zero`,
    `Papers.arxiv_2507_08141.dualAlphaOneCurvatureComponent_eq_zero`,
    `Papers.arxiv_2507_08141.scalarCurvature_dualAlphaOneConnection_eq_zero`,
    `Papers.arxiv_2507_08141.dualAlphaOneNormalizedScalarCurvature_eq_zero`,
    `Papers.arxiv_2507_08141.scalarCurvature_dualFisherRiemannianMetric`,
    `Papers.arxiv_2507_08141.dualLeviCivitaCurvatureComponent_eq`,
    `Papers.arxiv_2507_08141.dualLeviCivitaCurvatureComponent_zero_one_zero_one`,
    `Papers.arxiv_2507_08141.dualLeviCivitaCurvatureComponent_zero_one_one_zero`,
    `Papers.arxiv_2507_08141.dualLeviCivitaNormalizedScalarCurvature_eq`

---

### 4. Sample-Space Domain Typo and Theorem 3 Determinant Verification

- **Sample-space notation (`Manuscript.tex:270, 342`)**: In the displayed set definitions of the
  Gaussian model $S$, `Manuscript.tex` prints $x \in \mathbb{R}_+^*$. This is a copy-paste typo in
  the set notation: all expectation computations immediately following in the manuscript
  (`Manuscript.tex:393–394, 653–685`) integrate over the full real line $x \in \mathbb{R}$ (using
  $\mathbb{E}[X] = \mu$ for $\mu \in \mathbb{R}$ and $\mathbb{E}[(X - \mu)^2] = \sigma^2$).
  Accordingly, `Papers.arxiv_2507_08141.gaussianMeasure` (`Basic.lean:273`) and
  `Papers.arxiv_2507_08141.gaussianModelSet` (`Basic.lean:306`) formalize $S$ as a family of
  probability measures on `ℝ` (`Measure ℝ`, via `ProbabilityTheory.gaussianReal`).
- **Theorem 3 determinant (`Manuscript.tex:791–818`, `869`)**: Theorem 3 holds verbatim as printed
  in `Manuscript.tex`: lines 806 and 869 explicitly state $\operatorname{Det} G_d = \frac{1}{2\sigma^6}$,
  matching `Papers.arxiv_2507_08141.det_dualFisherMatrix` (`Metric.lean:830`), and lines 797–815
  match `dualFisherMatrix_eq` and `inv_dualFisherMatrix`. (Only intermediate algebraic typos occur
  inside the proof text at `Manuscript.tex:826–828`, omitting the squares on
  $\partial\theta_i/\partial\xi_1$ before line 832, and at `Manuscript.tex:844–845`, writing
  $2/\sigma^4$ before correcting to $\frac{1}{2\sigma^4}$ on line 846.)

## Source & Attribution

- **Title**: *Riemannian curvature of gaussian distribution in dual coordinate system*
- **Author(s)**: Prosper Rosaire Mama Assandje, Joseph Dongho, Thomas Bouetou Bouetou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.08141 (`arXiv:2507.08141v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4 (`Manuscript.tex:876`, `arXiv:2507.08141v1`)** — *Claimed non-zero
  torsion of $\nabla^{(1)}$ in dual coordinates $\xi = (\mu, \mu^2 + \sigma^2)$*: refuted by
  `Papers.arxiv_2507_08141.not_literal_theorem4_dualTorsion_nonzero` and
  `Papers.arxiv_2507_08141.not_literal_theorem4_dualAlphaOneConnection_torsion_nonzero` (with
  standing-hypothesis and non-metricity witnesses `Papers.arxiv_2507_08141.shiftedGaussianDual`
  and `Papers.arxiv_2507_08141.cubicForm_dualFisher_shiftedGaussianDual_ne_zero`; exact zero
  torsion proved in `Papers.arxiv_2507_08141.dualAlphaOneTorsion_eq_zero` and
  `Papers.arxiv_2507_08141.dualAlphaOneConnection_torsion_eq_zero`). See
  `## Formalization Notes` §2.
- **Theorem 5 (`Manuscript.tex:986`, `arXiv:2507.08141v1`)** — *Printed rational formulas for the
  dual Riemann curvature components and normalized scalar curvature $\mathcal{K}$*: refuted for
  Amari's $\alpha = 1$ connection $\nabla^{(1)}$ by
  `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_R1212` and
  `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_scalarCurvature`, and for the Fisher
  Levi-Civita connection $\nabla^{(0)}$ by
  `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_R1212` and
  `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_scalarCurvature` (with exact
  curvature and scalar-curvature formulas proved for both connections in
  `Papers/arxiv_2507_08141/Curvature.lean`). Theorem 5 is the final result of `Manuscript.tex`, so
  no downstream theorems are omitted. See `## Formalization Notes` §3.

## Module Structure

- `Papers/arxiv_2507_08141/Umbrella.lean`: Umbrella module re-exporting all four submodules.
- `Papers/arxiv_2507_08141/Basic.lean`: Gaussian statistical family, natural and dual coordinate
  charts and diffeomorphism, Jacobian $J_M$ and inverse $J_M^{-1}$, degree-$\le 2$ polynomial
  representation of tangent score functions, zero-mean characterization, repaired dual score basis,
  and refutation of the untransposed Theorem 1 print.
- `Papers/arxiv_2507_08141/Metric.lean`: Centered Gaussian moments up to order $4$, natural Fisher
  matrix $\mathrm{diag}(1/\sigma^2, 2/\sigma^2)$, dual Fisher metric quadratic pullback
  (Theorem 2), explicit dual Fisher matrix $G_d$, determinant $\frac{1}{2\sigma^6}$, inverse
  $G_d^{-1}$ (Theorem 3), positive-definiteness, and smooth `ContMDiffRiemannianMetric` /
  `RiemannianIsometry` bundle constructions.
- `Papers/arxiv_2507_08141/Torsion.lean`: Natural and dual $\alpha = 1$ Christoffel symbols, mixed
  second partial symmetry, incomplete tensorial sum `paperTensorialChristoffelSum`, genuine
  `CovariantDerivative` statistical connections $\nabla^{(-1)}$ and $\nabla^{(1)}$ on `dualDomain`,
  cubic-form non-metricity witness, zero-torsion theorems, and Theorem 4 refutations.
- `Papers/arxiv_2507_08141/Curvature.lean`: Dually flat vanishing curvature and scalar curvature of
  $\nabla^{(1)}$, Fisher Levi-Civita connection $\nabla^{(0)}$ with exact Christoffel symbols, all
  $16$ covariant Riemann curvature components, constant scalar curvature $-1$ and normalized
  Gaussian/scalar curvature $-1/2$, and Theorem 5 refutations.

## Source-to-Lean Cross-Reference

| Source item (`Manuscript.tex`) | Mathematical content | Lean 4 declaration(s) (`Papers.arxiv_2507_08141.*`) |
| :--- | :--- | :--- |
| §2, lines 266–314 | Univariate Gaussian density, measure, natural chart $\Theta = \{(\mu,\sigma) \mid \sigma > 0\}$, dual domain $\Xi = \{\xi_1^2 < \xi_2\}$ | `thetaDomain`, `dualDomain`, `gaussianDensity`, `gaussianDensity_eq`, `gaussianMeasure`, `gaussianModelSet`, `thetaChartEquiv` |
| §2.1–2.2, lines 315–334, 399–409 | Dual coordinate map $\xi = (\mu, \mu^2 + \sigma^2)$, inverse $(\xi_1, \sqrt{\xi_2 - \xi_1^2})$, smooth diffeomorphism $\Theta \simeq^\infty \Xi$ | `thetaToDual`, `dualToTheta`, `dualTransitionPartialHomeomorph`, `dualCoordDiffeomorph`, `dualChartEquiv` |
| §2.2, lines 412–451 | Transition Jacobian $J_M = \begin{pmatrix} 1 & 0 \\ 2\mu & 2\sigma \end{pmatrix}$, $\det J_M = 2\sigma \neq 0$, inverse $J_M^{-1} = (\bar{\mathcal{B}}^i_\alpha)$ | `jacobianThetaToDual`, `det_jacobianThetaToDual`, `det_jacobianThetaToDual_ne_zero`, `invJacobianDualToTheta`, `inv_jacobianThetaToDual`, `toMatrix_fderiv_thetaToDual`, `toMatrix_fderiv_dualToTheta` |
| §2.1–2.2, lines 302–313, 348–372 | Log-likelihood $l(x,\theta)$, natural score basis $\{\partial_\mu l, \partial_\sigma l\}$, quadratic polynomial representation $a x^2 + b x + c \in \sigma^{-3} \mathbb{R}[x]_{\le 2}$ | `gaussianLogLikelihood`, `hasFDerivAt_gaussianLogLikelihood`, `partialThetaLogLikelihood_zero`, `partialThetaLogLikelihood_one`, `scorePolynomial`, `scorePolynomial_mem_degreeLE`, `eval_scorePolynomial`, `contMDiff_scaled_scorePolynomial_coeffs` |
| §2.2, lines 374–398 (Eq. (2)) | Score zero-expectation $\mathbb{E}[\partial_i l] = 0$, $\mathbb{E}[X^2] = \sigma^2 + \mu^2$, zero-mean condition $c = -a(\mu^2 + \sigma^2) - b\mu$ | `integral_partialThetaLogLikelihood_eq_zero`, `integral_sq_gaussianMeasure`, `integral_quadratic_gaussianMeasure_eq_zero_iff` |
| §2.2 Theorem 1, lines 468–513 | Dual score basis $\partial_{\xi_\alpha} l = \sum_i \bar{\mathcal{B}}^i_\alpha \partial_{\theta_i} l$ (repaired) & refutation of untransposed print | `partialDualLogLikelihood_eq_sum_invJacobian`, `partialDualLogLikelihood_zero`, `partialDualLogLikelihood_one`, `not_literal_dualScoreBasis` |
| §2.2 Remark 3, lines 516–534 (Eqs. (3)–(4)) | Fisher metric score-product and negative-Hessian identity $g_{ij}(\theta) = -\mathbb{E}[\partial_i\partial_j l]$ | `thetaFisherEntry`, `thetaFisherEntry_eq_neg_integral_secondPartial` |
| §2.4 & §4, lines 584–606, 652–696, 888–891 (Eqs. (6)–(7), (12)) | Natural Fisher matrix $\mathrm{diag}(1/\sigma^2, 2/\sigma^2)$ and natural $\alpha = 1$ Christoffel symbols $\Gamma^{(1)}_{ijk}(\theta)$ (`-2/\sigma^3`, `-6/\sigma^3`) | `thetaFisherMatrix_eq`, `posDef_thetaFisherMatrix`, `thetaAlphaOneChristoffelFirstKind_zero_zero_zero`..`one_one_one`, `thetaAlphaOneChristoffelFirstKind_symm` |
| §3 Theorem 2, lines 701–787 | Dual Fisher metric pullback $g_{\alpha\beta}(\xi) = \frac{1}{\sigma^2}\bar{\mathcal{B}}^1_\alpha\bar{\mathcal{B}}^1_\beta + \frac{2}{\sigma^2}\bar{\mathcal{B}}^2_\alpha\bar{\mathcal{B}}^2_\beta$ and Riemannian isometry | `dualFisherEntry_eq_invJacobian_quadForm`, `thetaFisherRiemannianMetric`, `dualFisherRiemannianMetric`, `dualCoordRiemannianIsometry`, `dualFisherRiemannianMetric_inner` |
| §3 Theorem 3, lines 791–872 | Explicit dual Fisher matrix $G_d = \sigma^{-4}\begin{pmatrix} \sigma^2 + 2\mu^2 & -\mu \\ -\mu & 1/2 \end{pmatrix}$, $\det G_d = \frac{1}{2\sigma^6}$, inverse $G_d^{-1}$, positive-definiteness | `dualFisherMatrix_eq`, `dualFisherMatrix_eq_coords`, `det_dualFisherMatrix`, `dualInvFisherMatrix`, `inv_dualFisherMatrix`, `posDef_dualFisherMatrix`, `dualFisherMatrix_shiftedGaussianDual` |
| §4 Theorem 4, lines 876–982 | Dual $\alpha = 1$ connection $\nabla^{(1)}$, exact Christoffel symbols, incomplete tensorial sum, cubic-form non-metricity, zero torsion, and refutation of nonzero-torsion claim | `dualMixtureConnection`, `dualAlphaOneConnection`, `isStatisticalConnection_dualAlphaOneConnection`, `dualAlphaOneConnection_covariantComponent_eq`, `paperTensorialChristoffelSum_symm_first_two`, `paperTensorialChristoffelSum_asymm_last_two`, `dualAlphaOneTorsion_eq_zero`, `dualAlphaOneConnection_torsion_eq_zero`, `not_literal_theorem4_dualTorsion_nonzero`, `not_literal_theorem4_dualAlphaOneConnection_torsion_nonzero` |
| §2.4 (Eqs. (8)–(11)) & §4 Theorem 5, lines 986–1315 | Riemann curvature and normalized scalar curvature $\mathcal{K}$ for $\nabla^{(1)}$ ($0$) and Levi-Civita $\nabla^{(0)}$ ($\pm \frac{1}{4\sigma^6}$, $\mathrm{Scal} = -1$, $\mathcal{K}^{(0)} = -\frac{1}{2}$), plus refutations of printed Theorem 5 formulas | `curvatureTensor_dualAlphaOneConnection_eq_zero`, `dualAlphaOneCurvatureComponent_eq_zero`, `dualAlphaOneNormalizedScalarCurvature_eq_zero`, `dualLeviCivitaConnection`, `dualLeviCivitaChristoffel_zero_zero_zero`..`one_one_one`, `scalarCurvature_dualFisherRiemannianMetric`, `dualLeviCivitaCurvatureComponent_eq`, `dualLeviCivitaNormalizedScalarCurvature_eq`, `not_literal_theorem5_alphaOne_R1212`, `not_literal_theorem5_alphaOne_scalarCurvature`, `not_literal_theorem5_leviCivita_R1212`, `not_literal_theorem5_leviCivita_scalarCurvature` |
