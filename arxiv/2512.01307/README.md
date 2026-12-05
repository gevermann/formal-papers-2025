# Inversions of Stochastic Processes from Ergodic Measures of Nonlinear SDEs (`arXiv:2512.01307v1`)

Formalization in Lean 4 of Hongyu Liu and Zhihui Liu, *Inversions of stochastic processes from
ergodic measures of Nonlinear SDEs*, `arXiv:2512.01307v1`, *J. Inverse Ill-Posed Probl.* 34 (2026),
no. 2, 321–332.

## Formalization Notes

The notes below record mathematical adjustments and verified statement discrepancies encountered
while formalizing Hongyu Liu and Zhihui Liu, *Inversions of stochastic processes from ergodic
measures of Nonlinear SDEs*, `arXiv:2512.01307v1` (`SIP-20251201.tex`), *J. Inverse
Ill-Posed Probl.* 34 (2026), no. 2, 321–332.

### 1. Nonzero-Flux Solutions of the 1D Stationary Fokker–Planck Equation

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 3.1, proof of Theorem 3.1, line 354.
- **Note**: After writing the general solution of the one-dimensional stationary
  Fokker–Planck equation $(D p)'' - (b p)' = 0$ (Eq. (3.2)) with integration constant
  $C \in \mathbb{R}$ as
  $$p(x) = \frac{C}{2 D(x)} \int_{x_0}^x \exp\!\Bigl(\int_y^x \frac{b}{D}\,\mathrm{d}z\Bigr)\,\mathrm{d}y + \frac{D(x_0) p(x_0)}{D(x)} \exp\!\Bigl(\int_{x_0}^x \frac{b}{D}\,\mathrm{d}z\Bigr),$$
  the text states that the normalization condition $\int_{-\infty}^{\infty} p(x)\,\mathrm{d}x = 1$
  forces $C = 0$ under the speed-measure integrability condition
  $\int_{\mathbb{R}} e^{U(x)} / D(x)\,\mathrm{d}x < \infty$ (Eq. (3.1)). Without Feller's
  non-exit boundary condition on the scale density $e^{-U}$ at $\pm\infty$, integrable positive
  probability densities with nonzero probability flux $C \neq 0$ exist.
- **Counterexample**: Take $D(x) = b(x) = e^{2x} + e^{-x}$ and $U(x) = x$ on $\mathbb{R}$. Then
  $U'(x) = 1 = b(x) / D(x)$ and $\int_{\mathbb{R}} e^{U(x)} / D(x)\,\mathrm{d}x < \infty$, while
  $$p(x) := \frac{c}{e^{2x} + e^{-x}}, \qquad c := \Bigl(\int_{\mathbb{R}} \frac{\mathrm{d}y}{e^{2y} + e^{-y}}\Bigr)^{-1} > 0,$$
  is a strictly positive smooth probability density satisfying $(D p)'' - (b p)' = 0$ with
  nonzero probability flux $(D p)'(x) - b(x) p(x) = -c \neq 0$ and $p \neq p_{b,D}$.
- **Lean formalization and adjusted formulation**:
  - Counterexample: `Papers.arxiv_2512_01307.erratum_fokker_planck_1d_nonzero_flux_counterexample`
    in `Papers/arxiv_2512_01307/DriftInversion.lean`.
  - Adjusted formulation under Feller's non-exit scale condition
    $\int_{x_0}^{\infty} e^{-U(y)}\,\mathrm{d}y = \int_{-\infty}^{x_0} e^{-U(y)}\,\mathrm{d}y = \infty$
    (`Papers.arxiv_2512_01307.HasNonExitScale1D` in `Papers/arxiv_2512_01307/Defs.lean`):
    `Papers.arxiv_2512_01307.fokker_planck_1d_eq_gibbs_of_nonexit` in
    `Papers/arxiv_2512_01307/DriftInversion.lean`.

### 2. Coercivity Condition Eq. (3.22) in the Proof of Theorem 3.5

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 3.2, proof of Theorem 3.5, line 605.
- **Note**: In constructing a one-dimensional multiplicative-noise non-uniqueness pair with
  $b(x) = -2x / (1 + x^2)$, $D_2(x) = 1$ ($\sigma_2(x) = \sqrt{2}$), and $D_1(x) = 2 + x^2$
  ($\sigma_1(x) = \sqrt{2(2 + x^2)}$), line 605 states that both $(b, \sigma_1)$ and $(b, \sigma_2)$
  satisfy all four structural conditions Eqs. (3.21)–(3.24) of Example 3.1. For $(b, \sigma_1)$,
  however,
  $$2 b(x) x + \sigma_1(x)^2 = -\frac{4x^2}{1 + x^2} + 2(2 + x^2) = 2x^2 + \frac{4}{1 + x^2} \ge 2x^2 \quad \text{for all } x \in \mathbb{R},$$
  so the coercivity inequality $2 b(x) x + \sigma_1(x)^2 \le L_1 - L_2 x^2$ (Eq. (3.22)) fails
  for every $L_1 \in \mathbb{R}$ and $L_2 > 0$. (Both $(b, \sigma_1)$ and $(b, \sigma_2)$ do
  satisfy the speed-measure integrability condition Eq. (3.1) and Feller's non-exit scale
  condition at $\pm\infty$, so the non-uniqueness statement of Theorem 3.5 holds.)
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2512_01307.erratum_ex1_coercivity_counterexample` in
    `Papers/arxiv_2512_01307/DiffusionInversion.lean`.
  - Non-uniqueness theorem: `Papers.arxiv_2512_01307.multiplicative_diffusion_nonuniqueness_1d` in
    `Papers/arxiv_2512_01307/DiffusionInversion.lean`.

### 3. Divergence vs. Curl Characterization and Scaling Factor in Theorem 3.2

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 3.1, Theorem 3.2 and proof (Eq. (3.5)).
- **Note**: Theorem 3.2 states for general dimension $d \ge 2$ that $\pi_{b_1, D} = \pi_{b_2, D}$
  if and only if $(b_1 - b_2) p = \nabla \times \psi$ for some $C^1$ vector field
  $\psi : \mathbb{R}^d \to \mathbb{R}^d$. The vector curl $\nabla \times \psi$ is only defined
  as a vector field on $\mathbb{R}^d$ in dimension $d = 3$, whereas the general-$d$
  characterization in Eq. (3.5) is the divergence-free flux condition
  $\nabla \cdot [(b_1 - b_2) p] = 0$. Additionally, in the Gaussian counterexample with
  $b_1(x) = -\alpha x$, $\sigma = \sqrt{\beta}\,\mathrm{Id}_d$, and
  $p(x) = (\alpha / (\pi \beta))^{d/2} \exp(-\alpha |x|^2 / \beta)$, one has
  $\nabla \ln p(x) = -(2\alpha / \beta) x = (2/\beta) b_1(x)$, so
  $b_2 := b_1 - J \nabla \ln p = b_1 - (2/\beta) J b_1$; the source proof omits the factor
  $2/\beta$ and writes $b_2 = b_1 - J b_1$, which does not affect the skew-symmetry cancellation
  $\langle J x, x \rangle = 0$.
- **Lean formalization and adjusted formulation**:
  - General-$d$ divergence-free equivalence:
    `Papers.arxiv_2512_01307.drift_nonuniqueness_iff_div_zero_multiD` in
    `Papers/arxiv_2512_01307/MultiDDriftInversion.lean`.
  - Three-dimensional curl sufficiency (`(b₁ - b₂) p = ∇ × ψ ⇒ ∇ · ((b₁ - b₂) p) = 0`, omitting
    the 3D Helmholtz/Poincaré converse):
    `Papers.arxiv_2512_01307.drift_nonuniqueness_curl_3d` in
    `Papers/arxiv_2512_01307/MultiDDriftInversion.lean`.
  - Skew-symmetric Gaussian counterexample for all $d = n + 2 \ge 2$ with the exact $2/\beta$
    factor in $b_2 = b_1 - J \nabla \ln p$:
    `Papers.arxiv_2512_01307.drift_nonuniqueness_counterexample_multiD` in
    `Papers/arxiv_2512_01307/MultiDDriftInversion.lean`.

### 4. Missing Factor of $2$ in the Explicit Formula of Theorem 3.7

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 3.2, Theorem 3.7, Eq. (3.19) (derived from Eq. (3.18)).
- **Note**: From the additive-noise stationary Fokker–Planck equation
  $\frac{1}{2} \beta \Delta p - \nabla \cdot [b p] = 0$ (Eq. (3.18)), solving for $\beta$
  wherever $\Delta p \neq 0$ yields $\beta = 2 \nabla \cdot [b p] / \Delta p$. Equation (3.19) in
  Theorem 3.7 omits the factor of $2$ and writes
  $T_\beta^{-1}(p_{b,\beta}) (= \beta) \equiv \nabla \cdot [b p] / \Delta p$ (the factor of $2$
  cancels in the ratio identity Eq. (3.20)).
- **Lean formalization and adjusted formulation**:
  - Corrected explicit formula (`β = 2 ∇·(bp) / Δp` wherever `Δp ≠ 0`):
    `Papers.arxiv_2512_01307.additive_diffusion_inversion_formula_multiD` in
    `Papers/arxiv_2512_01307/DiffusionInversion.lean`.
  - Ratio stability identity (Eq. (3.20)) and injectivity on $\mathbb{R}^{n+1}$ ($d \ge 1$):
    `Papers.arxiv_2512_01307.additive_diffusion_inversion_ratio_multiD` and
    `Papers.arxiv_2512_01307.additive_diffusion_inversion_multiD` in
    `Papers/arxiv_2512_01307/DiffusionInversion.lean`.

### 5. Leading-Coefficient Condition and Nondegeneracy in Example 3.1

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 3.2, Example 3.1, Eqs. (3.21)–(3.24).
- **Note**: Example 3.1 states that one-dimensional polynomial coefficients
  $b(x) = \sum_{i=0}^{2k+1} a_i x^i$ and $\sigma(x) = \sum_{j=0}^{k+1} c_j x^j$ ($k \ge 1$)
  satisfy Eqs. (3.21)–(3.24) whenever $2 a_{2k+1} + c_{k+1}^2 < 0$. While
  $2 a_{2k+1} + c_{k+1}^2 < 0$ suffices for coercivity (Eq. (3.22)), it is insufficient for the
  coupled monotonicity condition (Eq. (3.21)): taking $k = 1$, $b(x) = -x^3$, and
  $\sigma(x) = \frac{4}{3} x^2 + 1$ gives $2 a_3 + c_2^2 = -2 + \frac{16}{9} = -\frac{2}{9} < 0$,
  yet as $y \to x$ the monotonicity quotient approaches
  $2 b'(x) + (\sigma'(x))^2 = -6 x^2 + \frac{64}{9} x^2 = \frac{10}{9} x^2 \to +\infty$, so
  Eq. (3.21) fails for every $L_0 > 0$. In addition, uniform pointwise nondegeneracy
  $D(x) = \frac{1}{2}\sigma(x)^2 > 0$ (Eq. (3.24)) requires $\sigma(x) \neq 0$ for all
  $x \in \mathbb{R}$.
- **Lean formalization and adjusted formulation**:
  - Strengthened polynomial verification under $2 a_{2k+1} + (k + 1)^2 c_{k+1}^2 < 0$ and
    $\forall x \in \mathbb{R},\; \sigma(x) \neq 0$:
    `Papers.arxiv_2512_01307.polynomial_sde_satisfies_example1` in
    `Papers/arxiv_2512_01307/PolynomialErgodicity.lean`.

### 6. Non-Vanishing Drift in Theorem 4.1(2) and Inverse Laplacian Trace in Section 4

- **Source location**: `SIP-20251201.tex` (`arXiv:2512.01307v1`),
  Section 4, trace remark before Eq. (4.2) and Theorem 4.1(2) (Eqs. (4.4), (4.8)–(4.9)).
- **Note**:
  1. In Theorem 4.1(2), the bijectivity of $T_\beta$ for fixed drift $b$ is stated without
     requiring $b \neq 0$. Under the fixed-$\mu_0$ Gibbs density representation Eq. (4.4),
     $p_{b,\beta}(x) = Z_U^{-1} e^{2 U(x)/\beta}$, if $b \equiv 0$ then $U$ is constant and
     $p_{0,\beta} \equiv 1$ for every $\beta > 0$, so injectivity of $T_\beta$ requires $b \neq 0$
     (which holds automatically under Example 4.1 by `Papers.arxiv_2512_01307.example2_drift_ne_zero`).
     Similarly, the pointwise quotient formulas Eqs. (4.8)–(4.9) require a non-vanishing directional
     projection $\langle e, b(x) \rangle \neq 0$, and upgrading $\mu_0$-a.e. equality of continuous
     Gibbs densities to pointwise equality uses full topological support of $\mu_0$
     (`[Measure.IsOpenPosMeasure μ₀]`).
  2. In describing the covariance operator $(-\Delta)^{-1}$ of the reference Gaussian measure
     $\mu_0$ on $L^2(0, 1)$, the text writes
     $\mathrm{Tr}(-\Delta) := \sum_{i \ge 1} \lambda_i = 1/6 < \infty$ for the Dirichlet Laplacian
     eigenvalues $\lambda_k = (k \pi)^2$; the intended trace-class identity is for the inverse
     operator: $\mathrm{Tr}((-\Delta)^{-1}) = \sum_{k=1}^{\infty} \lambda_k^{-1} = \sum_{k=1}^{\infty} (k\pi)^{-2} = 1/6$.
- **Lean formalization and adjusted formulation**:
  - Diffusion injectivity with explicit `∃ x : H, b x ≠ 0` and `[Measure.IsOpenPosMeasure μ₀]`,
    and directional/ratio formulas under `⟪e, b x⟫ ≠ 0`:
    `Papers.arxiv_2512_01307.spde_diffusion_injective`,
    `Papers.arxiv_2512_01307.spde_diffusion_directional_formula`, and
    `Papers.arxiv_2512_01307.spde_diffusion_ratio` in
    `Papers/arxiv_2512_01307/SPDEInversion.lean`.
  - Inverse Dirichlet Laplacian trace identity $\sum_{k=0}^\infty ((k+1)\pi)^{-2} = 1/6$:
    `Papers.arxiv_2512_01307.hasSum_inv_dirichletLaplacianEigenvalue` and
    `Papers.arxiv_2512_01307.tsum_inv_dirichletLaplacianEigenvalue` in
    `Papers/arxiv_2512_01307/SPDEInversion.lean`.

## Source & Attribution

- **Title**: *Inversions of stochastic processes from ergodic measures of Nonlinear SDEs*
- **Author(s)**: Hongyu Liu, Zhihui Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.01307v1 (`arXiv:2512.01307v1`); DOI: https://doi.org/10.1515/jlip-2025-0098; J. Inverse Ill-Posed Probl. 34 (2026), no. 2, 321–332
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, examples, and counterexamples in `Papers/arxiv_2512_01307/`
and `PaperLib/Analysis/EllipticPDE/HarmonicLiouville.lean` are proved with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the source paper (`SIP-20251201.tex`, `arXiv:2512.01307v1`, Section 2 and Section 4), the
admissibility class $\mathcal{A}$ bundles the existence of a unique strong/mild solution and a
unique ergodic measure whose stationary density with respect to Lebesgue measure (or the centered
Gaussian reference measure $\mu_0$ on $H$) solves the stationary Fokker–Planck equation and admits
the explicit Gibbs representation (Eqs. (3.4), (3.8), and (4.4)). Our formalization models the
stationary Fokker–Planck equations (`SolvesStationaryFP1D`, `SolvesStationaryFPMultiD`,
`SolvesLangevinFP`), invariant/ergodic measure definitions (`IsInvariantMeasure`,
`IsErgodicMeasure`), speed/Gibbs densities (`gibbsDensity1D`, `gibbsDensityMultiD`,
`gibbsDensityHilbert`), and structural coefficient conditions (`SatisfiesExample1Conditions`,
`SatisfiesExample2Conditions`) directly on Mathlib Euclidean and Hilbert spaces, proving every
identifiability, stability, gauge-equivalence, non-uniqueness, spectral-trace, and coercivity
result in Sections 2–4, together with Green's second identity and Liouville's theorem for
integrable harmonic functions on $\mathbb{R}^d$.

## Module Map

- `Papers/arxiv_2512_01307.lean`: Top-level umbrella importing and documenting all modules below.
- `PaperLib/Analysis/EllipticPDE/HarmonicLiouville.lean`: Reusable library module establishing
  Green's second identity on hyperrectangles (`Analysis.EllipticPDE.integral_laplacian_mul_eq_of_zero_boundary`)
  and Liouville's rigidity theorem for nonnegative integrable harmonic functions on $\mathbb{R}^d$
  (`Analysis.EllipticPDE.harmonic_eq_zero_of_nonneg_integrable`,
  `Analysis.EllipticPDE.not_exists_pos_integrable_harmonic`).
- `Papers/arxiv_2512_01307/Defs.lean`: Section 2 definitions of invariant and ergodic measures,
  diffusion tensors, stationary Fokker–Planck equations, speed/Gibbs densities,
  positivity/normalization lemmas, and structural conditions for Examples 3.1 and 4.1.
- `Papers/arxiv_2512_01307/DriftInversion.lean`: Section 3.1 (lines 319–395), including the 1D
  stationary Fokker–Planck first integral and Feller non-exit uniqueness theorem, Theorem 3.1,
  and Remark 3.1.
- `Papers/arxiv_2512_01307/MultiDDriftInversion.lean`: Section 3.1 (lines 396–491), including
  Theorem 3.2 and Theorem 3.3.
- `Papers/arxiv_2512_01307/DiffusionInversion.lean`: Section 3.2 (lines 494–704), including
  Theorem 3.4, Theorem 3.5, Theorem 3.6, and Theorem 3.7.
- `Papers/arxiv_2512_01307/PolynomialErgodicity.lean`: Example 3.1 (lines 710–727)
  establishing the monotonicity, coercivity, polynomial growth, and nondegeneracy conditions for
  one-dimensional polynomial SDEs.
- `Papers/arxiv_2512_01307/SPDEInversion.lean`: Section 4 (lines 736–846), including the
  Dirichlet Laplacian spectrum $\lambda_k = ((k+1)\pi)^2$ and trace identity
  $\sum_{k=0}^\infty \lambda_k^{-1} = 1/6$, Theorem 4.1, and Example 4.1.
- `## Formalization Notes`: Detailed mathematical adjustments, counterexamples, and Lean references.
