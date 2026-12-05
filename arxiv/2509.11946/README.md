# A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite Beams (`arXiv:2509.11946v1`)

Formalization in Lean 4 of the mathematical formulations, variational derivations, spectral discretizations, quadrature identities, and uncertainty-quantification formulas from Maryam Jalili and Samad Noeiaghdam, *A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite Beams* (`arXiv:2509.11946v1`).

## Formalization Notes

The notes below record minor mathematical discrepancies and scaling conventions identified while formalizing Maryam Jalili and Samad Noeiaghdam, *A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite Beams* (`arXiv:2509.11946v1`, `15-sep-PAPER__1_.tex`).

### 1. Chebyshev Index Alignment in the Simply Supported Trial Basis (Section 3.3.2, Eq. 18)

- **Source location**: Section 3.3.2, lines 312--318 of `15-sep-PAPER__1_.tex`.
- **Observation**: In Section 3.3.1, the clamped--clamped basis is indexed from $T_0(\xi)$ as $\phi_j(\xi) = (1 - \xi^2)^2\,T_{j-1}(\xi)$ for $j = 1, \dots, N$. In Section 3.3.2, the simply supported basis is written as $\phi_j(\xi) = (1 - \xi^2)\,T_j(\xi)$ for $j = 1, \dots, N$, starting at $T_1(\xi) = \xi$ rather than $T_0(\xi) = 1$.
- **Mathematical consequence**: Omitting the $j = 0$ mode $(1 - \xi^2)\,T_0(\xi) = 1 - \xi^2$ forces every linear combination $v(\xi) = \sum_{j=1}^N c_j (1 - \xi^2)\,T_j(\xi)$ to satisfy $\int_0^\pi \frac{v(\cos\theta)}{1 - \cos^2\theta}\,d\theta = \sum_{j=1}^N c_j \int_0^\pi \cos(j\theta)\,d\theta = 0$, preventing approximation of even positive-deflection modes such as the fundamental simply supported Euler--Bernoulli eigenmode $w_1^{\mathrm{SS}}(\xi) = \cos(\pi\xi / 2)$.
- **Formalization**: Both families are formalized in `Papers.arxiv_2509_11946.ChebyshevBasis`: `literalSSBasisFun_iteratedDeriv_two_l2_error_ge` establishes the uniform curvature lower bound $\int_{-1}^1 ((w_1^{\mathrm{SS}})''(\xi) - v''(\xi))^2\,d\xi \ge 1 / 64$ across all expansion orders $N \in \mathbb{N}$ for the 1-started family, while `simplySupportedBasisFun` ($\phi_k(\xi) = (1 - \xi^2)\,T_k(\xi)$, $k = 0, \dots, N-1$) restores completeness in the polynomial space (`mem_span_simplySupportedBasisPoly_iff`) and geometric $C^2([-1, 1])$ convergence (`exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv`).

### 2. Dimensional vs. Dimensionless Scaling in the Semi-Discrete Galerkin System (Sections 3.4--3.5 and 3.10, Eqs. 19--22 and 25)

- **Source location**: Section 3.4, Section 3.5, and Section 3.10, lines 320--356 and 444--448 of `15-sep-PAPER__1_.tex`.
- **Observation**: Eqs. (20)--(21) define $M_{ij} = \frac{L}{2}\int_{-1}^1 \rho_{\mathrm{eff}}(\xi) A(\xi)\,\phi_i(\xi)\phi_j(\xi)\,d\xi$ and $K_{ij} = \frac{8}{L^3}\int_{-1}^1 E_{\mathrm{eff}}(\xi) I(\xi)\,\phi_i''(\xi)\phi_j''(\xi)\,d\xi$ in dimensional SI units, whereas Eq. (22) defines the cubic force term $\mathcal{N}_i(\mathbf{q}) = -4\alpha\,G(\mathbf{q}) \sum_{n=1}^N q_n \int_{-1}^1 \phi_i''(\xi)\phi_n(\xi)\,d\xi$ directly from the dimensionless governing equation (Eq. 11) without including the dimensional stiffness factor $EI / L^3$.
- **Mathematical consequence**: In dimensionless time $\tau = t\sqrt{EI / (\rho A L^4)}$ (Section 2.7), Galerkin projection of Eq. (11) produces the dimensionless matrices $\tilde{M}_{ij} = \frac{1}{2}\int_{-1}^1 \phi_i(\xi)\phi_j(\xi)\,d\xi$ and $\tilde{K}_{ij} = 8\int_{-1}^1 \phi_i''(\xi)\phi_j''(\xi)\,d\xi$ alongside $\mathcal{N}_i(\mathbf{q})$. For uniform cross-sections, $M_{ij} = (\rho A L)\,\tilde{M}_{ij}$ and $K_{ij} = (EI / L^3)\,\tilde{K}_{ij}$, so the dimensional-time system carries $EI / L^3$ in front of $\mathcal{N}_i(\mathbf{q})$.
- **Formalization**: `Papers.arxiv_2509_11946.GalerkinRitz` defines both the dimensional matrices (`massMatrix`, `stiffnessMatrix`) and dimensionless matrices (`dimlessMassMatrix`, `dimlessStiffnessMatrix`), proves their exact scaling laws (`massMatrix_uniform`, `stiffnessMatrix_uniform`), and establishes the exact Galerkin projection identity on `dimlessBeamResidual` (`galerkinProjection_dimlessBeamResidual`).

### 3. Chebyshev Weight Jacobian in Gauss--Chebyshev Quadrature on $[-1, 1]$ (Section 3.6, Eq. 24)

- **Source location**: Section 3.6, lines 359--366 of `15-sep-PAPER__1_.tex`.
- **Observation**: Eq. (24) specifies the $N_q$-point Gauss--Chebyshev nodes $\xi_k = \cos\!\left(\frac{2k - 1}{2 N_q}\pi\right)$ and uniform weights $w_k = \frac{\pi}{N_q}$ ($k = 1, \dots, N_q$) and writes $\int_{-1}^1 f(\xi)\,d\xi \approx \sum_{k=1}^{N_q} w_k\,f(\xi_k)$ without the Chebyshev weight Jacobian $\sqrt{1 - \xi_k^2}$.
- **Mathematical consequence**: With uniform weights $w_k = \pi / N_q$, the Gauss--Chebyshev sum evaluates the weighted integral $\int_{-1}^1 \frac{f(\xi)}{\sqrt{1 - \xi^2}}\,d\xi = \int_0^\pi f(\cos\theta)\,d\theta$ (exact for polynomials of degree $< 2 N_q$; e.g., for $f \equiv 1$, $\sum_{k=1}^{N_q} w_k = \pi \neq 2$). Approximating an unweighted integral $\int_{-1}^1 f(\xi)\,d\xi = \int_0^\pi f(\cos\theta)\sin\theta\,d\theta$ requires multiplying each node evaluation by $\sqrt{1 - \xi_k^2} = \sin\!\left(\frac{2k - 1}{2 N_q}\pi\right)$.
- **Formalization**: `Papers.arxiv_2509_11946.Quadrature` proves exact polynomial integration with respect to the Chebyshev weight (`gaussChebyshevSum_poly_eq_integral`) as well as the unweighted change-of-variables formula (`integral_Icc_eq_integral_cos_mul_sin` and `integral_Icc_sqrt_mul_poly_eq_gaussChebyshevSum`).

### 4. Exact Equality in Eq. (4) and Significant-Figure Rounding in Table 4 (Sections 2.3 and 4.1)

- **Source location**: Section 2.3 (`\label{eq:freq_sens}`, line 177) and Section 4.1 (`\label{tab:material-properties}`, line 524) of `15-sep-PAPER__1_.tex`.
- **Observation**: Eq. (4) writes $\frac{\partial \ln f}{\partial \eta_E} \approx \frac{1}{2}\frac{V_{\mathrm{CNT}} E_{\mathrm{CNT}}}{E_{\mathrm{eff}}(\eta_E)}$ with an approximation sign because nonlinear amplitude-dependent frequency shifts are neglected; for the uniform-distribution linear reference frequency $f_{\mathrm{ref}}$ (Eq. 13), the logarithmic derivative holds with exact equality (`hasDerivAt_log_udReferenceFrequency_efficiency`). In Table 4, the reported second moment of area $I = (6.7 \pm 1.1)\times 10^{-12}\,\mathrm{m}^4$ for $b = 0.0100\,\mathrm{m}$ and $h = 0.0020\,\mathrm{m}$ is the two-significant-figure rounding of the exact rectangular value $I = bh^3/12 = \frac{20}{3}\times 10^{-12}\,\mathrm{m}^4 \approx 6.667 \times 10^{-12}\,\mathrm{m}^4$ (`rectMomentInertia_referenceBeamSection`).

## Source & Attribution

- **Title**: *A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite Beams*
- **Author(s)**: Maryam Jalili, Samad Noeiaghdam
- **Copyright**: Copyright © 2025 Maryam Jalili, Samad Noeiaghdam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11946 (`arXiv:2509.11946v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2509_11946` and are re-exported by `Papers/arxiv_2509_11946.lean`.
- **Empirical benchmark data**: Numerical simulation tables generated by external solvers (COMSOL/Abaqus FEM timings, digitised DMA experimental measurements, and Monte Carlo random-number draws in Sections 3.8, 4.2--4.8, and 5--6) are outside the scope of deductive proof; every analytical formula, variational theorem, spectral approximation bound, matrix reduction, quadrature law, and statistical estimator in the compiled source (`15-sep-PAPER__1_.tex`) is formalized.

## Module Map

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2509_11946.Homogenization` | §§2.1--2.3, 2.7, 4.1, 4.6--4.7 | Modified rule-of-mixtures $E_{\mathrm{eff}}(\bar{z}), \rho_{\mathrm{eff}}(\bar{z})$; sectional stiffnesses $EA, EI, \rho A$; symmetric FG bending stiffness enhancement (`bendingStiffness_fgSymmetricDistribution`); logarithmic sensitivity $\partial\ln f/\partial\eta_E$ (`hasDerivAt_log_udReferenceFrequency_efficiency`) and worked ratio $\sqrt{203/78}$. |
| `Papers.arxiv_2509_11946.VariationalBeam` | §§2.1, 2.4--2.7, 2.9 | von Kármán strain $\varepsilon_{xx}$; static axial condensation uniqueness and variational optimality (`strainEnergy_eq_condensedStrainEnergy_add_sq`); Hamilton's principle Euler--Lagrange equivalence (`first_variation_condensedAction_eq_zero_iff`); autonomous energy conservation (`beamMechanicalEnergy_eq_of_isClampedClamped`, `beamMechanicalEnergy_eq_of_isSimplySupported`); dimensionless scaling (`beamResidual_fromDimlessDisp`). |
| `Papers.arxiv_2509_11946.ChebyshevBasis` | §§3.1--3.3, 3.9, 6.3 | Coordinate map $\xi = 2x/L - 1$; clamped--clamped and simply supported polynomial trial bases (`clampedBasisPoly`, `simplySupportedBasisPoly`); $L^2$ curvature barrier $\ge 1/64$ for the literal 1-started S--S basis (`literalSSBasisFun_iteratedDeriv_two_l2_error_ge`); Bernstein-ellipse $C^2([-1,1])$ geometric convergence (`exists_clampedBasisFun_c2_approx_of_bernsteinEllipse`, `exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv`). |
| `Papers.arxiv_2509_11946.GalerkinRitz` | §§3.2, 3.4--3.5, 3.10, 4.5 | Boundary-adapted modal expansions; symmetry and positive definiteness of mass and stiffness matrices (`massMatrix_posDef`, `stiffnessMatrix_posSemidef`); separable cubic nonlinearity $\mathbf{f}_{\mathrm{nl}}(\mathbf{q}) = -4\alpha\mathbf{B}(\mathbf{q}^{\mathsf{T}}\mathbf{C}\mathbf{q})$ (`nonlinearComponent_eq_nonlinearForceVec`); Galerkin projection (`galerkinProjection_dimlessBeamResidual`); reduced energy conservation and single-mode Duffing hardening (`singleModeDuffing_hardening_pos`). |
| `Papers.arxiv_2509_11946.Quadrature` | §3.6 | Gauss--Chebyshev order $N_q = \max(20, N + 5)$, nodes $\xi_k = \cos(\frac{2k+1}{2N_q}\pi)$, and weights $w_k = \pi/N_q$; root property $T_{N_q}(\xi_k) = 0$; discrete orthogonality and exact polynomial quadrature for $\deg P < 2N_q$ (`gaussChebyshevSum_poly_eq_integral`); $[-1,1]$ Jacobian relation (`integral_Icc_sqrt_mul_poly_eq_gaussChebyshevSum`). |
| `Papers.arxiv_2509_11946.Uncertainty` | §§3.9, 3.13, 5.1--5.2, 6.2--6.3 | Two-level Monte Carlo means (`mcRunMean`, `mcGrandMean`) and Bessel-corrected sample variance/standard deviation (`mcUnbiasedVariance_eq_mul_sampleVariance`) on `ProbabilityTheory.sampleMean`/`sampleVariance`; relative percentage error (`relativePercentError`), MAPE (`meanAbsPercentError`), and exponential convergence envelope (`spectralConvergenceEnvelope`). |

See `## Formalization Notes` for mathematical notes on indexing, scaling factors, and quadrature weights in `arXiv:2509.11946v1`.
