# Formalization of *The dynamics around the collinear points of the elliptic three-body problem: a normal form approach*

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `E_HALO_v15_C.tex` (`arXiv:2510.21937v1`, *Physica D* 468, November 2024, 134302) and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Constant Offset in the Collinear Energy-Shift Formulas (Section 2.2, lines 331–335)

- **Source statement**: Section 2.2 expresses the rotating-pulsating synodic energy $E$ around $L_1, L_2, L_3$ in terms of the local energy $\widetilde{\mathcal{E}}$ by omitting the constant barycentric term $-\frac{1}{2}\mu(1-\mu)$ present in $\Omega(X, Y, Z, f)$ (`\label{omegarp}`, lines 259–261) and $W(X, Y, Z)$ (`lines 401–402`).
- **Counterexample**: [`effectivePotentialW_collinearPos_L₁_displayed_ne`](Papers/arxiv_2510_21937/EarthMoonL1.lean) proves for every $\mu \in (0, 1)$ at zero local coordinates $(q, p) = (0, 0)$ and $e = 0$ that `ertbpHamiltonian 0 μ 0 (localToSynodicPhase .L₁ μ (0, 0))` differs strictly from the literal right-hand side printed on line 331 by $-\frac{1}{2}\mu(1-\mu) < 0$.
- **Formalized statement**: [`effectivePotentialW_collinearPos_L₁`](Papers/arxiv_2510_21937/CollinearPoints.lean), [`effectivePotentialW_collinearPos_L₂`](Papers/arxiv_2510_21937/CollinearPoints.lean), [`effectivePotentialW_collinearPos_L₃`](Papers/arxiv_2510_21937/CollinearPoints.lean), and [`ertbpHamiltonian_zero_ecc_localToSynodicPhase`](Papers/arxiv_2510_21937/CollinearPoints.lean) establish the exact identity with the $+\frac{1}{2}\mu(1-\mu)$ potential constant included.

### 2. Gravitational Multipole Expansion Sign, Scaling, and Low-Order Terms (Section 2.2, lines 353–354)

- **Source statement**: The unnumbered display on lines 353–354 writes $-\frac{1-\mu}{r_1} - \frac{\mu}{r_2} = \sum_{n \ge 2} c_n(\mu)\,\rho^n \mathcal{P}_n(x/\rho)$ in the rescaled local coordinates $(x, y, z)$. Compared to the preceding definition of $c_n(\mu)$ (lines 338–345) and $\Omega$, this display reverses the overall sign, omits the $\gamma_j^2$ scaling factor, and omits the $n = 0$ constant and $n = 1$ dipole terms canceling the centrifugal/barycentric shift at $L_j$ (whereas `\label{ham1}` on line 368 uses the corrected $-\sum_{n \ge 2} c_n(\mu) T_n(x, y, z)$).
- **Counterexample**: [`multipole_display_false_at_zero`](Papers/arxiv_2510_21937/CollinearPoints.lean) proves for every $\mu \in (0, 1)$ and $j \in \{L_1, L_2, L_3\}$ at $q = 0$ that the displayed $n \ge 2$ sum evaluates to $0$, whereas $-\frac{1-\mu}{r_1(L_j)} - \frac{\mu}{r_2(L_j)} < 0$.
- **Formalized statement**: [`hasSum_gravPotential_collinear`](Papers/arxiv_2510_21937/CollinearPoints.lean) establishes the full $n \ge 0$ convergent series $\sum_{n=0}^{\infty} \gamma_j^2 c_n(\mu) T_n(q) = \frac{1-\mu}{r_1} + \frac{\mu}{r_2}$ on $\|q\| < R_j(\mu)$, and [`hasSum_effectivePotentialW_collinear`](Papers/arxiv_2510_21937/CollinearPoints.lean) extracts the quadratic-and-higher tail $\sum_{n \ge 2} c_n(\mu) T_n(q)$ for $(W(q) - W(L_j)) / \gamma_j^2 - \frac{1}{2}\|q\|^2$, matching [`localCollinearHamiltonian`](Papers/arxiv_2510_21937/CollinearPoints.lean).

### 3. Omitted Finite-Order Non-Resonance Hypothesis in Proposition `pro:cm` (Section 2.5, lines 577–601)

- **Source statement**: Proposition `\label{pro:cm}` states that to any order $N \in \mathbb{N}$ a canonical transformation eliminates all true-anomaly $f$-dependence from every normal-form term $K_n$ (property `(iii)`, line 600) while leaving $\{K_n, H_0^{(res)}\} = 0$ (property `(ii)`) and keeping $K_n$ dependent on $(Q_1, P_1)$ only via $Q_1 P_1$, without assuming non-resonance between the vertical frequency $\omega_z = \sqrt{c_2(\mu)}$ and the primary revolution frequency $1$.
- **Counterexamples**:
  - [`ertbp_L₂_resonant_counterexample`](Papers/arxiv_2510_21937/CenterManifoldNormalForm.lean) constructs an actual ERTBP mass ratio $\mu \in (0, 1/2)$ at $L_2$ where $\omega_z = 3/2$ (via `exists_mu_collinearCoeff_L₂_eq_nine_fourths`) and exhibits the degree-2 term $F = e^{-3 i f} q_2^2$, which lies in $\ker(\mathrm{homologicalOp})$, depends nontrivially on $f$, violates `HasResonantBalance`, and cannot be brought to an $f$-independent polynomial by adding any homological coboundary $\mathrm{homologicalOp}(\chi)$.
  - [`ertbp_L₁_resonant_counterexample`](Papers/arxiv_2510_21937/CenterManifoldNormalForm.lean) exhibits the analogous ERTBP counterexample at $L_1$ with $\mu \in (0, 1/2)$ and $\omega_z = 5/2$ ($F = e^{-5 i f} q_2^2$), and [`resonant_counterexample`](Papers/arxiv_2510_21937/HomologicalAlgebra.lean) provides the integer-resonance kernel term $e^{-2 i f} q_2$ at $\omega_z = 2$ violating both `IsAngleIndependent` and `HasEvenPhaseDegree`.
- **Formalized statement**: Under the explicit finite-order non-resonance condition `NonResonantUpTo omegaz (N + 2)` ($k\,\omega_z + m \neq 0$ for $k \in \mathbb{Z}$, $0 < |k| \le N + 2$, $m \in \mathbb{Z}$), [`homological_decomp`](Papers/arxiv_2510_21937/HomologicalAlgebra.lean), [`pro_cm_normal_form`](Papers/arxiv_2510_21937/CenterManifoldNormalForm.lean), and [`pro_cm_collinear`](Papers/arxiv_2510_21937/CenterManifoldNormalForm.lean) prove items `(i)`–`(iii)`, $Q_1 P_1$-dependence, even phase degree, and `expLieEquiv` invertibility. [`earthMoon_L₁_nonResonantUpTo_six`](Papers/arxiv_2510_21937/EarthMoonL1.lean) verifies this hypothesis unconditionally at $N = 4$ (polynomial degree $6$) for Earth–Moon $L_1$ (`earthMoon_L₁_pro_cm`).

### 4. Angle-Argument Typo in Hamilton's Equation `\label{EMJ}` for $\dot{\theta}_z$ (Section 4, line 752)

- **Source statement**: Equation `\label{EMJ}` prints $\dot{\theta}_z = \Omega_z + [2\beta J_z + \sigma J_y + 2\tau J_y \cos(2\theta_y - \theta_z)]$, omitting the coefficient `2` before $\theta_z$ inside the cosine.
- **Counterexample**: [`emj_thetaZ_rhs_paper_typo_counterexample`](Papers/arxiv_2510_21937/HaloBifurcation.lean) proves that at $(\theta_y, \theta_z) = (0, \pi/2)$ with $\tau \neq 0$ and $J_y \neq 0$, the true derivative $\partial K^{(CM)}_{N=1} / \partial J_z$ evaluates $\cos(-\pi) = -1$ whereas the printed expression evaluates $\cos(-\pi/2) = 0$.
- **Formalized statement**: [`hamiltonianVectorField_cmHamiltonianN1`](Papers/arxiv_2510_21937/HaloBifurcation.lean) derives the exact Hamiltonian vector field of `cmHamiltonianN1` under `TauCeti.stdSymplecticForm`, with $\cos(2\theta_y - 2\theta_z)$ in both $\dot{\theta}_y$ and $\dot{\theta}_z$.

### 5. Normalization Conventions in Section 5.4 Analytical Halo Formulas (lines 983 & 987–991)

- **Source statements**:
  1. Line 983 displays $J_{y,H} = (\mathcal{E} + \mathcal{R}_{eq})/2$ and $J_{z,H} = (\mathcal{E} - \mathcal{R}_{eq})/2$, which correspond to the `CPS` ([2015]) action variable $\mathcal{R}_{CPS} = J_y - J_z$ rather than Section 4's `\label{ER}` ($\mathcal{E} = J_y + J_z$, $\mathcal{R} = J_y$).
  2. Lines 987–991 display the halo frequency formula $\Omega_H$ with factors `(1 + 2 β ℰ)` and `(1 + δ)` corresponding to $\omega_z$-normalized `CPS` coefficients $(\alpha/\Omega_z, \beta/\Omega_z, \sigma/\Omega_z, \tau/\Omega_z, (\Omega_y - \Omega_z)/\Omega_z)$ rather than the unnormalized Section 3–4 coefficients of `K^{(tr)}`.
- **Counterexamples**: [`halo_action_line983_discrepancy`](Papers/arxiv_2510_21937/HaloBifurcation.lean) shows that for every non-planar halo orbit ($\mathcal{R}_{eq} \neq \mathcal{E}$), $(\mathcal{E} \pm \mathcal{R}_{eq})/2$ disagrees with $(J_{y,H}, J_{z,H}) = (\mathcal{R}_{eq}, \mathcal{E} - \mathcal{R}_{eq})$; [`haloFreq_line987_unnormalized_discrepancy`](Papers/arxiv_2510_21937/HaloBifurcation.lean) constructs an explicit admissible coefficient tuple (`exampleHaloCoeffs`, $\Omega_z = 2 \neq 1$, $\mathcal{E} = 1$) where substituting unnormalized coefficients into lines 987–991 yields $7/2$ while the true $\dot{\nu}$ equals $11/4$.
- **Formalized statement**: [`erLinearEquiv_symm_halo_actions`](Papers/arxiv_2510_21937/HaloBifurcation.lean) and [`cpsActionR_bridge`](Papers/arxiv_2510_21937/HaloBifurcation.lean) record both conventions and their translation; [`hamiltonianVectorField_ktrHamiltonian_halo_nu`](Papers/arxiv_2510_21937/HaloBifurcation.lean), [`hasDerivAt_ktrHamiltonian_halo_envelope`](Papers/arxiv_2510_21937/HaloBifurcation.lean), and [`haloFreq_cps_bridge`](Papers/arxiv_2510_21937/HaloBifurcation.lean) prove the exact unnormalized $\Omega_H$ formula and its identity with lines 987–991 after $\Omega_z$-rescaling.

### 6. Appendix `τ` Convention vs. `nfcm22` (`\label{frL6num}`, line 1208)

- **Source statement**: The numerical coefficient $\tau = -0.23307061 - 0.002303888\,\mathrm{e}^2$ printed in `\label{frL6num}` records the full `2τ` coefficient multiplying $J_y J_z \cos 2(\theta_y - \theta_z)$ (`CPS` convention) rather than half that value as written in $2\tau \cos 2(\theta_y - \theta_z)$ of `\label{nfcm22}` (line 679).
- **Counterexample**: [`earthMoon_haloBifurcationEnergy_verbatim_tau_erratum`](Papers/arxiv_2510_21937/EarthMoonL1.lean) proves that substituting verbatim `earthMoonCMCoeffs 0.0549` into `\label{bif}` (`haloBifurcationEnergyPlanar`) yields $0.207 < E_1 < 0.21$, incompatible with line 972's $E_1 \simeq 0.30698$.
- **Formalized statement**: [`earthMoonCMCoeffsHalfTau_tau_bridge`](Papers/arxiv_2510_21937/AppendixOrbits.lean) relates the two conventions via $2\tau_{\mathrm{half}} = \tau_{\mathrm{verbatim}}$, and [`earthMoon_haloBifurcationEnergy_ecc`](Papers/arxiv_2510_21937/EarthMoonL1.lean) & [`earthMoon_haloBifurcationEnergy_circular`](Papers/arxiv_2510_21937/EarthMoonL1.lean) prove $E_1(0.0549) \in (0.30699, 0.30700)$ (within $2\times 10^{-5}$ of $0.30688 + 0.03221\,\mathrm{e}^2$, with unrounded circular $(0.30688, 0.30689)$).

---

#### Additional Minor Notational Notes

- **Extended-phase-space action sign (lines 382, 526, 534, 558, 582)**: `\label{ham2}`, and Proposition `\label{pro:cm}` line 582 write `+ F`, whereas lines 526 and 558 write `- J_4` (matching $F = -J_4$, documented in `ComplexNormalForm.lean`).
- **Linear vs. cubic normal-mode truncation in Sections 5.2–5.3 (lines 912–913, 955, 965)**: For $e = 0.2$, solving the first-order (`N = 1`) frequency relations $\Omega_y + 2\alpha J_y = 2$, $\Omega_z + 2\beta J_z = 2$, $\Omega_z + 2\beta J_z = 3/2$ yields $J_y \approx 1.07491$ (cf. $1.075$), $J_z \approx 0.97684$ (cf. $0.9775$), $J_z \approx 2.69923$ (cf. $2.7030$), whereas for $e = 0.0549$ line 913's $J_y = 0.9287$ matches the full second-order (`N = 2`) equation $\Omega_y + 2\alpha J_y + 3\alpha_1 J_y^2 = 2$ ($J_y \approx 0.92873$). `EarthMoonL1.lean` formalizes both `N = 1` (`kappaYLinear`, `kappaZLinear`) and `N = 2` (`kappaY`, `kappaZ`) roots.
- **Appendix symbol typos**: In `\label{chi2}` (lines 1234–1252), $J_3$ denotes $J_z$; in `\label{xf}` (line 1276), $J2$ denotes $J_y$ (`AppendixOrbits.lean`).

## Source & Attribution

- **Title**: *The dynamics around the collinear points of the elliptic three-body problem: a normal form approach*
- **Author(s)**: Alessandra Celletti, Christoph Lhotka, Giuseppe Pucacco
- **Copyright**: Copyright © 2025 Alessandra Celletti, Christoph Lhotka, Giuseppe Pucacco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21937 (`arXiv:2510.21937v1`, compiled LaTeX source `E_HALO_v15_C.tex`); DOI: https://doi.org/10.1016/j.physd.2024.134302; *Physica D: Nonlinear Phenomena*, Volume 468, November 2024, 134302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations across `Papers/arxiv_2510_21937.lean` and `Papers/arxiv_2510_21937/*.lean` live inside `namespace Papers.arxiv_2510_21937` and compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

The formalization covers all analytical results, algebraic normal-form constructions, finite-order canonical transformations, invariant center-manifold reductions, halo bifurcation thresholds, Earth–Moon `L₁` numerical enclosures, and periodic shooting symmetries from Sections 2–6 and the Appendix of `E_HALO_v15_C.tex` (`arXiv:2510.21937v1`):
- Sections 2.1 & 2.3–2.4: rotating-pulsating frame, null extended-phase-space Hamiltonian (`TauCeti.extendedHamiltonian`), `1 / (1 + e cos f)` geometric series, `Sp(4, ℝ)` / `Sp(6, ℝ)` real diagonalization, and `Sp(6, ℂ)` complexification.
- Section 2.2: unique collinear Euler quintic roots `L₁, L₂, L₃`, universal stability bound `1 < c₂(μ)`, resonant parameter roots `ω_z = 3/2` and `5/2`, homogeneous Legendre generating expansion, convergent multipole series, and local rescaled Hamiltonian.
- Sections 2.5 & 3: finite-order extended Lie transform and inductive Proposition `pro:cm` (repaired with explicit finite-order non-resonance `NonResonantUpTo omegaz (N + 2)`), `ℝ⁶` symplectomorphism and `solss` inversion recursion, ERTBP resonance counterexamples, center-manifold collapse (`J_x = q₁ p₁ = 0`), odd-degree cancellation, canonical `QP` action-angle Darboux Jacobian, and center-manifold reduction to `K^{(CM)}`.
- Section 4: Hamilton's equations under `TauCeti.stdSymplecticForm`, `ℰ = J_y + J_z` conservation, canonical `\label{ER}` symplectomorphism, reduced Hamiltonian `K^{(tr)}`, inclined and halo equilibria, bifurcation thresholds `ℰ₁` and `E₁`, envelope-theorem halo frequency `Ω_H`, and `CPS` scaling bridges.
- Section 5 & Appendix: explicit Earth–Moon `L₁` (`μ = 0.012150586`) bracketing for `γ₁`, `c₂`, `λ_x`, `ω_y`, `ω_z`, unconditional verification of `NonResonantUpTo ... 6` instantiating Proposition `pro:cm` at book-keeping order `4` (polynomial degree `6`), planar `2:1` and vertical `2:1`/`3:2` Lyapunov actions and periodicity, halo bifurcation energy `E₁` and physical admissibility, and structural properties of the Appendix normal-form series, generating functions, and Cartesian trajectory expansions (`\label{omyz}`, `\label{chi1}`–`\label{zf}`).

Note on numerical validation runs: Section 6's empirical Wolfram Mathematica `NDSolve` 64-digit numerical integrations and graphical trajectory figures (`Figures 1–8`) are empirical solver artifacts rather than mathematical theorems; the analytical foundations of Section 6—Cauchy–Lipschitz uniqueness, planar invariance, time-reversal parity, periodic shooting equivalence (`P1 ↔ P2`), error-function reductions `F_k, G_k`, and the instantaneous Jacobi function `C_J`—are proved formally. Likewise, the closed-form numerical coefficients printed in the paper's Appendix (`\label{omyz}`, `\label{chi1}`–`\label{zf}`) are formalized verbatim (alongside the `2τ` `CPS` bridge in `earthMoonCMCoeffsHalfTau`) and verified consistent with the analytically bracketed linear frequencies and bifurcation thresholds.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `RotatingPulsating.lean` | Sec 2.1, Sec 2.3 | `orbitalRadius`, `hasDerivAt_comp_trueAnomaly`, `ertbpHamiltonian`, `SolvesErtbpODE`, `ertbpExtendedHamiltonian` |
| `QuadraticHamiltonian.lean` | Sec 2.4 | `hasSum_inv_one_add_mul_cos`, `quadHamiltonian0`, `lambdaX`, `omegaY`, `omegaZ`, `sympDiagMatrix`, `spatialDiagMatrix` |
| `ComplexNormalForm.lean` | Sec 2.4 | `complexifyVec`, `complexifyMatrix_mem_symplecticGroup`, `diagQuadHamiltonianComplex_resonant_split`, `eccentricQuadHamiltonianComplex` |
| `TrigPhasePoly.lean` | Sec 2.5 prep | `TrigPhasePoly`, `trigPoisson`, `trigPoisson_jacobi`, `H0Res`, `homologicalOp`, `homEig` |
| `HomologicalAlgebra.lean` | Sec 2.5 (`pro:cm`) | `IsAngleIndependent`, `DependsOnlyOnProdQ1P1`, `HasResonantBalance`, `NonResonantUpTo`, `homKernel`, `homological_decomp` |
| `LieSeries.lean` | Sec 2.5, Sec 3 | `expLieStep`, `expLieEquiv`, `lieSeriesTransform`, `lieGamma`, `solss_coeff_succ`, `extExpLieStep` |
| `CollinearPoints.lean` | Sec 2.2 | `CollinearPoint`, `collinearDist`, `collinearCoeff`, `one_lt_collinearCoeff_two`, `hasSum_effectivePotentialW_collinear`, `localCollinearHamiltonian` |
| `TimeReversalSymmetry.lean` | Sec 6 | `solvesErtbpODE_unique`, `ertbp_planar_invariance`, `symmetric_planar_orbit_parity`, `hasSymmetricEndpointP2_iff_hasPeriodP1`, `jacobiFunction` |
| `HaloBifurcation.lean` | Sec 4, Sec 5.2–5.4 | `CMNormalFormCoeffs`, `cmHamiltonianN1`, `cmHamiltonianN2`, `erLinearEquiv_isSymplectomorphism`, `ktrHamiltonian`, `haloReq`, `haloBifurcationEnergyPlanar`, `haloFreqUnnormalized` |
| `CenterManifoldNormalForm.lean` | Sec 2.5, Sec 3 | `pro_cm_normal_form`, `pro_cm_collinear`, `spatialDiagEquiv_isSymplectomorphism`, `ertbp_L₂_resonant_counterexample`, `cmRestrict`, `qpToComplex_canonical_darboux`, `eval_cmHamiltonianN1_qpToComplex` |
| `AppendixOrbits.lean` | Appendix, Sec 3, Sec 5 | `earthMoonOmegaY`, `earthMoonOmegaZ`, `earthMoonCMCoeffsHalfTau`, `earthMoonChi1`, `earthMoonChi2`, `earthMoonApproxPos`, periodicity & irrational non-periodicity |
| `EarthMoonL1.lean` | Sec 5 | `earthMoon_c₂_tight_mem_Ioo`, `earthMoon_linear_spectrum`, `earthMoon_L₁_nonResonantUpTo_six`, `earthMoon_L₁_pro_cm`, planar/vertical Lyapunov roots, `earthMoon_haloBifurcationEnergy_ecc`, `earthMoon_halo_physical_admissibility` |

## Build & Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2510_21937'`
- `lake exe axioms --module 'Papers.arxiv_2510_21937'`
