# An Adaptive Switch Strategy for Acquisition Functions in Bayesian Optimization of Wind Farm Layout

Lean 4 formalization of **Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou, and Onur Bilgen**, *"An adaptive switch strategy for acquisition functions in Bayesian optimization of wind farm layout"*, `arXiv:2502.10778v1` (2025-02-15).

## Formalization Notes

The notes below record three formula discrepancies in Section 3 and two notation/quantifier notes in Section 2.3 encountered while formalizing **Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou, and Onur Bilgen**, *"An adaptive switch strategy for acquisition functions in Bayesian optimization of wind farm layout"*, `arXiv:2502.10778v1` (`main.tex` lines 1–807). Each item cites the compiled source location in `arXiv:2502.10778v1`, links the Lean counterexample on non-degenerate domain parameters, and identifies the repaired Lean statement.

---

### 1. Vertical Gaussian Factor in Equation (20a) (`Section 3.2`, `main.tex` line 464, `arXiv:2502.10778v1`)

- **Compiled statement**: Equation (20a) (`main.tex` line 464, in Subsection 3.2 `\label{sec:gch}`) writes the normalized streamwise Gaussian wake velocity behind a rotor as
  $$\frac{u_G}{U_\infty} = 1 - C \exp\!\left(\frac{-(y - y_0)^2}{2\sigma_y^2\, e^{-(z - z_h)^2 / (2\sigma_z^2)}}\right).$$
- **Note**: Placing $e^{-(z - z_h)^2 / (2\sigma_z^2)}$ in the denominator of the lateral exponent instead of multiplying the velocity-deficit Gaussian factor causes the exponential argument to vanish identically along the lateral wake centerline $y = y_0$ for every vertical elevation $z \in \mathbb{R}$. Consequently, $u_G(y_0, z) = U_\infty (1 - C)$ is independent of $z$ and does not recover the freestream velocity $U_\infty$ as $|z - z_h| \to \infty$, contrary to the separable three-dimensional Gaussian wake formulation cited from King et al. (2021) / Bastankhah and Porté-Agel (2014),
  $$\frac{u_G}{U_\infty} = 1 - C \exp\!\left(-\frac{(y - y_0)^2}{2\sigma_y^2}\right)\exp\!\left(-\frac{(z - z_h)^2}{2\sigma_z^2}\right) = 1 - C \exp\!\left(-\frac{(y - y_0)^2}{2\sigma_y^2} - \frac{(z - z_h)^2}{2\sigma_z^2}\right).$$
- **Lean counterexample & amended theorem** (`Papers/arxiv_2502_10778/WakeAerodynamics.lean`):
  - Printed formula: `gaussianWakeVelPaper`, with `gaussianWakeVelPaper_centerline_const_z` and `not_tendsto_gaussianWakeVelPaper_centerline_z` proving that for all physical parameters $U_\infty > 0$, $C \in (0, 1]$, $\sigma_y > 0$, and $\sigma_z > 0$, $z \mapsto u_G^{\text{paper}}(y_0, z)$ fails to converge to $U_\infty$ as $z \to +\infty$.
  - Amended formula: `gaussianWakeVel`, agreeing with the printed expression at hub height $z = z_h$ (`gaussianWakeVel_eq_paper_at_hub`) and recovering $U_\infty$ in both lateral and vertical far-wake limits (`tendsto_gaussianWakeVel_y_atTop`, `tendsto_gaussianWakeVel_z_atTop`) while satisfying physical bounds $U_\infty(1 - C) \le u_G \le U_\infty$ (`gaussianWakeVel_bounds`).

---

### 2. Sign of Turbulent Eddy Viscosity in Equation (25b) (`Section 3.3`, `main.tex` line 514, `arXiv:2502.10778v1`)

- **Compiled statement**: Equation (25b) (`\label{equ:pkmu}`, `main.tex` line 514) defines the $k$-$\varepsilon$ turbulent eddy viscosity as
  $$\mu_t = -\rho C_\mu \frac{k^2}{\varepsilon},$$
  with $C_\mu = 0.09 > 0$ (`main.tex` line 517, citing Launder and Spalding, 1974).
- **Note**: For positive fluid density $\rho > 0$, $C_\mu > 0$, turbulent kinetic energy $k > 0$, and turbulent dissipation rate $\varepsilon > 0$, the leading minus sign makes $\mu_t < 0$. Substituted into the $k$-transport equation (24a) (`\label{equ:turbulence}`, `main.tex` line 505), a constant negative diffusivity $\mu_t / \sigma_k < 0$ renders the diffusion operator anti-diffusive (strictly positive at any spatial critical point of $k$ with strictly negative Laplacian $\Delta k < 0$), whereas the standard Launder–Spalding closure has $\mu_t = +\rho C_\mu k^2 / \varepsilon > 0$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2502_10778/WakeAerodynamics.lean`):
  - Printed formula: `eddyViscosityPaper`, with `eddyViscosityPaper_neg` proving $\mu_t^{\text{paper}} < 0$ for all $\rho, C_\mu, k, \varepsilon > 0$ and `eddyViscosityPaper_antidiffusive_at_max` exhibiting the anti-diffusive sign at a strict spatial maximum of $k$.
  - Amended formula: `eddyViscosity` (`= ρ * C_μ * k^2 / ε`), used in `IsKEpsilonSolutionOn` / `IsKEpsilonSolution` and inhabited by the exact coupled 3D RANS + $k$-$\varepsilon$ solution `isRANSSolution_and_isKEpsilonSolution_homogeneousDecay`.

---

### 3. Transposed Radii in Goldstein Torque Scale Equation (27c) (`Section 3.3`, `main.tex` line 533, `arXiv:2502.10778v1`)

- **Compiled statement**: For the Goldstein tangential body-force profile $f_{i\theta}(r) = A_\theta \frac{r^*\sqrt{1 - r^*}}{r^*(1 - r'_h) + r'_h}$ on the rotor annulus $r \in [R_H, R_P]$ of axial thickness $\Delta > 0$ (Equation (26b), `main.tex` line 524), Equation (27c) (`\label{equ:distributionpara}`, `main.tex` line 533) writes
  $$A_\theta = \frac{105}{8}\frac{Q}{\pi \Delta R_P (3 R_P + 4 R_H)(R_P - R_H)}.$$
- **Note**: Because $r^*(1 - r'_h) + r'_h = r / R_P$, integrating the tangential force moment over the cylindrical disk volume,
  $$\int_0^\Delta \int_0^{2\pi} \int_{R_H}^{R_P} f_{i\theta}(r)\, r \cdot r\,\mathrm{d}r\,\mathrm{d}\theta\,\mathrm{d}x = 2\pi\Delta R_P A_\theta \int_{R_H}^{R_P} r^* \sqrt{1 - r^*}\, r\,\mathrm{d}r,$$
  evaluates via $\int_0^1 u\sqrt{1-u}((R_P - R_H)u + R_H)\,\mathrm{d}u = \frac{4}{105}(3 R_H + 4 R_P)$ (matching $(3 R_H + 4 R_P)$ in the thrust factor $A_x$ of Equation (27b), `main.tex` line 532). With the transposed factor $(3 R_P + 4 R_H)$ in Equation (27c), the integrated rotor torque equals $Q \cdot \frac{3 R_H + 4 R_P}{3 R_P + 4 R_H}$, which differs strictly from $Q$ whenever $Q \neq 0$ and $0 \le R_H < R_P$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2502_10778/WakeAerodynamics.lean`):
  - Printed formula: `goldsteinTorqueScalePaper` and `goldsteinTangentialForcePaper`, with `annularDiskTorque_goldsteinTangentialForcePaper` and `annularDiskTorque_goldsteinTangentialForcePaper_ne` proving `annularDiskTorque Δ R_H R_P (goldsteinTangentialForcePaper Q Δ R_H R_P) ≠ Q` for all $\Delta > 0$, $0 \le R_H < R_P$, and $Q \neq 0$.
  - Amended formula: `goldsteinTorqueScale` and `goldsteinTangentialForce` (using $3 R_H + 4 R_P$), with `annularDiskTorque_goldsteinTangentialForce` proving exact torque recovery `annularDiskTorque Δ R_H R_P (goldsteinTangentialForce Q Δ R_H R_P) = Q` alongside `annularDiskThrust_goldsteinAxialForce` (`= T`).

---

### 4. Formalization Notes on Notation and Quantifiers (`Section 2.3`, `arXiv:2502.10778v1`)

- **Gaussian entropy symbol $\sigma(\boldsymbol{x})$ in Equation (9) (`Section 2.3.2`, `main.tex` lines 267–269, `arXiv:2502.10778v1`)**: Equation (9) writes $H(p(y \mid D_n, \boldsymbol{x})) = \frac{1 + \ln(2\pi)}{2} + \ln(\sigma(\boldsymbol{x}))$, which is exact when $\sigma(\boldsymbol{x}) > 0$ denotes the predictive standard deviation (consistent with $\gamma_{y^*,i}(\boldsymbol{x}) = (y^*_i - \mu(\boldsymbol{x}))/\sigma(\boldsymbol{x})$ in Equation (11), line 279), whereas line 269 verbally refers to $\sigma(\boldsymbol{x})$ as "the Kriging's predicted variances". In `Papers/arxiv_2502_10778/AcquisitionMES.lean`, `diffEntropy_gaussianReal_eq_closed` proves exactness for standard deviation $\sigma > 0$, and `diffEntropy_gaussianReal_ne_gaussianEntropyClosed` records that substituting variance $v \neq 1$ shifts the value by $\frac{1}{2}\ln v \neq 0$; either convention cancels identically in the subtracted MES formula of Equation (12) (`diffEntropy_sub_diffEntropy_upperTruncGaussian`).
- **Sample-index quantifier in Equation (13) (`Section 2.3.3`, `main.tex` line 314, `arXiv:2502.10778v1`)**: The MSP-to-MES switch condition $\sum_{j=1}^d |x^*_j - X_{i,j}| \le \varepsilon,\; i = 1, 2, \dots, M$ expresses proximity of $x^*$ to *some* existing training point ($\exists i,\, \|x^* - X_i\|_1 \le \varepsilon$, formalized as `mspSwitchTriggered` in `AcquisitionMES.lean`), corresponding to the MSP candidate convergence branch `\If{$\boldsymbol{x}_i\ \mathrm{converges}$}` in Algorithm 2 (`\label{algo:bo}`, `main.tex` line 378) and the prose on `main.tex` lines 308–316. Reading `$i = 1, \dots, M$` universally ($\forall i$) at the discrete setting $\varepsilon = 0$ (`main.tex` line 316) is unsatisfiable whenever the training set contains two distinct points (`not_forall_l1Dist_le_zero_of_injective`).

## Source & Attribution

- **Title**: *An adaptive switch strategy for acquisition functions in Bayesian optimization of wind farm layout*
- **Author(s)**: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou, Onur Bilgen
- **Copyright**: Copyright © 2025 Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou, Onur Bilgen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10778 (`arXiv:2502.10778v1`); arXiv math.OC (2025-02-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems in `Papers.arxiv_2502_10778` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no external theorem assumptions, and no open-conjecture hypotheses.

**Formalized vs. empirical scope**:
- **Formalized under standard Lean axioms**: every analytical equation, statistical/probabilistic surrogate formula, differential-entropy and mutual-information derivation, acquisition function, switching and stopping rule, multiplicative constraint-penalty formulation, benchmark function, 3D Gaussian wake velocity profile, 3D incompressible RANS and $k$-$\varepsilon$ PDE system, Goldstein actuator-disk force distribution and 1D momentum relation, discrete layout optimization domain, and 3D cylindrical CFD domain and power-law atmospheric inlet across Sections 2–5 of `arXiv:2502.10778v1` (`main.tex` lines 1–807).
- **Outside formalization scope**: empirical stochastic solver trajectories and numerical wall-clock benchmarks produced by external Python/C++ packages (`SMT` maximum-likelihood Kriging hyperparameter tuning, `SciPy` differential evolution population runs, `FLORIS` engineering wake simulations, `OpenFOAM` finite-volume RANS-ADM mesh discretizations), proprietary wind-turbine manufacturer $C_P$/$C_T$ lookup tables, Case III irregular site coordinate data not tabulated in `main.tex`, and external `figures/*.png` image files omitted from the arXiv TeX source archive.

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.10778v1`) | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| §2.1 Kriging model (`\label{sec:kriging}`, Eq. (1)–(3)) & §2.2 Constrained LHS (`\label{sec:lhs}`, Alg. 1) | Power-exponential correlation ($0 < p \le 2$), Schoenberg/Wendland strict positive definiteness, invertible Gram matrix, constant-trend Kriging predictor and MSE variance, stratified Latin hypercube sampling, iterative feasibility-filtered LHS | `Papers/arxiv_2502_10778/KrigingSampling.lean` |
| §2.3 Acquisition functions (`\label{sec:af}`, Eq. (4)–(13)) | MSP surrogate exploitation, bivariate expected conditional differential entropy and symmetric MES mutual-information identity (Eq. (7)–(8)), Gaussian and upper-truncated Gaussian differential entropies (`InformationTheory.diffEntropy`), closed-form MES information gain, exploitation/exploration monotonicity, $\ell_1$ MSP-to-MES switch criterion, hybrid DE initial population | `Papers/arxiv_2502_10778/AcquisitionMES.lean` |
| §2.4 Penalty function (`\label{sec:penalty}`, Eq. (14)) & §2.6 Ackley benchmark (`\label{sec:experiments}`, Eq. (18)) | Multiplicative constraint penalty and global maximizer equivalence under admissible penalties, $d$-dimensional Ackley function (`4D` and `10D` specializations), unique global minimum at $0$, strict non-global local minima in every nonzero orthant | `Papers/arxiv_2502_10778/AckleyBenchmark.lean` |
| §2.5 BO framework (`\label{sec:boframework}`, Eq. (15)–(17), Alg. 2) & §4.1 settings | Elite-population diversity `sampleStdDev`, Popoviciu's inequality, and pairwise separation lower bound, Kriging-coupled adaptive-switch BO state machine (`krigingBOStep`, `krigingBORun`) maximizing `mspAcquisition` and `krigingMES`, budget and anytime-optimality invariants, finite-domain discrete convergence under $\varepsilon = 0$, automatic `.stoppedMES` global-optimum halting upon exhaustion | `Papers/arxiv_2502_10778/OptimizationFramework.lean` |
| §3.1 WFLO objective (`\label{sec:problem}`, Eq. (19)), §3.2 Gaussian wake (`\label{sec:gch}`, Eq. (20)–(22)), §3.3 CFD RANS-ADM (`\label{sec:cfd}`, Eq. (23)–(29)) | Annual energy production (`8766` h/yr) and turbine-permutation invariance, 3D Gaussian wake deficit and freestream recovery, 3D incompressible RANS and Launder–Spalding $k$-$\varepsilon$ PDEs, Goldstein annular thrust/torque integrals, 1D axial-induction momentum theory, ADM rotor power | `Papers/arxiv_2502_10778/WakeAerodynamics.lean` |
| §4.1–4.2 Low-fidelity WFLO cases (`\label{sec:case_studies}`, Table 1–2) & §5 High-fidelity CFD (`\label{sec:high}`, Fig. 12, Table 3) | $1D \times 1D$ discrete candidate grids, Case I square $[0,18D]^2$ vs. Case II disk ($\text{area ratio} = \pi/4 < 1$), discrete AEP global optimum attainment for 16-turbine layouts, multi-step Kriging-coupled WFLO adaptive-switch trajectory witness (`exists_wflo_krigingBORun_switch_witness`), $24D \times 5D$ cylindrical CFD domain ($\text{volume} = 720\pi D^3$, $z$-axis rotational invariance), divergence-free power-law inlet $U_\infty (z/z_0)^\alpha$ ($\alpha = 0.14$, $z_0 = 90\,\mathrm{m}$) | `Papers/arxiv_2502_10778/WindFarmCasesCFD.lean` |

See `## Formalization Notes` for statement discrepancies and formalization notes recorded against `arXiv:2502.10778v1`.
