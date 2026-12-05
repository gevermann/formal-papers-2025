# Formalization of `arXiv:2510.27615v3`

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Liyao Lyu and Huan Lei, *"A stochastic branching particle method for solving non-conservative reaction-diffusion equations"*, `arXiv:2510.27615v3` (`main.tex`), proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A stochastic branching particle method for solving non-conservative reaction-diffusion equations*
- **Author(s)**: Liyao Lyu, Huan Lei
- **Copyright**: Copyright © 2025 Liyao Lyu, Huan Lei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27615 (`arXiv:2510.27615v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every item below refers to `arXiv:2510.27615v3` (`main.tex`, compiled text before `\end{document}` at line 1712). Each discrepancy was uncovered during formal verification in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and is accompanied by an exact machine-checked theorem or counterexample in `Papers/arxiv-2510.27615/`.

---

### 1. Section 2.5 (`sec:interpolation`, `main.tex:455-491`, Eq. (19)): Orthonormal Fourier Basis Normalization

- **Paper statement**: Defines the 1D real Fourier basis on $[-\pi, \pi]^d$ (equivalently $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$) as (`main.tex:474-480`)
  $$\phi_k(x) = \begin{cases} \frac{1}{\sqrt{2\pi}}, & k = 0, \\ \frac{1}{\sqrt{2\pi}} \cos(kx), & k \in \mathbb{Z}_+, \\ \frac{1}{\sqrt{2\pi}} \sin(kx), & k \in \mathbb{Z}_-. \end{cases}$$
- **Issue**: While $\phi_0(x) = (2\pi)^{-1/2}$ is $L^2([-\pi,\pi])$-normalized ($\int_{-\pi}^\pi \frac{1}{2\pi}\,dx = 1$), the nonzero modes $k \neq 0$ omit the factor $\sqrt{2}$ and satisfy $\int_{-\pi}^\pi |\phi_k(x)|^2\,dx = \frac{1}{2} \neq 1$. Consequently, the resulting truncated Fourier operator attenuates every nonzero mode by $1/2$ and is not an orthogonal projection ($\mathcal{P}_K^2 \neq \mathcal{P}_K$).
- **Exact formalization & counterexample**: In `FourierTorus.lean`, `realTrig1D` uses the $L^2(\mathbb{T})$-orthonormal normalization $(2\pi)^{-1/2}$ for $k = 0$ and $\pi^{-1/2}$ for $k \neq 0$ (`integral_realTrig1D_mul`, `integral_realTrigProd_mul`, `cubeProjFun_idem`), while `realTrigPaper1D`, `cubeProjPaperFun_realTrig1D_one`, `cubeProjPaperFun_not_idem`, and `integral_sub_cubeProjPaperFun_sq_eq_quarter` formalize the paper's unnormalized basis and prove its $1/2$ attenuation and non-idempotence.

---

### 2. Section 3, Eqs. (21) & (23) (`main.tex:532-555, 586-596, 657-680`) & Proposition 2 (`prop:u_K_mu`, `main.tex:558-575`): Multiplier Regularity, Compensated Martingales, Trace vs. Rank-One Quadratic Variation, and Inhomogeneous $O(1/N)$ Gronwall Source

- **Paper statement**:
  1. Proposition 2 (`prop:u_K_mu`, `main.tex:558-575`) assumes only that $a$ and $r$ are bounded and Lipschitz continuous, and uses $H^{s-1}$ / $H^s$ multiplier estimates (`main.tex:614-627, 653`) for $s > d/2 + 1$.
  2. Eq. (21) (`main.tex:532-555`) separates out the finite-variation reaction drift $+\int_0^t \langle f, r(\mathcal{P}_K \mu^N)\mu^N\rangle\,d\tau$ on `main.tex:540` while writing the birth/death integrals against uncompensated counting processes $\mathcal{R}^{N,\text{birth}}_i, \mathcal{R}^{N,\text{death}}_i$ (`main.tex:543-546`).
  3. Applying Hilbert-space Itô's formula to $E_K(t) = \frac{1}{2}\|e_K(t)\|_{H^{-s}}^2 = \frac{1}{2}\sum_k (1 + |k|^2)^{-s} \langle \phi_k, u_K - \mu^N\rangle^2$, Eq. (23) (`main.tex:586-596`) writes the Brownian and jump quadratic variations as rank-one evaluations along $\phi_K = (I - \Delta)^{-s} e_K$,
     $$I_4 = \frac{D}{N^2}\sum_{i \in \mathcal{I}(t)} |\nabla (I - \Delta)^{-s} e(X_i)|^2, \qquad I_5 = \frac{1}{2N^2}\sum_{i \in \mathcal{I}(t)} |\phi_K(X_i)|^2 |r(\mathcal{P}_K\mu^N(X_i))|,$$
     then bounds $I_4 + I_5 \le \frac{C}{N} E_K(t)$ (`main.tex:657-680`) to claim the homogeneous Gronwall estimate $\mathbb{E}[E_K(t)] \le \exp(C t)\mathbb{E}[E_K(0)]$ (`main.tex:569-574, 684-696`).
- **Issues**:
  1. Composition with a Lipschitz function does not preserve $H^\sigma(\mathbb{T}^d)$ for $\sigma > 3/2$ (in particular, for $d = 1, s = 3$, $s - 1 = 2$). Moreover, for nonlinear $a$ or $r$ acting on $\mathcal{P}_K \mu^N$ (where $\mu^N$ is a finite sum of Dirac masses), $\|\mathcal{P}_K \mu^N\|_{L^\infty}$ and $\|a(\mathcal{P}_K \mu^N)\|_{H^{s-1}}$ grow with $K$, so only in the constant-coefficient case is the Gronwall constant independent of $K$ (whereas $N$-independence holds in both the nonlinear $C^{2q}$ and constant-coefficient regimes).
  2. Subtracting the compensator from $\mathcal{R}^{N,\text{birth}}_i, \mathcal{R}^{N,\text{death}}_i$ is required in Eq. (21) so the reaction drift is not double-counted and the jump integrals are zero-mean martingales.
  3. Because the particles' Brownian motions and jump processes are independent across $i \in \mathcal{I}(t)$, applying Itô's formula mode-by-mode to $\frac{1}{2}\sum_k (1 + |k|^2)^{-s} e_k(t)^2$ produces the **Hilbert-space trace** quadratic variation
     $$I_4^{\text{true}} = \frac{D}{N^2}\sum_{i \in \mathcal{I}(t)} \sum_{j=1}^d \|\partial_j \delta_{X_i}\|_{H^{-s}}^2 = \frac{D |\mathcal{I}(t)|}{N^2} C_{\text{grad}}(d,s), \qquad I_5^{\text{true}} = \frac{C_{\text{Agmon}}(d,s)^2}{2 N^2}\sum_{i \in \mathcal{I}(t)} |r(\mathcal{P}_K \mu^N(X_i))|,$$
     rather than the rank-one projections $I_4, I_5$ onto $\phi_K = (I - \Delta)^{-s} e_K$. Indeed, for $N = 1$ Brownian particle on $\mathbb{T}^1$ ($D = 1, a \equiv 0, r \equiv 0$) and $u_K \equiv (2\pi)^{-1}$, translation invariance makes $E_K(t)$ deterministically constant ($\frac{d}{dt}\mathbb{E}[E_K(t)] = 0$), whereas $\partial_x (I - \Delta)^{-s}(u_K - \delta_{X_t})(X_t) = 0$ by oddness in $k$, so the paper's rank-one formula gives $I_1 + I_2 + I_3 + I_4 + I_5 = -\|e\|_{H^{-(s-1)}}^2 + 2 E_K \le -\frac{1}{8\pi} < 0 \neq 0$.
  4. Because $I_4^{\text{true}} + I_5^{\text{true}} = O(1/N)$ is an inhomogeneous source term rather than $O(E_K(t)/N)$, no $N$-uniform homogeneous bound $\mathbb{E}[E_K(T)] \le C_T \mathbb{E}[E_K(0)]$ can hold across deterministic initial $N$-particle configurations: equispaced $N$-point configurations on $\mathbb{T}^1$ satisfy $E_K(0) = O(N^{-2})$ while independent Brownian diffusion drives $\mathbb{E}[E_K(1)] \ge \frac{1 - e^{-2}}{16\pi N} = \Omega(N^{-1})$. Crucially, combining the exact inhomogeneous bound $\mathbb{E}[E_K(t)] \le C_T(\mathbb{E}[E_K(0)] + 1/N)$ with the i.i.d. initial Monte Carlo sampling bound $\mathbb{E}[E_K(0)] \le C_s / N$ (`main.tex:1027-1028`) recovers the paper's headline total error estimate Eq. (27) (`main.tex:1029`) with $N$-independent constant (and fully $(K, N)$-uniform constant in the constant-coefficient case).
- **Counterexamples & exact formalization**:
  - `FractionalSobolev.lean` (`not_mem_fracSobolev_two_lipschitz_comp_trigPoly`) proves Lipschitz non-preservation of $H^2(\mathbb{T}^1)$, while `norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le` proves the $H^\sigma$-multiplier bound for $C^{2q}$ coefficients ($2q > d/2 + \sigma$).
  - `BranchingProcessCalculus.lean` (`IsBranchingDiffusionProcess`, `expected_sobErrEnergy_iid_le`) abstracts the continuous-time jump-diffusion SDE of Eq. (21) into its first- and second-moment Dynkin equations against $C^2(\mathbb{T}^d)$ test functions, and `ConstCoeffBranchingModel.lean` (`isBranchingDiffusionProcess_constCoeff`) realizes this abstraction concretely as a non-degenerate $N$-particle process in the constant-coefficient case, together with the exact i.i.d. initial bound $\mathbb{E}[E_K(0)] \le \frac{C_{\text{Agmon}}(d,s)^2}{2N}$.
  - `Eq37Counterexamples.lean` proves both `eq37_rank_one_qv_discrepancy` (strict discrepancy $\le -\frac{1}{8\pi} < 0$ vs. $\frac{d}{dt}\mathbb{E}[E_K(t)] = 0$ on $(0, 1)$) and `prop31_homogeneous_gronwall_not_uniform_in_N` (non-existence of any $N$-uniform homogeneous constant $C$).
  - `ParticleSpatialCoercivity.lean` and `ParticleConvergence.lean` prove the exact Hilbert-space Itô/Dynkin identity (`hasDerivAt_expectedParticleSobErrEnergy`), the amended $N$-uniform $C^{2q}$ Proposition 2 (`prop_u_K_mu` with explicit $N$-independent, $K$-dependent constant), and the fully $(K, N)$-uniform constant-coefficient Proposition 2 (`prop_u_K_mu_linear_uniform`).
  - `JointConvergenceAndAlgorithms.lean` proves the combined Eq. (27) bounds (`combined_hneg_s_error_bound_general`, `combined_hneg_s_error_bound`, `combined_hneg_s_error_bound_galerkin_linear_uniform`) with explicit $N$-independent prefactor `combinedErrorConstGeneral` in the nonlinear $C^{2q}$ case and explicit $(K, N)$-uniform prefactor `combinedLinearUniformConst` in the constant-coefficient case.

---

### 3. Section 3, Proposition 3 (`prop:u_u_K`, `main.tex:933-945`): Dependence of $C_T$ on $\|u\|_{L^\infty}$

- **Paper statement**: States Proposition 3 (`prop:u_u_K`, `main.tex:933-945`) with a constant $C_T > 0$ depending only on $T$ and the coefficients $a, r, D$, omitting $\|u\|_{L^\infty}$ in the advection and reaction estimates $E_1, E_3$ (`main.tex:970-972, 1005-1015`).
- **Issue**: Bounding $|(r(u) - r(\mathcal{P}_K u_K)) u| \le C_{b,\text{lip}} |u - \mathcal{P}_K u_K| \|u\|_{L^\infty}$ introduces a factor of $\|u\|_{L^\infty}$ into the Gronwall exponent. Without an $L^\infty$ bound on $u$, no uniform constant $C_T$ exists even when $|r(z)| \le 1$ and $\operatorname{Lip}(r) = 1$.
- **Counterexample & exact correction**:
  - `ErrorEstimates.lean` (`prop_u_u_K_requires_linfty_bound`) tests the instantaneous spatial energy derivative `prop32EnergyRhs` for $d = 1, D = 1, a \equiv 0, r(z) = \sin z$, and spatially constant data $u(t, x) \equiv 2\pi n$, $u_K(t, x) \equiv 2\pi n + \pi/2$ (so $(I - \mathcal{P}_0)u = 0$), proving that the instantaneous relative $L^2$ error growth rate is unbounded as $n \to \infty$.
  - `ErrorEstimates.lean` (`prop32_spatial_energy_bound`, `prop32GronwallConst`, `prop_u_u_K`, `prop_u_u_K_uniform`) proves Proposition 3 with explicit $(m, K, u, u_K)$-independent constant `prop32GronwallConst d D T C_blip M_u` depending on $M_u \ge \sup_{t \in [0, T]} \|u(t)\|_{L^\infty}$, together with its quantified uniform existential form `prop_u_u_K_uniform`.

---

### 4. Section 4 (`sec:extension`, `main.tex:1072-1143`, Algorithm 5 `alg:ks`): Keller–Segel Reaction Normalization, Diffusion Strength, and Drift Sign

- **Paper statement**: Rescaling $u = Z_u \rho_u$ and $v = Z_v \rho_v$ (`main.tex:1075-1078`) in the 2D Keller–Segel system (`equ:KS`, `main.tex:193-198`)
  $$\partial_t u - \nabla \cdot (\nabla u - \chi(u)\nabla v) = f_u(u, v), \qquad \partial_t v - \Delta v = f_v(u, v),$$
  Section 4 (`main.tex:1100`) and Algorithm 5 (`alg:ks`, `main.tex:1124, 1131`) specify:
  1. birth–death rates $\tilde{r}_u(\rho_u, \rho_v) = \frac{f_u(Z_u \rho_u, Z_v \rho_v)}{\rho_u}$ and $\tilde{r}_v(\rho_u, \rho_v) = \frac{f_v(Z_u \rho_u, Z_v \rho_v)}{\rho_v}$;
  2. diffusion strengths $\sigma_u = \sigma_v = 1$;
  3. chemotactic drift $b_u = -\frac{Z_v}{Z_u \rho_u}\chi(Z_u \rho_u)\nabla\rho_v$.
- **Issue**:
  1. Dividing $f_u(Z_u \rho_u, Z_v \rho_v)$ by $\rho_u$ rather than $Z_u \rho_u$ (and similarly for $\rho_v$) leaves an extra factor of $Z_u$ (resp. $Z_v$) in $\partial_t \rho_u$ and $\partial_t \rho_v$.
  2. Matching unit diffusion $\Delta \rho_u, \Delta \rho_v$ via the Kolmogorov forward operator $\tilde{\mathcal{A}}p = -\nabla \cdot (bp) + \frac{1}{2}\sigma^2 \Delta p$ (`main.tex:321`) requires $\frac{1}{2}\sigma^2 = 1$, i.e., $\sigma_u = \sigma_v = \sqrt{2}$ rather than $1$.
  3. Matching $-\nabla \cdot (\frac{Z_v}{Z_u}\chi(Z_u \rho_u)\nabla\rho_v)$ via $-\nabla \cdot (b_u \rho_u)$ requires $b_u = +\frac{Z_v}{Z_u \rho_u}\chi(Z_u \rho_u)\nabla\rho_v$ rather than $-$.
- **Exact verification & formalization**: In `ChemotaxisSystems.lean`, we prove the exact rescaled equivalence (`isKellerSegelSolution_normalized_iff`), the exact Kolmogorov forward operator identities with $\sigma_u = \sigma_v = \sqrt{2}$ and $+b_u$ (`kolmogorovForwardTorus_ks_match_u`, `kolmogorovForwardTorus_ks_match_v`), and the three discrepancy witnesses (`ks_unscaled_reaction_discrepancy`, `ks_sigma_one_diffusion_discrepancy`, `ks_drift_sign_discrepancy`).

## Module Architecture

All declarations live strictly inside `namespace Papers.arxiv_2510_27615` and are exported via `Papers/arxiv-2510.27615.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `StochasticBranching.lean` | Sections 2.3–2.4, `alg:sde`, `alg:birthdeath`, `prop:stochastic_branch` (Prop. 1) | `ParticleConfig`, `empiricalMeasure`, `listEmpiricalMeasure`, `eulerMaruyamaPoint`, `sdePropagate`, `branchOffspringLaw`, `birthDeathList`, `postBranchEmpiricalMeasure`, `prop_stochastic_branch_hasLaw`, `prop_stochastic_branch_real_c2b`, `variance_postBranchEmpiricalMeasure_le` |
| `FourierTorus.lean` | Section 2.5, `alg:interpolate` (Alg. 3) | `Torus2Pi`, `torusMeasure`, `realTrig1D`, `realTrigProd`, `cubeModes`, `cubeTrigCoeff`, `cubeMeasureCoeff`, `cubeProjFun`, `cubeProjMeasure`, `torusPartialDeriv`, `torusGrad`, `torusDiv`, `torusLaplacian`, `cubeProjPaperFun_not_idem` |
| `FractionalSobolevBase.lean` | Section 3 | `TorusFracSobolev`, `besselShift`, `besselPotential`, `fracSobolevPairing`, `fracPartialDeriv`, `fracLaplacian`, `fracSobolevPairing_fracLaplacian_besselShift` |
| `FractionalSobolevEmbeddings.lean` | Section 3 | `l2ToFracSobolev`, `fracSobolevToL2`, `smoothToFracSobolev`, `norm_sq_sub_cubeProjFun_smooth_le`, `measureToFracSobolev`, `diracFracSobolev`, `cubeProjFrac` |
| `FractionalSobolevEval.lean` | Section 3 | `agmonConst`, `fracSobolevEval`, `abs_fracSobolevEval_le`, `sum_sq_torusGrad_fracSobolevEval_le`, `mulCoeff`, `modeBox` |
| `FractionalSobolev.lean` | Section 3 | `mulModeOp`, `mulSmoothFracSobolev`, `norm_mulSmoothFracSobolev_le`, `norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le`, `not_mem_fracSobolev_two_lipschitz_comp_trigPoly` |
| `ChemotaxisSystems.lean` | Sections 2.1–2.3, 4 (`alg:ks`, Alg. 5), 5 | `scalarADRRhs`, `IsScalarADRSolution`, `torusMass`, `hasDerivAt_torusMass`, `sbmTorusStep`, `integral_sbmTorusStep`, `IsKellerSegelSolution`, `ks_unscaled_reaction_discrepancy`, `ks_sigma_one_diffusion_discrepancy`, `ks_drift_sign_discrepancy`, `case2_chemical_mass_exact` |
| `ErrorEstimates.lean` | Section 3 (`equ:projected` Eq. (20), `prop:u_u_K` Prop. 3) | `gronwall_nonneg_bound`, `projectedADRRhs`, `IsProjectedADRSolution`, `prop32_spatial_energy_bound`, `prop32GronwallConst`, `prop_u_u_K`, `prop_u_u_K_uniform`, `prop_u_u_K_requires_linfty_bound` |
| `BranchingProcessCalculus.lean` | Section 3 (Eq. (21), initial sampling) | `sobErrEnergy`, `sobErrHi`, `concreteFluxDiff`, `concreteReactDiff`, `IsBranchingDiffusionProcess`, `initDensityMeasure`, `expected_sobErr_sq_iid_eq`, `expected_sobErrEnergy_iid_le` |
| `GaussianSteinSemigroup.lean` | Section 3 | `torusShift`, `stdGaussianVec`, `stein_coord_torusShift`, `singleParticleSemigroup`, `hasDerivAt_singleParticleSemigroup` |
| `ConstCoeffBranchingModel.lean` | Section 3 | `ConstCoeffBDSpace`, `constCoeffBDMeasure`, `constCoeffBDAlive`, `constCoeffBDPos`, `constCoeffBD_iid_init`, `isBranchingDiffusionProcess_constCoeff` |
| `ParticleSpatialCoercivity.lean` | Section 3 (`prop:u_K_mu`, Prop. 2) | `prop31TrueTermI4`, `prop31TrueTermI5`, `prop31TrueQvRate`, `prop31_true_spatial_energy_bound`, `prop31_true_spatial_energy_bound_smooth`, `prop31_true_spatial_energy_bound_constCoeff`, `integrable_particleSobErrEnergy`, `integrable_fullSobErrSq` |
| `ParticleConvergence.lean` | Section 3 (`prop:u_K_mu`, Prop. 2) | `continuousOn_expectedParticleSobErrEnergy`, `hasDerivAt_expectedParticleSobErrEnergy`, `prop_u_K_mu`, `prop_u_K_mu_linear_uniform` |
| `Eq37Counterexamples.lean` | Section 3 (`## Formalization Notes` Item 2) | `eq37_rank_one_qv_discrepancy`, `prop31_homogeneous_gronwall_not_uniform_in_N` |
| `JointConvergenceAndAlgorithms.lean` | Section 3 (Eq. (27), `alg:linear` Alg. 4) & Section 4 (`alg:ks` Alg. 5) | `combinedErrorConstGeneral`, `combinedLinearUniformConst`, `combined_hneg_s_error_bound_general`, `combined_hneg_s_error_bound`, `combined_hneg_s_error_bound_galerkin_linear_uniform`, `sbmLinearStepParticles`, `sbmLinearRun`, `ksStepParticles`, `ksStepFieldU`, `ksStepFieldV`, `ksRun`, `witness_2d_error_estimates_joint` |

## Formalization Context

During formalization of `arXiv:2510.27615v3` (`main.tex`), we identified and formalized exact repairs and counterexamples for mathematical/notational discrepancies in Sections 2.5, 3, and 4 of the manuscript; see `## Formalization Notes` for full details and exact Lean witnesses.
