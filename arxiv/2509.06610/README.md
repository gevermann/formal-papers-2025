# Fisher Entropic Fokker--Planck Model of Monatomic Rarefied Gases (`arXiv:2509.06610`)

Lean 4 formalization of the mathematical theory and algorithm in *Fisher entropic Fokker--Planck
model of monatomic rarefied gases* by Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and
Hossein Gorji (`arXiv:2509.06610`, staged `2025-09-08` preprint).

## Formalization Notes

All references below are to the compiled source `main.tex` of the
staged `2025-09-08` preprint of *Fisher entropic Fokker--Planck model of monatomic rarefied gases*
by Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji (`arXiv:2509.06610`).
Each item below records a compiled mathematical discrepancy under all standing assumptions,
together with its formal counterexample and amended statement in `namespace Papers.arxiv_2509_06610`
(all proved under standard Lean axioms).

1. **Traceless stress tensor definition (`main.tex:176`, Section 2.2)**
   - **Source statement**: Defines $\sigma_{ij} = \Pi_{ij} - \frac{1}{3} p \delta_{ij}$ alongside
     $p = \frac{1}{3}\mathrm{tr}(\Pi)$.
   - **Note**: With $p = \frac{1}{3}\mathrm{tr}(\Pi)$, the trace of
     $\Pi_{ij} - \frac{1}{3}p\delta_{ij}$ is $3p - p = 2p \neq 0$ whenever $p \neq 0$; the
     traceless stress tensor used later at `main.tex:555` is $\sigma_{ij} = \Pi_{ij} - p\delta_{ij}$.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.source_stressTensor_trace_ne_zero` (evaluates to $2 \neq 0$ on
     `stdGaussian3D`); repaired in `Papers.arxiv_2509_06610.stressTensor` and
     `Papers.arxiv_2509_06610.trace_stressTensor_eq_zero`.

2. **Laplacian factor in Theorem 4.1 and sign/factor of $h[f]$ (`main.tex:330, 443`, Sections 4.2, 4.4, 5.1)**
   - **Source statement**: Theorem 4.1 (Eq. (24), `main.tex:330`)
     states the constraint right-hand side as $(2k+2)(2k+1) c_d \langle \|v'\|^{2k}_2, f\rangle$,
     and `main.tex:443` defines $h[f] = -c_d[f]\langle \|v'\|^{2k}_2, f\rangle$.
   - **Note**: In $\mathbb{R}^3$,
     $\Delta_{v,v}\|v'\|^{2k+2} = (2k+2)(2k+3)\|v'\|^{2k}$ (not $(2k+2)(2k+1)\|v'\|^{2k}$, which
     is the 1D second derivative). Moreover, substituting $\nabla_v \cdot A[f]$ into the entropy
     constraint gives $h[f] = +(2k+2)(2k+3) c_d \langle \|v'\|^{2k}_2, f\rangle$, with the opposite
     sign and missing dimensional factor relative to `main.tex:443`.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.source_entropy_constraint_factor_counterexample`,
     `Papers.arxiv_2509_06610.source_entropy_constraint_residual_of_literal`, and
     `Papers.arxiv_2509_06610.source_entropyRhs_sign_counterexample`; repaired in
     `Papers.arxiv_2509_06610.polyLap_radialEvenPoly_succ`,
     `Papers.arxiv_2509_06610.entropy_constraint_repaired`,
     `Papers.arxiv_2509_06610.hasDerivAt_entropyFunctional_fefp`, and
     `Papers.arxiv_2509_06610.entropyRhs`.

3. **Index set and stabilization sign in weak-consistency moment equations (`main.tex:210, 364, 369–370`, Sections 2.2 & 4.3)**
   - **Source statement**: Eq. (28) (`main.tex:364`) sums $\beta \in I_r^3$ instead of
     $\beta \in \hat{I}_{2k}^3$, and Eq. (29) (`main.tex:369–370`) writes
     $-c_d[f]\langle \nabla_v\|v'\|_2^d \cdot \nabla_v H_\alpha(v'), f\rangle$ in $g_\alpha$
     (and Eq. (13) at `main.tex:210` prints $I_\alpha^3$ for $I_r^3$).
   - **Note**: The drift potential $\Phi^{(r)}$ runs over $\hat{I}_{2k}^3 = I_r^3 \cup \{\varphi\}$,
     so omitting $\beta = \varphi$ drops the $c_\varphi R_{\alpha\varphi}$ coupling term; and moving
     the $-c_d \nabla_v \|v'\|_2^d$ drift term to the right-hand side reverses its sign to
     $+c_d[f]\langle \nabla_v\|v'\|_2^d \cdot \nabla_v H_\alpha(v'), f\rangle$.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.source_weakConsistencyRhs_sign_counterexample` and
     `Papers.arxiv_2509_06610.source_moment_eq_index_set_omits_phi`; repaired in
     `Papers.arxiv_2509_06610.weakConsistencyRhs`,
     `Papers.arxiv_2509_06610.moment_equation_iff_gramMatrix`, and
     `Papers.arxiv_2509_06610.fefpDrift_reconstructCoeffs_weaklyConsistent_and_entropic`.

4. **Positive definiteness of $R[f]$ requires $1 \notin \mathrm{span}\{H_\alpha\}$ (`main.tex:123, 212, 714, 998`, Appendix A)**
   - **Source statement**: Appendix A (`main.tex:998`) deduces strict positivity of
     $\langle \|\sum_\alpha z_\alpha \nabla_v H_\alpha\|^2, f\rangle$ solely from linear
     independence of $\{H_\alpha\}$, and `main.tex:714` includes $1$ in the polynomial list.
   - **Note**: Because $\nabla_v 1 = 0$, linear independence of $\{H_\alpha\}$ allows
     $1 \in \mathrm{span}\{H_\alpha\}$, making $R[f]$ singular. Strict positive definiteness
     requires linear independence of $\{1\} \cup \{H_\alpha\}$ (equivalently linear independence
     of $\{\nabla_v H_\alpha\}$).
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.gramMatrix_not_posDef_of_const_mem` and
     `Papers.arxiv_2509_06610.gramMatrix_monomial3_not_posDef`; repaired in
     `Papers.arxiv_2509_06610.linearIndependent_option_elim_one_iff_pderiv` and
     `Papers.arxiv_2509_06610.gramMatrix_posDef`.

5. **Theorem 4.3 invertibility of $L[f]$ and Maxwellian singularity (`main.tex:521–523, 653–670`, Sections 4.4 & 5.2)**
   - **Source statement**: Theorem 4.3 (`main.tex:521–523`) asserts
     that both linear systems (36) and (37) admit a unique solution whenever $T > 0$, with proof
     (`main.tex:653–670`) claiming the Schur complement of $L[f]$ with respect to $\bar{R}[f]$ is
     $-R^{-1}_{\varphi\varphi} Q_\varphi^2 < 0$.
   - **Note**: The proof conflates $\bar{R}^{-1}$ with the upper-left block $(R^{-1})_{11}$,
     omitting the rank-one Sherman--Morrison term. When $R$ is symmetric positive definite, the
     exact Schur complement is
     $L/\bar{R} = R^{-1}_{\varphi\varphi}\bigl((r \cdot \bar{R}^{-1}\bar{Q})^2 - Q_\varphi^2\bigr)$
     (where $r_\alpha = R_{\alpha\varphi}$ for $\alpha \neq \varphi$), so $L[f]$ is invertible if
     and only if $|r \cdot \bar{R}^{-1}\bar{Q}| \neq |Q_\varphi|$. In particular, at the
     Maxwellian equilibrium `stdGaussian3D` ($T > 0$) with
     $\|v'\|^2 \in \mathrm{span}\{H_\alpha\}_{\alpha \neq \varphi}$ (including the 10-element 3D
     basis of Section 6.1), $r \cdot \bar{R}^{-1}\bar{Q} = Q_\varphi$ and $L[f]$ is singular
     ($\det L[f] = 0$). Off equilibrium, $L[f]$ is invertible (witnessed explicitly on the
     isotropic two-Gaussian mixture `mixGaussian3D`).
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.coupledMatrix_singular_at_maxwellian` and
     `Papers.arxiv_2509_06610.coupledMatrix_basis3D_singular_at_stdGaussian3D`; repaired in
     `Papers.arxiv_2509_06610.schurComplementScalar_coupledMatrix_of_posDef`,
     `Papers.arxiv_2509_06610.isUnit_coupledMatrix_iff`,
     `Papers.arxiv_2509_06610.existsUnique_coupledSystem_iff`, and
     `Papers.arxiv_2509_06610.coupledMatrix_basis3D_invertible_witness`.

6. **Formula typos in $S[f]$ and block inverse $L^{-1}$ (`main.tex:428, 745–750`, Sections 4.4 & 6.2)**
   - **Source statement**: `main.tex:428` inserts an extra summation index $\beta$ in the second
     term of $S[f]$; `main.tex:745` writes $\bar{R}_{10,10}^{-1}$ for $R_{10,10}^{-1}$; and
     `main.tex:747–750` prints a minus sign in the $(1,1)$ block and a plus sign in the $(2,1)$
     block of $L^{-1}$.
   - **Note**: For a symmetric bordered matrix $L = \begin{pmatrix} \bar{R} & \bar{Q} \\ \bar{Q}^T & S \end{pmatrix}$
     with Schur complement $s = L/\bar{R} \neq 0$, the exact inverse has $(1,1)$ block
     $\bar{R}^{-1} + s^{-1} \bar{R}^{-1}\bar{Q}\bar{Q}^T\bar{R}^{-1}$ and $(2,1)$ block
     $-s^{-1} \bar{Q}^T \bar{R}^{-1}$.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.source_coupledMatrix_inv_sign_counterexample`; repaired in
     `Papers.arxiv_2509_06610.coupledScalar_eq_of_isSymm`,
     `Papers.arxiv_2509_06610.inv_coupledMatrix_repaired`,
     `Papers.arxiv_2509_06610.submatrix_inv_shermanMorrison`, and
     `Papers.arxiv_2509_06610.inv_coupledMatrix_basis3D`.

7. **Termwise sum vs. ratio of sums in time scale derivation (`main.tex:566`, Section 4.5)**
   - **Source statement**: Eq. (47) (`main.tex:566`) writes
     $\tau = \frac{2\mu}{p}\sum_{i=1}^3 \frac{(1/\lambda_i - 1)^2\lambda_i}{1/\lambda_i - 1} = \frac{2\mu}{p}$.
   - **Note**: Putting the ratio inside the sum gives
     $\frac{2\mu}{p}\sum_{i=1}^3 (1 - \lambda_i) = \frac{2\mu}{p}(3 - 3) = 0 \neq \frac{2\mu}{p}$
     whenever $\sum_i \lambda_i = 3$ and $\lambda_i \neq 1$. The correct expression equating
     Eqs. (45) and (46) is the global ratio of sums
     $\frac{2\mu}{p}\frac{\sum_i (1/\lambda_i - 1)^2 \lambda_i}{\sum_i (1/\lambda_i - 1)} = \frac{2\mu}{p}$.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.source_timescale_termwise_sum_counterexample`; repaired in
     `Papers.arxiv_2509_06610.sum_fisher_eq_sum_boltz` and
     `Papers.arxiv_2509_06610.timeScale_eq_two_mul_div_iff`.

8. **Theorem 4.4 requires strict stabilization $c_d > 0$ (or $c = 0$) and Section 5.3 generator inequality (`main.tex:598, 695`, Sections 4.6 & 5.3)**
   - **Source statement**: Theorem 4.4 (`main.tex:598`) allows
     $c_d \ge 0$ (defined by Eq. (22)), and Section 5.3 (`main.tex:695`, Eq. (57)) writes
     $-A(v)\cdot \nabla_v V(v) + \sqrt{2\theta/\tau}\,\Delta_{v,v} V(v) \le a V(v)$ for
     $V(v) = \|v\|_2^2$.
   - **Note**: First, $c_d = 0$ is attained by non-Maxwellian densities sharing the $r$-th
     central moment of $f_0$, and a frozen drift with $c_d = 0$ and $c_\varphi > 0$ exhibits
     finite-time explosion before $t = 1$ for both deterministic and positive-noise Brownian paths.
     Second, the generator inequality at `main.tex:695` has a reversed drift sign ($-A\cdot\nabla V$
     instead of $+A\cdot\nabla V$), uses $\sqrt{2\theta/\tau}$ instead of $D$, and fails at
     $v = 0$ where $V(0) = 0$ while $\Delta V(0) = 6 > 0$.
   - **Counterexample and formalization**:
     `Papers.arxiv_2509_06610.not_exists_solvesGlobalAdditivePath_fefpDrift_cd_zero`,
     `Papers.arxiv_2509_06610.not_exists_isGlobalAdditiveSDESolution_fefpDrift_cd_zero`,
     `Papers.arxiv_2509_06610.exists_nonMaxwellian_stabCoeff_eq_zero`,
     `Papers.arxiv_2509_06610.source_generator_eq_fails_at_origin`, and
     `Papers.arxiv_2509_06610.source_generator_eq_wrong_drift_sign`; repaired in
     `Papers.arxiv_2509_06610.existsUnique_solvesGlobalAdditivePath_fefpDrift`,
     `Papers.arxiv_2509_06610.existsUnique_isGlobalAdditiveSDESolution_fefpDrift`, and
     `Papers.arxiv_2509_06610.exists_khasminskii_lyapunov_bound_fefpDrift`.

9. **Section 6.1, Section 6.4, and Appendix C 3D drift, time integration, and matrix typos (`main.tex:720, 727, 771, 779, 1036–1149`)**
   - **Source statements & discrepancies**:
     - `main.tex:720`: $A^{HO}_i$ prints $3 c^{(3)} v'_i \|v\|_2^2$ whereas
       $\partial_{v_i}\|v'\|_2^4 = 4 v'_i \|v'\|_2^2$ (`source_A_HO_cubic_coeff_counterexample`).
     - `main.tex:727`: $c^{(0)}_i$ omits the $1/\rho$ factor on $2\Pi_{ij}c^{(2)}_j$ and places
       $6(q_i/\rho)c^{(3)}$ inside $\sum_{j=1}^3$ (`source_momentumC0_counterexample`; repaired in
       `momentumC0` and `integral_fefpDrift3D_eq_zero`).
     - `main.tex:766`: Omits the tilde on central moments $\tilde{\mathrm{m}}_\alpha^{(p)}$ in the
       Monte Carlo estimator discussion.
     - `main.tex:771`: The split-step noise amplitude $\sqrt{D_n (\tau_n/2)(1 - e^{-2s_n})}$ in
       Eq. (63) scales as $\sqrt{D_n \Delta t}$ as $\Delta t \to 0^+$, missing the factor $2$ needed
       to match Euler--Maruyama $\sqrt{2 D_n \Delta t}$ for Eq. (48)
       (`source_ou_noise_factor_counterexample`; repaired in `halfStepVelocity` and
       `halfStepVelocity_eulerMaruyama_noise_limit`).
     - `main.tex:779`: Eq. (65) defines $\varepsilon_n$ inverted, unsquared, and uncentered as
       $\hat{\mathbb{E}}^{(N)}[\|M_{n+1/2}\|_2^2]/\hat{\mathbb{E}}^{(N)}[\|M_n\|_2^2]$, which
       violates kinetic energy conservation
       (`source_energyScaleFactor_fails_conservation_counterexample`; repaired in
       `energyScaleFactor`, `finalVelocityUpdate_conserves_momentum`, and
       `finalVelocityUpdate_conserves_energy`).
     - `main.tex:1036–1149` (Appendix C): $B$ is asymmetric ($B_{12} = 2\tilde{\mathrm{m}}^{(0)}_{12}$
       vs. $B_{21} = \tilde{\mathrm{m}}^{(0)}_{12}$), $Y$ has factor $8$ instead of $10$, $Q_{10}$
       has $5\tilde{\mathrm{m}}^{(2)}$ instead of $20\tilde{\mathrm{m}}^{(2)}$, and $b$ has
       inconsistent signs and duplicated production indices (`source_appendixC_B_not_symm_counterexample`,
       `source_appendixC_Q_counterexample`, `source_appendixC_b_sign_counterexample`).

## Source & Attribution

- **Title**: *Fisher entropic Fokker-Planck model of monatomic rarefied gases*
- **Author(s)**: Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, Hossein Gorji
- **Copyright**: Copyright © 2025 Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, Hossein Gorji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06610v1 (`arXiv:2509.06610v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, identity, theorem (Theorems 4.1, 4.2, 4.3, 4.4),
  derivation, and algorithm (Algorithm 1) in `main.tex` (Sections
  2--6 and Appendices A and C) is formalized in `namespace Papers.arxiv_2509_06610` and exported
  via `Papers/arxiv-2509.06610.lean`.
- All proofs hold strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero non-standard axioms.
- Where the compiled preprint contains mathematical discrepancies (including the dimensional
  Laplacian factor in Theorem 4.1, the Maxwellian singularity and Sherman--Morrison Schur
  complement in Theorem 4.3, the $c_d = 0$ finite-time blowup in Theorem 4.4, and explicit
  formula/sign typos in Sections 2, 4, 5, 6, and Appendix C), the formalization proves both
  explicit counterexamples to the literal printed expressions and the sharp amended theorems
  together with all downstream claims; see `## Formalization Notes` for details.
- Section 7 (`Numerical results`: DSMC/FP shock-profile simulation plots) and Section 8
  (`Conclusion and final remarks`: prose discussion) contain no mathematical theorems.
- Reusable coercive locally Lipschitz additive-noise SDE theory developed for Theorem 4.4 resides
  in `PaperLib/Probability/StochasticDifferentialEquation/AdditiveNoise/CoerciveDrift.lean`.

## Module Map & Paper Correspondence

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2509.06610/Notation.lean` | Sec. 2.1--2.2, 6.3 | Multi-index sets (`multiIndexSet`, `augmentedIndex`, `radialEvenPoly`), velocity moments & macroscopic fields (`gasDensity`, `meanVel`, `thetaParam`, `pressureTensor`, `stressTensor`, `heatFlux`), `fpOperator`, `linearFpDrift`, `cubicFpDrift`, `IsWeaklyConsistent`, `mcCondExpectation`, `stdGaussian3D`. |
| `Papers/arxiv-2509.06610/EntropyFisher.lean` | Sec. 3, 4.1--4.2, 5.1 | `maxwellBoltzmann3D`, `entropyFunctional` & Gibbs H-theorem minimum (`entropyFunctional_maxwellBoltzmann3D_le`), `fisherInfoRel`, 3D integration by parts, `fefpDrift`, `stabCoeff`, and **Theorem 4.1** (`entropy_constraint_repaired`, `hasDerivAt_entropyFunctional_fefp`). |
| `Papers/arxiv-2509.06610/BoltzmannMoments.lean` | Sec. 4.3 | $O(3)$-invariant sphere integrals on `sphereSurfaceMeasure 3`, Maxwell-molecule Boltzmann production terms (`boltzmann_stressTensor_production`, `boltzmann_heatFlux_production`, `boltzmann_poly_production_closed`). |
| `Papers/arxiv-2509.06610/BoltzmannTrend.lean` | Sec. 4.3 | **Theorem 4.2** (`truesdell_hierarchical_trend_to_equilibrium`, `maxwell_stress_relaxation`, `maxwell_heatFlux_relaxation`): real-analyticity and exponential relaxation of hierarchical moment ODEs. |
| `Papers/arxiv-2509.06610/WeakConsistencyTimeScale.lean` | Sec. 4.3, 4.5 | Weak-consistency moment equations (`weakConsistencyRhs`, `moment_equation_iff_gramMatrix`, `fefpDrift_reconstructCoeffs_weaklyConsistent_and_entropic`) and elliptic-Gaussian entropy decay matching (`ellipticGaussian3D`, `hasDerivAt_entropyFunctional_ellipticGaussian3D_of_stressRelaxation`, `fisherInfoRel_ellipticGaussian3D`, `timeScale_eq_two_mul_div_iff`: $\tau = 2\mu/p$). |
| `Papers/arxiv-2509.06610/LinearSystem.lean` | Sec. 4.4, 5.2, 6.2, App. A | Gram matrix SPD (`gramMatrix_posDef`), **Theorem 4.3** sharp invertibility criterion (`schurComplementScalar_coupledMatrix_of_posDef`, `isUnit_coupledMatrix_iff`, `existsUnique_coupledSystem_iff`), Maxwellian singularity (`coupledMatrix_singular_at_maxwellian`), and Sherman--Morrison block inverse (`inv_coupledMatrix_repaired`, `submatrix_inv_shermanMorrison`). |
| `Papers/arxiv-2509.06610/SDERegularity.lean` | Sec. 4.6, 5.3 | **Theorem 4.4** global pathwise and filtered-space well-posedness of frozen-coefficient FE-FP velocity and position SDEs (`existsUnique_solvesGlobalAdditivePath_fefpDrift`, `existsUnique_isGlobalAdditiveSDESolution_fefpDrift`), Khasminskii Lyapunov bound (`exists_khasminskii_lyapunov_bound_fefpDrift`), and $c_d = 0$ finite-time blowup counterexamples. |
| `Papers/arxiv-2509.06610/Model3DAlgorithm.lean` | Sec. 6.1--6.5, App. C | Explicit 10-element 3D basis (`basis3D`, `gramMatrix_basis3D_posDef`, equilibrium singularity & `mixGaussian3D` non-equilibrium invertibility witness), `fefpDrift3D`, `momentumC0`, split-step velocity update (`finalVelocityUpdate_conserves_momentum`, `finalVelocityUpdate_conserves_energy`, `halfStepVelocity_eulerMaruyama_drift_limit`, `halfStepVelocity_eulerMaruyama_noise_limit`), and **Algorithm 1** (`algTimeStep`, `algTimeStep_conserves_cell_momentum_and_energy`). |
| `Papers/arxiv-2509.06610.lean` | All | Public umbrella re-exporting all eight paper modules. |
