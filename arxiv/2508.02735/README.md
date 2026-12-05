# Floquet Stability of Periodically Stationary Pulses in a Short-Pulse Fiber Laser (`arXiv:2508.02735v1`)

Lean 4 (`v4.36.0`) formalization of Vrushaly Shinglot and John Zweck, *Floquet stability of periodically stationary pulses in a short-pulse fiber laser* (`VSSIAP23Article.tex`, `arXiv:2508.02735v1`, publication date 2024-05-10, DOI `10.1137/23m1598106`).

## Source & Attribution

- **Title**: *Floquet Stability of Periodically Stationary Pulses in a Short-Pulse Fiber Laser*
- **Author(s)**: Vrushaly Shinglot, John Zweck
- **Copyright**: Copyright © 2024 Vrushaly Shinglot, John Zweck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02735 (`arXiv:2508.02735v1`; `NOTICE` lists `arXiv ID: 2508.02735`); DOI: https://doi.org/10.1137/23m1598106; SIAM Journal on Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules compile cleanly with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

Scope of the formalization:
- **Analytical scope**: The spatial differential operators, linearizations, and formal adjoints of the Haus master equation (HME) and focusing cubic nonlinear Schrödinger equation (NLSE) are formalized on the canonical Sobolev chain $H^2(\mathbb{R}, \mathbb{C}) \hookrightarrow H^1(\mathbb{R}, \mathbb{C}) \hookrightarrow L^2(\mathbb{R}, \mathbb{R}^2)$ (using Bessel potential spaces and the unitary angular Fourier transform), while the full coupled PDE well-posedness and global nonlinear round-trip flow $\mathcal{R}$ are modeled via Fréchet- or curve-differentiable symmetry-equivariant transfer maps `R` and their linearizations `M` (as the paper itself defers global existence/smoothness hypotheses on the pulse to prior analytical work `[shinglot2023essential]`). Note also that [`not_hasFDerivAt_kerrStep_L2`](Papers/arxiv_2508_02735/SplitStepAdjoint.lean) proves why linearization of the nonlinear Kerr step genuinely requires $H^1(\mathbb{R}, \mathbb{C}) \hookrightarrow C_0(\mathbb{R}, \mathbb{C})$ rather than $L^2(\mathbb{R}, \mathbb{R}^2)$.
- **Numerical verification scope**: Rather than executing MATLAB BFGS optimization or finite-window FFT eigenvalue solvers inside Lean, Section 7 is represented analytically via the $L^2$ error metrics `absError` and `relError`, Gaussian pulse embeddings `gaussianPulseSchwartz` / `gaussianPulseH2`, exact Cauchy–DFT Fornberg spectral differentiation on polynomials of degree $< M$ (including $M = 4$ cubics), the nonlinear-to-linearized directional derivative bridge `hasDerivAt_hmeNonlinearOp`, and the joint instantiation [`kimLaser_joint_verification`](Papers/arxiv_2508_02735/Verification.lean) on the Kim laser cavity parameters.
- **Statement discrepancies**: Six discrepancies found between the printed source formulas/statements and the mathematical proofs are documented in [Formalization Notes](#formalization-notes), together with verified counterexamples and repaired statements.

## Module Overview

All declarations live in `namespace Papers.arxiv_2508_02735` and are exported by [`Papers/arxiv_2508_02735.lean`](Papers/arxiv_2508_02735/).

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| [`Carriers.lean`](Papers/arxiv_2508_02735/Carriers.lean) | §§2–3 | `RealVec2`, `ComplexVec2`, `PulseL2`, `complexToRealVec`, `scalarToVecPulse`, `planarJ`, `rotOp`, `translatePulse`, `complexifyPulseCLM`, `angularFourierₗᵢ`, `h1ToPulse`, `h2ToPulse`, translation & derivative Fourier identities |
| [`Model.lean`](Papers/arxiv_2508_02735/Model.lean) | §§2–3 | `pulseEnergy`, `saturableGain`, `outputCoupler`, `dispersionCompensator`, `saturableAbsorber`, repaired `linearizedSA` (`hasDerivAt_saturableAbsorber`) vs. `paperLinearizedSA`, `filterOpK`, `dispOpL`, `kerrLinM1`, `kerrLinM2`, `nonlocalGainOpP`, `hmeLinearizedOp`, `hmeAdjointOp`, `roundTripOp`, `monodromyOp`, `hasDerivAt_roundTripOp_kim_comp` |
| [`PoincareMap.lean`](Papers/arxiv_2508_02735/PoincareMap.lean) | §4 | `poincareFunctional`, `normalizedPoincareObj`, `poincareGrad`, Theorem 4.1 variational gradient (`hasFDerivAt_poincareFunctional_pulse`, `hasDerivAt_poincareFunctional_pulse`, `adjoint_kimMonodromyOp`, `poincare_fiber_inner_conservation`, `poincare_fiber_hme_inner_conservation`, `poincare_fiber_adjoint_propagator`), Proposition 4.2 complex phase elimination, and counterexamples |
| [`SplitStep.lean`](Papers/arxiv_2508_02735/SplitStep.lean) | §§5.1–5.2 | Magnus & symmetric exponential splitting accuracy (`splitStepMagnusAccuracy`, `splitStepSymmetricAccuracy`), Lie–Trotter obstruction (`splitStepLieTrotterCounterexamplePulse`), three-level Richardson extrapolation (`splitStepRichardson`), `kerrStep`, `hmeLinearStep`, `gainDeriv`, `gainStepApprox`, `strangStep` |
| [`SplitStepAdjoint.lean`](Papers/arxiv_2508_02735/SplitStepAdjoint.lean) | §§5.3–5.4 | Repaired `hasDerivAt_theta_kerr` vs. `erratum_theta_deriv_missing_gamma_h`, `linKerrStep` (`hasFDerivAt_kerrStep_h1`), `not_hasFDerivAt_kerrStep_L2`, `dGduApprox`, `linHMELinearStep` (`hasDerivAt_hmeLinearStep_wrt_psi`), `gradGApprox`, `adjointLinKerrStep` vs. `paperAdjointLinKerrStep`, `adjointLinHMELinearStep`, `adjointLinStrangStep` (`adjoint_linStrangStep_dGduApprox`) |
| [`Spectrum.lean`](Papers/arxiv_2508_02735/Spectrum.lean) | §6 | `modifiedRoundTripOp`, `modifiedMonodromyOp`, `modifiedMonodromyOpComplex`, `phaseEigenfunction`, `translationEigenfunction`, automatic $\mathbb{R}/\mathbb{C}$ linear independence (`linearIndependent_phase_translation_real`, `linearIndependent_phase_translation_complex`), `two_le_finrank_eigenspace_one_modifiedMonodromyOpComplex`, `exists_counterexample_prop_phtr_zero_pulse`, `nlseSoliton`, soliton modes, conjugate symmetry, `asymptoticModifiedMonodromy`, `essSpecSpiralSet`, and Weyl invariance (`essentialSpectrum_asymptoticModifiedMonodromy_add_nonlocalGain`) |
| [`Verification.lean`](Papers/arxiv_2508_02735/Verification.lean) | §7, §§2–3 | `absError`, `relError`, `gaussianSigma`, `gaussianPulseSchwartz`, `gaussianPulseH2`, `fornbergIntegral_eq_deriv`, `fornbergDFT_eq_deriv_polynomial`, `fornbergDFT_four_eq_deriv_cubic`, `hmeNonlinearOp`, `nlseNonlinearOp`, `hasDerivAt_hmeNonlinearOp`, Kim parameters (`kimRoundTripDispersion_eq`), and `kimLaser_joint_verification` |

## Verification

Build and inspect axioms on the root umbrella module:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_02735
lake exe axioms --module Papers.arxiv_2508_02735
```

## Formalization Notes

Source checked: Vrushaly Shinglot and John Zweck, *Floquet stability of periodically stationary pulses in a short-pulse fiber laser*, `VSSIAP23Article.tex` (`arXiv:2508.02735v1`, `NOTICE` lists `arXiv ID: 2508.02735`, publication date 2024-05-10, DOI `10.1137/23m1598106`). Every item below refers strictly to compiled source text and is accompanied by a verified counterexample and repaired statement inside `Papers.arxiv_2508_02735`.

### 1. Sign of the rank-one term in the linearized saturable absorber (`VSSIAP23Article.tex:450`)

- **Printed statement (Eq. (3.6))**:
  $$\mathcal{U}^{\mathrm{SA}}(\boldsymbol{\psi}_{\mathrm{in}})\mathbf{u}_{\mathrm{in}} = \left(1 - \ell(\boldsymbol{\psi}_{\mathrm{in}}) - \frac{2\ell^2(\boldsymbol{\psi}_{\mathrm{in}})}{\ell_0 P_{\mathrm{sat}}}\boldsymbol{\psi}_{\mathrm{in}}\boldsymbol{\psi}_{\mathrm{in}}^T\right)\mathbf{u}_{\mathrm{in}}.$$
- **Formalization note**: Differentiating $\mathcal{P}^{\mathrm{SA}}(\boldsymbol{\psi}) = \left(1 - \frac{\ell_0}{1 + \|\boldsymbol{\psi}\|^2/P_{\mathrm{sat}}}\right)\boldsymbol{\psi}$ (Eq. (2.9)) yields a $+$ sign in front of the rank-one saturation term, because $\ell(\boldsymbol{\psi})$ decreases as $\|\boldsymbol{\psi}\|^2$ increases.
- **Lean verification ([`Model.lean`](Papers/arxiv_2508_02735/Model.lean))**:
  - Repaired operator and exact pointwise Fréchet / $L^2$ directional derivative: `linearizedSA`, `coeFn_linearizedSA_loss_form`, `hasFDerivAt_saPointwise`, `hasDerivAt_saturableAbsorber`, `adjoint_linearizedSA`.
  - Disproof of the printed `-` formula (`paperLinearizedSA`): `paperLinearizedSA_ne_linearizedSA`, `not_hasDerivAt_paperLinearizedSA`, and concrete unit-box witness `exists_pulse_paperLinearizedSA_ne`.

### 2. Complex Poincaré functional reduction (Proposition 4.2; Eqs. (4.13)–(4.17), `VSSIAP23Article.tex:608–670`)

- **Printed statement**: Defines $\mathcal{E}(\psi_0, \theta) = \frac{1}{2}\|\mathcal{R}(\psi_0) - e^{i\theta}\psi_0\|_{L^2(\mathbb{R}, \mathbb{C})}$, writes $(\cos\theta, \sin\theta) = (G, H)/\sqrt{G^2 + H^2}$, and states that $(\psi_0, \theta)$ is a local minimum of $\mathcal{E}$ iff $\psi_0$ is a local minimum of $\mathcal{F}$.
- **Formalization notes**:
  1. Eq. (4.13) omits the square exponent on the $L^2$ norm (needed for the trigonometric expansion in Eq. (4.18)).
  2. The unit-direction formula and local-minimum equivalence omit the nondegeneracy condition $G(\psi_0)^2 + H(\psi_0)^2 > 0$.
  3. The forward and backward local-minimum equivalence omits the condition that $\theta$ is an optimal phase for $\psi_0$ (`IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ ψ₀ τ) θ`, plus local continuity of $\mathcal{R}_{\mathbb{C}}$ at $\psi_0$ for the forward direction).
- **Lean verification ([`PoincareMap.lean`](Papers/arxiv_2508_02735/PoincareMap.lean))**:
  - Repaired results: `scalarPoincareFunctional_eq_sub`, `optCosSin_eq_cos_sin_optPhase`, `isLocalMin_scalarPoincareFunctional_theta_iff`, `hasFDerivAt_reducedPoincareFunctional`, `isLocalMin_scalarPoincareFunctional_iff`.
  - Counterexamples: `erratum_norm_unSquared_ne`, `erratum_degenerate_GH_globalMin_ne_optCosSin` (nonzero pulse $e_0 = \mathbf{1}_{[0,1)}$ with $R_{\mathbb{C}}(\cdot) = \mathbf{1}_{[1,2)}$, giving $G^2 + H^2 = 0$, global minimum at $\theta = 0$, and no scalar multiple of $(G, H)$ matching $(\cos\theta, \sin\theta)$), `erratum_localMin_reduced_not_localMin_arbitrary_theta`, `erratum_degenerate_GH_localMin_E_not_localMin_F`.

### 3. Missing factor $\gamma h$ in $\theta'(\epsilon)$ (proof of Proposition 5.4, `VSSIAP23Article.tex:1010–1011`)

- **Printed proof formula (`VSSIAP23Article.tex:1010–1011`)**: Writes $\theta'(\epsilon) = 2\gamma h\,\boldsymbol{\psi}(t)^T \mathbf{u}(t) + 2\epsilon\|\mathbf{u}(t)\|^2$ for $\theta(\epsilon) = \gamma\|\boldsymbol{\psi} + \epsilon\mathbf{u}\|^2 h$.
- **Formalization note**: Differentiating $\gamma\|\boldsymbol{\psi} + \epsilon\mathbf{u}\|^2 h$ gives $2\gamma h\,\langle \boldsymbol{\psi}, \mathbf{u}\rangle + 2\epsilon \gamma h\,\|\mathbf{u}\|^2$, missing $\gamma h$ on the $\epsilon$-dependent remainder (the stated proposition at $\epsilon = 0$ is unaffected).
- **Lean verification ([`SplitStepAdjoint.lean`](Papers/arxiv_2508_02735/SplitStepAdjoint.lean))**: `hasDerivAt_theta_kerr`, `erratum_theta_deriv_missing_gamma_h`, and concrete Kim-parameter witness `exists_witness_theta_deriv_missing_gamma_h`.

### 4. Missing step size $h$ in the adjoint linearized Kerr operator (`VSSIAP23Article.tex:1195–1198`)

- **Printed formula (Eq. (5.58), Proposition 5.6)**:
  $$[\exp(\mathcal{B}(t+h, t))]^* = (\mathbf{I} - 2\gamma \boldsymbol{\psi}(t)\boldsymbol{\psi}(t)^T \mathbf{J})\,\mathbf{R}(-\gamma\|\boldsymbol{\psi}(t)\|^2 h).$$
- **Formalization note**: Taking the Hilbert-space adjoint of the linearized Kerr solution operator in Proposition 5.4 ($\mathbf{R}(\gamma\|\boldsymbol{\psi}\|^2 h)(\mathbf{I} + 2\gamma h\,\mathbf{J}\boldsymbol{\psi}\boldsymbol{\psi}^T)$) preserves the step-size factor $h$ in $(\mathbf{I} - 2\gamma h\,\boldsymbol{\psi}\boldsymbol{\psi}^T \mathbf{J})\,\mathbf{R}(-\gamma\|\boldsymbol{\psi}\|^2 h)$.
- **Lean verification ([`SplitStepAdjoint.lean`](Papers/arxiv_2508_02735/SplitStepAdjoint.lean))**:
  - Repaired adjoint: `adjointLinKerrStep`, `coeFn_adjointLinKerrStep_matrix_form`, `adjoint_linKerrStep`.
  - Disproof of the printed missing-$h$ operator (`paperAdjointLinKerrStep`): `paperAdjointLinKerrStep_ne_adjointLinKerrStep` and Gaussian $H^1$ Kim-parameter witness `exists_pulse_paperAdjointLinKerrStep_ne`.

### 5. Nonvanishing pulse hypothesis in Proposition 6.1 (`VSSIAP23Article.tex:1328–1352`)

- **Printed statement**: States for any periodically stationary pulse $\boldsymbol{\psi}$ with $\boldsymbol{\psi}, \boldsymbol{\psi}_x \in L^2(\mathbb{R}, \mathbb{R}^2)$ that $\widetilde{\mathcal{M}}\mathbf{u}_{\mathrm{ph}} = \mathbf{u}_{\mathrm{ph}}$, $\widetilde{\mathcal{M}}\mathbf{u}_{\mathrm{tr}} = \mathbf{u}_{\mathrm{tr}}$, and hence $\lambda = 1$ is an eigenvalue of $\widetilde{\mathcal{M}}$ with multiplicity at least two.
- **Formalization note**: The conclusion that $\lambda = 1$ is an eigenvalue requires $\boldsymbol{\psi} \neq 0$ (otherwise $\mathbf{u}_{\mathrm{ph}} = \mathbf{u}_{\mathrm{tr}} = 0$, and an attenuated linear cavity satisfies $\mathcal{R}(0) = \mathbf{R}(\theta)0$ with $\|\widetilde{\mathcal{M}}\| < 1$). Once $\boldsymbol{\psi} \neq 0$ with $\boldsymbol{\psi} \in H^1(\mathbb{R}, \mathbb{C})$, linear independence of $\mathbf{u}_{\mathrm{ph}}$ and $\mathbf{u}_{\mathrm{tr}}$ holds automatically.
- **Lean verification ([`Spectrum.lean`](Papers/arxiv_2508_02735/Spectrum.lean))**:
  - Repaired statements: `linearIndependent_phase_translation_real`, `linearIndependent_phase_translation_complex`, `exists_two_dim_subspace_eigenspace_one_modifiedMonodromyOpComplex`, `two_le_finrank_eigenspace_one_modifiedMonodromyOpComplex`.
  - Counterexample at $\boldsymbol{\psi} = 0$: `exists_counterexample_prop_phtr_zero_pulse`.

### 6. Jordan-block relation for the NLSE soliton frequency mode (`VSSIAP23Article.tex:1373`)

- **Printed remark**: For $\psi(t, x) = A\,\mathrm{sech}\{A[x - x_0 + \Omega t]\}\,\exp\{i[\Phi + \tfrac{1}{2}(A^2 - \Omega^2)t - \Omega x]\}$, states $\mathcal{L}\psi_A = A\psi_\Phi$ and $\mathcal{L}\psi_\Omega = A\psi_{x_0}$.
- **Formalization note**: Under this parameterization at $(t, x_0, \Omega, \Phi) = (0, 0, 0, 0)$, differentiating yields $\psi_\Omega(y) = -i y w(y)$ and $\psi_{x_0}(y) = -w'(y)$, which satisfy $\mathcal{L}\psi_\Omega = -\psi_{x_0}$ rather than $A\psi_{x_0}$ (while $\mathcal{L}\psi_A = A\psi_\Phi$ holds as printed).
- **Lean verification ([`Spectrum.lean`](Papers/arxiv_2508_02735/Spectrum.lean))**: `nlseSolitonLinOp_solitonModeA`, `nlseSolitonLinOp_solitonModeOmega`, and concrete counterexample `nlseSolitonLinOp_solitonModeOmega_ne` at $A = 2$, $y = 1$.
