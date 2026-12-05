# PDESpectralRefiner: Achieving More Accurate Long Rollouts with Spectral Adjustment

Formalization in Lean 4 of the mathematical definitions, schedules, propositions, spectral Gaussian noise equivalence, and fluid-dynamics PDE formulation from Li Luo, *PDESpectralRefiner: Achieving More Accurate Long Rollouts with Spectral Adjustment* (`arXiv:2506.10711v1`).

## Formalization Notes

The notes below record three formula discrepancies identified in the compiled LaTeX source (`aaai25.tex`) of Li Luo, *PDESpectralRefiner: Achieving More Accurate Long Rollouts with Spectral Adjustment* (`arXiv:2506.10711v1`). Machine-checked counterexamples for each printed formula are provided in `Papers/arxiv_2506_10711/Errata.lean`.

### 1. Trigonometric Factor Order in Proposition 1, Equation (14) (`aaai25.tex:529-530`)

- **Source location**: `aaai25.tex`, Proposition 1, Equation (14) (lines 529–530), in `arXiv:2506.10711v1`.
- **Note**: For the blurring schedule $\tau_t = \frac{\sigma_B^2}{2}\sin^4\!\left(\frac{\pi t}{2}\right)$ (defined on line 433), the time derivative is
  $$\frac{d\tau_t}{dt} = 2\pi \sigma_B^2 \sin^3\!\left(\frac{t\pi}{2}\right)\cos\!\left(\frac{t\pi}{2}\right).$$
  Applying the chain rule $\frac{\partial r_t^2}{\partial \phi_t} = \frac{\partial r_t^2}{\partial t} \frac{\partial t}{\partial \phi_t}$ yields the factor $\sin^3\!\left(\frac{t\pi}{2}\right)\cos\!\left(\frac{t\pi}{2}\right)$ in the blurring-rate term of $\frac{\partial r_t^2}{\partial \phi_t}$. Equation (14) prints $\cos^3\!\left(\frac{t\pi}{2}\right)\sin\!\left(\frac{t\pi}{2}\right)$ instead.
- **Counterexample and formalization**:
  - `Papers.arxiv_2506_10711.printedBlurRadiusSqDerivPhi` and `Papers.arxiv_2506_10711.printedBlurRadiusSqDerivPhi_counterexample` (`Papers/arxiv_2506_10711/Errata.lean`) prove that the printed formula differs from the exact derivative at $(\sigma_0, \sigma_B, \Lambda, t) = (1/2, 1, 1, 1/3)$.
  - `Papers.arxiv_2506_10711.blurRadiusSqDerivPhi` and `Papers.arxiv_2506_10711.hasDerivAt_ellipticRadiusSq_phi` (`Papers/arxiv_2506_10711/VPrediction.lean`) state and prove the exact chain-rule derivative with $\sin^3\!\left(\frac{t\pi}{2}\right)\cos\!\left(\frac{t\pi}{2}\right)$.

### 2. Power of $r_t$ in the Radial Numerator Coefficient of Proposition 2, Equation (15) (`aaai25.tex:569`)

- **Source location**: `aaai25.tex`, Proposition 2, Equation (15) (line 569), in `arXiv:2506.10711v1`.
- **Note**: From the forward process $\mathbf{u}_{\mathbf{z}_t} = \alpha_t d_t \mathbf{u}_{\mathbf{x}} + \sigma_t \mathbf{u}_{\boldsymbol{\epsilon}}$ and the velocity decomposition $\hat{\mathbf{v}}_t = \frac{1}{r_t}\left(\alpha_t \mathbf{u}_{\boldsymbol{\epsilon}} - \sigma_t d_t \mathbf{u}_{\mathbf{x}}\right) + \frac{1}{2 r_t^2}\frac{\partial r_t^2}{\partial \phi_t} \mathbf{u}_{\mathbf{z}_t}$ (Equations (12)–(13), lines 526–527), eliminating $\mathbf{u}_{\boldsymbol{\epsilon}}$ gives
  $$r_t \sigma_t \hat{\mathbf{v}}_t = \left(\alpha_t + \frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t}\sigma_t\right)\mathbf{u}_{\mathbf{z}_t} - d_t \mathbf{u}_{\mathbf{x}},$$
  so solving for $\mathbf{u}_{\mathbf{x}}$ yields $\frac{1}{2 r_t}\frac{\partial r_t^2}{\partial \phi_t}\sigma_t$ in the coefficient of $\mathbf{u}_{\mathbf{z}_t}$. Equation (15) prints $\frac{1}{2 r_t^2}\frac{\partial r_t^2}{\partial \phi_t}\sigma_t$ (with $r_t^2$ instead of $r_t$ in the denominator, matching the coefficient from Equations (12)–(13) before multiplying through by $r_t$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2506_10711.printedBlurSampleFromVelocity` and `Papers.arxiv_2506_10711.printedBlurSampleFromVelocity_counterexample` (`Papers/arxiv_2506_10711/Errata.lean`) prove that the printed formula fails to recover $\mathbf{u}_{\mathbf{x}} = 1$ on the variance-preserving schedule $(\alpha, \sigma) = (3/5, 4/5)$ at $(\Lambda, \tau, \frac{\partial r_t^2}{\partial \phi_t}) = (1, 1, 1)$ with $\mathbf{u}_{\boldsymbol{\epsilon}} = 0$.
  - `Papers.arxiv_2506_10711.blurSampleFromVelocity` and `Papers.arxiv_2506_10711.blurSampleFromVelocity_eq_ux` (`Papers/arxiv_2506_10711/VPrediction.lean`) state and prove exact sample recovery with $\frac{1}{2 r_t}$.

### 3. Numerator Powers of $\alpha_{t|s}$ and $\alpha_s$ in the Reverse Posterior Mean, inline after Equation (5) and Equation (9) (`aaai25.tex:393, 439`)

- **Source location**: `aaai25.tex`, inline after Equation (5) and Equation (9) (lines 393 and 439), in `arXiv:2506.10711v1`.
- **Note**: For the linear Gaussian Markov chain $q(\mathbf{z}_s \mid \mathbf{x}) = \mathcal{N}(\alpha_s \mathbf{x}, \sigma_s^2 \mathbf{I})$ and $q(\mathbf{z}_t \mid \mathbf{z}_s) = \mathcal{N}(\alpha_{t|s}\mathbf{z}_s, \sigma_{t|s}^2 \mathbf{I})$, completing the square in the posterior density $q(\mathbf{z}_s \mid \mathbf{z}_t, \mathbf{x}) \propto q(\mathbf{z}_t \mid \mathbf{z}_s) q(\mathbf{z}_s \mid \mathbf{x})$ gives precision $\sigma_{t \to s}^{-2} = \sigma_{t|s}^{-2}\alpha_{t|s}^2 + \sigma_s^{-2}$ and posterior mean
  $$\bm{\mu}_{t \to s}(\mathbf{z}_t, \mathbf{x}) = \sigma_{t \to s}^2 \left(\frac{\alpha_{t|s}}{\sigma_{t|s}^2}\mathbf{z}_t + \frac{\alpha_s}{\sigma_s^2}\mathbf{x}\right).$$
  The formulas inline after Equation (5) and in Equation (9) print $\alpha_{t|s}^2$ and $\alpha_s^2$ in the numerators of the weights on $\mathbf{z}_t$ and $\mathbf{x}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2506_10711.printedDdpmPosteriorMean` and `Papers.arxiv_2506_10711.printedDdpmPosteriorMean_counterexample` (`Papers/arxiv_2506_10711/Errata.lean`) verify that on the variance-preserving transition $(\alpha_{t|s}, \sigma_{t|s}) = (\alpha_s, \sigma_s) = (1/2, \sqrt{3}/2)$ with $\mathbf{x} = 1$ and $\mathbf{z}_t = \alpha_{t|s}\alpha_s \mathbf{x} = 1/4$, the printed formula evaluates to $1/4$ rather than the true posterior mean $\alpha_s \mathbf{x} = 1/2$.
  - `Papers.arxiv_2506_10711.ddpmPosteriorMean` and `Papers.arxiv_2506_10711.ddpmPosteriorMean_self` (`Papers/arxiv_2506_10711/Schedules.lean`) state and prove the exact Gaussian Bayesian posterior mean with first powers $\alpha_{t|s}$ and $\alpha_s$.

## Source & Attribution

- **Title**: *PDESpectralRefiner: Achieving More Accurate Long Rollouts with Spectral Adjustment*
- **Author(s)**: Li Luo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.10711 (`arXiv:2506.10711v1`); arXiv cs.CE (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2506_10711/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_10711`.

- **Formalized mathematical content**:
  - **Section 3.1 & Table 1**: Autoregressive PDE forward rollout iteration (`rolloutIterate`), one-step MSE loss (`oneStepMseLoss`), unrolled multi-step MSE loss (`unrolledMseLoss`), and autonomous/exact-solver properties.
  - **Section 3.2**: Variance-preserving DDPM noise schedules (`IsVariancePreserving`, trigonometric parametrization `isVariancePreserving_cos_sin` and inverse `isVariancePreserving_arctan`), exact DDPM reverse posterior variance and mean (`ddpmPosteriorVar`, `ddpmPosteriorMean`), and standard circular v-prediction (`ddpmVelocity`, orthogonality `ddpmVelocity_inner_eq_zero`, sample/noise recovery `ddpmVelocity_recover_sample`, `ddpmVelocity_recover_noise`, and initial-step target `ddpmVelocity_initial_step`).
  - **Sections 3.3 & 4, Figure 1, Proposition 1, & Proposition 2**: Exponential noise schedules (`expNoiseSigma`, `expNoiseAlpha`), blurring schedules $\tau_t$ (`blurTauSin4`, `blurTauCos2`, `blurTauSin2`), downward and upward per-mode spectral scaling factors (`downwardScale`, `upwardScale`, `dampedDownwardScale`), spectral forward corruption (`spectralForward`), elliptic trajectory radius $r_t$ (`ellipticRadius`), frequency-dependent signal-to-noise ratio monotonicity (`spectralSnr_downward_lt_ddpm`, `spectralSnr_upward_gt_ddpm`, `spectralSnr_downward_anti`, `spectralSnr_upward_mono`), orthogonal tangential/radial velocity decomposition (`blurTangentialVelocity`, `blurRadialUnit`, `blurRadialVelocity`, `blurVelocity`, `blurTangentialVelocity_inner_eq`), chain-rule derivatives $\frac{\partial r_t^2}{\partial \phi_t}$ and $\frac{\partial r_t}{\partial \phi_t}$ (`blurRadiusSqDerivPhi`, `hasDerivAt_ellipticRadiusSq_phi`, `hasDerivAt_ellipticRadius_phi`), initial-step MSE training objective recovery (`blurVelocity_initial_cos2_eq_neg_ux`, `oneStepMseLoss_blurVelocity_initial_cos2`, `blurVelocity_initial_sin2`), and exact sample and noise reconstruction (`blurSampleFromVelocity`, `blurSampleFromVelocity_eq_ux`, `blurNoiseFromVelocity`, `blurNoiseFromVelocity_eq_uε`).
  - **Section 4.1.1**: Unitary 1D and 2D discrete Fourier transforms on `ZMod N` and `ZMod N₁ × ZMod N₂` (`unitaryDft1D`, `unitaryDft2D`) and proof that i.i.d. real $\mathcal{N}(0, 1)$ spatial noise transforms to real $\mathcal{N}(0, 1)$ at self-conjugate modes ($2k = 0$, including DC modes $[0]$ and $[0, 0]$) and standard complex Gaussian $\mathcal{CN}(0, 1)$ ($\mathcal{N}(0, 1/2)$ real and imaginary parts with zero covariance and unit expected squared modulus) at generic modes ($2k \neq 0$).
  - **Section 5.1**: Spatial divergence (`spatialDiv`), derivation of incompressibility $\nabla \cdot \mathbf{v} = 0$ from mass conservation $\partial_t \rho + \nabla \cdot (\rho \mathbf{v}) = 0$ for constant nonzero density (`spatialDiv_eq_zero_of_const_density`), and the incompressible Navier–Stokes PDE system (`IsIncompressibleNavierStokes`).
- **Omitted empirical material**: Neural-network architecture details (U-Net / FNO), training hyperparameters, and numerical PDE benchmark evaluations in Sections 4.2, 5.2–5.4, and 6 are empirical/experimental and not formalized.

## Module Organization

- `Papers/arxiv_2506_10711.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_2506_10711/Schedules.lean`: Rollout iterates, MSE loss functions, variance-preserving and blurring schedules, spectral scaling factors, elliptic radius, SNR monotonicity, phase invariance, and DDPM reverse posterior moments.
- `Papers/arxiv_2506_10711/VPrediction.lean`: Circular DDPM v-prediction, elliptic trajectory decomposition (Figure 1), Proposition 1 tangential/radial velocity and chain-rule derivatives, initial-step MSE loss recovery, and Proposition 2 sample/noise reconstruction.
- `Papers/arxiv_2506_10711/SpectralGaussian.lean`: Unitary 1D and 2D DFT Gaussian noise equivalence theorems and the incompressible Navier–Stokes equations.
- `Papers/arxiv_2506_10711/Errata.lean`: Compiling counterexamples and exact algebraic repairs for the three compiled formula discrepancies documented in `## Formalization Notes`.
