# Bridging Statistical Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework (`arXiv:2505.01019v1`)

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source `RDF_17_T.tex` of Netzer Moriya, *Bridging Statistical Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework* (`arXiv:2505.01019v1`), along with the corrected formulations and compiling counterexamples formalized in [`EquivalenceBRDF.lean`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean) under **standard Lean axioms**.

---

### 1. Radial Zernike Polynomial Sum Denominator (Appendix B.2, `RDF_17_T.tex:1460`)

- **Compiled source statement**: For even $n$, equation `RDF_17_T.tex:1460` writes the radial polynomial as
  $$R_n^0(\rho) = \sum_{k=0}^{n/2} \frac{(-1)^k (n - k)!}{k! \left(\frac{n}{2} - k\right)! \left(\frac{n}{2} + k\right)!} \rho^{n - 2k},$$
  with $\left(\frac{n}{2} + k\right)!$ in the second denominator factor in place of a second factor of $\left(\frac{n}{2} - k\right)!$.
- **Note**: Because the standard radial Zernike polynomial for azimuthal order $m = 0$ is $R_{2r}^0(\rho) = P_r^{(0,0)}(2\rho^2 - 1) = \sum_{k=0}^r \frac{(-1)^k (2r - k)!}{k! ((r - k)!)^2} \rho^{2r - 2k}$, replacing one factor of $(r - k)!$ by $(r + k)!$ alters every $k \ge 1$ term. For $n = 2$ ($r = 1$), the printed formula gives $2\rho^2 - \tfrac{1}{2}$ instead of $2\rho^2 - 1$, violating both unit-boundary normalization $R_2^0(1) = 1$ ($3/2 \ne 1$) and radial orthogonality to $R_0^0(\rho) = 1$ ($\int_0^1 (2\rho^2 - \tfrac{1}{2})\rho\,\mathrm{d}\rho = \tfrac{1}{4} \ne 0$).
- **Formal repair & counterexample**: Both the shared library (`Polynomial.zernikeRadial`) and the formalization use the standard radial Zernike polynomial. The discrepancy is verified in [`erratum_radial_zernike_sum_counterexample`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean#L324-L369).

---

### 2. Hankel and Circular-Aperture Fourier Transform of Radially Symmetric Zernike Modes (Sections 2.3.2, 2.4.1, 2.4.3 & Appendices B.4–B.5, `RDF_17_T.tex:500, 764, 770, 811, 1496, 1506, 1514`)

- **Compiled source statement**: For even $n = 2m$, equations `RDF_17_T.tex:500, 1496, 1506, 1514` write
  $$\int_0^1 R_n^0(\rho) J_0(2\pi f_r R \rho)\,\rho\,\mathrm{d}\rho = \frac{(-1)^{n/2}}{2\pi\sqrt{n+1}} \frac{J_{n+1}(2\pi f_r R)}{(f_r R)^{n+1}}, \qquad F_{n0}(f_r) = \frac{(-1)^{n/2} i^n}{2\pi (f_r R)^{n+1}} J_{n+1}(2\pi f_r R),$$
  and `RDF_17_T.tex:764, 770, 811` propagate the $(f_r R)^{-(2n+2)}$ power into $|F_{n0}(f_r)|^2$.
- **Note**:
  1. **Radial denominator exponent**: Noll's Hankel identity for the $m = 0$ radial polynomial $R_{2m}^0(\rho)$ evaluates to
     $$\int_0^1 R_{2m}^0(\rho) J_0(2\pi f_r R \rho)\,\rho\,\mathrm{d}\rho = (-1)^m \frac{J_{2m+1}(2\pi f_r R)}{2\pi f_r R},$$
     with linear denominator $f_r R$ independent of $n = 2m$, rather than $(f_r R)^{n+1}$.
  2. **Angular normalization and $i^n$ phase**: Since $\int_0^{2\pi} e^{-i 2\pi f_r R\rho \cos(\theta - \phi_f)}\,\mathrm{d}\theta = 2\pi J_0(2\pi f_r R\rho)$ is purely real and $Z_{2m,0}(x) = \sqrt{2m+1}\,R_{2m}^0(\|x\|)$ (with the unit-disk $1/\pi$ normalization), integrating over the unit disk cancels $2\pi$ rather than retaining $\frac{1}{2\pi}$ and introduces no factor $i^n$:
     $$\int_{B(0, 1)} Z_{2m}^0(x)\, e^{-i 2\pi R \langle \xi, x \rangle}\,\mathrm{d}x = (-1)^m \sqrt{2m+1}\, \frac{J_{2m+1}(2\pi R \|\xi\|)}{R \|\xi\|}.$$
- **Formal repair & counterexample**: The exact Hankel and unit-disk Fourier transforms are proved unconditionally in `PaperLib.Analysis.OrthogonalPolynomials.ZernikeHankel` (`Polynomial.integral_zernikeRadial_mul_besselJ_zero`, `Polynomial.fourierTransform_zernikeDisk_zero`), `PSDModels.lean` uses the exact $(f_r R)^{-2}$ spectral kernel in `radialZernikeSpectralWeight` (under which the Gaussian spectral weights satisfy rigorous super-exponential cutoff decay), and the $m = 0$ and $m = 1$ discrepancies are proved in [`erratum_hankel_zernike_exponent_counterexample`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean#L377-L428).

---

### 3. Longitudinal vs. Transverse Deflection Direction (Appendix A.3, `RDF_17_T.tex:1373` vs. `187, 429, 1379`)

- **Compiled source statement**: In Appendix A.3, `RDF_17_T.tex:1373` writes the deflection vector as $\mathbf{D}(\mathbf{r}_0) = \delta\theta \cdot \mathbf{r}_0$ along the nominal reflection unit vector $\mathbf{r}_0$, immediately before `1379` sets $\mathbf{D}(\mathbf{r}_0) = -\frac{\lambda}{4\pi}\nabla\Phi(x,y)$ and Section 2.2.4 (`429`) specifies $\mathbf{D}(\mathbf{r}_0) = \mathbf{t}\theta$ with unit vector $\mathbf{t}$ orthogonal to $\mathbf{r}_0$.
- **Note**: Any nonzero scalar multiple $c \cdot \mathbf{r}_0$ is parallel to $\mathbf{r}_0$ (changing only length along $\mathbf{r}_0$ rather than ray angle) and has zero component in the plane orthogonal to $\mathbf{r}_0$, whereas the true angular deflection vector $\mathbf{t}\theta$ is orthogonal to $\mathbf{r}_0$.
- **Formal repair & counterexample**: Section 2.2.4 (`RayDeflection.lean`) uses the orthogonal direction $\mathbf{r}(\theta) = \mathbf{r}_0 \cos\theta + \mathbf{t} \sin\theta$ (`perturbedDirection`) and transverse surface gradient `rayDeflection`, and [`erratum_longitudinal_deflection_counterexample`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean#L435-L455) exhibits $\mathbf{r}_0 = (0, 0, 1)$ and $\mathbf{D} = (d_x, d_y, 0) \ne 0$.

---

### 4. Unit-Disk Area Normalization in Zernike Orthonormality (Sections 2.3.2 and 2.3.4, `RDF_17_T.tex:528, 594`)

- **Compiled source statement**: Equations `RDF_17_T.tex:528, 594` write unit-disk orthonormality without the $1 / \pi$ area normalization:
  $$\iint_{x^2 + y^2 \le 1} Z_i(\rho,\theta)\, Z_j(\rho,\theta)\,\rho\,\mathrm{d}\rho\,\mathrm{d}\theta = \delta_{ij}.$$
- **Note**: With standard Zernike normalization $Z_{00} = 1$ (and $Z_{n0} = \sqrt{n+1}\,R_n^0$), integrating over the unit disk of area $\pi$ yields $\iint_{\rho \le 1} Z_{00}^2\,\rho\,\mathrm{d}\rho\,\mathrm{d}\theta = \pi \ne 1$, so orthonormality requires the area factor $1 / \pi$: $\frac{1}{\pi}\iint_{\rho \le 1} Z_i Z_j = \delta_{ij}$.
- **Formal repair & counterexample**: Parseval's identity in `StatisticalZernike.lean` (`truncatedZernikePhase_unitDisk_parseval`, `expected_unitDisk_variance_truncatedZernikePhase`) includes the $1/\pi$ factor, and [`erratum_zernike_area_normalization_counterexample`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean#L460-L481) verifies that the unnormalized integral of $Z_{00}^2$ equals $\pi \ne 1$ while $(1/\pi) \int_{B(0, 1)} Z_{00}^2 = 1$.

## Source & Attribution

- **Title**: *Bridging Statistical Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2025 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01019 (`arXiv:2505.01019v1`); App. Opt. Vol. 64, Issue 23, pp. 6830-6847 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a formalization in Lean 4 (`v4.36.0`, `module` system) of the mathematical definitions, analytical derivations, probabilistic modal properties, and geometric-optics theorems from Netzer Moriya's paper (`arXiv:2505.01019v1`, source file `RDF_17_T.tex`, Sections 1–5 and Appendices A–C).

- **Theoretical vs. Numerical Scope**: In `RDF_17_T.tex` (Section 4 and Conclusion), numerical Monte Carlo ray-tracing experiments comparing $10^5$ sampled rays against Harvey–Shack simulations are explicitly deferred to companion Part II; this formalization covers the analytical theorems, probabilistic moment/concentration identities, volumetric metrics, and physical regime inequalities proved in the paper itself, and repairs four mathematical discrepancies documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2505_01019.lean`](Papers/arxiv_2505_01019/) — root re-export module for `Papers.arxiv_2505_01019`.
- [`Defs.lean`](Papers/arxiv_2505_01019/Defs.lean) — core definitions (`opticalPathDiff`, `wavefrontPhase`, `rayDeflection`, `obliqueRayDeflection`, `perturbedDirection`, `IsSmallAngleValid`, `IsObliqueSmallAngleValid`, `uniformBandPSD`, `gaussianPSD`, `freqStdOfCorrLen`, `gaussianAngularStd`, `zernikeSpectralWeight`, `radialZernikeSpectralWeight`, `truncatedZernikePhase`, `IsTruncationAccurate`, `fourierPhaseScreen`, `harveyShackBRDF`, `focalPlaneIntersection`, `imperfectFocalBody`, `normalizedCrossCorrelation`, `truncationError`, `IsPhysicalRegimeValid`) and `@[simp]` expansion lemmas.
- [`RayDeflection.lean`](Papers/arxiv_2505_01019/RayDeflection.lean) — OPD-to-phase conversion, gradient chain rules for normal and oblique incidence, ray-deflection superposition linearity, small-angle criteria and physical benchmarks, 3D perturbed unit-ray norm and Taylor linearization error bounds, and exact phase-averaged mean-square gradient and deflection identities for Fourier phase screens.
- [`PSDModels.lean`](Papers/arxiv_2505_01019/PSDModels.lean) — 2D integrals and amplitude-variance inversions for uniform band-limited and Gaussian PSDs, correlation-length identities, radial Zernike spectral weights and narrow-band bounds, factorial and Stirling super-exponential cutoff decay bounds with mirror benchmarks, and power-law high-frequency truncation scaling.
- [`StatisticalZernike.lean`](Papers/arxiv_2505_01019/StatisticalZernike.lean) — unit-disk Parseval identity on orthonormal Zernike modes, additive composition of systematic and roughness aberrations, Gaussian aberration coefficient laws and pairwise covariances, correlated Cholesky modal synthesis, spectral truncation tail bounds, and $2/N \to 0$ realization variance decay via the fourth standard normal moment.
- [`EquivalenceBRDF.lean`](Papers/arxiv_2505_01019/EquivalenceBRDF.lean) — height-to-phase-to-deflection PSD cancellation chain, normalized BRDF angular probability density, focal-plane intersection radius and hollow-cone bounds, normalized cross-correlation Cauchy–Schwarz and scale-invariance theorems, imperfect focal body monotonicity/scaling, physical-regime bounds, and compiling counterexamples for the four compiled source discrepancies.
- [`PaperLib/Analysis/OrthogonalPolynomials/ZernikeHankel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/ZernikeHankel.lean) — upstream Hankel transform of radial Zernike polynomials $\int_0^1 R_{2m}^0(\rho) J_0(a\rho)\rho\,\mathrm{d}\rho = (-1)^m J_{2m+1}(a)/a$ and 2D circular-aperture Fourier transform $\int_{B(0, 1)} Z_{2m}^0(x) e^{-i 2\pi R \langle \xi, x \rangle}\,\mathrm{d}x$.
- `## Formalization Notes` — statement discrepancies identified in `arXiv:2505.01019v1` (`RDF_17_T.tex`) together with their formal repairs and compiling counterexamples.
