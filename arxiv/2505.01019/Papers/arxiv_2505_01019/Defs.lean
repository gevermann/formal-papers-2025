module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Bridging Statistical
   Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework",
   arXiv:2505.01019 (v1), https://arxiv.org/abs/2505.01019v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Ray Deflection Function and Zernike–Fourier Framework

This module defines the canonical optical, spectral, and geometric quantities of Netzer Moriya's
Ray Deflection Function (RDF) framework (`arXiv:2505.01019v1`): round-trip optical path
difference, reflected wavefront phase, transverse ray deflection function (normal and oblique
incidence), small-angle validity criteria, uniform band-limited and Gaussian power spectral
densities, Zernike modal spectral weights and truncated phase synthesis, Harvey–Shack BRDF
relations, imperfect focal bodies, normalized cross-correlation, and physical validity regimes.

## Main declarations

- `Papers.arxiv_2505_01019.opticalPathDiff`: round-trip optical path difference
  $\mathrm{OPD}(r) = 2 h(r) \cos \theta_i$.
- `Papers.arxiv_2505_01019.wavefrontPhase`: reflected wavefront phase
  $\Phi(r) = \frac{2\pi}{\lambda} \mathrm{OPD}(r) = \frac{4\pi}{\lambda} h(r) \cos \theta_i$.
- `Papers.arxiv_2505_01019.rayDeflection`: paraxial ray deflection function
  $\mathbf{D}(r) = -\frac{\lambda}{4\pi} \nabla \Phi(r)$ on $\mathbb{R}^2$.
- `Papers.arxiv_2505_01019.obliqueRayDeflection`: oblique-incidence ray deflection
  $\mathbf{D}_{\theta_i}(r) = -\frac{\lambda}{4\pi \cos \theta_i} \nabla \Phi(r)$.
- `Papers.arxiv_2505_01019.perturbedDirection`: three-dimensional deflected unit direction
  $\mathbf{r}(\theta) = \mathbf{r}_0 \cos \theta + \mathbf{t} \sin \theta$.
- `Papers.arxiv_2505_01019.IsSmallAngleValid`,
  `Papers.arxiv_2505_01019.IsObliqueSmallAngleValid`: small-angle approximation criteria.
- `Papers.arxiv_2505_01019.uniformBandPSD`, `Papers.arxiv_2505_01019.gaussianPSD`:
  band-limited uniform and Gaussian spatial power spectral densities.
- `Papers.arxiv_2505_01019.zernikeSpectralWeight`,
  `Papers.arxiv_2505_01019.radialZernikeSpectralWeight`,
  `Papers.arxiv_2505_01019.truncatedZernikePhase`: Zernike spectral weights and modal phase.
- `Papers.arxiv_2505_01019.harveyShackBRDF`, `Papers.arxiv_2505_01019.imperfectFocalBody`,
  `Papers.arxiv_2505_01019.normalizedCrossCorrelation`: Harvey–Shack BRDF and focal-volume
  equivalence metrics.

## Source correspondence

- `RDF_17_T.tex` (`arXiv:2505.01019v1`): Sections 2.1–2.4, 3.1–3.2, 4.1–4.4, 5.1–5.3,
  and Appendices A–C.

## Formalization Notes

- For radially symmetric Zernike spectral weights (`radialZernikeSpectralWeight`), we use the
  exact circular-aperture Fourier transform $|F_{2m, 0}(f_r)|^2 =
  (2m + 1) J_{2m + 1}(2\pi f_r R)^2 / (f_r R)^2$ rather than the $(f_r R)^{-2n - 2}$ expression
  in `RDF_17_T.tex:500, 811, 1514`.
-/

open MeasureTheory Set Filter Real
open scoped Interval Matrix

@[expose] public section

namespace Papers.arxiv_2505_01019

section OpticsAndRDF

/-- Round-trip optical path difference $\mathrm{OPD}(r) = 2 h(r) \cos \theta_i$ created by a
surface height deviation $h \colon \mathbb{R}^2 \to \mathbb{R}$ at incidence angle $\theta_i$. -/
noncomputable def opticalPathDiff (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θi : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * h r * Real.cos θi

/-- Definitional expansion of `opticalPathDiff`. -/
theorem opticalPathDiff_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θi : ℝ) :
    opticalPathDiff h θi = fun r ↦ 2 * h r * Real.cos θi :=
  rfl

/-- Pointwise evaluation of `opticalPathDiff`. -/
@[simp] theorem opticalPathDiff_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θi : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    opticalPathDiff h θi r = 2 * h r * Real.cos θi :=
  rfl

/-- Reflected wavefront phase perturbation $\Phi(r) = \frac{2\pi}{\lambda}\,\mathrm{OPD}(r) =
\frac{4\pi}{\lambda} h(r) \cos \theta_i$ induced by surface height $h$ at wavelength $\lambda$
and incidence angle $\theta_i$. -/
noncomputable def wavefrontPhase (lam θi : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi / lam) * h r * Real.cos θi

/-- Definitional expansion of `wavefrontPhase`. -/
theorem wavefrontPhase_def (lam θi : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    wavefrontPhase lam θi h = fun r ↦ (4 * Real.pi / lam) * h r * Real.cos θi :=
  rfl

/-- Pointwise evaluation of `wavefrontPhase`. -/
@[simp] theorem wavefrontPhase_apply (lam θi : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    wavefrontPhase lam θi h r = (4 * Real.pi / lam) * h r * Real.cos θi :=
  rfl

/-- Paraxial ray deflection function $\mathbf{D}(r) = -\frac{\lambda}{4\pi} \nabla \Phi(r)$ on
$\mathbb{R}^2$, using Mathlib's Euclidean gradient `gradient`. -/
noncomputable def rayDeflection (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(lam / (4 * Real.pi))) • gradient Φ r

/-- Definitional expansion of `rayDeflection`. -/
theorem rayDeflection_def (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rayDeflection lam Φ = fun r ↦ (-(lam / (4 * Real.pi))) • gradient Φ r :=
  rfl

/-- Pointwise evaluation of `rayDeflection`. -/
@[simp] theorem rayDeflection_apply (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam Φ r = (-(lam / (4 * Real.pi))) • gradient Φ r :=
  rfl

/-- Oblique-incidence ray deflection function
$\mathbf{D}_{\theta_i}(r) = -\frac{\lambda}{4\pi \cos \theta_i} \nabla \Phi(r)$. -/
noncomputable def obliqueRayDeflection (lam θi : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(lam / (4 * Real.pi * Real.cos θi))) • gradient Φ r

/-- Definitional expansion of `obliqueRayDeflection`. -/
theorem obliqueRayDeflection_def (lam θi : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    obliqueRayDeflection lam θi Φ =
      fun r ↦ (-(lam / (4 * Real.pi * Real.cos θi))) • gradient Φ r :=
  rfl

/-- Pointwise evaluation of `obliqueRayDeflection`. -/
@[simp] theorem obliqueRayDeflection_apply (lam θi : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    obliqueRayDeflection lam θi Φ r =
      (-(lam / (4 * Real.pi * Real.cos θi))) • gradient Φ r :=
  rfl

/-- Three-dimensional deflected ray direction $\mathbf{r}(\theta) = \mathbf{r}_0 \cos \theta +
\mathbf{t} \sin \theta$ obtained by rotating the nominal reflection vector $\mathbf{r}_0$ by
angle $\theta$ toward the transverse unit vector $\mathbf{t}$. -/
noncomputable def perturbedDirection (r₀ t : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos θ • r₀ + Real.sin θ • t

/-- Definitional expansion of `perturbedDirection`. -/
theorem perturbedDirection_def (r₀ t : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    perturbedDirection r₀ t θ = Real.cos θ • r₀ + Real.sin θ • t :=
  rfl

/-- Small-angle validity condition $2(\sigma / l_c) < 0.1$ (equivalently $\sigma / l_c < 0.05$)
for a surface with RMS roughness $\sigma \ge 0$ and correlation length $l_c > 0$. -/
def IsSmallAngleValid (σ lc : ℝ) : Prop :=
  0 < lc ∧ 0 ≤ σ ∧ σ / lc < 1 / 20

/-- Unfolding lemma for `IsSmallAngleValid`. -/
@[simp] theorem isSmallAngleValid_iff (σ lc : ℝ) :
    IsSmallAngleValid σ lc ↔ 0 < lc ∧ 0 ≤ σ ∧ σ / lc < 1 / 20 :=
  Iff.rfl

/-- Oblique-incidence small-angle validity condition $\sigma / l_c < 0.05 \cos \theta_i$ with
$\cos \theta_i > 0$. -/
def IsObliqueSmallAngleValid (σ lc θi : ℝ) : Prop :=
  0 < lc ∧ 0 ≤ σ ∧ 0 < Real.cos θi ∧ σ / lc < (1 / 20) * Real.cos θi

/-- Unfolding lemma for `IsObliqueSmallAngleValid`. -/
@[simp] theorem isObliqueSmallAngleValid_iff (σ lc θi : ℝ) :
    IsObliqueSmallAngleValid σ lc θi ↔
      0 < lc ∧ 0 ≤ σ ∧ 0 < Real.cos θi ∧ σ / lc < (1 / 20) * Real.cos θi :=
  Iff.rfl

end OpticsAndRDF

section PSDAndZernike

/-- Band-limited uniform two-dimensional power spectral density taking constant value $P_0$ on
the frequency annulus $f_{\min} \le \|f\| \le f_{\max}$ and $0$ elsewhere. -/
noncomputable def uniformBandPSD (P₀ fmin fmax : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if fmin ≤ ‖f‖ ∧ ‖f‖ ≤ fmax then P₀ else 0

/-- Definitional expansion of `uniformBandPSD`. -/
theorem uniformBandPSD_def (P₀ fmin fmax : ℝ) :
    uniformBandPSD P₀ fmin fmax = fun f ↦ if fmin ≤ ‖f‖ ∧ ‖f‖ ≤ fmax then P₀ else 0 :=
  rfl

/-- Pointwise evaluation of `uniformBandPSD`. -/
@[simp] theorem uniformBandPSD_apply (P₀ fmin fmax : ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    uniformBandPSD P₀ fmin fmax f = if fmin ≤ ‖f‖ ∧ ‖f‖ ≤ fmax then P₀ else 0 :=
  rfl

/-- Isotropic Gaussian two-dimensional power spectral density
$\mathrm{PSD}(f) = P_0 \exp(-\|f\|^2 / (2\sigma_f^2))$. -/
noncomputable def gaussianPSD (P₀ σf : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P₀ * Real.exp (-(‖f‖ ^ 2 / (2 * σf ^ 2)))

/-- Definitional expansion of `gaussianPSD`. -/
theorem gaussianPSD_def (P₀ σf : ℝ) :
    gaussianPSD P₀ σf = fun f ↦ P₀ * Real.exp (-(‖f‖ ^ 2 / (2 * σf ^ 2))) :=
  rfl

/-- Pointwise evaluation of `gaussianPSD`. -/
@[simp] theorem gaussianPSD_apply (P₀ σf : ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    gaussianPSD P₀ σf f = P₀ * Real.exp (-(‖f‖ ^ 2 / (2 * σf ^ 2))) :=
  rfl

/-- Spatial-frequency standard deviation $\sigma_f = 1 / (2\pi l_c)$ corresponding to
correlation length $l_c$. -/
noncomputable def freqStdOfCorrLen (lc : ℝ) : ℝ :=
  1 / (2 * Real.pi * lc)

/-- Definitional expansion of `freqStdOfCorrLen`. -/
theorem freqStdOfCorrLen_def (lc : ℝ) :
    freqStdOfCorrLen lc = 1 / (2 * Real.pi * lc) :=
  rfl

/-- Angular scatter standard deviation $\sigma_\theta = \lambda / (2\pi l_c)$ for a Gaussian
correlated surface at wavelength $\lambda$ and correlation length $l_c$. -/
noncomputable def gaussianAngularStd (lam lc : ℝ) : ℝ :=
  lam / (2 * Real.pi * lc)

/-- Definitional expansion of `gaussianAngularStd`. -/
theorem gaussianAngularStd_def (lam lc : ℝ) :
    gaussianAngularStd lam lc = lam / (2 * Real.pi * lc) :=
  rfl

/-- General Zernike modal spectral weight
$\omega = \int_{\mathbb{R}^2} \mathrm{PSD}(f) \|F(f)\|^2\,\mathrm{d}f$. -/
noncomputable def zernikeSpectralWeight (psd : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  ∫ f : EuclideanSpace ℝ (Fin 2), psd f * ‖F f‖ ^ 2

/-- Definitional expansion of `zernikeSpectralWeight`. -/
theorem zernikeSpectralWeight_def (psd : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) :
    zernikeSpectralWeight psd F = ∫ f : EuclideanSpace ℝ (Fin 2), psd f * ‖F f‖ ^ 2 :=
  rfl

/-- Exact radial Zernike spectral weight for an isotropic radial PSD $\mathrm{PSD}(f_r)$ and
even radial order $n = 2m$:
$\omega_{2m, 0} = 2\pi (2m + 1) \int_0^\infty \mathrm{PSD}(f_r)
\frac{J_{2m + 1}(2\pi f_r R)^2}{(f_r R)^2} f_r\,\mathrm{d}f_r$. -/
noncomputable def radialZernikeSpectralWeight (psd : ℝ → ℝ) (R : ℝ) (m : ℕ) : ℝ :=
  2 * Real.pi * (2 * (m : ℝ) + 1) *
    ∫ fr in Ioi (0 : ℝ), psd fr *
      (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / (fr * R) ^ 2) * fr

/-- Definitional expansion of `radialZernikeSpectralWeight`. -/
theorem radialZernikeSpectralWeight_def (psd : ℝ → ℝ) (R : ℝ) (m : ℕ) :
    radialZernikeSpectralWeight psd R m =
      2 * Real.pi * (2 * (m : ℝ) + 1) *
        ∫ fr in Ioi (0 : ℝ), psd fr *
          (Real.besselJ (Nat.cast (2 * m + 1)) (2 * Real.pi * fr * R) ^ 2 / (fr * R) ^ 2) * fr :=
  rfl

/-- Truncated Zernike modal phase expansion $\Phi_S(x) = \sum_{j \in S} C_j Z_{j.1}^{j.2}(x)$
over the normalized unit disk $x \in B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def truncatedZernikePhase (S : Finset (ℕ × ℤ)) (C : ℕ × ℤ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j ∈ S, C j * Polynomial.zernikeDisk j.1 j.2 x

/-- Definitional expansion of `truncatedZernikePhase`. -/
theorem truncatedZernikePhase_def (S : Finset (ℕ × ℤ)) (C : ℕ × ℤ → ℝ) :
    truncatedZernikePhase S C = fun x ↦ ∑ j ∈ S, C j * Polynomial.zernikeDisk j.1 j.2 x :=
  rfl

/-- Pointwise evaluation of `truncatedZernikePhase`. -/
@[simp] theorem truncatedZernikePhase_apply (S : Finset (ℕ × ℤ)) (C : ℕ × ℤ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    truncatedZernikePhase S C x = ∑ j ∈ S, C j * Polynomial.zernikeDisk j.1 j.2 x :=
  rfl

/-- Zernike truncation accuracy criterion $\sum_{j \in S} \omega_j \ge (1 - \epsilon) \sigma^2$. -/
def IsTruncationAccurate {ι : Type*} (ω : ι → ℝ) (S : Finset ι) (σsq eps : ℝ) : Prop :=
  (1 - eps) * σsq ≤ ∑ j ∈ S, ω j

/-- Unfolding lemma for `IsTruncationAccurate`. -/
@[simp] theorem isTruncationAccurate_iff {ι : Type*} (ω : ι → ℝ) (S : Finset ι)
    (σsq eps : ℝ) :
    IsTruncationAccurate ω S σsq eps ↔ (1 - eps) * σsq ≤ ∑ j ∈ S, ω j :=
  Iff.rfl

/-- Discrete spatial-frequency phase screen
$\Phi(x, y) = \sum_{k \in S} A_k \cos(2\pi f_{x, k} x + 2\pi f_{y, k} y + \phi_k)$. -/
noncomputable def fourierPhaseScreen {ι : Type*} (amps freqX freqY phase : ι → ℝ)
    (S : Finset ι) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k ∈ S, amps k * Real.cos (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 + phase k)

/-- Definitional expansion of `fourierPhaseScreen`. -/
theorem fourierPhaseScreen_def {ι : Type*} (amps freqX freqY phase : ι → ℝ) (S : Finset ι) :
    fourierPhaseScreen amps freqX freqY phase S = fun r ↦
      ∑ k ∈ S, amps k *
        Real.cos (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 + phase k) :=
  rfl

/-- Pointwise evaluation of `fourierPhaseScreen`. -/
@[simp] theorem fourierPhaseScreen_apply {ι : Type*} (amps freqX freqY phase : ι → ℝ)
    (S : Finset ι) (r : EuclideanSpace ℝ (Fin 2)) :
    fourierPhaseScreen amps freqX freqY phase S r =
      ∑ k ∈ S, amps k *
        Real.cos (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 + phase k) :=
  rfl

end PSDAndZernike

section BRDFAndFocalVolume

/-- Harvey–Shack Bidirectional Reflectance Distribution Function
$\mathrm{BRDF}(\Delta\alpha, \Delta\beta) = c \cdot \mathrm{PSD}(\Delta\alpha / \lambda,
\Delta\beta / \lambda)$. -/
noncomputable def harveyShackBRDF (scale lam : ℝ) (psd : EuclideanSpace ℝ (Fin 2) → ℝ)
    (dα dβ : ℝ) : ℝ :=
  scale * psd !₂[dα / lam, dβ / lam]

/-- Definitional expansion of `harveyShackBRDF`. -/
theorem harveyShackBRDF_def (scale lam : ℝ) (psd : EuclideanSpace ℝ (Fin 2) → ℝ)
    (dα dβ : ℝ) :
    harveyShackBRDF scale lam psd dα dβ = scale * psd !₂[dα / lam, dβ / lam] :=
  rfl

/-- Focal-plane intersection $(f \tan \theta_s \cos \phi_s, f \tan \theta_s \sin \phi_s)$
for a ray scattered at polar angle $\theta_s$ and azimuth $\phi_s$ by a system of focal length $f$.
-/
noncomputable def focalPlaneIntersection (f θs φs : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[f * Real.tan θs * Real.cos φs, f * Real.tan θs * Real.sin φs]

/-- Definitional expansion of `focalPlaneIntersection`. -/
theorem focalPlaneIntersection_def (f θs φs : ℝ) :
    focalPlaneIntersection f θs φs =
      !₂[f * Real.tan θs * Real.cos φs, f * Real.tan θs * Real.sin φs] :=
  rfl

/-- Imperfect focal body (iFB) superlevel set $\{x \in \mathbb{R}^3 \mid N(x) \ge k\}$ of a
three-dimensional focal-volume ray density $N \colon \mathbb{R}^3 \to \mathbb{R}$ at threshold $k$.
-/
def imperfectFocalBody (N : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | k ≤ N x}

/-- Membership characterization for `imperfectFocalBody`. -/
@[simp] theorem mem_imperfectFocalBody_iff (N : EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ imperfectFocalBody N k ↔ k ≤ N x :=
  Iff.rfl

/-- Normalized cross-correlation (NCC) between two discrete volumetric ray-density arrays over a
finite voxel index set $S$. -/
noncomputable def normalizedCrossCorrelation {ι : Type*} (S : Finset ι)
    (nzf nhs : ι → ℝ) : ℝ :=
  (∑ i ∈ S, nzf i * nhs i) /
    Real.sqrt ((∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2))

/-- Definitional expansion of `normalizedCrossCorrelation`. -/
theorem normalizedCrossCorrelation_def {ι : Type*} (S : Finset ι) (nzf nhs : ι → ℝ) :
    normalizedCrossCorrelation S nzf nhs =
      (∑ i ∈ S, nzf i * nhs i) /
        Real.sqrt ((∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2)) :=
  rfl

/-- High-frequency PSD truncation error
$\epsilon_{\mathrm{trunc}} =
\sqrt{2\pi \int_{f_{\max}}^\infty \mathrm{PSD}(f_r) f_r\,\mathrm{d}f_r}$. -/
noncomputable def truncationError (psd : ℝ → ℝ) (fmax : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * ∫ fr in Ioi fmax, psd fr * fr)

/-- Definitional expansion of `truncationError`. -/
theorem truncationError_def (psd : ℝ → ℝ) (fmax : ℝ) :
    truncationError psd fmax = Real.sqrt (2 * Real.pi * ∫ fr in Ioi fmax, psd fr * fr) :=
  rfl

/-- Combined physical validity regime for the scalar geometric-optics ray deflection model:
$\sigma / \lambda < 0.1$, $\sigma / l_c < 0.3$, $\mathrm{rmsSlope} < 0.2$, and Fresnel parameter
$l_c^2 / (\lambda z) > 10$. -/
def IsPhysicalRegimeValid (σ lam lc rmsSlope z : ℝ) : Prop :=
  0 < lam ∧ 0 < lc ∧ 0 < z ∧ 0 ≤ σ ∧ 0 ≤ rmsSlope ∧
    σ / lam < 1 / 10 ∧ σ / lc < 3 / 10 ∧ rmsSlope < 1 / 5 ∧ 10 < lc ^ 2 / (lam * z)

/-- Unfolding lemma for `IsPhysicalRegimeValid`. -/
@[simp] theorem isPhysicalRegimeValid_iff (σ lam lc rmsSlope z : ℝ) :
    IsPhysicalRegimeValid σ lam lc rmsSlope z ↔
      0 < lam ∧ 0 < lc ∧ 0 < z ∧ 0 ≤ σ ∧ 0 ≤ rmsSlope ∧
        σ / lam < 1 / 10 ∧ σ / lc < 3 / 10 ∧ rmsSlope < 1 / 5 ∧ 10 < lc ^ 2 / (lam * z) :=
  Iff.rfl

end BRDFAndFocalVolume

end Papers.arxiv_2505_01019
