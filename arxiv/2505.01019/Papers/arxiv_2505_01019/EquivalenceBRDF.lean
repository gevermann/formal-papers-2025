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

public import Papers.arxiv_2505_01019.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeHankel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Statistical Equivalence, Harvey–Shack BRDF, Focal Volume Geometry, and Errata Counterexamples

This module formalizes Sections 3.1–3.2, 4.1–4.4, and 5.1.2–5.3 of Netzer Moriya's Ray Deflection
Function framework (`arXiv:2505.01019v1`): the spectral chain converting height PSD to wavefront
phase PSD and angular deflection PSD, normalization and proportionality of the scattered angular
ray distribution to the Harvey–Shack BRDF, focal-plane intersection radius and hollow-cone geometry,
scale invariance and Cauchy–Schwarz bounds for the volumetric normalized cross-correlation (NCC),
threshold monotonicity and scaling of the imperfect focal body (iFB), physical regime bounds, and
counterexamples documenting discrepancies in compiled formulas of `RDF_17_T.tex`.

## Main declarations

- `Papers.arxiv_2505_01019.phasePSDFromHeight`,
  `Papers.arxiv_2505_01019.deflectionPSDFromPhase`,
  `Papers.arxiv_2505_01019.deflectionPSDFromPhase_phasePSDFromHeight`,
  `Papers.arxiv_2505_01019.integral_deflectionPSDFromPhase_phasePSDFromHeight`: phase-to-ray
  PSD chain and mean-square angular deflection integral.
- `Papers.arxiv_2505_01019.normalizedAngularDensity`,
  `Papers.arxiv_2505_01019.brdf_normalized_density_integral`: unit-integral normalization and
  positive proportionality of the scattered angular density to the BRDF.
- `Papers.arxiv_2505_01019.norm_sq_focalPlaneIntersection`,
  `Papers.arxiv_2505_01019.hollowCone_radial_bounds`: focal-plane intersection radius
  $x^2 + y^2 = (f \tan \theta_s)^2$ and hollow-cone radial containment.
- `Papers.arxiv_2505_01019.normalizedCrossCorrelation_abs_le_one`,
  `Papers.arxiv_2505_01019.normalizedCrossCorrelation_scale_invariant`,
  `Papers.arxiv_2505_01019.normalizedCrossCorrelation_eq_one_of_pos_smul`: Cauchy–Schwarz
  bound $|\mathrm{NCC}| \le 1$, positive scale invariance, and unit correlation for proportional
  ray densities.
- `Papers.arxiv_2505_01019.imperfectFocalBody_antitone`,
  `Papers.arxiv_2505_01019.imperfectFocalBody_smul`,
  `Papers.arxiv_2505_01019.isPhysicalRegimeValid_implies_bounds`: threshold monotonicity and
  scaling of imperfect focal bodies and explicit parameter bounds in the geometric-optics regime.
- `Papers.arxiv_2505_01019.erratum_radial_zernike_sum_counterexample`,
  `Papers.arxiv_2505_01019.erratum_hankel_zernike_exponent_counterexample`,
  `Papers.arxiv_2505_01019.erratum_longitudinal_deflection_counterexample`,
  `Papers.arxiv_2505_01019.erratum_zernike_area_normalization_counterexample`: counterexamples
  for four discrepancies in `RDF_17_T.tex`.

## Source correspondence

- `RDF_17_T.tex` (`arXiv:2505.01019v1`): Sections 3.1–3.2, 4.1–4.4, 5.1.2, 5.3, and
  Appendices A–B.

## Formalization Notes

- `RDF_17_T.tex:1460` writes $(n/2 + k)!$ instead of $(n/2 - k)!$ in the denominator of
  $R_n^0(\rho)$ (`erratum_radial_zernike_sum_counterexample`).
- `RDF_17_T.tex:500, 811, 1496, 1514` divides by $(f_r R)^{n+1}$ (and misplaces $2\pi$ and
  $\sqrt{n+1}$) in the radial Zernike Hankel and circular-aperture Fourier transforms
  (`erratum_hankel_zernike_exponent_counterexample`).
- `RDF_17_T.tex:1373` writes $\mathbf{D}(\mathbf{r}_0) = \delta\theta \cdot \mathbf{r}_0$
  along the nominal reflection axis instead of transverse to $\mathbf{r}_0$ as in `429`
  (`erratum_longitudinal_deflection_counterexample`).
- `RDF_17_T.tex:528, 594` omits the unit-disk area factor $1 / \pi$ in Zernike orthonormality
  (`erratum_zernike_area_normalization_counterexample`).
-/

open MeasureTheory Set Filter Real

@[expose] public section

namespace Papers.arxiv_2505_01019

section PhaseToRayPSD

/-- Reflected wavefront phase power spectral density
$\mathrm{PSD}_\Phi(f) = (4\pi / \lambda)^2 \cos^2\theta_i \, \mathrm{PSD}_h(f)$ induced by a
surface height power spectral density $\mathrm{PSD}_h$ at wavelength $\lambda$ and incidence
angle $\theta_i$. -/
noncomputable def phasePSDFromHeight (lam θi : ℝ) (psdh : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi / lam) ^ 2 * Real.cos θi ^ 2 * psdh f

/-- Definitional expansion of `phasePSDFromHeight`. -/
theorem phasePSDFromHeight_def (lam θi : ℝ) (psdh : EuclideanSpace ℝ (Fin 2) → ℝ) :
    phasePSDFromHeight lam θi psdh =
      fun f ↦ (4 * Real.pi / lam) ^ 2 * Real.cos θi ^ 2 * psdh f :=
  rfl

/-- Pointwise evaluation of `phasePSDFromHeight`. -/
@[simp] theorem phasePSDFromHeight_apply (lam θi : ℝ) (psdh : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    phasePSDFromHeight lam θi psdh f =
      (4 * Real.pi / lam) ^ 2 * Real.cos θi ^ 2 * psdh f :=
  rfl

/-- Angular ray-deflection power spectral density
$\mathrm{PSD}_\theta(f) = (\lambda / (4\pi))^2 \|f\|^2 \, \mathrm{PSD}_\Phi(f)$. -/
noncomputable def deflectionPSDFromPhase (lam : ℝ) (psdΦ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam / (4 * Real.pi)) ^ 2 * ‖f‖ ^ 2 * psdΦ f

/-- Definitional expansion of `deflectionPSDFromPhase`. -/
theorem deflectionPSDFromPhase_def (lam : ℝ) (psdΦ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    deflectionPSDFromPhase lam psdΦ =
      fun f ↦ (lam / (4 * Real.pi)) ^ 2 * ‖f‖ ^ 2 * psdΦ f :=
  rfl

/-- Pointwise evaluation of `deflectionPSDFromPhase`. -/
@[simp] theorem deflectionPSDFromPhase_apply (lam : ℝ) (psdΦ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    deflectionPSDFromPhase lam psdΦ f =
      (lam / (4 * Real.pi)) ^ 2 * ‖f‖ ^ 2 * psdΦ f :=
  rfl

/-- **Pointwise phase-to-ray PSD cancellation**: for any nonzero wavelength $\lambda \ne 0$, the
factors $(\lambda / (4\pi))^2$ and $(4\pi / \lambda)^2$ cancel identically, yielding
$\mathrm{PSD}_\theta(f) = \cos^2\theta_i \, \|f\|^2 \, \mathrm{PSD}_h(f)$. -/
theorem deflectionPSDFromPhase_phasePSDFromHeight {lam : ℝ} (hlam : lam ≠ 0) (θi : ℝ)
    (psdh : EuclideanSpace ℝ (Fin 2) → ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    deflectionPSDFromPhase lam (phasePSDFromHeight lam θi psdh) f =
      Real.cos θi ^ 2 * ‖f‖ ^ 2 * psdh f := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [deflectionPSDFromPhase_apply, phasePSDFromHeight_apply]
  field_simp [hlam, hpi]

/-- **Mean-square angular deflection integral**: integrating the angular deflection PSD over
$\mathbb{R}^2$ expresses $\langle |\mathbf{D}|^2 \rangle$ directly in terms of the second radial
moment of the surface height PSD. -/
theorem integral_deflectionPSDFromPhase_phasePSDFromHeight {lam : ℝ} (hlam : lam ≠ 0)
    (θi : ℝ) (psdh : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ f : EuclideanSpace ℝ (Fin 2),
      deflectionPSDFromPhase lam (phasePSDFromHeight lam θi psdh) f =
      Real.cos θi ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), ‖f‖ ^ 2 * psdh f := by
  have hpt : (fun f : EuclideanSpace ℝ (Fin 2) ↦
      deflectionPSDFromPhase lam (phasePSDFromHeight lam θi psdh) f) =
      fun f ↦ Real.cos θi ^ 2 * (‖f‖ ^ 2 * psdh f) := by
    ext f
    rw [deflectionPSDFromPhase_phasePSDFromHeight hlam θi psdh, mul_assoc]
  rw [hpt, integral_const_mul]

end PhaseToRayPSD

section BRDFAndFocalGeometry

/-- Normalized scattered ray angular probability density
$P(u) = \mathrm{BRDF}(u) / \int_{\mathbb{R}^2} \mathrm{BRDF}(v)\,\mathrm{d}v$. -/
noncomputable def normalizedAngularDensity (brdf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  brdf u / ∫ v : EuclideanSpace ℝ (Fin 2), brdf v

/-- Definitional expansion of `normalizedAngularDensity`. -/
theorem normalizedAngularDensity_def (brdf : EuclideanSpace ℝ (Fin 2) → ℝ) :
    normalizedAngularDensity brdf =
      fun u ↦ brdf u / ∫ v : EuclideanSpace ℝ (Fin 2), brdf v :=
  rfl

/-- Pointwise evaluation of `normalizedAngularDensity`. -/
@[simp] theorem normalizedAngularDensity_apply (brdf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    normalizedAngularDensity brdf u = brdf u / ∫ v : EuclideanSpace ℝ (Fin 2), brdf v :=
  rfl

/-- **BRDF probability density normalization and proportionality**: whenever
$0 < \int_{\mathbb{R}^2} \mathrm{BRDF}(u)\,\mathrm{d}u$, the normalized density $P$ has unit
total integral $\int_{\mathbb{R}^2} P(u)\,\mathrm{d}u = 1$ and is a positive scalar multiple of
$\mathrm{BRDF}$. -/
theorem brdf_normalized_density_integral {brdf : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpos : 0 < ∫ u : EuclideanSpace ℝ (Fin 2), brdf u) :
    (∫ u : EuclideanSpace ℝ (Fin 2), normalizedAngularDensity brdf u = 1) ∧
      ∃ c > 0, ∀ u, normalizedAngularDensity brdf u = c * brdf u := by
  refine ⟨?_, (∫ v : EuclideanSpace ℝ (Fin 2), brdf v)⁻¹, inv_pos.mpr hpos, fun u ↦ ?_⟩
  · simp_rw [normalizedAngularDensity_apply]
    rw [integral_div, div_self hpos.ne']
  · simp only [normalizedAngularDensity_apply, div_eq_inv_mul]

/-- **Focal-plane intersection squared radius**: a ray scattered at polar angle $\theta_s$ and
azimuth $\phi_s$ intersects the focal plane at squared radial distance
$x^2 + y^2 = (f \tan \theta_s)^2$. -/
theorem norm_sq_focalPlaneIntersection (f θs φs : ℝ) :
    ‖focalPlaneIntersection f θs φs‖ ^ 2 = (f * Real.tan θs) ^ 2 := by
  rw [focalPlaneIntersection_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (f * Real.tan θs * Real.cos φs) ^ 2 + (f * Real.tan θs * Real.sin φs) ^ 2
      = (f * Real.tan θs) ^ 2 * (Real.cos φs ^ 2 + Real.sin φs ^ 2) := by ring
    _ = (f * Real.tan θs) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = (f * Real.tan θs) ^ 2 := mul_one _

/-- **Hollow-cone radial containment**: for an axial plane $z > f$ and polar scattering angles
$0 \le \theta_{\min} \le \theta_s \le \theta_{\max} < \pi / 2$, the transverse ray radius
$r(z) = (z - f)\tan\theta_s$ lies between $r_{\min}(z) = (z - f)\tan\theta_{\min}$ and
$r_{\max}(z) = (z - f)\tan\theta_{\max}$. -/
theorem hollowCone_radial_bounds {z f θmin θs θmax : ℝ} (hz : f < z)
    (h0 : 0 ≤ θmin) (hmin : θmin ≤ θs) (hmax : θs ≤ θmax) (hpi : θmax < Real.pi / 2) :
    (z - f) * Real.tan θmin ≤ (z - f) * Real.tan θs ∧
      (z - f) * Real.tan θs ≤ (z - f) * Real.tan θmax := by
  have hzf : 0 ≤ z - f := sub_nonneg.mpr hz.le
  have hθmin_mem : θmin ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt (hmin.trans hmax) hpi⟩
  have hθs_mem : θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hmax hpi⟩
  have hθmax_mem : θmax ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hpi⟩
  have htan1 : Real.tan θmin ≤ Real.tan θs :=
    Real.strictMonoOn_tan.monotoneOn hθmin_mem hθs_mem hmin
  have htan2 : Real.tan θs ≤ Real.tan θmax :=
    Real.strictMonoOn_tan.monotoneOn hθs_mem hθmax_mem hmax
  exact ⟨mul_le_mul_of_nonneg_left htan1 hzf, mul_le_mul_of_nonneg_left htan2 hzf⟩

/-- **Cauchy–Schwarz bound for normalized cross-correlation**: for any finite voxel set $S$ and
real ray-density arrays $N_{\mathrm{ZF}}, N_{\mathrm{HS}}$, $|\mathrm{NCC}(N_{\mathrm{ZF}},
N_{\mathrm{HS}})| \le 1$. -/
theorem normalizedCrossCorrelation_abs_le_one {ι : Type*} (S : Finset ι)
    (nzf nhs : ι → ℝ) :
    |normalizedCrossCorrelation S nzf nhs| ≤ 1 := by
  rw [normalizedCrossCorrelation_def, abs_div]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S nzf nhs
  have hden_nonneg : 0 ≤ Real.sqrt ((∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2)) :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hden_nonneg]
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    have hprod_nonneg : 0 ≤ (∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have habs_sq : |∑ i ∈ S, nzf i * nhs i| ^ 2 ≤
        Real.sqrt ((∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hprod_nonneg]
      exact hcs
    nlinarith [abs_nonneg (∑ i ∈ S, nzf i * nhs i)]

/-- **Positive scale invariance of normalized cross-correlation**: scaling $N_{\mathrm{ZF}}$ and
$N_{\mathrm{HS}}$ by positive factors $\alpha, \beta > 0$ leaves $\mathrm{NCC}$ invariant. -/
theorem normalizedCrossCorrelation_scale_invariant {ι : Type*} (S : Finset ι)
    (nzf nhs : ι → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    normalizedCrossCorrelation S (fun i ↦ α * nzf i) (fun i ↦ β * nhs i) =
      normalizedCrossCorrelation S nzf nhs := by
  rw [normalizedCrossCorrelation_def, normalizedCrossCorrelation_def]
  have hnum : ∑ i ∈ S, (α * nzf i) * (β * nhs i) =
      (α * β) * ∑ i ∈ S, nzf i * nhs i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq1 : ∑ i ∈ S, (α * nzf i) ^ 2 = α ^ 2 * ∑ i ∈ S, nzf i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq2 : ∑ i ∈ S, (β * nhs i) ^ 2 = β ^ 2 * ∑ i ∈ S, nhs i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod : (α ^ 2 * ∑ i ∈ S, nzf i ^ 2) * (β ^ 2 * ∑ i ∈ S, nhs i ^ 2) =
      (α * β) ^ 2 * ((∑ i ∈ S, nzf i ^ 2) * (∑ i ∈ S, nhs i ^ 2)) := by ring
  rw [hnum, hsq1, hsq2, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hα hβ).le]
  exact mul_div_mul_left _ _ (mul_pos hα hβ).ne'

/-- **Unit normalized cross-correlation for positively proportional ray densities**: if
$N_{\mathrm{HS}}$ is not identically zero on $S$ and $N_{\mathrm{ZF}} = c N_{\mathrm{HS}}$ with
$c > 0$, then $\mathrm{NCC}(N_{\mathrm{ZF}}, N_{\mathrm{HS}}) = 1$. -/
theorem normalizedCrossCorrelation_eq_one_of_pos_smul {ι : Type*} (S : Finset ι)
    (nhs : ι → ℝ) (hpos : ∃ i ∈ S, nhs i ≠ 0) {c : ℝ} (hc : 0 < c) :
    normalizedCrossCorrelation S (fun i ↦ c * nhs i) nhs = 1 := by
  have h1 : normalizedCrossCorrelation S (fun i ↦ c * nhs i) (fun i ↦ 1 * nhs i) =
      normalizedCrossCorrelation S nhs nhs :=
    normalizedCrossCorrelation_scale_invariant S nhs nhs hc zero_lt_one
  simp only [one_mul] at h1
  rw [h1, normalizedCrossCorrelation_def]
  obtain ⟨i₀, hi₀, hne⟩ := hpos
  have hsum_pos : 0 < ∑ i ∈ S, nhs i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, hi₀, sq_pos_of_ne_zero hne⟩
  have hsq_eq : ∑ i ∈ S, nhs i * nhs i = ∑ i ∈ S, nhs i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (nhs i)).symm
  rw [hsq_eq, ← sq, Real.sqrt_sq hsum_pos.le, div_self hsum_pos.ne']

/-- **Threshold antitonicity of the imperfect focal body**: raising the density threshold
$k_1 \le k_2$ shrinks the superlevel set $\mathrm{iFB}(N, k_2) \subseteq \mathrm{iFB}(N, k_1)$. -/
theorem imperfectFocalBody_antitone (N : EuclideanSpace ℝ (Fin 3) → ℝ) {k₁ k₂ : ℝ}
    (hk : k₁ ≤ k₂) :
    imperfectFocalBody N k₂ ⊆ imperfectFocalBody N k₁ := by
  intro x hx
  simp only [mem_imperfectFocalBody_iff] at hx ⊢
  exact hk.trans hx

/-- **Positive intensity scaling of the imperfect focal body**: scaling both the volumetric ray
density $N$ and threshold $k$ by $c > 0$ preserves $\mathrm{iFB}$. -/
theorem imperfectFocalBody_smul (N : EuclideanSpace ℝ (Fin 3) → ℝ) {c : ℝ} (hc : 0 < c)
    (k : ℝ) :
    imperfectFocalBody (fun x ↦ c * N x) (c * k) = imperfectFocalBody N k := by
  ext x
  simp only [mem_imperfectFocalBody_iff]
  exact mul_le_mul_iff_of_pos_left hc

/-- **Explicit parameter bounds in the geometric-optics validity regime**: `IsPhysicalRegimeValid`
implies $\sigma < \lambda / 10$, $\sigma < 3 l_c / 10$, $\mathrm{rmsSlope} < 1 / 5$, and
$10 \lambda z < l_c^2$. -/
theorem isPhysicalRegimeValid_implies_bounds {σ lam lc rmsSlope z : ℝ}
    (h : IsPhysicalRegimeValid σ lam lc rmsSlope z) :
    σ < lam / 10 ∧ σ < 3 * lc / 10 ∧ rmsSlope < 1 / 5 ∧ 10 * (lam * z) < lc ^ 2 := by
  rw [isPhysicalRegimeValid_iff] at h
  obtain ⟨hlam, hlc, hz, _, _, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, ?_⟩
  · have h1' := (div_lt_div_iff₀ hlam (by norm_num : (0 : ℝ) < 10)).mp h1
    linarith
  · have h2' := (div_lt_div_iff₀ hlc (by norm_num : (0 : ℝ) < 10)).mp h2
    linarith
  · exact (lt_div_iff₀ (mul_pos hlam hz)).mp h4

end BRDFAndFocalGeometry

section SourceErrataCounterexamples

/-- **Erratum 1 counterexample (`RDF_17_T.tex:1460`)**: at $n = 2$, the paper's radial sum
formula $\sum_{k=0}^{n/2} \frac{(-1)^k (n-k)!}{k!(n/2-k)!(n/2+k)!} \rho^{n-2k}$ evaluates to
$2\rho^2 - 1/2$, violating the unit-boundary normalization $R_2^0(1) = 1$ ($3/2 \ne 1$) and
radial orthogonality to $R_0^0 = 1$ ($\int_0^1 (2\rho^2 - 1/2)\rho\,\mathrm{d}\rho = 1/4 \ne 0$).
-/
theorem erratum_radial_zernike_sum_counterexample :
    let paperSum : ℝ → ℝ := fun ρ ↦
      ∑ k ∈ Finset.range 2,
        ((-1 : ℝ) ^ k * ((2 - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((1 - k).factorial : ℝ) * ((1 + k).factorial : ℝ))) *
          ρ ^ (2 - 2 * k)
    paperSum 1 = 3 / 2 ∧
      paperSum 1 ≠ (Polynomial.zernikeRadial 2 0).eval 1 ∧
      (∫ ρ in (0 : ℝ)..1, paperSum ρ * (Polynomial.zernikeRadial 0 0).eval ρ * ρ) = 1 / 4 ∧
      (∫ ρ in (0 : ℝ)..1,
        (Polynomial.zernikeRadial 2 0).eval ρ * (Polynomial.zernikeRadial 0 0).eval ρ * ρ) = 0 := by
  dsimp only
  have hsum_eval : ∀ ρ : ℝ,
      (∑ k ∈ Finset.range 2,
        ((-1 : ℝ) ^ k * ((2 - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((1 - k).factorial : ℝ) * ((1 + k).factorial : ℝ))) *
          ρ ^ (2 - 2 * k)) = 2 * ρ ^ 2 - 1 / 2 := by
    intro ρ
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
    ring
  have hr21 : (Polynomial.zernikeRadial 2 0).eval 1 = 1 :=
    Polynomial.eval_one_zernikeRadial (by decide) (by decide)
  have hint_bad : (∫ ρ in (0 : ℝ)..1,
      (2 * ρ ^ 2 - 1 / 2) * (Polynomial.zernikeRadial 0 0).eval ρ * ρ) = 1 / 4 := by
    simp only [Polynomial.zernikeRadial_zero_zero, Polynomial.eval_one, mul_one]
    have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 4 - (1 / 4) * x ^ 2) ((2 * ρ ^ 2 - 1 / 2) * ρ) ρ :=
      fun ρ _ ↦ by
        convert (((hasDerivAt_pow 4 ρ).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 2 ρ).const_mul (1 / 4 : ℝ))) using 1
        ring
    have hint : IntervalIntegrable (fun ρ : ℝ ↦ (2 * ρ ^ 2 - 1 / 2) * ρ) volume 0 1 :=
      ((by fun_prop : Continuous fun ρ : ℝ ↦ (2 * ρ ^ 2 - 1 / 2) * ρ).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  have hint_good : (∫ ρ in (0 : ℝ)..1,
      (Polynomial.zernikeRadial 2 0).eval ρ * (Polynomial.zernikeRadial 0 0).eval ρ * ρ) = 0 :=
    Polynomial.integral_zernikeRadial_mul_eq_zero (by decide : (2 : ℕ) ≠ 0)
  refine ⟨?_, ?_, ?_, hint_good⟩
  · rw [hsum_eval]
    norm_num
  · rw [hsum_eval, hr21]
    norm_num
  · simp_rw [hsum_eval]
    exact hint_bad

/-- **Erratum 2 counterexample (`RDF_17_T.tex:500, 811, 1496, 1514`)**: at $m = 0$ ($n = 0$), the
exact Hankel integral $\int_0^1 R_0^0(\rho) J_0(2\pi f_r R\rho)\rho\,\mathrm{d}\rho$ equals
$J_1(2\pi f_r R) / (2\pi f_r R)$, so the unit-disk Fourier transform $\mathcal{F}\{Z_{00}\}$
equals $J_1(2\pi f_r R) / (f_r R)$ rather than $J_1(2\pi f_r R) / (2\pi f_r R)$ (off by $2\pi$);
at $m = 1$ ($n = 2$), the exact Hankel integral is $-J_3(2\pi f_r R) / (2\pi f_r R)$ rather than
$-J_3(2\pi f_r R) / (2\pi \sqrt{3}(f_r R)^3)$. -/
theorem erratum_hankel_zernike_exponent_counterexample {fr R : ℝ} (hfr : 0 < fr) (hR : 0 < R) :
    (∫ ρ in (0 : ℝ)..1,
      (Polynomial.zernikeRadial 0 0).eval ρ * Real.besselJ 0 (2 * Real.pi * fr * R * ρ) * ρ) =
      Real.besselJ 1 (2 * Real.pi * fr * R) / (2 * Real.pi * fr * R) ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((Polynomial.zernikeDisk 0 0 x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * R * (@inner ℝ _ _ !₂[fr, 0] x : ℂ))) =
      (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) / ((fr * R : ℝ) : ℂ) ∧
    (Real.besselJ 1 (2 * Real.pi * fr * R) ≠ 0 →
      (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) / ((fr * R : ℝ) : ℂ) ≠
        (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) / (2 * Real.pi * ((fr * R : ℝ) : ℂ))) ∧
    (∫ ρ in (0 : ℝ)..1,
      (Polynomial.zernikeRadial 2 0).eval ρ * Real.besselJ 0 (2 * Real.pi * fr * R * ρ) * ρ) =
      -Real.besselJ 3 (2 * Real.pi * fr * R) / (2 * Real.pi * fr * R) := by
  have hfrR : fr * R ≠ 0 := (mul_pos hfr hR).ne'
  have ha : 2 * Real.pi * fr * R ≠ 0 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [mul_assoc]
    exact mul_ne_zero h2pi hfrR
  have hhank0 := Polynomial.integral_zernikeRadial_mul_besselJ_zero 0 ha
  simp only [Nat.mul_zero, pow_zero, one_mul, zero_add, Nat.cast_one] at hhank0
  have hnorm_fr : ‖(!₂[fr, 0] : EuclideanSpace ℝ (Fin 2))‖ = fr := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [abs_of_pos hfr, Real.sqrt_sq hfr.le]
  have hRξ : R * ‖(!₂[fr, 0] : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := by
    rw [hnorm_fr]
    exact (mul_pos hR hfr).ne'
  have hft0 := Polynomial.fourierTransform_zernikeDisk_zero 0 (R := R) (ξ := !₂[fr, 0]) hRξ
  norm_num [hnorm_fr] at hft0
  have hcomm : 2 * Real.pi * R * fr = 2 * Real.pi * fr * R := by ring
  rw [hcomm, ← Complex.ofReal_mul, mul_comm R fr] at hft0
  simp_rw [← neg_mul] at hft0
  have hhank1 := Polynomial.integral_zernikeRadial_mul_besselJ_zero 1 ha
  simp only [Nat.mul_one, pow_one, neg_one_mul, show 2 * 1 + 1 = 3 by decide,
    Nat.cast_ofNat] at hhank1
  refine ⟨hhank0, hft0, fun hb1 heq ↦ ?_, hhank1⟩
  have hb1C : (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hb1
  have hfrRC : ((fr * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfrR
  have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcross := (div_eq_div_iff hfrRC (mul_ne_zero h2piC hfrRC)).mp heq
  have h1eq : (1 : ℂ) = 2 * (Real.pi : ℂ) := by
    have hmul : (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) * ((fr * R : ℝ) : ℂ) * 1 =
        (Real.besselJ 1 (2 * Real.pi * fr * R) : ℂ) * ((fr * R : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ)) := by
      linear_combination -hcross
    exact mul_left_cancel₀ (mul_ne_zero hb1C hfrRC) hmul
  have hre := congrArg Complex.re h1eq
  simp only [Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith [Real.two_le_pi]

/-- **Erratum 3 counterexample (`RDF_17_T.tex:1373` vs `429`)**: for unit nominal reflection
direction $r_0 = (0, 0, 1) \in \mathbb{R}^3$, any scalar multiple $c \cdot r_0$ vanishes in the
transverse $(x, y)$ components, whereas a nonzero transverse deflection $D = (d_x, d_y, 0)$ with
$(d_x, d_y) \ne (0, 0)$ is orthogonal to $r_0$ and cannot equal $c \cdot r_0$ for any
$c \in \mathbb{R}$. -/
theorem erratum_longitudinal_deflection_counterexample {dx dy : ℝ}
    (hxy : dx ≠ 0 ∨ dy ≠ 0) :
    let r₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let D : EuclideanSpace ℝ (Fin 3) := !₂[dx, dy, 0]
    ‖r₀‖ = 1 ∧ @inner ℝ _ _ r₀ D = 0 ∧ ∀ c : ℝ, D ≠ c • r₀ := by
  dsimp only
  have hr₀ : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  have hinner : @inner ℝ _ _ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[dx, dy, 0] = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
  refine ⟨hr₀, hinner, fun c hce ↦ ?_⟩
  rcases hxy with hdx | hdy
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hce
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero] at h0
    exact hdx h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hce
    simp only [PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
      mul_zero] at h1
    exact hdy h1

/-- **Erratum 4 counterexample (`RDF_17_T.tex:528, 594`)**: for the piston mode $Z_{00} = 1$,
the unweighted unit-disk integral $\int_{B(0, 1)} Z_{00}(x)^2\,\mathrm{d}x = \pi \ne 1$, whereas
the area-normalized integral $\frac{1}{\pi}\int_{B(0, 1)} Z_{00}(x)^2\,\mathrm{d}x = 1$. -/
theorem erratum_zernike_area_normalization_counterexample :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 0 0 x ^ 2) = Real.pi ∧
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 0 0 x ^ 2) ≠ 1 ∧
    (1 / Real.pi) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 0 0 x ^ 2) = 1 := by
  have hnorm : (1 / Real.pi) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 0 0 x ^ 2) = 1 := by
    have h00 := Polynomial.integral_zernikeDisk_mul (n := 0) (n' := 0) (m := 0) (m' := 0)
      (by decide) (by decide) (by decide) (by decide)
    simp_rw [← sq] at h00
    simp only [↓reduceIte] at h00
    exact h00
  have hunnorm : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 0 0 x ^ 2) = Real.pi := by
    have hmul := congrArg (Real.pi * ·) hnorm
    rw [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul, mul_one] at hmul
    exact hmul
  refine ⟨hunnorm, ?_, hnorm⟩
  rw [hunnorm]
  linarith [Real.two_le_pi]

end SourceErrataCounterexamples

end Papers.arxiv_2505_01019
