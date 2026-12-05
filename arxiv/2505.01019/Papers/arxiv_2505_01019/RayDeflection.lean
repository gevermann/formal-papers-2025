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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Ray Deflection Function, Small-Angle Regime, and Phase-Screen Slope Statistics

This module formalizes the geometric-optics and phase-perturbation foundations of Netzer Moriya's
Ray Deflection Function (RDF) framework (`arXiv:2505.01019v1`):

1. **Optical Path Difference and Wavefront Phase** (Sections 2.2, 5.1.1, Appendix A.1):
   conversion between round-trip optical path difference $\mathrm{OPD}(r) = 2 h(r) \cos \theta_i$
   and reflected wavefront phase $\Phi(r) = \frac{2\pi}{\lambda}\,\mathrm{OPD}(r)$, together with
   normal-incidence simplification $\theta_i = 0$.
2. **Wavefront Gradient and Ray Deflection** (Sections 1, 2.2, 5.1.1, Appendices A.2–A.3):
   chain-rule derivation of the paraxial ray deflection
   $\mathbf{D}(r) = -\frac{\lambda}{4\pi} \nabla \Phi(r) = (-\cos \theta_i) \nabla h(r) =
   -\frac{1}{2} \nabla \mathrm{OPD}(r)$, normal-incidence specialization $-\nabla h(r)$, oblique
   incidence $\mathbf{D}_{\theta_i}(r) = -\nabla h(r)$, and linearity of $\mathbf{D}$ under phase
   addition and scalar multiplication.
3. **Small-Angle Validity Criteria and Optical Benchmarks** (Section 2.2.1, Section 5.3):
   equivalence $2(\sigma / l_c) < 1/10 \iff \sigma / l_c < 1/20$, monotonicity from oblique
   validity to paraxial validity, physical-regime implications, and concrete optical benchmarks
   (super-polished $\sigma = 10^{-8}\,\mathrm{m}, l_c = 10^{-3}\,\mathrm{m}$; moderate roughness
   $\sigma = 10^{-7}\,\mathrm{m}, l_c = 10^{-4}\,\mathrm{m}$; grazing incidence at $80^\circ$).
4. **Three-Dimensional Perturbed Ray Geometry** (Section 2.2.4):
   unit-norm preservation $\|\mathbf{r}_0 \cos\theta + \mathbf{t} \sin\theta\| = 1$ for
   orthonormal $\mathbf{r}_0, \mathbf{t} \in \mathbb{R}^3$, directional cosine projection
   $\langle \mathbf{r}_0, \mathbf{r}(\theta) \rangle = \cos\theta$, exact squared linearization
   residual $(\cos\theta - 1)^2 + (\sin\theta - \theta)^2$, and explicit small-angle Taylor error
   bounds $\|\mathbf{r}(\theta) - (\mathbf{r}_0 + \theta \mathbf{t})\| \le \theta^2$ for
   $|\theta| \le 1$, yielding $\le 1\%$ error when $|\theta| \le 1/10$.
5. **Discrete Spatial-Frequency Phase Screen and Mean-Square Slope** (Section 2.2.1,
   Appendices A.4–A.5):
   exact Euclidean gradient of the multi-mode Fourier phase screen
   $\Phi(x, y) = \sum_{k \in S} A_k \cos(2\pi f_{x, k} x + 2\pi f_{y, k} y + \phi_k)$ and exact
   high-dimensional phase-averaged mean-square gradient and mean-square ray deflection over
   uniformly distributed independent phases $\phi \in [0, 2\pi]^S$:
   $$\frac{1}{(2\pi)^{|S|}} \int_{[0, 2\pi]^S} \|\nabla \Phi(r)\|^2\,\mathrm{d}\phi
     = 2\pi^2 \sum_{k \in S} A_k^2 (f_{x, k}^2 + f_{y, k}^2).$$

## Main declarations

- `Papers.arxiv_2505_01019.wavefrontPhase_eq_two_pi_div_lam_mul_opticalPathDiff`,
  `Papers.arxiv_2505_01019.wavefrontPhase_zero`,
  `Papers.arxiv_2505_01019.opticalPathDiff_zero`
- `Papers.arxiv_2505_01019.gradient_wavefrontPhase`,
  `Papers.arxiv_2505_01019.rayDeflection_wavefrontPhase`,
  `Papers.arxiv_2505_01019.rayDeflection_wavefrontPhase_zero`,
  `Papers.arxiv_2505_01019.rayDeflection_wavefrontPhase_eq_neg_half_gradient_opticalPathDiff`,
  `Papers.arxiv_2505_01019.obliqueRayDeflection_wavefrontPhase`,
  `Papers.arxiv_2505_01019.rayDeflection_add`,
  `Papers.arxiv_2505_01019.obliqueRayDeflection_add`
- `Papers.arxiv_2505_01019.isSmallAngleValid_iff_two_mul_lt`,
  `Papers.arxiv_2505_01019.isObliqueSmallAngleValid_implies_isSmallAngleValid`,
  `Papers.arxiv_2505_01019.optical_benchmark_superpolished`,
  `Papers.arxiv_2505_01019.optical_benchmark_moderate`,
  `Papers.arxiv_2505_01019.optical_benchmark_grazing`
- `Papers.arxiv_2505_01019.norm_perturbedDirection_eq_one`,
  `Papers.arxiv_2505_01019.norm_perturbedDirection_sub_linear`,
  `Papers.arxiv_2505_01019.norm_perturbedDirection_sub_linear_le_sq`,
  `Papers.arxiv_2505_01019.norm_perturbedDirection_sub_linear_lt_one_percent`
- `Papers.arxiv_2505_01019.gradient_fourierPhaseScreen`,
  `Papers.arxiv_2505_01019.phaseAverage_norm_gradient_fourierPhaseScreen_sq`,
  `Papers.arxiv_2505_01019.phaseAverage_norm_rayDeflection_fourierPhaseScreen_sq`

## Source correspondence

- `RDF_17_T.tex` (`arXiv:2505.01019v1`): Sections 1 (`eq:1`), 2.2 (`eq:r_0`, `eq:Dr0`),
  2.2.1, 2.2.4, 5.1.1, 5.3, and Appendix A (`appendix:RDF`).

## Formalization Notes

None in the sections formalized in this module.
-/

open MeasureTheory Set Filter Real InnerProductSpace
open scoped Gradient Interval Matrix

public section

namespace Papers.arxiv_2505_01019

/-! ### 1. Optical Path Difference and Wavefront Phase -/

section OpticalPathAndPhase

/-- Wavefront phase expressed directly in terms of the round-trip optical path difference:
$\Phi(r) = \frac{2\pi}{\lambda}\,\mathrm{OPD}(r)$. -/
theorem wavefrontPhase_eq_two_pi_div_lam_mul_opticalPathDiff (lam θi : ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    wavefrontPhase lam θi h r = (2 * Real.pi / lam) * opticalPathDiff h θi r := by
  rw [wavefrontPhase_apply, opticalPathDiff_apply]
  ring

/-- Normal-incidence optical path difference $\mathrm{OPD}(r) = 2 h(r)$ at $\theta_i = 0$. -/
theorem opticalPathDiff_zero (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    opticalPathDiff h 0 r = 2 * h r := by
  simp [opticalPathDiff_apply]

/-- Normal-incidence wavefront phase $\Phi(r) = \frac{4\pi}{\lambda} h(r)$ at $\theta_i = 0$. -/
theorem wavefrontPhase_zero (lam : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    wavefrontPhase lam 0 h r = (4 * Real.pi / lam) * h r := by
  simp [wavefrontPhase_apply]

/-- Wavefront phase scales additively with surface height superpositions $h_1 + h_2$. -/
theorem wavefrontPhase_add (lam θi : ℝ) (h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    wavefrontPhase lam θi (h₁ + h₂) r =
      wavefrontPhase lam θi h₁ r + wavefrontPhase lam θi h₂ r := by
  simp only [wavefrontPhase_apply, Pi.add_apply]
  ring

end OpticalPathAndPhase

/-! ### 2. Wavefront Gradient Chain Rule and Ray Deflection -/

section GradientAndRayDeflection

private lemma gradient_const_mul_euclidean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    gradient (fun y ↦ c * f y) x = c • gradient f x := by
  simpa only [Pi.smul_def, smul_eq_mul, conj_trivial] using
    TauCeti.gradient_const_smul (f := f) (x := x) c

/-- Gradient of the round-trip optical path difference:
$\nabla(\mathrm{OPD})(r) = (2 \cos \theta_i) \nabla h(r)$. -/
theorem gradient_opticalPathDiff (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θi : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    gradient (opticalPathDiff h θi) r = (2 * Real.cos θi) • gradient h r := by
  have heq : opticalPathDiff h θi = fun y ↦ (2 * Real.cos θi) * h y := by
    ext y
    rw [opticalPathDiff_apply]
    ring
  rw [heq, gradient_const_mul_euclidean]

/-- Gradient of the reflected wavefront phase:
$\nabla \Phi(r) = \left(\frac{4\pi \cos \theta_i}{\lambda}\right) \nabla h(r)$. -/
theorem gradient_wavefrontPhase (lam θi : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    gradient (wavefrontPhase lam θi h) r =
      ((4 * Real.pi / lam) * Real.cos θi) • gradient h r := by
  have heq : wavefrontPhase lam θi h = fun y ↦ ((4 * Real.pi / lam) * Real.cos θi) * h y := by
    ext y
    rw [wavefrontPhase_apply]
    ring
  rw [heq, gradient_const_mul_euclidean]

/-- **Paraxial ray deflection of a rough reflecting surface**: for $\lambda \ne 0$, the ray
deflection induced by `wavefrontPhase lam θi h` equals $(-\cos \theta_i) \nabla h(r)$
(note that `gradient` vanishes simultaneously on both sides if $h$ is not differentiable at $r$,
and equals the classical gradient when `DifferentiableAt ℝ h r`). -/
theorem rayDeflection_wavefrontPhase {lam : ℝ} (hlam : lam ≠ 0) (θi : ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam (wavefrontPhase lam θi h) r = (-Real.cos θi) • gradient h r := by
  rw [rayDeflection_apply, gradient_wavefrontPhase, smul_smul]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hlam, hpi]

/-- **Normal-incidence ray deflection**: at $\theta_i = 0$ and $\lambda \ne 0$,
$\mathbf{D}(r) = -\nabla h(r)$. -/
theorem rayDeflection_wavefrontPhase_zero {lam : ℝ} (hlam : lam ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam (wavefrontPhase lam 0 h) r = -gradient h r := by
  rw [rayDeflection_wavefrontPhase hlam, Real.cos_zero, neg_one_smul]

/-- **Ray deflection in terms of optical path difference**: for $\lambda \ne 0$,
$\mathbf{D}(r) = -\frac{1}{2} \nabla(\mathrm{OPD})(r)$ (the factor $1/2$ reflecting the
round-trip doubling $\mathrm{OPD} = 2 h \cos\theta_i$). -/
theorem rayDeflection_wavefrontPhase_eq_neg_half_gradient_opticalPathDiff {lam : ℝ}
    (hlam : lam ≠ 0) (θi : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam (wavefrontPhase lam θi h) r =
      (-(1 / 2 : ℝ)) • gradient (opticalPathDiff h θi) r := by
  rw [rayDeflection_wavefrontPhase hlam, gradient_opticalPathDiff, smul_smul]
  congr 1
  ring

/-- **Oblique-incidence ray deflection**: when $\lambda \ne 0$ and $\cos \theta_i \ne 0$, dividing
by the obliquity factor $\cos \theta_i$ recovers the exact surface-height gradient
$\mathbf{D}_{\theta_i}(r) = -\nabla h(r)$. -/
theorem obliqueRayDeflection_wavefrontPhase {lam θi : ℝ} (hlam : lam ≠ 0)
    (hcos : Real.cos θi ≠ 0) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    obliqueRayDeflection lam θi (wavefrontPhase lam θi h) r = -gradient h r := by
  rw [obliqueRayDeflection_apply, gradient_wavefrontPhase, smul_smul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hscalar : -(lam / (4 * Real.pi * Real.cos θi)) * (4 * Real.pi / lam * Real.cos θi) = -1 := by
    field_simp [hlam, hcos, hpi]
  rw [hscalar, neg_one_smul]

/-- Oblique ray deflection reduces to paraxial ray deflection at normal incidence $\theta_i = 0$. -/
theorem obliqueRayDeflection_zero (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    obliqueRayDeflection lam 0 Φ r = rayDeflection lam Φ r := by
  simp [obliqueRayDeflection_apply, rayDeflection_apply]

/-- **Superposition of ray deflections** (Section 2.4.4): if $\Phi_1$ and $\Phi_2$ are
differentiable at $r$, then the ray deflection of the combined wavefront $\Phi_1 + \Phi_2$
is the vector sum of their individual ray deflections. -/
theorem rayDeflection_add (lam : ℝ) {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ Φ₁ r)
    (h₂ : DifferentiableAt ℝ Φ₂ r) :
    rayDeflection lam (Φ₁ + Φ₂) r = rayDeflection lam Φ₁ r + rayDeflection lam Φ₂ r := by
  rw [rayDeflection_apply, rayDeflection_apply, rayDeflection_apply,
    TauCeti.gradient_add h₁ h₂, smul_add]

/-- Superposition of oblique-incidence ray deflections for differentiable $\Phi_1, \Phi_2$. -/
theorem obliqueRayDeflection_add (lam θi : ℝ) {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ Φ₁ r)
    (h₂ : DifferentiableAt ℝ Φ₂ r) :
    obliqueRayDeflection lam θi (Φ₁ + Φ₂) r =
      obliqueRayDeflection lam θi Φ₁ r + obliqueRayDeflection lam θi Φ₂ r := by
  rw [obliqueRayDeflection_apply, obliqueRayDeflection_apply, obliqueRayDeflection_apply,
    TauCeti.gradient_add h₁ h₂, smul_add]

/-- Scalar homogeneity: $\mathbf{D}(c \cdot \Phi)(r) = c \cdot \mathbf{D}(\Phi)(r)$. -/
theorem rayDeflection_smul (lam c : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam (c • Φ) r = c • rayDeflection lam Φ r := by
  rw [rayDeflection_apply, rayDeflection_apply, TauCeti.gradient_const_smul, conj_trivial,
    smul_comm]

end GradientAndRayDeflection

/-! ### 3. Small-Angle Approximation Criteria and Optical Surface Benchmarks -/

section SmallAngleCriteria

/-- Equivalence between the RMS reflected-angle criterion $2(\sigma / l_c) < 0.1$ and the
slope-ratio threshold $\sigma / l_c < 0.05$ (`RDF_17_T.tex:246–252`). -/
theorem isSmallAngleValid_iff_two_mul_lt (σ lc : ℝ) :
    IsSmallAngleValid σ lc ↔ 0 < lc ∧ 0 ≤ σ ∧ 2 * (σ / lc) < 1 / 10 := by
  rw [isSmallAngleValid_iff]
  constructor <;> rintro ⟨hlc, hσ, hlt⟩ <;> exact ⟨hlc, hσ, by linarith⟩

/-- Oblique small-angle validity $\sigma / l_c < 0.05 \cos\theta_i$ implies paraxial small-angle
validity $\sigma / l_c < 0.05$ since $\cos\theta_i \le 1$. -/
theorem isObliqueSmallAngleValid_implies_isSmallAngleValid {σ lc θi : ℝ}
    (h : IsObliqueSmallAngleValid σ lc θi) : IsSmallAngleValid σ lc := by
  rw [isObliqueSmallAngleValid_iff] at h
  rw [isSmallAngleValid_iff]
  rcases h with ⟨hlc, hσ, _, hlt⟩
  refine ⟨hlc, hσ, ?_⟩
  have hcos : Real.cos θi ≤ 1 := Real.cos_le_one θi
  linarith

/-- At normal incidence $\theta_i = 0$, oblique and paraxial small-angle validity coincide. -/
theorem isObliqueSmallAngleValid_zero_iff (σ lc : ℝ) :
    IsObliqueSmallAngleValid σ lc 0 ↔ IsSmallAngleValid σ lc := by
  simp [isObliqueSmallAngleValid_iff, isSmallAngleValid_iff]

/-- Benchmark 1 (`RDF_17_T.tex:255–256`): a typical polished optical surface with RMS roughness
$\sigma = 10\,\mathrm{nm} = 10^{-8}\,\mathrm{m}$ and correlation length
$l_c = 1\,\mathrm{mm} = 10^{-3}\,\mathrm{m}$ has ratio $\sigma / l_c = 10^{-5}$ and satisfies
`IsSmallAngleValid`. -/
theorem optical_benchmark_superpolished :
    (1e-8 : ℝ) / 1e-3 = 1e-5 ∧ IsSmallAngleValid 1e-8 1e-3 := by
  rw [isSmallAngleValid_iff]
  norm_num

/-- Benchmark 2 (`RDF_17_T.tex:257–258`): a rougher optical surface with RMS roughness
$\sigma = 100\,\mathrm{nm} = 10^{-7}\,\mathrm{m}$ and correlation length
$l_c = 100\,\mu\mathrm{m} = 10^{-4}\,\mathrm{m}$ has ratio $\sigma / l_c = 10^{-3}$ and satisfies
`IsSmallAngleValid`. -/
theorem optical_benchmark_moderate :
    (1e-7 : ℝ) / 1e-4 = 1e-3 ∧ IsSmallAngleValid 1e-7 1e-4 := by
  rw [isSmallAngleValid_iff]
  norm_num

/-- Benchmark 3 (`RDF_17_T.tex:273–274`): at grazing incidence ($\theta_i \approx 80^\circ$, where
$\cos \theta_i \le 0.174$), the oblique small-angle threshold $(1 / 20) \cos \theta_i$ is at most
$0.0087$, so every valid oblique configuration satisfies $\sigma / l_c < 0.0087$. -/
theorem optical_benchmark_grazing {σ lc θi : ℝ} (hcos_le : Real.cos θi ≤ 0.174)
    (hvalid : IsObliqueSmallAngleValid σ lc θi) :
    (1 / 20 : ℝ) * Real.cos θi ≤ 0.0087 ∧ σ / lc < 0.0087 := by
  rw [isObliqueSmallAngleValid_iff] at hvalid
  rcases hvalid with ⟨_, _, _, hlt⟩
  constructor <;> linarith

/-- Concrete inhabitation of the combined physical validity regime `IsPhysicalRegimeValid`
(Section 5.3, `RDF_17_T.tex:1269–1289`) for a visible-light mirror ($\lambda = 5 \times 10^{-7}\,
\mathrm{m}$, $\sigma = 10^{-8}\,\mathrm{m}$, $l_c = 10^{-3}\,\mathrm{m}$, RMS slope $2 \times
10^{-5}$, propagation distance $z = 0.1\,\mathrm{m}$). -/
theorem isPhysicalRegimeValid_optical_benchmark :
    IsPhysicalRegimeValid 1e-8 5e-7 1e-3 2e-5 1e-1 := by
  rw [isPhysicalRegimeValid_iff]
  norm_num

end SmallAngleCriteria

/-! ### 4. Three-Dimensional Deflected Ray Direction Geometry -/

section PerturbedDirectionGeometry

/-- If the nominal reflection direction $\mathbf{r}_0 \in \mathbb{R}^3$ and transverse direction
$\mathbf{t} \in \mathbb{R}^3$ are orthonormal ($\|\mathbf{r}_0\| = 1$, $\|\mathbf{t}\| = 1$,
$\langle \mathbf{r}_0, \mathbf{t} \rangle = 0$), then the deflected ray
$\mathbf{r}(\theta) = \mathbf{r}_0 \cos\theta + \mathbf{t} \sin\theta$ has unit Euclidean norm for
every angle $\theta \in \mathbb{R}$. -/
theorem norm_perturbedDirection_eq_one {r₀ t : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ r₀ t = 0) (θ : ℝ) :
    ‖perturbedDirection r₀ t θ‖ = 1 := by
  have hsq : ‖perturbedDirection r₀ t θ‖ ^ 2 = 1 := by
    rw [perturbedDirection_def, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, hr₀, ht, mul_one, mul_one,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth,
      mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (perturbedDirection r₀ t θ)]

/-- Directional cosine projection $\langle \mathbf{r}_0, \mathbf{r}(\theta) \rangle = \cos\theta$
between the nominal reflection vector and the deflected ray direction. -/
theorem inner_perturbedDirection_eq_cos {r₀ t : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ = 1) (horth : inner ℝ r₀ t = 0) (θ : ℝ) :
    inner ℝ r₀ (perturbedDirection r₀ t θ) = Real.cos θ := by
  rw [perturbedDirection_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hr₀, horth]
  ring

/-- Exact squared Euclidean norm of the difference between the exact rotated unit ray
$\mathbf{r}_0 \cos\theta + \mathbf{t} \sin\theta$ and its small-angle linearization
$\mathbf{r}_0 + \theta \mathbf{t}$ (`RDF_17_T.tex:424–427`):
$\|\mathbf{r}(\theta) - (\mathbf{r}_0 + \theta \mathbf{t})\|^2 =
(\cos\theta - 1)^2 + (\sin\theta - \theta)^2$. -/
theorem norm_perturbedDirection_sub_linear {r₀ t : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ r₀ t = 0) (θ : ℝ) :
    ‖perturbedDirection r₀ t θ - (r₀ + θ • t)‖ ^ 2 =
      (Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2 := by
  have hsub : perturbedDirection r₀ t θ - (r₀ + θ • t) =
      (Real.cos θ - 1) • r₀ + (Real.sin θ - θ) • t := by
    rw [perturbedDirection_def]
    module
  rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hr₀, ht, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    horth, mul_zero, mul_zero, mul_zero, add_zero]

/-- Quantitative small-angle linearization bound: for $|\theta| \le 1$, the Euclidean error
between the rotated ray direction and its linear approximation $\mathbf{r}_0 + \theta\mathbf{t}$
satisfies $\|\mathbf{r}(\theta) - (\mathbf{r}_0 + \theta \mathbf{t})\| \le \theta^2$. -/
theorem norm_perturbedDirection_sub_linear_le_sq {r₀ t : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ r₀ t = 0) {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖perturbedDirection r₀ t θ - (r₀ + θ • t)‖ ≤ θ ^ 2 := by
  have hcos_tay := Real.cos_bound hθ
  have hsin_tay := Real.sin_bound hθ
  have hθ2_le : |θ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg θ) hθ
  have hθ4 : |θ| ^ 4 = (θ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  have hθ3 : |θ ^ 3| ≤ θ ^ 2 := by
    calc |θ ^ 3| = |θ| ^ 3 := abs_pow θ 3
      _ = |θ| ^ 2 * |θ| := by ring
      _ ≤ |θ| ^ 2 * 1 := by gcongr
      _ = θ ^ 2 := by rw [mul_one, sq_abs]
  have hθ5 : |θ| ^ 5 ≤ θ ^ 2 := by
    calc |θ| ^ 5 = |θ| ^ 2 * |θ| ^ 3 := by ring
      _ ≤ |θ| ^ 2 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg θ) hθ
      _ = θ ^ 2 := by rw [mul_one, sq_abs]
  have hcos_abs : |Real.cos θ - 1| ≤ (53 / 96 : ℝ) * θ ^ 2 := by
    have htri : |Real.cos θ - 1| ≤ |Real.cos θ - (1 - θ ^ 2 / 2)| + |-(θ ^ 2 / 2)| := by
      have heq : Real.cos θ - 1 = (Real.cos θ - (1 - θ ^ 2 / 2)) + (-(θ ^ 2 / 2)) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hhalf : |-(θ ^ 2 / 2)| = θ ^ 2 / 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hpow4_le : |θ| ^ 4 ≤ θ ^ 2 := by
      calc |θ| ^ 4 = |θ| ^ 2 * |θ| ^ 2 := by ring
        _ ≤ |θ| ^ 2 * 1 := by gcongr
        _ = θ ^ 2 := by rw [mul_one, sq_abs]
    linarith
  have hsin_abs : |Real.sin θ - θ| ≤ (53 / 300 : ℝ) * θ ^ 2 := by
    have htri : |Real.sin θ - θ| ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |-(θ ^ 3 / 6)| := by
      have heq : Real.sin θ - θ = (Real.sin θ - (θ - θ ^ 3 / 6)) + (-(θ ^ 3 / 6)) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hsixth : |-(θ ^ 3 / 6)| ≤ θ ^ 2 / 6 := by
      rw [abs_neg, abs_div, show |(6 : ℝ)| = 6 by norm_num]
      linarith
    linarith
  have hsq_le : ‖perturbedDirection r₀ t θ - (r₀ + θ • t)‖ ^ 2 ≤ (θ ^ 2) ^ 2 := by
    rw [norm_perturbedDirection_sub_linear hr₀ ht horth]
    have hc2 : (Real.cos θ - 1) ^ 2 ≤ ((53 / 96 : ℝ) * θ ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
    have hs2 : (Real.sin θ - θ) ^ 2 ≤ ((53 / 300 : ℝ) * θ ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
    nlinarith [sq_nonneg (θ ^ 2)]
  nlinarith [norm_nonneg (perturbedDirection r₀ t θ - (r₀ + θ • t)), sq_nonneg θ]

/-- Verification of the $< 1\%$ small-angle error claim (`RDF_17_T.tex:241–243`): when
$|\theta| \le 0.1\,\mathrm{rad}$, the linearization error satisfies
$\|\mathbf{r}(\theta) - (\mathbf{r}_0 + \theta \mathbf{t})\| \le 0.01$. -/
theorem norm_perturbedDirection_sub_linear_lt_one_percent {r₀ t : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : ‖r₀‖ = 1) (ht : ‖t‖ = 1) (horth : inner ℝ r₀ t = 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 10) :
    ‖perturbedDirection r₀ t θ - (r₀ + θ • t)‖ ≤ 1 / 100 := by
  have h1 : |θ| ≤ 1 := hθ.trans (by norm_num)
  have hle := norm_perturbedDirection_sub_linear_le_sq hr₀ ht horth h1
  have hsq : θ ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg θ]
  exact hle.trans hsq

end PerturbedDirectionGeometry

/-! ### 5. Discrete Spatial-Frequency Phase Screen Gradient & Mean-Square Slope -/

section FourierPhaseScreen

private lemma hasFDerivAt_coord_fin2 (i : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i) r :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private lemma hasGradientAt_affine_cos (A fx fy φ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        A * Real.cos (2 * Real.pi * fx * x 0 + 2 * Real.pi * fy * x 1 + φ))
      (!₂[-2 * Real.pi * fx * A *
            Real.sin (2 * Real.pi * fx * r 0 + 2 * Real.pi * fy * r 1 + φ),
          -2 * Real.pi * fy * A *
            Real.sin (2 * Real.pi * fx * r 0 + 2 * Real.pi * fy * r 1 + φ)]) r := by
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * Real.pi * fx * x 0 + 2 * Real.pi * fy * x 1 + φ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * Real.pi * fx) • p0 + (2 * Real.pi * fy) • p1
  have hθ : HasFDerivAt θ L r := by
    have h0 := (hasFDerivAt_coord_fin2 0 r).const_mul (2 * Real.pi * fx)
    have h1 := (hasFDerivAt_coord_fin2 1 r).const_mul (2 * Real.pi * fy)
    simpa [θ, L, p0, p1] using (h0.add h1).add_const φ
  have hcos : HasFDerivAt (fun x ↦ A * Real.cos (θ x))
      ((-A * Real.sin (θ r)) • L) r := by
    have hd : HasDerivAt (fun t : ℝ ↦ A * Real.cos t) (-A * Real.sin (θ r)) (θ r) := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (θ r)).const_mul A
    exact hd.comp_hasFDerivAt r hθ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcos.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, θ, L, p0, p1]
  change -A * Real.sin (2 * Real.pi * fx * r 0 + 2 * Real.pi * fy * r 1 + φ) *
      (2 * Real.pi * fx * v 0 + 2 * Real.pi * fy * v 1) =
    v 0 * (-2 * Real.pi * fx * A *
        Real.sin (2 * Real.pi * fx * r 0 + 2 * Real.pi * fy * r 1 + φ)) +
      v 1 * (-2 * Real.pi * fy * A *
        Real.sin (2 * Real.pi * fx * r 0 + 2 * Real.pi * fy * r 1 + φ))
  ring

private lemma gradient_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (S : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ k ∈ S, DifferentiableAt ℝ (f k) x) :
    gradient (fun y ↦ ∑ k ∈ S, f k y) x = ∑ k ∈ S, gradient (f k) x ∧
      DifferentiableAt ℝ (fun y ↦ ∑ k ∈ S, f k y) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_grad, hs_diff⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfun : (fun y ↦ ∑ k ∈ insert a s, f k y) = f a + (fun y ↦ ∑ k ∈ s, f k y) := by
      ext y
      simp [Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [hfun, TauCeti.gradient_add ha_diff hs_diff, hs_grad, Finset.sum_insert ha]
    · rw [hfun]
      exact ha_diff.add hs_diff

/-- Smoothness (`Differentiable ℝ`) of the discrete spatial-frequency phase screen
`fourierPhaseScreen amps freqX freqY phase S`. -/
theorem differentiable_fourierPhaseScreen {ι : Type*} (amps freqX freqY phase : ι → ℝ)
    (S : Finset ι) :
    Differentiable ℝ (fourierPhaseScreen amps freqX freqY phase S) := by
  intro r
  rw [fourierPhaseScreen_def]
  exact (gradient_finset_sum S _ r fun k _ ↦
    (hasGradientAt_affine_cos (amps k) (freqX k) (freqY k) (phase k) r).differentiableAt).2

/-- **Exact Euclidean gradient of a discrete spatial-frequency phase screen**
(`RDF_17_T.tex:308, 1401`):
$$\nabla \Phi(r) = \sum_{k \in S}
  \begin{pmatrix}
    -2\pi f_{x, k} A_k \sin(2\pi f_{x, k} r_0 + 2\pi f_{y, k} r_1 + \phi_k) \\
    -2\pi f_{y, k} A_k \sin(2\pi f_{x, k} r_0 + 2\pi f_{y, k} r_1 + \phi_k)
  \end{pmatrix}.$$ -/
theorem gradient_fourierPhaseScreen {ι : Type*} (amps freqX freqY phase : ι → ℝ)
    (S : Finset ι) (r : EuclideanSpace ℝ (Fin 2)) :
    gradient (fourierPhaseScreen amps freqX freqY phase S) r =
      ∑ k ∈ S, !₂[-2 * Real.pi * freqX k * amps k *
            Real.sin (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 + phase k),
          -2 * Real.pi * freqY k * amps k *
            Real.sin (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 + phase k)] := by
  rw [fourierPhaseScreen_def, (gradient_finset_sum S _ r fun k _ ↦
    (hasGradientAt_affine_cos (amps k) (freqX k) (freqY k) (phase k) r).differentiableAt).1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (hasGradientAt_affine_cos (amps k) (freqX k) (freqY k) (phase k) r).gradient

private lemma integral_sin_add_Ioc (c : ℝ) :
    ∫ φ in Ioc (0 : ℝ) (2 * Real.pi), Real.sin (c + φ) = 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_comp_add_left (fun t ↦ Real.sin t) c, integral_sin]
  simp [Real.cos_add_two_pi]

private lemma integral_sin_sq_add_Ioc (c : ℝ) :
    ∫ φ in Ioc (0 : ℝ) (2 * Real.pi), Real.sin (c + φ) ^ 2 = Real.pi := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_comp_add_left (fun t ↦ Real.sin t ^ 2) c]
  have htrig : ∀ t : ℝ, Real.sin t ^ 2 = 1 / 2 - (1 / 2) * Real.cos (2 * t) := fun t ↦ by
    linarith [Real.cos_two_mul' t, Real.sin_sq_add_cos_sq t]
  simp_rw [htrig]
  have hint_cos : IntervalIntegrable (fun x : ℝ ↦ (1 / 2) * Real.cos (2 * x))
      volume (c + 0) (c + 2 * Real.pi) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / 2) * Real.cos (2 * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) (by norm_num : (2 : ℝ) ≠ 0),
    integral_cos]
  have hsin : Real.sin (2 * (c + 2 * Real.pi)) = Real.sin (2 * c) := by
    rw [show 2 * (c + 2 * Real.pi) = 2 * c + 2 * (2 * Real.pi) by ring]
    simpa using Real.sin_add_nat_mul_two_pi (2 * c) 2
  rw [add_zero, hsin, sub_self]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  ring

private lemma integral_box_single_sin_sq {S : Type*} [Fintype S] (k : S) (c : ℝ) :
    ∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
        Real.sin (c + φ k) ^ 2 =
      (2 * Real.pi) ^ Fintype.card S / 2 := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hpi : (volume : Measure (S → ℝ)).restrict
      (Set.univ.pi fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)) = Measure.pi (fun _ : S ↦ μ) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [hpi]
  let g : S → ℝ → ℝ := fun j x ↦ if j = k then Real.sin (c + x) ^ 2 else 1
  have hprod : (fun φ : S → ℝ ↦ Real.sin (c + φ k) ^ 2) =
      fun φ : S → ℝ ↦ ∏ j : S, g j (φ j) := by
    ext φ
    dsimp only [g]
    rw [Finset.prod_ite_eq' Finset.univ k (fun j ↦ Real.sin (c + φ j) ^ 2)]
    simp
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := g)]
  have heval : ∀ j : S, (∫ x : ℝ, g j x ∂μ) = if j = k then Real.pi else 2 * Real.pi := by
    intro j
    dsimp only [g]
    split_ifs with hjk
    · exact integral_sin_sq_add_Ioc c
    · rw [integral_const, smul_eq_mul, mul_one]
      dsimp only [μ]
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
  simp_rw [heval]
  have hcard : (Finset.univ.erase k).card + 1 = Fintype.card S :=
    Finset.card_erase_add_one (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have herase : ∏ x ∈ Finset.univ.erase k, (if x = k then Real.pi else 2 * Real.pi) =
      ∏ _x ∈ Finset.univ.erase k, (2 * Real.pi) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    exact ite_eq_right_iff.mpr fun hxk ↦ absurd hxk (Finset.ne_of_mem_erase hx)
  rw [herase, Finset.prod_const, ← hcard, pow_succ]
  ring

private lemma integral_box_pair_sin_eq_zero {S : Type*} [Fintype S] {j k : S} (hjk : j ≠ k)
    (cj ck : ℝ) :
    ∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
        Real.sin (cj + φ j) * Real.sin (ck + φ k) = 0 := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hpi : (volume : Measure (S → ℝ)).restrict
      (Set.univ.pi fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)) = Measure.pi (fun _ : S ↦ μ) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [hpi]
  let g : S → ℝ → ℝ := fun i x ↦
    if i = j then Real.sin (cj + x) else if i = k then Real.sin (ck + x) else 1
  have hprod : (fun φ : S → ℝ ↦ Real.sin (cj + φ j) * Real.sin (ck + φ k)) =
      fun φ : S → ℝ ↦ ∏ i : S, g i (φ i) := by
    ext φ
    dsimp only [g]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hk_mem : k ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    simp only [↓reduceIte, hjk.symm]
    have hrest : ∏ i ∈ (Finset.univ.erase j).erase k,
        (if i = j then Real.sin (cj + φ i) else if i = k then Real.sin (ck + φ i) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hij, hik]
    rw [hrest, mul_one]
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := g)]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  dsimp only [g]
  simp only [↓reduceIte]
  exact integral_sin_add_Ioc cj

/-- **Phase-averaged mean-square gradient of a Fourier phase screen**
(`RDF_17_T.tex:308, 1391, 1401`): averaging $\|\nabla \Phi(r)\|^2$ over independent uniform
phases $\phi \in (0, 2\pi]^S$ yields the exact spectral second moment
$$\frac{1}{(2\pi)^{|S|}} \int_{(0, 2\pi]^S}
    \|\nabla (\mathrm{fourierPhaseScreen}\;A\;f_x\;f_y\;\phi\;S)(r)\|^2\,\mathrm{d}\phi
  = 2\pi^2 \sum_{k \in S} A_k^2 (f_{x, k}^2 + f_{y, k}^2).$$ -/
theorem phaseAverage_norm_gradient_fourierPhaseScreen_sq {ι : Type*} [DecidableEq ι]
    (amps freqX freqY : ι → ℝ) (S : Finset ι) (r : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi) ^ S.card)⁻¹ *
      (∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
        ‖gradient
          (fourierPhaseScreen amps freqX freqY
            (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2) =
      2 * Real.pi ^ 2 * ∑ k ∈ S, amps k ^ 2 * (freqX k ^ 2 + freqY k ^ 2) := by
  let B : Set (S → ℝ) := Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi))
  have hB_cpt : IsCompact (Set.univ.pi (fun _ : S ↦ Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_sub : B ⊆ Set.univ.pi (fun _ : S ↦ Icc (0 : ℝ) (2 * Real.pi)) :=
    Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
  let c : S → ℝ := fun k ↦ 2 * Real.pi * freqX k.1 * r 0 + 2 * Real.pi * freqY k.1 * r 1
  let v : S → (S → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k φ ↦
    !₂[-2 * Real.pi * freqX k.1 * amps k.1 * Real.sin (c k + φ k),
       -2 * Real.pi * freqY k.1 * amps k.1 * Real.sin (c k + φ k)]
  have hgrad : ∀ φ : S → ℝ,
      ‖gradient (fourierPhaseScreen amps freqX freqY
          (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2 =
        ∑ j : S, ∑ k : S, inner ℝ (v j φ) (v k φ) := by
    intro φ
    rw [gradient_fourierPhaseScreen]
    have hsum_attach :
        (∑ k ∈ S, !₂[-2 * Real.pi * freqX k * amps k *
            Real.sin (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 +
              (if h : k ∈ S then φ ⟨k, h⟩ else 0)),
          -2 * Real.pi * freqY k * amps k *
            Real.sin (2 * Real.pi * freqX k * r 0 + 2 * Real.pi * freqY k * r 1 +
              (if h : k ∈ S then φ ⟨k, h⟩ else 0))]) =
          ∑ k : S, v k φ := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [v, c, k.2]
    rw [hsum_attach, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
  have hinner : ∀ (j k : S) (φ : S → ℝ),
      inner ℝ (v j φ) (v k φ) =
        4 * Real.pi ^ 2 * amps j.1 * amps k.1 *
          (freqX j.1 * freqX k.1 + freqY j.1 * freqY k.1) *
          (Real.sin (c j + φ j) * Real.sin (c k + φ k)) := by
    intro j k φ
    simp only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hgrad, hinner]
  have hint_pair : ∀ j k : S, IntegrableOn
      (fun φ : S → ℝ ↦ 4 * Real.pi ^ 2 * amps j.1 * amps k.1 *
          (freqX j.1 * freqX k.1 + freqY j.1 * freqY k.1) *
          (Real.sin (c j + φ j) * Real.sin (c k + φ k))) B volume := by
    intro j k
    have hcont : Continuous (fun φ : S → ℝ ↦ 4 * Real.pi ^ 2 * amps j.1 * amps k.1 *
        (freqX j.1 * freqX k.1 + freqY j.1 * freqY k.1) *
        (Real.sin (c j + φ j) * Real.sin (c k + φ k))) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hB_cpt).mono_set hB_sub
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hint_pair j k]
  have hrow : ∀ j : S,
      (∫ φ : S → ℝ in B, ∑ k : S, 4 * Real.pi ^ 2 * amps j.1 * amps k.1 *
          (freqX j.1 * freqX k.1 + freqY j.1 * freqY k.1) *
          (Real.sin (c j + φ j) * Real.sin (c k + φ k))) =
        (2 * Real.pi) ^ Fintype.card S *
          (2 * Real.pi ^ 2 * (amps j.1 ^ 2 * (freqX j.1 ^ 2 + freqY j.1 ^ 2))) := by
    intro j
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_pair j k]
    rw [Finset.sum_eq_single j]
    · rw [MeasureTheory.integral_const_mul]
      have hsq_sin : (fun φ : S → ℝ ↦ Real.sin (c j + φ j) * Real.sin (c j + φ j)) =
          fun φ ↦ Real.sin (c j + φ j) ^ 2 := by ext φ; ring
      rw [hsq_sin, integral_box_single_sin_sq j (c j)]
      ring
    · intro k _ hkj
      rw [MeasureTheory.integral_const_mul,
        integral_box_pair_sin_eq_zero hkj.symm (c j) (c k), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow, ← Finset.mul_sum]
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  rw [hcard]
  have hpow_ne : (2 * Real.pi) ^ S.card ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
  congr 1
  exact (Finset.sum_attach S fun k ↦ amps k ^ 2 * (freqX k ^ 2 + freqY k ^ 2))

/-- **Phase-averaged mean-square ray deflection of a Fourier phase screen**
(`RDF_17_T.tex:187, 912, 1391`): since $\mathbf{D}(r) = -\frac{\lambda}{4\pi} \nabla \Phi(r)$,
the phase-averaged squared ray deflection equals
$$\frac{1}{(2\pi)^{|S|}} \int_{(0, 2\pi]^S} \|\mathbf{D}(r)\|^2\,\mathrm{d}\phi
  = \frac{\lambda^2}{8} \sum_{k \in S} A_k^2 (f_{x, k}^2 + f_{y, k}^2).$$ -/
theorem phaseAverage_norm_rayDeflection_fourierPhaseScreen_sq {ι : Type*} [DecidableEq ι]
    (lam : ℝ) (amps freqX freqY : ι → ℝ) (S : Finset ι) (r : EuclideanSpace ℝ (Fin 2)) :
    ((2 * Real.pi) ^ S.card)⁻¹ *
      (∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
        ‖rayDeflection lam
          (fourierPhaseScreen amps freqX freqY
            (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2) =
      (lam ^ 2 / 8) * ∑ k ∈ S, amps k ^ 2 * (freqX k ^ 2 + freqY k ^ 2) := by
  have hnorm : ∀ φ : S → ℝ,
      ‖rayDeflection lam
          (fourierPhaseScreen amps freqX freqY
            (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2 =
        (lam / (4 * Real.pi)) ^ 2 *
          ‖gradient
            (fourierPhaseScreen amps freqX freqY
              (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2 := by
    intro φ
    rw [rayDeflection_apply, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  simp_rw [hnorm, MeasureTheory.integral_const_mul]
  calc ((2 * Real.pi) ^ S.card)⁻¹ *
        ((lam / (4 * Real.pi)) ^ 2 *
          ∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
            ‖gradient (fourierPhaseScreen amps freqX freqY
              (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2)
      = (lam / (4 * Real.pi)) ^ 2 *
          (((2 * Real.pi) ^ S.card)⁻¹ *
            ∫ φ : S → ℝ in Set.univ.pi (fun _ : S ↦ Ioc (0 : ℝ) (2 * Real.pi)),
              ‖gradient (fourierPhaseScreen amps freqX freqY
                (fun i ↦ if h : i ∈ S then φ ⟨i, h⟩ else 0) S) r‖ ^ 2) := by ring
    _ = (lam / (4 * Real.pi)) ^ 2 *
          (2 * Real.pi ^ 2 * ∑ k ∈ S, amps k ^ 2 * (freqX k ^ 2 + freqY k ^ 2)) := by
        rw [phaseAverage_norm_gradient_fourierPhaseScreen_sq]
    _ = (lam ^ 2 / 8) * ∑ k ∈ S, amps k ^ 2 * (freqX k ^ 2 + freqY k ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring

end FourierPhaseScreen

end Papers.arxiv_2505_01019
