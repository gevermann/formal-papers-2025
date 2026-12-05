module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_16489.HardyEmbedding

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Morera

/-!
# Harmonic Poisson Integral and Isometric Isomorphism on $h^\infty_{\mathbb{C}}(\mathbb{D})$

This module formalizes Section 3 (including the polydisk remark) of Mario P. Maletzki,
*"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits"* (`arXiv:2511.16489v1`).

Following the paper's Herglotz--Riesz kernel $g(t, z) = \frac{1 + e^{-it}z}{1 - e^{-it}z}$,
Fubini's theorem on rectangle boundaries, and Morera's theorem (`TauCeti.morera`), we prove that
the Poisson integral $F(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi} f(e^{it}) P_z(t)\,dt$ of any
real-valued (and hence any complex-valued) function $f \in L^1(\mathbb{T})$ is harmonic on
$\mathbb{D}$. For $g \in L^\infty(\mathbb{T})$, its Poisson integral lies in
$h^\infty_{\mathbb{C}}(\mathbb{D})$ and inverts the radial boundary-value map $u \mapsto u^*$,
yielding the surjective complex-linear isometry
$h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T})$.

## Main declarations

* `poissonIntegralCircle`, `poissonIntegralReal`, `poissonIntegralCircle_eq_intervalIntegral`,
  `poissonIntegralReal_eq_intervalIntegral`: the Poisson integral on $\mathbb{D}$ for complex-
  and real-valued functions in $L^1(\mathbb{T})$.
* `herglotzKernelAngle`, `re_herglotzKernelAngle_eq`, `herglotzIntegralL1`,
  `differentiableOn_herglotzIntegralL1`: the Herglotz--Riesz kernel $g(t, z) =
  \frac{1 + e^{-it}z}{1 - e^{-it}z}$ and holomorphicity of $G(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi}
  g(t, z) f(t)\,dt$ on $\mathbb{D}$ via Fubini's theorem and Morera's theorem.
* `harmonicOnNhd_poissonIntegralReal`, `harmonicOnNhd_poissonIntegralCircle`: harmonicity on
  $\mathbb{D}$ of the Poisson integral of real- and complex-valued $L^1(\mathbb{T})$ functions.
* `poissonIntegralBoundedHarmonic`, `hInftyHarmonicBoundaryEquiv`,
  `surjective_harmonicBoundaryLinearIsometry`,
  `hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic`: the surjective linear isometry
  $h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T})$ and its
  restriction to $H^\infty(\mathbb{D})$.
* `starBoundedHarmonicDisk`, `hInftyHarmonicBoundaryEquiv_star`: conjugation compatibility of
  the boundary isomorphism.
* `polydiskPoissonKernel`, `polydiskPoissonKernel_nonneg`, `polydiskPoissonKernel_neg`,
  `integral_polydiskPoissonKernelCircle_eq_one`: product Poisson kernel on polydisks $\mathbb{D}^n$.

## Source correspondence

* Section 3, definition of the Poisson integral (line 258): `poissonIntegralCircle`,
  `poissonIntegralReal`, `poissonIntegralCircle_eq_intervalIntegral`.
* Section 3, Proposition 1 (lines 264--275, `\label{Poisson-int}`): `herglotzKernelAngle`,
  `re_herglotzKernelAngle_eq`, `herglotzIntegralL1`, `differentiableOn_herglotzIntegralL1`,
  `harmonicOnNhd_poissonIntegralReal`, `harmonicOnNhd_poissonIntegralCircle`.
* Section 3, Theorem 2 (lines 253--256, 281--283, `\label{isometria h(D)}`):
  `poissonIntegralBoundedHarmonic`, `hInftyHarmonicBoundaryEquiv`,
  `surjective_harmonicBoundaryLinearIsometry`,
  `hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic`.
* Section 3, polydisk remark (lines 285--287): `polydiskPoissonKernel`,
  `polydiskPoissonKernel_nonneg`, `polydiskPoissonKernel_neg`,
  `integral_polydiskPoissonKernelCircle_eq_one`.

## Formalization Notes

* In Section 3 (`\label{isometria h(D)}`, lines 249--256 of `arXiv:2511.16489v1`), the
  boundary-value isomorphism
  $h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T})$ is realized as a
  surjective complex-linear isometry (`LinearIsometryEquiv`) preserving complex conjugation
  (`hInftyHarmonicBoundaryEquiv_star`) and restricting to the algebra homomorphism
  `hInftyBoundaryHom` on $H^\infty(\mathbb{D})$, rather than an algebra isomorphism on all of
  $h^\infty_{\mathbb{C}}(\mathbb{D})$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Interval Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopHarmonic : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

/-! ### 1. Poisson Integral on $L^1(\mathbb{T})$ and Herglotz--Riesz / Morera Harmonicity Proof -/

/-- The Poisson integral $F(z) = \int_{\mathbb{T}} P_z(\zeta) f(\zeta)\,d\sigma(\zeta)$ of
$f \in L^1(\mathbb{T})$. -/
def poissonIntegralCircle (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) (z : ℂ) : ℂ :=
  ∫ ζ : Circle, (diskPoissonKernelCircle z ζ : ℂ) * f ζ ∂(uniformSphereMeasure ℂ)

/-- Explicit definition of `poissonIntegralCircle`. -/
theorem poissonIntegralCircle_def (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) (z : ℂ) :
    poissonIntegralCircle f z =
      ∫ ζ : Circle, (diskPoissonKernelCircle z ζ : ℂ) * f ζ ∂(uniformSphereMeasure ℂ) := by
  rw [poissonIntegralCircle]

/-- The real-valued Poisson integral $F(z) = \int_{\mathbb{T}} P_z(\zeta) f(\zeta)\,d\sigma(\zeta)$
of a real-valued function $f \in L^1(\mathbb{T}; \mathbb{R})$. -/
def poissonIntegralReal (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) (z : ℂ) : ℝ :=
  ∫ ζ : Circle, diskPoissonKernelCircle z ζ * f ζ ∂(uniformSphereMeasure ℂ)

/-- Explicit definition of `poissonIntegralReal`. -/
theorem poissonIntegralReal_def (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) (z : ℂ) :
    poissonIntegralReal f z =
      ∫ ζ : Circle, diskPoissonKernelCircle z ζ * f ζ ∂(uniformSphereMeasure ℂ) := by
  rw [poissonIntegralReal]

/-- Angular $[-\pi, \pi]$ formula for `poissonIntegralCircle` at $z = r e^{i\sigma}$
($0 \le r < 1$):
$F(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem poissonIntegralCircle_eq_intervalIntegral (f : Lp ℂ 1 (uniformSphereMeasure ℂ))
    (r σ : ℝ) :
    poissonIntegralCircle f ((r : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        f (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) := by
  rw [poissonIntegralCircle_def, integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]

/-- Angular $[-\pi, \pi]$ formula for `poissonIntegralReal` at $z = r e^{i\sigma}$ ($0 \le r < 1$):
$F(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem poissonIntegralReal_eq_intervalIntegral (f : Lp ℝ 1 (uniformSphereMeasure ℂ))
    (r σ : ℝ) :
    poissonIntegralReal f ((r : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        f (Circle.exp t) * unitDiskPoissonKernel r (σ - t) := by
  rw [poissonIntegralReal_def, integral_uniformSphereMeasure_eq_intervalIntegral_real]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]

/-- The Herglotz--Riesz kernel $g(t, z) = \frac{1 + e^{-it} z}{1 - e^{-it} z}$ on
$\mathbb{R} \times \mathbb{C}$. -/
def herglotzKernelAngle (t : ℝ) (z : ℂ) : ℂ :=
  (1 + exp ((-(t : ℂ)) * I) * z) / (1 - exp ((-(t : ℂ)) * I) * z)

/-- Explicit definition of `herglotzKernelAngle`. -/
theorem herglotzKernelAngle_def (t : ℝ) (z : ℂ) :
    herglotzKernelAngle t z =
      (1 + exp ((-(t : ℂ)) * I) * z) / (1 - exp ((-(t : ℂ)) * I) * z) := by
  rw [herglotzKernelAngle]

private lemma one_sub_exp_neg_mul_ne_zero {t : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - exp ((-(t : ℂ)) * I) * z ≠ 0 := by
  intro h
  have hnorm : ‖exp ((-(t : ℂ)) * I) * z‖ = 1 := by
    have heq : exp ((-(t : ℂ)) * I) * z = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one]
  have hneg : (-(t : ℂ)) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, hneg, norm_exp_ofReal_mul_I, one_mul] at hnorm
  linarith [mem_ball_zero_iff.mp hz]

/-- Real-part identity for the Herglotz--Riesz kernel: for $z \in \mathbb{D}$,
$\mathrm{Re}\, g(t, z) = P_z(t)$. -/
theorem re_herglotzKernelAngle_eq (t : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (herglotzKernelAngle t z).re = diskPoissonKernelAngle z t := by
  let w : ℂ := exp ((-(t : ℂ)) * I) * z
  have hw_norm : ‖w‖ = ‖z‖ := by
    have hneg : (-(t : ℂ)) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, hneg, norm_exp_ofReal_mul_I, one_mul]
  have hden_ne : 1 - w ≠ 0 := one_sub_exp_neg_mul_ne_zero hz
  have hre_div : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [div_re, normSq_eq_norm_sq]
    have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
      simp only [add_re, one_re, sub_re, add_im, one_im, zero_add, sub_im, zero_sub,
        ← normSq_eq_norm_sq, normSq_apply]
      ring
    rw [← add_div, hnum]
  have hden_norm : ‖1 - w‖ = ‖(Circle.exp t : ℂ) - z‖ := by
    have hfac : (Circle.exp t : ℂ) - z = (Circle.exp t : ℂ) * (1 - w) := by
      simp only [w, Circle.coe_exp, mul_sub, mul_one, ← mul_assoc, ← exp_add]
      have h0 : (t : ℂ) * I + -(t : ℂ) * I = 0 := by ring
      rw [h0, exp_zero, one_mul]
    rw [hfac, norm_mul, Circle.norm_coe, one_mul]
  rw [herglotzKernelAngle_def, diskPoissonKernelAngle_def]
  change ((1 + w) / (1 - w)).re = _
  rw [hre_div, hw_norm, hden_norm]

/-- For fixed $t \in \mathbb{R}$, $z \mapsto g(t, z)$ is holomorphic on $\mathbb{D}$. -/
theorem differentiableOn_herglotzKernelAngle (t : ℝ) :
    DifferentiableOn ℂ (herglotzKernelAngle t) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [funext (herglotzKernelAngle_def t)]
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((differentiableAt_const 1).add (differentiableAt_id.const_mul _)).div
    ((differentiableAt_const 1).sub (differentiableAt_id.const_mul _))
    (one_sub_exp_neg_mul_ne_zero hz)

/-- Joint continuity of $(t, z) \mapsto g(t, z)$ on $\mathbb{R} \times \mathbb{D}$. -/
theorem continuousOn_herglotzKernelAngle :
    ContinuousOn (fun p : ℝ × ℂ ↦ herglotzKernelAngle p.1 p.2) (univ ×ˢ ball (0 : ℂ) 1) := by
  refine ContinuousOn.div ?_ ?_ fun p hp ↦ one_sub_exp_neg_mul_ne_zero hp.2
  · exact continuousOn_const.add ((by fun_prop : Continuous fun p : ℝ × ℂ ↦
      exp ((-(p.1 : ℂ)) * I) * p.2).continuousOn)
  · exact continuousOn_const.sub ((by fun_prop : Continuous fun p : ℝ × ℂ ↦
      exp ((-(p.1 : ℂ)) * I) * p.2).continuousOn)

/-- The Herglotz--Riesz integral $G(z) = \frac{1}{2\pi} \int_{-\pi}^{\pi} g(t, z) f(e^{it})\,dt$
for $f \in L^1(\mathbb{T}; \mathbb{R})$. -/
def herglotzIntegralL1 (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
    herglotzKernelAngle t z * (f (Circle.exp t) : ℂ)

/-- Explicit definition of `herglotzIntegralL1`. -/
theorem herglotzIntegralL1_def (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) (z : ℂ) :
    herglotzIntegralL1 f z =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        herglotzKernelAngle t z * (f (Circle.exp t) : ℂ) := by
  rw [herglotzIntegralL1]

private def herglotzKernelCircle (z : ℂ) (ζ : Circle) : ℂ :=
  (1 + star (ζ : ℂ) * z) / (1 - star (ζ : ℂ) * z)

private lemma one_sub_star_circle_mul_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (ζ : Circle) :
    1 - star (ζ : ℂ) * z ≠ 0 := by
  intro h
  have hnorm : ‖star (ζ : ℂ) * z‖ = 1 := by
    have heq : star (ζ : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one]
  rw [norm_mul, norm_star, Circle.norm_coe, one_mul] at hnorm
  linarith [mem_ball_zero_iff.mp hz]

private lemma herglotzKernelCircle_exp (z : ℂ) (t : ℝ) :
    herglotzKernelCircle z (Circle.exp t) = herglotzKernelAngle t z := by
  have hstar : star (Circle.exp t : ℂ) = exp ((-(t : ℂ)) * I) := by
    rw [Circle.coe_exp, star_def, ← exp_conj]
    simp
  simp only [herglotzKernelCircle, herglotzKernelAngle, hstar]

private lemma herglotzIntegralL1_eq_circle_integral (f : Lp ℝ 1 (uniformSphereMeasure ℂ))
    (z : ℂ) :
    herglotzIntegralL1 f z =
      ∫ ζ : Circle, herglotzKernelCircle z ζ * (f ζ : ℂ) ∂(uniformSphereMeasure ℂ) := by
  rw [herglotzIntegralL1_def, integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [herglotzKernelCircle_exp]

private lemma continuous_herglotzKernelCircle_prod :
    Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ herglotzKernelCircle p.1.1 p.2) := by
  refine Continuous.div ?_ ?_ fun p ↦ one_sub_star_circle_mul_ne_zero p.1.2 p.2
  · exact continuous_const.add ((continuous_star.comp
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst))
  · exact continuous_const.sub ((continuous_star.comp
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst))

private lemma differentiableOn_herglotzKernelCircle (ζ : Circle) :
    DifferentiableOn ℂ (fun z : ℂ ↦ herglotzKernelCircle z ζ) (ball (0 : ℂ) 1) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((differentiableAt_const 1).add (differentiableAt_id.const_mul _)).div
    ((differentiableAt_const 1).sub (differentiableAt_id.const_mul _))
    (one_sub_star_circle_mul_ne_zero hz ζ)

private lemma intervalIntegrable_f_exp (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    IntervalIntegrable (fun t : ℝ ↦ f (Circle.exp t)) volume (-Real.pi) Real.pi :=
  integrable_uniformSphereMeasure_iff_intervalIntegrable.mp
    (memLp_one_iff_integrable.mp (Lp.memLp f))

private lemma intervalIntegrable_ofReal_f_exp (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    IntervalIntegrable (fun t : ℝ ↦ (f (Circle.exp t) : ℂ)) volume (-Real.pi) Real.pi :=
  intervalIntegrable_iff.mpr
    (Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp (intervalIntegrable_f_exp f)))

/-- Real-part identity on $\mathbb{D}$: $\mathrm{Re}\, G(z) = \mathrm{poissonIntegralReal}\,f\,z$
for $z \in \mathbb{D}$. -/
theorem re_herglotzIntegralL1_eq (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (herglotzIntegralL1 f z).re = poissonIntegralReal f z := by
  have hcont : Continuous fun t : ℝ ↦ herglotzKernelAngle t z :=
    continuousOn_herglotzKernelAngle.comp_continuous
      (continuous_id.prodMk continuous_const) fun t ↦ ⟨mem_univ t, hz⟩
  have hint : IntervalIntegrable (fun t : ℝ ↦ herglotzKernelAngle t z * (f (Circle.exp t) : ℂ))
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal_f_exp f).continuousOn_mul hcont.continuousOn
  have hpi : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [herglotzIntegralL1_def, poissonIntegralReal_def,
    integral_uniformSphereMeasure_eq_intervalIntegral_real, hpi,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_herglotzKernelAngle_eq t hz, diskPoissonKernelCircle_exp, mul_comm]

private lemma norm_herglotzKernelAngle_le_of_mem_ball {z₀ z : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball z₀ ((1 - ‖z₀‖) / 2)) (t : ℝ) :
    ‖herglotzKernelAngle t z‖ ≤ 2 / ((1 - ‖z₀‖) / 2) := by
  set δ : ℝ := (1 - ‖z₀‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz₀))
  have hz_dist : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + δ := by
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      simpa using norm_add_le z₀ (z - z₀)
    linarith
  let w : ℂ := exp ((-(t : ℂ)) * I) * z
  have hw_norm : ‖w‖ = ‖z‖ := by
    have hneg : (-(t : ℂ)) * I = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, hneg, norm_exp_ofReal_mul_I, one_mul]
  have hw_le : ‖w‖ ≤ 1 - δ := by
    rw [hw_norm]
    dsimp only [δ] at hz_norm ⊢
    linarith
  have hnum : ‖1 + w‖ ≤ 2 := by
    have hle : ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le 1 w
    rw [norm_one] at hle
    linarith
  have hden : δ ≤ ‖1 - w‖ := by
    have hle : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖1 - w‖ := norm_sub_norm_le 1 w
    rw [norm_one] at hle
    linarith
  rw [herglotzKernelAngle_def]
  change ‖(1 + w) / (1 - w)‖ ≤ 2 / δ
  rw [norm_div]
  exact div_le_div₀ (by positivity) hnum hδ hden

/-- Continuity of `herglotzIntegralL1 f` on $\mathbb{D}$. -/
theorem continuousOn_herglotzIntegralL1 (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    ContinuousOn (herglotzIntegralL1 f) (ball (0 : ℂ) 1) := by
  refine isOpen_ball.continuousOn_iff.mpr fun z₀ hz₀ ↦ ?_
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz₀))
  let F : ℂ → ℝ → ℂ := fun z t ↦ herglotzKernelAngle t z * (f (Circle.exp t) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ (2 / δ) * ‖f (Circle.exp t)‖
  have hfC : IntervalIntegrable (fun t : ℝ ↦ (f (Circle.exp t) : ℂ)) volume (-Real.pi) Real.pi :=
    intervalIntegrable_ofReal_f_exp f
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Ι (-Real.pi) Real.pi)) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    have hcont : Continuous fun t : ℝ ↦ herglotzKernelAngle t z :=
      continuousOn_herglotzKernelAngle.comp_continuous
        (continuous_id.prodMk continuous_const) fun t ↦ ⟨mem_univ t, hz⟩
    exact (intervalIntegrable_iff.mp (hfC.continuousOn_mul hcont.continuousOn)).aestronglyMeasurable
  have h_bound : ∀ᶠ z in 𝓝 z₀, ∀ᵐ t ∂volume, t ∈ Ι (-Real.pi) Real.pi → ‖F z t‖ ≤ bound t := by
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    refine Eventually.of_forall fun t _ ↦ ?_
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (norm_herglotzKernelAngle_le_of_mem_ball hz₀ hz t)
      (norm_nonneg _)
  have bound_integrable : IntervalIntegrable bound volume (-Real.pi) Real.pi :=
    (intervalIntegrable_f_exp f).norm.const_mul (2 / δ)
  have h_cont : ∀ᵐ t ∂volume, t ∈ Ι (-Real.pi) Real.pi →
      ContinuousAt (fun z : ℂ ↦ F z t) z₀ := by
    refine Eventually.of_forall fun t _ ↦ ?_
    have hkt : ContinuousAt (herglotzKernelAngle t) z₀ :=
      (differentiableOn_herglotzKernelAngle t).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz₀)
    exact hkt.mul continuousAt_const
  have hint_cont : ContinuousAt
      (fun z : ℂ ↦ ∫ t in -Real.pi..Real.pi, F z t) z₀ :=
    intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound bound_integrable h_cont
  have hdef : herglotzIntegralL1 f =
      fun z : ℂ ↦ (1 / (2 * Real.pi) : ℂ) * ∫ t in -Real.pi..Real.pi, F z t := by
    ext z
    exact herglotzIntegralL1_def f z
  rw [hdef]
  exact (continuousAt_const (y := (1 / (2 * Real.pi) : ℂ))).mul hint_cont

private lemma continuousOn_intervalIntegral_herglotzKernel_comp
    {a b : ℝ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (uIcc a b))
    (hγ_mem : MapsTo γ (uIcc a b) (ball (0 : ℂ) 1)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in a..b, herglotzKernelAngle t (γ s))
      (uIcc (-Real.pi) Real.pi) := by
  let K : Set (ℝ × ℝ) := uIcc (-Real.pi) Real.pi ×ˢ uIcc a b
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ herglotzKernelAngle p.1 (γ p.2)) K :=
    continuousOn_herglotzKernelAngle.comp
      (continuousOn_fst.prodMk (hγ_cont.comp continuousOn_snd mapsTo_snd_prod))
      fun p hp ↦ ⟨mem_univ p.1, hγ_mem hp.2⟩
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn hK_cont
  intro t₀ ht₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have ht_cont : ContinuousOn (fun s : ℝ ↦ herglotzKernelAngle t (γ s)) (uIcc a b) :=
      continuousOn_herglotzKernelAngle.comp (continuousOn_const.prodMk hγ_cont)
        fun s hs ↦ ⟨mem_univ t, hγ_mem hs⟩
    exact (ht_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun s hs ↦ ?_
    exact hC (t, s) ⟨ht, uIoc_subset_uIcc hs⟩
  · refine Eventually.of_forall fun s hs ↦ ?_
    exact (continuousOn_herglotzKernelAngle.comp
      (continuousOn_id.prodMk continuousOn_const)
      fun t _ ↦ ⟨mem_univ t, hγ_mem (uIoc_subset_uIcc hs)⟩).continuousWithinAt ht₀

private lemma intervalIntegral_herglotzIntegralL1_comp (f : Lp ℝ 1 (uniformSphereMeasure ℂ))
    {a b : ℝ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (uIcc a b))
    (hγ_mem : MapsTo γ (uIcc a b) (ball (0 : ℂ) 1)) :
    (∫ s in a..b, herglotzIntegralL1 f (γ s)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t in -Real.pi..Real.pi,
        (f (Circle.exp t) : ℂ) * ∫ s in a..b, herglotzKernelAngle t (γ s) := by
  have hdef : (fun s : ℝ ↦ herglotzIntegralL1 f (γ s)) =
      fun s ↦ (1 / (2 * Real.pi) : ℂ) * ∫ t in -Real.pi..Real.pi,
        herglotzKernelAngle t (γ s) * (f (Circle.exp t) : ℂ) := by
    ext s
    exact herglotzIntegralL1_def f (γ s)
  rw [hdef, intervalIntegral.integral_const_mul]
  congr 1
  let U : Set (ℝ × ℝ) := uIoc a b ×ˢ uIoc (-Real.pi) Real.pi
  let K : Set (ℝ × ℝ) := uIcc a b ×ˢ uIcc (-Real.pi) Real.pi
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ herglotzKernelAngle p.2 (γ p.1)) K :=
    continuousOn_herglotzKernelAngle.comp
      (continuousOn_snd.prodMk (hγ_cont.comp continuousOn_fst mapsTo_fst_prod))
      fun p hp ↦ ⟨mem_univ p.2, hγ_mem hp.1⟩
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn hK_cont
  have hU_meas : MeasurableSet U := measurableSet_uIoc.prod measurableSet_uIoc
  have hU_sub : U ⊆ K := Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have hfin : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  have hf_int : Integrable (fun t : ℝ ↦ (f (Circle.exp t) : ℂ))
      (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    intervalIntegrable_iff.mp (intervalIntegrable_ofReal_f_exp f)
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ (f (Circle.exp p.2) : ℂ)) (volume.restrict U) := by
    have h := hf_int.comp_snd (volume.restrict (uIoc a b))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hker_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ herglotzKernelAngle p.2 (γ p.1))
      (volume.restrict U) :=
    (hK_cont.mono hU_sub).aestronglyMeasurable hU_meas
  have hker_bound : ∀ᵐ p ∂(volume.restrict U), ‖herglotzKernelAngle p.2 (γ p.1)‖ ≤ C :=
    ae_restrict_of_forall_mem hU_meas fun p hp ↦ hC p (hU_sub hp)
  have hint_prod : IntegrableOn
      (Function.uncurry fun s t : ℝ ↦ herglotzKernelAngle t (γ s) * (f (Circle.exp t) : ℂ)) U :=
    hf_prod.bdd_mul hker_aesm hker_bound
  rw [intervalIntegral_intervalIntegral_swap hint_prod]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, mul_comm]

private lemma isConservativeOn_herglotzIntegralL1 (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    Complex.IsConservativeOn (herglotzIntegralL1 f) (ball (0 : ℂ) 1) := by
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  have hbot_mem : MapsTo (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I)
      (uIcc z.re w.re) (ball (0 : ℂ) 1) := fun x hx ↦
    hzw (Complex.mem_reProdIm.mpr ⟨by simp [hx], by simp [left_mem_uIcc]⟩)
  have htop_mem : MapsTo (fun x : ℝ ↦ (x : ℂ) + (w.im : ℂ) * I)
      (uIcc z.re w.re) (ball (0 : ℂ) 1) := fun x hx ↦
    hzw (Complex.mem_reProdIm.mpr ⟨by simp [hx], by simp [right_mem_uIcc]⟩)
  have hright_mem : MapsTo (fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * I)
      (uIcc z.im w.im) (ball (0 : ℂ) 1) := fun y hy ↦
    hzw (Complex.mem_reProdIm.mpr ⟨by simp [right_mem_uIcc], by simp [hy]⟩)
  have hleft_mem : MapsTo (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I)
      (uIcc z.im w.im) (ball (0 : ℂ) 1) := fun y hy ↦
    hzw (Complex.mem_reProdIm.mpr ⟨by simp [left_mem_uIcc], by simp [hy]⟩)
  have hbot_cont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) (uIcc z.re w.re) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I).continuousOn
  have htop_cont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (w.im : ℂ) * I) (uIcc z.re w.re) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (w.im : ℂ) * I).continuousOn
  have hright_cont : ContinuousOn (fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * I) (uIcc z.im w.im) :=
    (by fun_prop : Continuous fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * I).continuousOn
  have hleft_cont : ContinuousOn (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) (uIcc z.im w.im) :=
    (by fun_prop : Continuous fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I).continuousOn
  have hfC : IntervalIntegrable (fun t : ℝ ↦ (f (Circle.exp t) : ℂ)) volume (-Real.pi) Real.pi :=
    intervalIntegrable_ofReal_f_exp f
  have hint_bot : IntervalIntegrable
      (fun t : ℝ ↦ (f (Circle.exp t) : ℂ) * ∫ x in z.re..w.re,
        herglotzKernelAngle t ((x : ℂ) + (z.im : ℂ) * I))
      volume (-Real.pi) Real.pi :=
    hfC.mul_continuousOn (continuousOn_intervalIntegral_herglotzKernel_comp hbot_cont hbot_mem)
  have hint_top : IntervalIntegrable
      (fun t : ℝ ↦ (f (Circle.exp t) : ℂ) * ∫ x in z.re..w.re,
        herglotzKernelAngle t ((x : ℂ) + (w.im : ℂ) * I))
      volume (-Real.pi) Real.pi :=
    hfC.mul_continuousOn (continuousOn_intervalIntegral_herglotzKernel_comp htop_cont htop_mem)
  have hint_right : IntervalIntegrable
      (fun t : ℝ ↦ (f (Circle.exp t) : ℂ) * ∫ y in z.im..w.im,
        herglotzKernelAngle t ((w.re : ℂ) + (y : ℂ) * I))
      volume (-Real.pi) Real.pi :=
    hfC.mul_continuousOn (continuousOn_intervalIntegral_herglotzKernel_comp hright_cont hright_mem)
  have hint_left : IntervalIntegrable
      (fun t : ℝ ↦ (f (Circle.exp t) : ℂ) * ∫ y in z.im..w.im,
        herglotzKernelAngle t ((z.re : ℂ) + (y : ℂ) * I))
      volume (-Real.pi) Real.pi :=
    hfC.mul_continuousOn (continuousOn_intervalIntegral_herglotzKernel_comp hleft_cont hleft_mem)
  rw [intervalIntegral_herglotzIntegralL1_comp f hbot_cont hbot_mem,
    intervalIntegral_herglotzIntegralL1_comp f htop_cont htop_mem,
    intervalIntegral_herglotzIntegralL1_comp f hright_cont hright_mem,
    intervalIntegral_herglotzIntegralL1_comp f hleft_cont hleft_mem]
  have hfubini :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t in -Real.pi..Real.pi, (f (Circle.exp t) : ℂ) *
            ∫ x in z.re..w.re, herglotzKernelAngle t ((x : ℂ) + (z.im : ℂ) * I)) -
        (1 / (2 * Real.pi) : ℂ) *
          (∫ t in -Real.pi..Real.pi, (f (Circle.exp t) : ℂ) *
            ∫ x in z.re..w.re, herglotzKernelAngle t ((x : ℂ) + (w.im : ℂ) * I)) +
        I • ((1 / (2 * Real.pi) : ℂ) *
          (∫ t in -Real.pi..Real.pi, (f (Circle.exp t) : ℂ) *
            ∫ y in z.im..w.im, herglotzKernelAngle t ((w.re : ℂ) + (y : ℂ) * I))) -
        I • ((1 / (2 * Real.pi) : ℂ) *
          (∫ t in -Real.pi..Real.pi, (f (Circle.exp t) : ℂ) *
            ∫ y in z.im..w.im, herglotzKernelAngle t ((z.re : ℂ) + (y : ℂ) * I))) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t in -Real.pi..Real.pi,
        (f (Circle.exp t) : ℂ) *
          (Complex.wedgeIntegral z w (herglotzKernelAngle t) +
            Complex.wedgeIntegral w z (herglotzKernelAngle t)) := by
    simp only [smul_eq_mul]
    rw [mul_left_comm I (1 / (2 * Real.pi) : ℂ), mul_left_comm I (1 / (2 * Real.pi) : ℂ),
      ← intervalIntegral.integral_const_mul I, ← intervalIntegral.integral_const_mul I,
      ← mul_sub, ← mul_add, ← mul_sub,
      ← intervalIntegral.integral_sub hint_bot hint_top,
      ← intervalIntegral.integral_add (hint_bot.sub hint_top) (hint_right.const_mul I),
      ← intervalIntegral.integral_sub ((hint_bot.sub hint_top).add (hint_right.const_mul I))
        (hint_left.const_mul I)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfubini]
  have hzero : ∀ t : ℝ,
      Complex.wedgeIntegral z w (herglotzKernelAngle t) +
        Complex.wedgeIntegral w z (herglotzKernelAngle t) = 0 := fun t ↦
    add_eq_zero_iff_eq_neg.mpr ((differentiableOn_herglotzKernelAngle t).isConservativeOn z w hzw)
  simp [hzero]

/-- **Holomorphicity of the Herglotz--Riesz integral** (`Proposition 1` auxiliary step):
$G(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi} g(t, z) f(e^{it})\,dt$ is holomorphic on $\mathbb{D}$
via Morera's theorem (`TauCeti.morera`). -/
theorem differentiableOn_herglotzIntegralL1 (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    DifferentiableOn ℂ (herglotzIntegralL1 f) (ball (0 : ℂ) 1) :=
  TauCeti.morera isOpen_ball (continuousOn_herglotzIntegralL1 f)
    (isConservativeOn_herglotzIntegralL1 f)

/-- Analyticity of `herglotzIntegralL1 f` on $\mathbb{D}$. -/
theorem analyticOnNhd_herglotzIntegralL1 (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    AnalyticOnNhd ℂ (herglotzIntegralL1 f) (ball (0 : ℂ) 1) :=
  (differentiableOn_herglotzIntegralL1 f).analyticOnNhd isOpen_ball

/-- **Proposition 1 (`\label{Poisson-int}` of `arXiv:2511.16489v1`)**: for any real-valued
$f \in L^1(\mathbb{T})$, its Poisson integral $F(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi}
f(e^{it}) P_z(t)\,dt$ is harmonic on $\mathbb{D}$. -/
theorem harmonicOnNhd_poissonIntegralReal (f : Lp ℝ 1 (uniformSphereMeasure ℂ)) :
    HarmonicOnNhd (poissonIntegralReal f) (ball (0 : ℂ) 1) := by
  intro z hz
  have heq : poissonIntegralReal f =ᶠ[𝓝 z] fun w ↦ (herglotzIntegralL1 f w).re := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (re_herglotzIntegralL1_eq f hw).symm
  exact (harmonicAt_congr_nhds heq).mpr
    (analyticOnNhd_herglotzIntegralL1 f z hz).harmonicAt_re

/-- Complex-valued extension of Proposition 1: for any $f \in L^1(\mathbb{T}; \mathbb{C})$, its
Poisson integral is complex-valued harmonic on $\mathbb{D}$. -/
theorem harmonicOnNhd_poissonIntegralCircle (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    HarmonicOnNhd (poissonIntegralCircle f) (ball (0 : ℂ) 1) := by
  let fre : Lp ℝ 1 (uniformSphereMeasure ℂ) :=
    (Complex.reCLM.comp_memLp f).toLp (Complex.reCLM ∘ ⇑f)
  let fim : Lp ℝ 1 (uniformSphereMeasure ℂ) :=
    (Complex.imCLM.comp_memLp f).toLp (Complex.imCLM ∘ ⇑f)
  have hre_ae : ⇑fre =ᵐ[uniformSphereMeasure ℂ] fun ζ : Circle ↦ (f ζ).re :=
    (Complex.reCLM.comp_memLp f).coeFn_toLp
  have him_ae : ⇑fim =ᵐ[uniformSphereMeasure ℂ] fun ζ : Circle ↦ (f ζ).im :=
    (Complex.imCLM.comp_memLp f).coeFn_toLp
  let mulICLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have heq_on : ∀ w ∈ ball (0 : ℂ) 1,
      poissonIntegralCircle f w =
        Complex.ofRealCLM (poissonIntegralReal fre w) + mulICLM (poissonIntegralReal fim w) := by
    intro w hw
    let kw : C(Circle, ℝ) :=
      ⟨diskPoissonKernelCircle w, continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp hw)⟩
    have hre_int : Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle w ζ * fre ζ)
        (uniformSphereMeasure ℂ) :=
      (memLp_one_iff_integrable.mp (Lp.memLp fre)).bdd_mul kw.continuous.aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ kw.norm_coe_le_norm ζ)
    have him_int : Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle w ζ * fim ζ)
        (uniformSphereMeasure ℂ) :=
      (memLp_one_iff_integrable.mp (Lp.memLp fim)).bdd_mul kw.continuous.aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ kw.norm_coe_le_norm ζ)
    have hre_comm : Complex.ofRealCLM (poissonIntegralReal fre w) =
        ∫ ζ : Circle, Complex.ofRealCLM (diskPoissonKernelCircle w ζ * fre ζ)
          ∂(uniformSphereMeasure ℂ) := by
      rw [poissonIntegralReal_def]
      exact (Complex.ofRealCLM.integral_comp_comm hre_int).symm
    have him_comm : mulICLM (poissonIntegralReal fim w) =
        ∫ ζ : Circle, mulICLM (diskPoissonKernelCircle w ζ * fim ζ)
          ∂(uniformSphereMeasure ℂ) := by
      rw [poissonIntegralReal_def]
      exact (mulICLM.integral_comp_comm him_int).symm
    have hadd_int :
        (∫ ζ : Circle, Complex.ofRealCLM (diskPoissonKernelCircle w ζ * fre ζ)
            ∂(uniformSphereMeasure ℂ)) +
          (∫ ζ : Circle, mulICLM (diskPoissonKernelCircle w ζ * fim ζ)
            ∂(uniformSphereMeasure ℂ)) =
        ∫ ζ : Circle,
          Complex.ofRealCLM (diskPoissonKernelCircle w ζ * fre ζ) +
            mulICLM (diskPoissonKernelCircle w ζ * fim ζ)
          ∂(uniformSphereMeasure ℂ) :=
      (integral_add (Complex.ofRealCLM.integrable_comp hre_int)
        (mulICLM.integrable_comp him_int)).symm
    have hsplit : (fun ζ : Circle ↦ (diskPoissonKernelCircle w ζ : ℂ) * f ζ)
        =ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦
          Complex.ofRealCLM (diskPoissonKernelCircle w ζ * fre ζ) +
            mulICLM (diskPoissonKernelCircle w ζ * fim ζ) := by
      filter_upwards [hre_ae, him_ae] with (ζ : Circle) hre him
      have hre' : fre ζ = (f ζ).re := hre
      have him' : fim ζ = (f ζ).im := him
      rw [hre', him']
      apply Complex.ext <;> simp [mulICLM]
    rw [poissonIntegralCircle_def, hre_comm, him_comm, hadd_int]
    exact integral_congr_ae hsplit
  intro z hz
  have heq : poissonIntegralCircle f =ᶠ[𝓝 z]
      fun w : ℂ ↦
        Complex.ofRealCLM (poissonIntegralReal fre w) + mulICLM (poissonIntegralReal fim w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact heq_on w hw
  exact (harmonicAt_congr_nhds heq).mpr
    (((harmonicOnNhd_poissonIntegralReal fre z hz).comp_CLM Complex.ofRealCLM).add
      ((harmonicOnNhd_poissonIntegralReal fim z hz).comp_CLM mulICLM))

/-! ### 2. Surjective Isometric Isomorphism $h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}]
L^\infty(\mathbb{T})$ -/

private def linftyToL1Harmonic (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    Lp ℂ 1 (uniformSphereMeasure ℂ) :=
  ((Lp.memLp g).mono_exponent le_top).toLp g

private lemma coeFn_linftyToL1Harmonic (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    ⇑(linftyToL1Harmonic g) =ᵐ[uniformSphereMeasure ℂ] ⇑g :=
  MemLp.coeFn_toLp _

private lemma integral_diskPoissonKernelCircle_mul_eq_poissonIntegralCircle
    (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) (z : ℂ) :
    (∫ ζ : Circle, (diskPoissonKernelCircle z ζ : ℂ) * g ζ ∂(uniformSphereMeasure ℂ)) =
      poissonIntegralCircle (linftyToL1Harmonic g) z := by
  rw [poissonIntegralCircle_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyToL1Harmonic g] with (ζ : Circle) hζ
  have hζ' : linftyToL1Harmonic g ζ = g ζ := hζ
  rw [hζ']

private lemma integral_diskPoissonKernelCircle_real_harmonic (z : ball (0 : ℂ) 1) :
    ∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ ∂(uniformSphereMeasure ℂ) = 1 := by
  let r : ℝ := ‖z.1‖
  let σ : ℝ := Complex.arg z.1
  have hr0 : 0 ≤ r := norm_nonneg z.1
  have hr1 : r < 1 := mem_ball_zero_iff.mp z.2
  have hz_polar : z.1 = (r : ℂ) * exp ((σ : ℂ) * I) := (norm_mul_exp_arg_mul_I z.1).symm
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_real]
  have hcongr : (∫ t in -Real.pi..Real.pi, diskPoissonKernelCircle z.1 (Circle.exp t)) =
      ∫ t in -Real.pi..Real.pi, unitDiskPoissonKernel r (σ - t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hz_polar, diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t]
  have hshift : (∫ t in -Real.pi..Real.pi, unitDiskPoissonKernel r (σ - t)) =
      ∫ u in -Real.pi..Real.pi, unitDiskPoissonKernel r u := by
    rw [intervalIntegral.integral_comp_sub_left (unitDiskPoissonKernel r) σ]
    have hper : Function.Periodic (unitDiskPoissonKernel r) (2 * Real.pi) :=
      periodic_unitDiskPoissonKernel r
    have hp1 := hper.intervalIntegral_add_eq (σ - Real.pi) (-Real.pi)
    have heq1 : σ - Real.pi + 2 * Real.pi = σ - -Real.pi := by ring
    have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [heq1, heq2] at hp1
    exact hp1
  rw [hcongr, hshift]
  exact intervalIntegral_unitDiskPoissonKernel hr0 hr1

private lemma norm_integral_diskPoissonKernelCircle_mul_le
    (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) (z : ball (0 : ℂ) 1) :
    ‖∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ ∂(uniformSphereMeasure ℂ)‖ ≤
      ‖g‖ := by
  have hz_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  have hker_nonneg : ∀ ζ : Circle, 0 ≤ diskPoissonKernelCircle z.1 ζ := fun ζ ↦ by
    rw [diskPoissonKernelCircle_def]
    exact div_nonneg (by nlinarith [norm_nonneg z.1, hz_norm]) (sq_nonneg _)
  have hae_norm : ∀ᵐ ζ ∂(uniformSphereMeasure ℂ), ‖g ζ‖ ≤ ‖g‖ := by
    simpa only [← toReal_eLpNorm, ← Lp.norm_def] using ae_le_lpNorm_exponent_top (Lp.memLp g)
  have hae_bound : ∀ᵐ ζ ∂(uniformSphereMeasure ℂ),
      ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ‖ ≤ diskPoissonKernelCircle z.1 ζ * ‖g‖ := by
    filter_upwards [hae_norm] with (ζ : Circle) hζ
    have hζ' : ‖g ζ‖ ≤ ‖g‖ := hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hker_nonneg ζ)]
    exact mul_le_mul_of_nonneg_left hζ' (hker_nonneg ζ)
  let k : C(Circle, ℝ) := ⟨diskPoissonKernelCircle z.1, continuous_diskPoissonKernelCircle hz_norm⟩
  have hker_int : Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ)
      (uniformSphereMeasure ℂ) := by
    have hmem : MemLp (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ) 1
        (uniformSphereMeasure ℂ) :=
      (Lp.memLp (unitCircleToLp ℝ ℝ 1 k)).ae_eq
        (coeFn_unitCircleToLp (𝕜 := ℝ) (E := ℝ) (p := 1) k)
    exact memLp_one_iff_integrable.mp hmem
  have hint_ker : Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ * ‖g‖)
      (uniformSphereMeasure ℂ) :=
    hker_int.mul_const ‖g‖
  have hint_lhs : Integrable (fun ζ : Circle ↦ ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ‖)
      (uniformSphereMeasure ℂ) := by
    have hkC : Continuous fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ) :=
      continuous_ofReal.comp (continuous_diskPoissonKernelCircle hz_norm)
    have hmem1 : MemLp (fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ)) 1
        (uniformSphereMeasure ℂ) :=
      (Lp.memLp (diskPoissonKernelL1 z)).ae_eq (coeFn_diskPoissonKernelL1 z)
    exact (((Lp.memLp g).integrable_mul hmem1).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).norm
  calc ‖∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ ∂(uniformSphereMeasure ℂ)‖
      ≤ ∫ ζ : Circle, ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ‖ ∂(uniformSphereMeasure ℂ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ * ‖g‖ ∂(uniformSphereMeasure ℂ) :=
        integral_mono_ae hint_lhs hint_ker hae_bound
    _ = (∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ ∂(uniformSphereMeasure ℂ)) * ‖g‖ :=
        integral_mul_const _ _
    _ = ‖g‖ := by rw [integral_diskPoissonKernelCircle_real_harmonic z, one_mul]

/-- The Poisson integral of $g \in L^\infty(\mathbb{T})$ as an element of
$h^\infty_{\mathbb{C}}(\mathbb{D})$. -/
def poissonIntegralBoundedHarmonic (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    BoundedHarmonicDisk :=
  let F : ball (0 : ℂ) 1 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ball (0 : ℂ) 1 ↦
        ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ ∂(uniformSphereMeasure ℂ))
      (by
        have hcont : ContinuousOn (poissonIntegralCircle (linftyToL1Harmonic g))
            (ball (0 : ℂ) 1) :=
          (harmonicOnNhd_poissonIntegralCircle (linftyToL1Harmonic g)).continuousOn
        have hfun : (fun z : ball (0 : ℂ) 1 ↦
            ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ
              ∂(uniformSphereMeasure ℂ)) =
            (ball (0 : ℂ) 1).domRestrict (poissonIntegralCircle (linftyToL1Harmonic g)) := by
          ext z
          exact integral_diskPoissonKernelCircle_mul_eq_poissonIntegralCircle g z.1
        rw [hfun]
        exact continuousOn_iff_continuous_domRestrict.mp hcont)
      ‖g‖ (norm_integral_diskPoissonKernelCircle_mul_le g)
  ⟨F, mem_BoundedHarmonicDisk_iff.mpr fun z hz ↦ by
    have heq : bcfZeroExtend F =ᶠ[𝓝 z] poissonIntegralCircle (linftyToL1Harmonic g) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [bcfZeroExtend_of_mem F hw]
      exact integral_diskPoissonKernelCircle_mul_eq_poissonIntegralCircle g w
    exact (harmonicAt_congr_nhds heq).mpr
      (harmonicOnNhd_poissonIntegralCircle (linftyToL1Harmonic g) z hz)⟩

/-- Pointwise evaluation of `poissonIntegralBoundedHarmonic g` on $\mathbb{D}$. -/
@[simp, grind =]
theorem coe_poissonIntegralBoundedHarmonic (g : Lp ℂ ∞ (uniformSphereMeasure ℂ))
    (z : ball (0 : ℂ) 1) :
    (poissonIntegralBoundedHarmonic g).1 z =
      ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ ∂(uniformSphereMeasure ℂ) := by
  rw [poissonIntegralBoundedHarmonic]
  rfl

/-- Applying the boundary-value map $u \mapsto u^*$ to the Poisson integral of
$g \in L^\infty(\mathbb{T})$ recovers $g$. -/
@[simp]
theorem harmonicBoundaryLinearIsometry_poissonIntegralBoundedHarmonic
    (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    harmonicBoundaryLinearIsometry (poissonIntegralBoundedHarmonic g) = g := by
  refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
  rw [integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry,
    coe_poissonIntegralBoundedHarmonic]

/-- Surjectivity of `harmonicBoundaryLinearIsometry` onto $L^\infty(\mathbb{T})$. -/
theorem surjective_harmonicBoundaryLinearIsometry :
    Function.Surjective harmonicBoundaryLinearIsometry := fun g ↦
  ⟨poissonIntegralBoundedHarmonic g,
    harmonicBoundaryLinearIsometry_poissonIntegralBoundedHarmonic g⟩

/-- **Isometric linear isomorphism $h^\infty_{\mathbb{C}}(\mathbb{D}) \simeqₗᵢ[\mathbb{C}]
L^\infty(\mathbb{T})$** (Theorem 2 of `arXiv:2511.16489v1`, `\label{isometria h(D)}`): mapping
$u \in h^\infty_{\mathbb{C}}(\mathbb{D})$ to its unique radial boundary function $u^* \in
L^\infty(\mathbb{T})$ is a surjective complex-linear isometry whose inverse is the Poisson
integral. -/
def hInftyHarmonicBoundaryEquiv :
    BoundedHarmonicDisk ≃ₗᵢ[ℂ] Lp ℂ ∞ (uniformSphereMeasure ℂ) :=
  LinearIsometryEquiv.ofSurjective harmonicBoundaryLinearIsometry
    surjective_harmonicBoundaryLinearIsometry

@[simp]
theorem hInftyHarmonicBoundaryEquiv_apply (u : BoundedHarmonicDisk) :
    hInftyHarmonicBoundaryEquiv u = harmonicBoundaryLinearIsometry u := by
  rw [hInftyHarmonicBoundaryEquiv, LinearIsometryEquiv.coe_ofSurjective]

@[simp]
theorem hInftyHarmonicBoundaryEquiv_symm_apply (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    hInftyHarmonicBoundaryEquiv.symm g = poissonIntegralBoundedHarmonic g :=
  hInftyHarmonicBoundaryEquiv.injective (by simp)

/-- On $H^\infty(\mathbb{D})$, `hInftyHarmonicBoundaryEquiv` restricts to the isometric
$\mathbb{C}$-algebra homomorphism `hInftyBoundaryHom`. -/
theorem hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyHarmonicBoundaryEquiv (hInftyToBoundedHarmonic f) = hInftyBoundaryHom f := by
  rw [hInftyHarmonicBoundaryEquiv_apply, hInftyBoundaryHom_def]

/-- Pointwise complex conjugation $u \mapsto \overline{u}$ on $h^\infty_{\mathbb{C}}(\mathbb{D})$.
-/
def starBoundedHarmonicDisk (u : BoundedHarmonicDisk) : BoundedHarmonicDisk :=
  let U : ball (0 : ℂ) 1 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ star (u.1 z)) (continuous_star.comp u.1.continuous)
      ‖u.1‖ fun z ↦ by simpa using u.1.norm_coe_le_norm z
  ⟨U, mem_BoundedHarmonicDisk_iff.mpr fun z hz ↦ by
    have heq : bcfZeroExtend U =ᶠ[𝓝 z] conjCLE ∘ bcfZeroExtend u.1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [Function.comp_apply, bcfZeroExtend_of_mem U hw, bcfZeroExtend_of_mem u.1 hw]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr
      ((harmonicAt_comp_CLE_iff conjCLE).2 ((mem_BoundedHarmonicDisk_iff.mp u.2) z hz))⟩

@[simp]
theorem coe_starBoundedHarmonicDisk (u : BoundedHarmonicDisk) (z : ball (0 : ℂ) 1) :
    (starBoundedHarmonicDisk u).1 z = star (u.1 z) := by
  rw [starBoundedHarmonicDisk]
  rfl

/-- Compatibility of `hInftyHarmonicBoundaryEquiv` with complex conjugation on
$h^\infty_{\mathbb{C}}(\mathbb{D})$ and $L^\infty(\mathbb{T})$. -/
theorem hInftyHarmonicBoundaryEquiv_star (u : BoundedHarmonicDisk) :
    hInftyHarmonicBoundaryEquiv (starBoundedHarmonicDisk u) =
      star (hInftyHarmonicBoundaryEquiv u) := by
  refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
  rw [hInftyHarmonicBoundaryEquiv_apply,
    integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry,
    coe_starBoundedHarmonicDisk, hInftyHarmonicBoundaryEquiv_apply]
  let ustar := harmonicBoundaryLinearIsometry u
  have hint : Integrable (fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ)
      (uniformSphereMeasure ℂ) := by
    have hmem : MemLp (fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ)) 1
        (uniformSphereMeasure ℂ) :=
      (Lp.memLp (diskPoissonKernelL1 z)).ae_eq (coeFn_diskPoissonKernelL1 z)
    exact ((Lp.memLp ustar).integrable_mul hmem).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hcomm : conjCLE (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ
        ∂(uniformSphereMeasure ℂ)) =
      ∫ ζ : Circle, conjCLE ((diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ)
        ∂(uniformSphereMeasure ℂ) :=
    (conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  have hcongr : (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * (star ustar) ζ
        ∂(uniformSphereMeasure ℂ)) =
      ∫ ζ : Circle, conjCLE ((diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ)
        ∂(uniformSphereMeasure ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star ustar] with (ζ : Circle) hζ
    have hζ' : (star ustar) ζ = star (ustar ζ) := hζ
    rw [hζ']
    change (diskPoissonKernelCircle z.1 ζ : ℂ) * star (ustar ζ) =
      star ((diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ)
    simp
  rw [hcongr, ← hcomm, integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry]
  rfl

/-- Complete Theorem 2 (`\label{isometria h(D)}`) summary for $h^\infty_{\mathbb{C}}(\mathbb{D})$:
every $u \in h^\infty_{\mathbb{C}}(\mathbb{D})$ is uniquely represented via the Poisson integral
of $u^* = \mathrm{hInftyHarmonicBoundaryEquiv}\,u \in L^\infty(\mathbb{T})$,
`hInftyHarmonicBoundaryEquiv` is a conjugation-preserving surjective complex-linear isometry onto
$L^\infty(\mathbb{T})$, and it restricts on $H^\infty(\mathbb{D})$ to `hInftyBoundaryHom`. -/
theorem boundedHarmonic_boundary_isometry :
    (∀ u : BoundedHarmonicDisk, ∃! ustar : Lp ℂ ∞ (uniformSphereMeasure ℂ),
      ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ),
        u.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
            norm_exp_ofReal_mul_I, mul_one]
          exact hr1⟩ =
          (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
            ustar (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ)) ∧
      (∀ (u : BoundedHarmonicDisk) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ),
        u.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
            norm_exp_ofReal_mul_I, mul_one]
          exact hr1⟩ =
          (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
            hInftyHarmonicBoundaryEquiv u (Circle.exp t) *
              (unitDiskPoissonKernel r (σ - t) : ℂ)) ∧
      Function.Bijective hInftyHarmonicBoundaryEquiv ∧
      Isometry hInftyHarmonicBoundaryEquiv ∧
      (∀ u : BoundedHarmonicDisk,
        hInftyHarmonicBoundaryEquiv (starBoundedHarmonicDisk u) =
          star (hInftyHarmonicBoundaryEquiv u)) ∧
      (∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
        hInftyHarmonicBoundaryEquiv (hInftyToBoundedHarmonic f) = hInftyBoundaryHom f) := by
  refine ⟨fun u ↦ ⟨harmonicBoundaryLinearIsometry u, fun {r} hr0 hr1 σ ↦
      (intervalIntegral_harmonicBoundaryLinearIsometry u hr0 hr1 σ).symm, fun g hg ↦ ?_⟩,
    fun u {r} hr0 hr1 σ ↦ by
      rw [hInftyHarmonicBoundaryEquiv_apply]
      exact (intervalIntegral_harmonicBoundaryLinearIsometry u hr0 hr1 σ).symm,
    hInftyHarmonicBoundaryEquiv.bijective, hInftyHarmonicBoundaryEquiv.isometry,
    hInftyHarmonicBoundaryEquiv_star,
    hInftyHarmonicBoundaryEquiv_comp_hInftyToBoundedHarmonic⟩
  refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
  let r : ℝ := ‖z.1‖
  let σ : ℝ := Complex.arg z.1
  have hr0 : 0 ≤ r := norm_nonneg z.1
  have hr1 : r < 1 := mem_ball_zero_iff.mp z.2
  have hz_polar : z.1 = (r : ℂ) * exp ((σ : ℂ) * I) := (norm_mul_exp_arg_mul_I z.1).symm
  let w : ball (0 : ℂ) 1 := ⟨(r : ℂ) * exp ((σ : ℂ) * I), by rw [← hz_polar]; exact z.2⟩
  have hz_sub : z = w := Subtype.ext hz_polar
  rw [hz_sub]
  have h1 : (∫ ζ : Circle, (diskPoissonKernelCircle w.1 ζ : ℂ) *
      g ζ ∂(uniformSphereMeasure ℂ)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        g (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) := by
    rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]
  rw [h1, ← hg hr0 hr1 σ, integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry]

/-! ### 3. Product Poisson Kernel on Polydisks $\mathbb{D}^n$ (Remark, lines 285--287) -/

/-- The product Poisson kernel on the $n$-polydisk $\mathbb{D}^n$ in angular coordinates:
$P_r(\theta) = \prod_{i = 1}^{n} P_{r_i}(\theta_i)$. -/
def polydiskPoissonKernel (n : ℕ) (r θ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, unitDiskPoissonKernel (r i) (θ i)

/-- Explicit definition of `polydiskPoissonKernel`. -/
theorem polydiskPoissonKernel_def (n : ℕ) (r θ : Fin n → ℝ) :
    polydiskPoissonKernel n r θ = ∏ i : Fin n, unitDiskPoissonKernel (r i) (θ i) := by
  rw [polydiskPoissonKernel]

/-- Nonnegativity of `polydiskPoissonKernel` when $0 \le r_i < 1$ for every coordinate $i$. -/
theorem polydiskPoissonKernel_nonneg {n : ℕ} {r : Fin n → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (θ : Fin n → ℝ) :
    0 ≤ polydiskPoissonKernel n r θ := by
  rw [polydiskPoissonKernel_def]
  exact Finset.prod_nonneg fun i _ ↦ unitDiskPoissonKernel_nonneg (hr0 i) (hr1 i) (θ i)

/-- Evenness $P_r(-\theta) = P_r(\theta)$ of `polydiskPoissonKernel`. -/
@[simp]
theorem polydiskPoissonKernel_neg (n : ℕ) (r θ : Fin n → ℝ) :
    polydiskPoissonKernel n r (-θ) = polydiskPoissonKernel n r θ := by
  simp only [polydiskPoissonKernel_def, Pi.neg_apply, unitDiskPoissonKernel_neg]

/-- The product Poisson kernel on $\mathbb{D}^n \times \mathbb{T}^n$:
$P_z(\zeta) = \prod_{i = 1}^{n} P_{z_i}(\zeta_i)$. -/
def polydiskPoissonKernelCircle (n : ℕ) (z : Fin n → ℂ) (ζ : Fin n → sphere (0 : ℂ) 1) : ℝ :=
  ∏ i : Fin n, poissonKernel 0 (z i) (ζ i)

/-- Explicit definition of `polydiskPoissonKernelCircle`. -/
theorem polydiskPoissonKernelCircle_def (n : ℕ) (z : Fin n → ℂ)
    (ζ : Fin n → sphere (0 : ℂ) 1) :
    polydiskPoissonKernelCircle n z ζ = ∏ i : Fin n, poissonKernel 0 (z i) (ζ i) := by
  rw [polydiskPoissonKernelCircle]

/-- Nonnegativity of `polydiskPoissonKernelCircle` for $z \in \mathbb{D}^n$. -/
theorem polydiskPoissonKernelCircle_nonneg {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (ζ : Fin n → sphere (0 : ℂ) 1) :
    0 ≤ polydiskPoissonKernelCircle n z ζ := by
  rw [polydiskPoissonKernelCircle_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have hi : ‖z i‖ < 1 := mem_ball_zero_iff.mp (hz i)
  rw [poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp (ζ i).2, one_pow]
  exact div_nonneg (by nlinarith [norm_nonneg (z i), hi]) (sq_nonneg _)

/-- Unit-mass normalization of `polydiskPoissonKernelCircle` with respect to the product measure
on $\mathbb{T}^n$ for every $z \in \mathbb{D}^n$. -/
theorem integral_polydiskPoissonKernelCircle_eq_one (n : ℕ) (z : Fin n → ball (0 : ℂ) 1) :
    ∫ ζ : Fin n → sphere (0 : ℂ) 1, polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ
        ∂(Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ) = 1 := by
  simp_rw [polydiskPoissonKernelCircle_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (η : sphere (0 : ℂ) 1) ↦ poissonKernel 0 (z i).1 (η : ℂ))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change (∫ η : Circle, poissonKernel 0 (z i).1 (η : ℂ) ∂(uniformSphereMeasure ℂ)) = 1
  simp_rw [← diskPoissonKernelCircle_eq_poissonKernel]
  exact integral_diskPoissonKernelCircle_real_harmonic (z i)

/-- The Poisson integral on the polydisk $\mathbb{D}^n$ for
$f \in L^1(\mathbb{T}^n)$. -/
def polydiskPoissonIntegralCircle (n : ℕ)
    (f : Lp ℂ 1 (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ))
    (z : Fin n → ℂ) : ℂ :=
  ∫ ζ : Fin n → sphere (0 : ℂ) 1, (polydiskPoissonKernelCircle n z ζ : ℂ) * f ζ
    ∂(Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ)

/-- Explicit definition of `polydiskPoissonIntegralCircle`. -/
theorem polydiskPoissonIntegralCircle_def (n : ℕ)
    (f : Lp ℂ 1 (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ))
    (z : Fin n → ℂ) :
    polydiskPoissonIntegralCircle n f z =
      ∫ ζ : Fin n → sphere (0 : ℂ) 1, (polydiskPoissonKernelCircle n z ζ : ℂ) * f ζ
        ∂(Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ) := by
  rw [polydiskPoissonIntegralCircle]

/-- The polydisk Poisson integral reproduces the constant function $1$ on $\mathbb{D}^n$. -/
theorem polydiskPoissonIntegralCircle_one (n : ℕ) (z : Fin n → ball (0 : ℂ) 1) :
    polydiskPoissonIntegralCircle n
      (Lp.const 1 (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ) (1 : ℂ))
      (fun i ↦ (z i).1) = 1 := by
  let μ := Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure ℂ)
  have hae : (fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
        (polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ : ℂ) * (Lp.const 1 μ (1 : ℂ)) ζ)
      =ᵐ[μ]
      fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
        (polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ : ℂ) := by
    filter_upwards [Lp.coeFn_const 1 μ (1 : ℂ)] with (ζ : Fin n → sphere (0 : ℂ) 1) hζ
    have hζ' : (Lp.const 1 μ (1 : ℂ)) ζ = 1 := hζ
    rw [hζ', mul_one]
  have hcont_i : ∀ i : Fin n, Continuous fun ξ : Fin n → sphere (0 : ℂ) 1 ↦
      poissonKernel 0 (z i).1 (ξ i : ℂ) := fun i ↦ by
    have hden_ne : ∀ ξ : Fin n → sphere (0 : ℂ) 1,
        ‖(ξ i : ℂ) - 0 - ((z i).1 - 0)‖ ^ 2 ≠ 0 := fun ξ ↦ by
      rw [sub_zero, sub_zero]
      have hne : (ξ i : ℂ) - (z i).1 ≠ 0 := by
        intro h0
        have heq : (ξ i : ℂ) = (z i).1 := sub_eq_zero.mp h0
        have h1 : ‖(ξ i : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (ξ i).2
        have h2 : ‖(z i).1‖ < 1 := mem_ball_zero_iff.mp (z i).2
        linarith [congrArg norm heq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hfun : (fun ξ : Fin n → sphere (0 : ℂ) 1 ↦ poissonKernel 0 (z i).1 (ξ i : ℂ)) =
        fun ξ ↦ (‖(ξ i : ℂ) - 0‖ ^ 2 - ‖(z i).1 - 0‖ ^ 2) /
          ‖(ξ i : ℂ) - 0 - ((z i).1 - 0)‖ ^ 2 := by
      ext ξ
      exact poissonKernel_def 0 (z i).1 (ξ i : ℂ)
    rw [hfun]
    exact ((((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm.pow
      2).sub continuous_const).div
      ((((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).sub
        continuous_const).norm.pow 2)
      hden_ne
  have hker_eq : (fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
      polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ) =
      ∏ i : Fin n, fun ξ : Fin n → sphere (0 : ℂ) 1 ↦
        poissonKernel 0 (z i).1 (ξ i : ℂ) := by
    ext ζ
    rw [polydiskPoissonKernelCircle_def, Finset.prod_apply]
  have hcont : Continuous fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
      polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ := by
    rw [hker_eq]
    exact Finset.prod_induction _ (fun g : (Fin n → sphere (0 : ℂ) 1) → ℝ ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun i _ ↦ hcont_i i
  have hmeas : Measurable fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
      polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ := by
    rw [funext (polydiskPoissonKernelCircle_def n (fun i ↦ (z i).1))]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ (hcont_i i).measurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (fun ζ : Fin n → sphere (0 : ℂ) 1 ↦
      polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ) μ :=
    Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ζ ↦ hC ζ (mem_univ ζ))
  rw [polydiskPoissonIntegralCircle_def]
  change (∫ ζ : Fin n → sphere (0 : ℂ) 1,
      (polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ : ℂ) * (Lp.const 1 μ (1 : ℂ)) ζ ∂μ) = 1
  rw [integral_congr_ae hae]
  change (∫ ζ : Fin n → sphere (0 : ℂ) 1,
      Complex.ofRealCLM (polydiskPoissonKernelCircle n (fun i ↦ (z i).1) ζ) ∂μ) = 1
  rw [Complex.ofRealCLM.integral_comp_comm hint,
    integral_polydiskPoissonKernelCircle_eq_one n z]
  rfl

end Papers.arxiv_2511_16489


