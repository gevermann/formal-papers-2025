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

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Papers.arxiv_2511_16489.HarmonicIsomorphism
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Counterexamples and Statement Repairs for `arXiv:2511.16489v1`

This module formalizes machine-checked counterexamples and repaired statements for two statement
discrepancies in `arXiv:2511.16489v1` (Mario P. Maletzki, *Embedding $H^\infty(\mathbb{D})$ into
$L^\infty(\mathbb{T})$: a proof without non-tangential limits*):

1. **Boundary evaluation in the general-disk Poisson integral formula**:
   In `elsarticle-template-harv.tex` (lines 200–201, `\label{Poisson-har}`), the Poisson integral
   formula for a harmonic function $u$ on $D(a, R)$ continuous on $\overline{D(a, R)}$ writes the
   boundary factor as $u(e^{it})$ rather than $u(a + R e^{it})$. For $u(z) = \mathrm{Re}(z)$, this
   omits scaling by $R$ when $a = 0, R = 2, z = 1$ (yielding $1/2 \ne 1$) and omits translation by
   $a$ when $a = 2, R = 1, z = 2$ (yielding $0 \ne 2$). Replacing $u(e^{it})$ by $u(a + R e^{it})$
   restores the identity for all $a \in \mathbb{C}$, $R > 0$, and $z = a + \rho e^{i\sigma} \in
   D(a, R)$.

2. **Pointwise multiplication and algebra structure on bounded harmonic functions**:
   In `elsarticle-template-harv.tex` (lines 249–256, `\label{isometria h(D)}`), the boundary-value
   bijection $f \mapsto f^*$ from the space $h^\infty_{\mathbb{C}}(\mathbb{D})$ of bounded
   complex-valued harmonic functions on $\mathbb{D}$ onto $L^\infty(\mathbb{T})$ is stated as an
   isometric algebra isomorphism. While $f \mapsto f^*$ is an isometric complex-linear isomorphism,
   $h^\infty_{\mathbb{C}}(\mathbb{D})$ is not closed under pointwise multiplication (for instance,
   $z$ and $\overline{z}$ are bounded harmonic on $\mathbb{D}$, whereas $z \overline{z} = |z|^2$ is
   not harmonic at $0$; similarly $(\mathrm{Re}\,z)^2$ is not harmonic at $0$), and the Poisson
   extension of the boundary product $f^* g^* = 1$ in $L^\infty(\mathbb{T})$ is the constant
   function $1$, which differs from $z \overline{z}$ at every $z \in \mathbb{D}$.

## Main declarations

* `eq_poisson_integral_disk_center_radius`: repaired general-disk Poisson integral formula
  with boundary evaluation $u(a + R e^{it})$.
* `poisson_integral_unscaled_re_radius_two_eq_half`,
  `poisson_integral_unscaled_re_radius_two_counterexample`: radius-scaling counterexample
  ($a = 0, R = 2, \rho = 1, \sigma = 0, z = 1, u = \mathrm{Re}$).
* `poisson_integral_unscaled_re_center_two_eq_zero`,
  `poisson_integral_unscaled_re_center_two_counterexample`: center-shift counterexample
  ($a = 2, R = 1, \rho = 0, \sigma = 0, z = 2, u = \mathrm{Re}$).
* `exists_harmonicContOnCl_ne_unscaled_poisson_integral`,
  `not_forall_harmonicContOnCl_eq_unscaled_poisson_integral`,
  `not_forall_harmonicContOnCl_complex_eq_unscaled_poisson_integral`: existential witness and
  negations of the unscaled general-disk formula for real- and complex-valued harmonic functions.
* `not_harmonicAt_mul_star_zero`, `not_harmonicOnNhd_mul_star_ball_zero_one`,
  `bounded_harmonicOnNhd_id_and_star_mul_not_harmonic`: non-closure of bounded
  complex-valued harmonic functions on $\mathbb{D}$ under pointwise multiplication.
* `not_harmonicAt_re_sq_zero`, `not_harmonicOnNhd_re_sq_ball_zero_one`,
  `bounded_harmonicOnNhd_re_sq_not_harmonic`: non-closure of bounded real-valued harmonic
  functions on $\mathbb{D}$ under pointwise squaring.
* `unitCircleCoordLp`, `unitCircleConjLp`,
  `unitCircleCoordLp_mul_unitCircleConjLp`,
  `poisson_integral_unitCircleCoordLp_eq`,
  `poisson_integral_unitCircleConjLp_eq`,
  `poisson_integral_unitCircleCoordLp_mul_unitCircleConjLp_eq_one`,
  `poisson_integral_unitCircleCoordLp_mul_ne_mul_star`,
  `angular_poisson_integral_unitCircleCoordLp_mul_ne_mul_star`: incompatibility between
  multiplication in $L^\infty(\mathbb{T})$ and pointwise evaluation on $\mathbb{D}$ under the
  Poisson integral.
* `boundedHarmonicDisk_coord`, `boundedHarmonicDisk_conjCoord`,
  `not_harmonicOnNhd_boundedHarmonicDisk_coord_mul_conj`,
  `not_exists_boundedHarmonicDisk_eq_coord_mul_conj`,
  `hInftyHarmonicBoundaryEquiv_unitCircleCoordLp_symm`,
  `hInftyHarmonicBoundaryEquiv_unitCircleConjLp_symm`,
  `hInftyHarmonicBoundaryEquiv_symm_mul_ne_mul`: direct counterexamples expressed on the
  paper's `BoundedHarmonicDisk` and `hInftyHarmonicBoundaryEquiv`.

## Source correspondence

* `elsarticle-template-harv.tex`, lines 200–201,
  `\label{Poisson-har}`: counterexamples `poisson_integral_unscaled_re_radius_two_counterexample`,
  `poisson_integral_unscaled_re_center_two_counterexample`,
  `exists_harmonicContOnCl_ne_unscaled_poisson_integral`,
  `not_forall_harmonicContOnCl_eq_unscaled_poisson_integral`,
  `not_forall_harmonicContOnCl_complex_eq_unscaled_poisson_integral`, and repaired formula
  `eq_poisson_integral_disk_center_radius`.
* `elsarticle-template-harv.tex`, lines 249–256,
  `\label{isometria h(D)}`: counterexamples `bounded_harmonicOnNhd_id_and_star_mul_not_harmonic`,
  `bounded_harmonicOnNhd_re_sq_not_harmonic`,
  `poisson_integral_unitCircleCoordLp_mul_ne_mul_star`,
  `angular_poisson_integral_unitCircleCoordLp_mul_ne_mul_star`,
  `not_harmonicOnNhd_boundedHarmonicDisk_coord_mul_conj`,
  `not_exists_boundedHarmonicDisk_eq_coord_mul_conj`, and
  `hInftyHarmonicBoundaryEquiv_symm_mul_ne_mul`.

## Formalization Notes

* `elsarticle-template-harv.tex`, lines 200–201 (`\label{Poisson-har}`): $u(e^{it})$ is written in
  place of $u(a + R e^{it})$ in the Poisson integral on $D(a, R)$.
* `elsarticle-template-harv.tex`, lines 249–256 (`\label{isometria h(D)}`): $h^\infty_{\mathbb{C}}
  (\mathbb{D}) \to L^\infty(\mathbb{T})$ is an isometric linear isomorphism rather than an algebra
  isomorphism, since pointwise products of bounded harmonic functions need not be harmonic and do
  not match Poisson integrals of boundary products in $L^\infty(\mathbb{T})$.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

/-! ### Section 1: Private Analytic, Periodic, and Circle-Measure Helpers -/

private lemma harmonicOnNhd_re_set (s : Set ℂ) : HarmonicOnNhd Complex.re s :=
  fun x _ ↦ (analyticAt_id (𝕜 := ℂ) (z := x)).harmonicAt_re

private lemma harmonicContOnCl_re_ball (a : ℂ) (R : ℝ) :
    HarmonicContOnCl Complex.re (ball a R) :=
  HarmonicContOnCl.mk_ball (harmonicOnNhd_re_set _) continuous_re.continuousOn

private lemma harmonicOnNhd_id_set (s : Set ℂ) : HarmonicOnNhd (fun z : ℂ ↦ z) s :=
  fun x _ ↦ (analyticAt_id (𝕜 := ℂ) (z := x)).harmonicAt

private lemma harmonicOnNhd_star_set (s : Set ℂ) : HarmonicOnNhd (fun z : ℂ ↦ star z) s :=
  fun x _ ↦ (harmonicAt_comp_CLE_iff conjCLE).2 (analyticAt_id (𝕜 := ℂ) (z := x)).harmonicAt

private lemma polar_mem_ball {a : ℂ} {R ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ < R) (σ : ℝ) :
    a + (ρ : ℂ) * exp ((σ : ℂ) * I) ∈ ball a R := by
  rw [mem_ball, dist_self_add_left, Complex.norm_mul, norm_real, Real.norm_of_nonneg hρ0,
    norm_exp_ofReal_mul_I, mul_one]
  exact hρR

private lemma poissonKernel_circleMap_eq {a : ℂ} {R ρ : ℝ} (hR : 0 < R) (σ t : ℝ) :
    poissonKernel a (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) (circleMap a R t) =
      (1 - (ρ / R) ^ 2) / (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  rw [poissonKernel_def]
  have hz : circleMap a R t - a = (R : ℂ) * exp ((t : ℂ) * I) := by
    simp [circleMap]
  have hw : a + (ρ : ℂ) * exp ((σ : ℂ) * I) - a = (ρ : ℂ) * exp ((σ : ℂ) * I) :=
    add_sub_cancel_left _ _
  rw [hz, hw]
  have hn1 : ‖(R : ℂ) * exp ((t : ℂ) * I)‖ ^ 2 = R ^ 2 := by
    rw [Complex.norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs]
  have hn2 : ‖(ρ : ℂ) * exp ((σ : ℂ) * I)‖ ^ 2 = ρ ^ 2 := by
    rw [Complex.norm_mul, norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs]
  have hd : ‖(R : ℂ) * exp ((t : ℂ) * I) - (ρ : ℂ) * exp ((σ : ℂ) * I)‖ ^ 2 =
      R ^ 2 - 2 * R * ρ * Real.cos (σ - t) + ρ ^ 2 := by
    rw [← normSq_eq_norm_sq, exp_ofReal_mul_I, exp_ofReal_mul_I, normSq_apply]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, mul_im, I_re, I_im,
      sub_im, add_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
    have hct := Real.sin_sq_add_cos_sq t
    have hcσ := Real.sin_sq_add_cos_sq σ
    rw [Real.cos_sub]
    linear_combination R ^ 2 * hct + ρ ^ 2 * hcσ
  rw [hn1, hn2, hd, ← mul_div_mul_right (1 - (ρ / R) ^ 2) _ hR2]
  congr 1
  · field_simp [hR.ne']
  · field_simp [hR.ne']

private lemma integral_neg_pi_to_pi_eq_zero_to_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Function.Periodic g (2 * Real.pi)) :
    (∫ t in -Real.pi..Real.pi, g t) = ∫ t in 0..(2 * Real.pi), g t := by
  have h := hg.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, zero_add] at h
  exact h

/-! ### Section 2: General-Disk Poisson Formula and Counterexamples to the Unscaled Formula -/

/-- Repaired Poisson integral formula on an arbitrary open disk $D(a, R)$: if $u : \mathbb{C} \to
\mathbb{R}$ is harmonic on $D(a, R)$ and continuous on $\overline{D(a, R)}$, then for every
$0 \le \rho < R$ and $\sigma \in \mathbb{R}$, $u(a + \rho e^{i\sigma})$ equals the Poisson average
of $t \mapsto u(a + R e^{it})$ over $[-\pi, \pi]$. -/
theorem eq_poisson_integral_disk_center_radius {a : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : HarmonicContOnCl u (ball a R)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ < R) (σ : ℝ) :
    u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) *
        ∫ t in -Real.pi..Real.pi,
          u (a + (R : ℂ) * exp ((t : ℂ) * I)) *
            ((1 - (ρ / R) ^ 2) / (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2)) := by
  have hR : 0 < R := lt_of_le_of_lt hρ0 hρR
  have hw : a + (ρ : ℂ) * exp ((σ : ℂ) * I) ∈ ball a R := polar_mem_ball hρ0 hρR σ
  rw [← hu.circleAverage_poissonKernel_smul hw, Real.circleAverage_def, smul_eq_mul, one_div]
  congr 1
  have hper : Function.Periodic
      (fun t : ℝ ↦ u (a + (R : ℂ) * exp ((t : ℂ) * I)) *
        ((1 - (ρ / R) ^ 2) / (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2)))
      (2 * Real.pi) := by
    intro t
    have hexp : exp (((t + 2 * Real.pi : ℝ) : ℂ) * I) = exp ((t : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add]
      simpa [mul_assoc] using exp_two_pi_mul_I
    have hcos : Real.cos (σ - (t + 2 * Real.pi)) = Real.cos (σ - t) := by
      rw [show σ - (t + 2 * Real.pi) = (σ - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
    simp only [hexp, hcos]
  rw [integral_neg_pi_to_pi_eq_zero_to_two_pi hper]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change poissonKernel a (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) (circleMap a R t) *
      u (circleMap a R t) = _
  rw [poissonKernel_circleMap_eq hR σ t]
  have hc : circleMap a R t = a + (R : ℂ) * exp ((t : ℂ) * I) := by
    simp [circleMap]
  rw [hc, mul_comm]

private lemma unscaled_poisson_integral_re_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ) :
    (1 / (2 * Real.pi)) *
        (∫ t in -Real.pi..Real.pi,
          (exp ((t : ℂ) * I)).re *
            ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2))) =
      ((r : ℂ) * exp ((σ : ℂ) * I)).re := by
  have h := eq_poisson_integral_disk_center_radius (harmonicContOnCl_re_ball 0 1) hr0 hr1 σ
  simpa only [zero_add, ofReal_one, one_mul, div_one] using h.symm

/-- At $r = 1/2$ and $\sigma = 0$, the unit-circle Poisson integral of $\mathrm{Re}(e^{it})$ equals
$1/2$. -/
theorem poisson_integral_unscaled_re_radius_two_eq_half :
    (1 / (2 * Real.pi)) *
        (∫ t in -Real.pi..Real.pi,
          (exp ((t : ℂ) * I)).re *
            ((1 - (1 / 2 : ℝ) ^ 2) /
              (1 - 2 * (1 / 2 : ℝ) * Real.cos (0 - t) + (1 / 2 : ℝ) ^ 2))) =
      1 / 2 := by
  rw [unscaled_poisson_integral_re_eq (by norm_num) (by norm_num) 0]
  simp

/-- Radius-scaling counterexample ($a = 0$, $R = 2$, $\rho = 1$, $\sigma = 0$, $z = 1$,
$u = \mathrm{Re}$) showing that evaluating $u$ on the unit circle $e^{it}$ instead of the boundary
circle $a + R e^{it}$ of $D(a, R)$ yields $1/2$ rather than $u(1) = 1$. -/
theorem poisson_integral_unscaled_re_radius_two_counterexample :
    HarmonicOnNhd Complex.re (ball (0 : ℂ) 2) ∧
      ContinuousOn Complex.re (closedBall (0 : ℂ) 2) ∧
      HarmonicContOnCl Complex.re (ball (0 : ℂ) 2) ∧
      (1 : ℂ) ∈ ball (0 : ℂ) 2 ∧
      (1 : ℂ) = (0 : ℂ) + ((1 : ℝ) : ℂ) * exp (((0 : ℝ) : ℂ) * I) ∧
      (1 : ℂ).re = 1 ∧
      (1 / (2 * Real.pi)) *
          (∫ t in -Real.pi..Real.pi,
            (exp ((t : ℂ) * I)).re *
              ((1 - (1 / 2 : ℝ) ^ 2) /
                (1 - 2 * (1 / 2 : ℝ) * Real.cos (0 - t) + (1 / 2 : ℝ) ^ 2))) =
        1 / 2 ∧
      (1 / (2 * Real.pi)) *
          (∫ t in -Real.pi..Real.pi,
            (exp ((t : ℂ) * I)).re *
              ((1 - (1 / 2 : ℝ) ^ 2) /
                (1 - 2 * (1 / 2 : ℝ) * Real.cos (0 - t) + (1 / 2 : ℝ) ^ 2))) ≠
        (1 : ℂ).re := by
  refine ⟨harmonicOnNhd_re_set _, continuous_re.continuousOn, harmonicContOnCl_re_ball 0 2,
    by simp, by simp, one_re, poisson_integral_unscaled_re_radius_two_eq_half, ?_⟩
  rw [poisson_integral_unscaled_re_radius_two_eq_half, one_re]
  norm_num

/-- At $r = 0/1$ and $\sigma = 0$, the unit-circle Poisson integral of $\mathrm{Re}(e^{it})$ equals
$0$. -/
theorem poisson_integral_unscaled_re_center_two_eq_zero :
    (1 / (2 * Real.pi)) *
        (∫ t in -Real.pi..Real.pi,
          (exp ((t : ℂ) * I)).re *
            ((1 - (0 / 1 : ℝ) ^ 2) /
              (1 - 2 * (0 / 1 : ℝ) * Real.cos (0 - t) + (0 / 1 : ℝ) ^ 2))) =
      0 := by
  rw [unscaled_poisson_integral_re_eq (by norm_num) (by norm_num) 0]
  simp

/-- Center-shift counterexample ($a = 2$, $R = 1$, $\rho = 0$, $\sigma = 0$, $z = 2$,
$u = \mathrm{Re}$) showing that evaluating $u$ on the centered unit circle $e^{it}$ instead of the
shifted circle $a + R e^{it}$ of $D(a, R)$ yields $0$ rather than $u(2) = 2$. -/
theorem poisson_integral_unscaled_re_center_two_counterexample :
    HarmonicOnNhd Complex.re (ball (2 : ℂ) 1) ∧
      ContinuousOn Complex.re (closedBall (2 : ℂ) 1) ∧
      HarmonicContOnCl Complex.re (ball (2 : ℂ) 1) ∧
      (2 : ℂ) ∈ ball (2 : ℂ) 1 ∧
      (2 : ℂ) = (2 : ℂ) + ((0 : ℝ) : ℂ) * exp (((0 : ℝ) : ℂ) * I) ∧
      (2 : ℂ).re = 2 ∧
      (1 / (2 * Real.pi)) *
          (∫ t in -Real.pi..Real.pi,
            (exp ((t : ℂ) * I)).re *
              ((1 - (0 / 1 : ℝ) ^ 2) /
                (1 - 2 * (0 / 1 : ℝ) * Real.cos (0 - t) + (0 / 1 : ℝ) ^ 2))) =
        0 ∧
      (1 / (2 * Real.pi)) *
          (∫ t in -Real.pi..Real.pi,
            (exp ((t : ℂ) * I)).re *
              ((1 - (0 / 1 : ℝ) ^ 2) /
                (1 - 2 * (0 / 1 : ℝ) * Real.cos (0 - t) + (0 / 1 : ℝ) ^ 2))) ≠
        (2 : ℂ).re := by
  refine ⟨harmonicOnNhd_re_set _, continuous_re.continuousOn, harmonicContOnCl_re_ball 2 1,
    by simp, by simp, by norm_num, poisson_integral_unscaled_re_center_two_eq_zero, ?_⟩
  rw [poisson_integral_unscaled_re_center_two_eq_zero]
  norm_num

/-- Existential counterexample showing that there exist a disk $D(a, R)$ with $R > 0$, a function
$u : \mathbb{C} \to \mathbb{R}$ harmonic on $D(a, R)$ and continuous on $\overline{D(a, R)}$, and
polar parameters $0 < \rho < R$, $\sigma \in \mathbb{R}$ for which $u(a + \rho e^{i\sigma})$
differs from the unscaled unit-circle Poisson integral. -/
theorem exists_harmonicContOnCl_ne_unscaled_poisson_integral :
    ∃ (a : ℂ) (R : ℝ) (u : ℂ → ℝ) (ρ σ : ℝ),
      0 < R ∧ 0 < ρ ∧ ρ < R ∧
        HarmonicContOnCl u (ball a R) ∧
        ContinuousOn u (closedBall a R) ∧
        a + (ρ : ℂ) * exp ((σ : ℂ) * I) ∈ ball a R ∧
        u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) ≠
          (1 / (2 * Real.pi)) *
            ∫ t in -Real.pi..Real.pi,
              u (exp ((t : ℂ) * I)) *
                ((1 - (ρ / R) ^ 2) / (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2)) := by
  refine ⟨0, 2, Complex.re, 1, 0, by norm_num, by norm_num, by norm_num,
    harmonicContOnCl_re_ball 0 2, continuous_re.continuousOn, by simp, ?_⟩
  have h := poisson_integral_unscaled_re_radius_two_eq_half
  simp only [zero_add, ofReal_one, ofReal_zero, zero_mul, exp_zero, mul_one, one_re]
  linarith

/-- The universally quantified general-disk Poisson integral formula with unscaled boundary
evaluation $u(e^{it})$ does not hold for all disks $D(a, R)$. -/
theorem not_forall_harmonicContOnCl_eq_unscaled_poisson_integral :
    ¬ (∀ (a : ℂ) (R : ℝ), 0 < R →
        ∀ u : ℂ → ℝ, HarmonicContOnCl u (ball a R) →
        ∀ (ρ σ : ℝ), 0 ≤ ρ → ρ < R →
          u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) =
            (1 / (2 * Real.pi)) *
              ∫ t in -Real.pi..Real.pi,
                u (exp ((t : ℂ) * I)) *
                  ((1 - (ρ / R) ^ 2) / (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2))) := by
  intro hall
  obtain ⟨a, R, u, ρ, σ, hR, hρ0, hρR, hu, -, -, hne⟩ :=
    exists_harmonicContOnCl_ne_unscaled_poisson_integral
  exact hne (hall a R hR u hu ρ σ hρ0.le hρR)

/-- Complex-valued corollary: the universally quantified general-disk Poisson integral formula
with unscaled boundary evaluation $u(e^{it})$ does not hold for all complex-valued harmonic
functions on all disks $D(a, R)$. -/
theorem not_forall_harmonicContOnCl_complex_eq_unscaled_poisson_integral :
    ¬ (∀ (a : ℂ) (R : ℝ), 0 < R →
        ∀ u : ℂ → ℂ, HarmonicContOnCl u (ball a R) →
        ∀ (ρ σ : ℝ), 0 ≤ ρ → ρ < R →
          u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) =
            (1 / (2 * Real.pi)) *
              ∫ t in -Real.pi..Real.pi,
                u (exp ((t : ℂ) * I)) *
                  (((1 - (ρ / R) ^ 2) /
                    (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2) : ℝ) : ℂ)) := by
  intro hall
  refine not_forall_harmonicContOnCl_eq_unscaled_poisson_integral
    fun a R hR u hu ρ σ hρ0 hρR ↦ ?_
  have hc := hall a R hR (Complex.ofRealCLM ∘ u) (hu.comp_CLM Complex.ofRealCLM) ρ σ hρ0 hρR
  have hint :
      (∫ t in -Real.pi..Real.pi,
        (Complex.ofRealCLM ∘ u) (exp ((t : ℂ) * I)) *
          (((1 - (ρ / R) ^ 2) /
            (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2) : ℝ) : ℂ)) =
        ((∫ t in -Real.pi..Real.pi,
          u (exp ((t : ℂ) * I)) *
            ((1 - (ρ / R) ^ 2) /
              (1 - 2 * (ρ / R) * Real.cos (σ - t) + (ρ / R) ^ 2)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Complex.ofReal_mul]
  rw [hint] at hc
  have hpi : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Function.comp_apply, Complex.ofRealCLM_apply, hpi, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-! ### Section 3: Non-Closure of Bounded Harmonic Functions on $\mathbb{D}$ Under Multiplication -/

private lemma exists_pos_radius_harmonicOnNhd_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → F} (hf : HarmonicAt f 0) :
    ∃ r : ℝ, 0 < r ∧ HarmonicOnNhd f (closedBall 0 |r|) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) 0 hf
  refine ⟨ε / 2, half_pos hε, fun z hz ↦ hsub ?_⟩
  rw [abs_of_pos (half_pos hε)] at hz
  exact closedBall_subset_ball (half_lt_self hε) hz

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_def, mul_conj, normSq_eq_norm_sq]

/-- The pointwise product $z \mapsto z \overline{z} = \|z\|^2$ of the identity and complex
conjugation is not harmonic at $0 \in \mathbb{C}$. -/
theorem not_harmonicAt_mul_star_zero :
    ¬ HarmonicAt (fun z : ℂ ↦ z * star z) 0 := by
  intro hf
  obtain ⟨r, hr, hnhd⟩ := exists_pos_radius_harmonicOnNhd_closedBall hf
  have havg : Real.circleAverage (fun z : ℂ ↦ z * star z) 0 r = 0 := by
    simpa using hnhd.circleAverage_eq
  have hconst : EqOn (fun z : ℂ ↦ z * star z) (fun _ : ℂ ↦ ((r ^ 2 : ℝ) : ℂ)) (sphere 0 |r|) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
    dsimp only
    rw [mul_star_eq_ofReal_norm_sq, hz]
  rw [Real.circleAverage_congr_sphere hconst, Real.circleAverage_def,
    intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul] at havg
  have hr2 : r ^ 2 = 0 := ofReal_eq_zero.mp havg
  exact (pow_ne_zero 2 hr.ne') hr2

/-- The pointwise product $z \mapsto z \overline{z}$ is not harmonic on the open unit disk
$\mathbb{D} = B(0, 1)$. -/
theorem not_harmonicOnNhd_mul_star_ball_zero_one :
    ¬ HarmonicOnNhd (fun z : ℂ ↦ z * star z) (ball (0 : ℂ) 1) :=
  fun h ↦ not_harmonicAt_mul_star_zero (h 0 (mem_ball_self zero_lt_one))

/-- Both $z \mapsto z$ and $z \mapsto \overline{z}$ are complex-valued harmonic functions bounded
by $1$ on the open unit disk $\mathbb{D}$, yet their pointwise product $z \mapsto z \overline{z} =
\|z\|^2$ is neither harmonic at $0$ nor harmonic on $\mathbb{D}$. -/
theorem bounded_harmonicOnNhd_id_and_star_mul_not_harmonic :
    HarmonicOnNhd (fun z : ℂ ↦ z) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1) ∧
      HarmonicOnNhd (fun z : ℂ ↦ star z) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖star z‖ ≤ 1) ∧
      (∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ)) ∧
      ¬ HarmonicAt (fun z : ℂ ↦ z * star z) 0 ∧
      ¬ HarmonicOnNhd (fun z : ℂ ↦ z * star z) (ball (0 : ℂ) 1) := by
  refine ⟨harmonicOnNhd_id_set _, fun z hz ↦ (mem_ball_zero_iff.mp hz).le,
    harmonicOnNhd_star_set _, fun z hz ↦ by simpa using (mem_ball_zero_iff.mp hz).le,
    mul_star_eq_ofReal_norm_sq, not_harmonicAt_mul_star_zero,
    not_harmonicOnNhd_mul_star_ball_zero_one⟩

private lemma circleAverage_re_sq_zero (r : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ z.re ^ 2) 0 r = r ^ 2 / 2 := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hfun : (fun θ : ℝ ↦ (circleMap 0 r θ).re ^ 2) = fun θ : ℝ ↦ r ^ 2 * Real.cos θ ^ 2 := by
    ext θ
    simp only [circleMap, zero_add, exp_ofReal_mul_I, mul_re, ofReal_re, add_re,
      I_re, mul_zero, ofReal_im, I_im, mul_one, zero_mul, add_zero, sub_zero]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
      have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      exact (Real.hasDerivAt_sin (2 * θ) |>.comp θ hmul).div_const 4
    convert h1.add h2 using 1
    rw [Real.cos_two_mul]
    ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [Real.sin_two_mul, Real.sin_two_pi]
    ring
  rw [hsin, mul_zero, Real.sin_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- The square $z \mapsto (\mathrm{Re}\,z)^2$ of the real-part coordinate function is not harmonic
at $0 \in \mathbb{C}$. -/
theorem not_harmonicAt_re_sq_zero :
    ¬ HarmonicAt (fun z : ℂ ↦ z.re ^ 2) 0 := by
  intro hf
  obtain ⟨r, hr, hnhd⟩ := exists_pos_radius_harmonicOnNhd_closedBall hf
  have havg : Real.circleAverage (fun z : ℂ ↦ z.re ^ 2) 0 r = 0 := by
    simpa using hnhd.circleAverage_eq
  rw [circleAverage_re_sq_zero] at havg
  linarith [sq_pos_of_pos hr]

/-- The square $z \mapsto (\mathrm{Re}\,z)^2$ is not harmonic on the open unit disk
$\mathbb{D} = B(0, 1)$. -/
theorem not_harmonicOnNhd_re_sq_ball_zero_one :
    ¬ HarmonicOnNhd (fun z : ℂ ↦ z.re ^ 2) (ball (0 : ℂ) 1) :=
  fun h ↦ not_harmonicAt_re_sq_zero (h 0 (mem_ball_self zero_lt_one))

/-- The real-valued function $u = \mathrm{Re}$ is harmonic and bounded by $1$ on $\mathbb{D}$, yet
its pointwise square $z \mapsto (\mathrm{Re}\,z)^2$ is neither harmonic at $0$ nor harmonic on
$\mathbb{D}$. -/
theorem bounded_harmonicOnNhd_re_sq_not_harmonic :
    HarmonicOnNhd Complex.re (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, |z.re| ≤ 1) ∧
      ¬ HarmonicAt (fun z : ℂ ↦ z.re ^ 2) 0 ∧
      ¬ HarmonicOnNhd (fun z : ℂ ↦ z.re ^ 2) (ball (0 : ℂ) 1) := by
  refine ⟨harmonicOnNhd_re_set _, fun z hz ↦ (abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le,
    not_harmonicAt_re_sq_zero, not_harmonicOnNhd_re_sq_ball_zero_one⟩

/-! ### Section 4: Boundary Multiplication in $L^\infty(\mathbb{T})$ vs. Poisson Evaluation -/

/-- The coordinate function $\zeta \mapsto \zeta$ on the unit circle $\mathbb{T}$, viewed as an
element of $L^\infty(\mathbb{T}) = L^\infty(\mathbb{S}^1, \sigma; \mathbb{C})$. -/
def unitCircleCoordLp : Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) :=
  ContinuousMap.toLp ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) ℂ
    ⟨fun ζ : sphere (0 : ℂ) 1 ↦ (ζ : ℂ), continuous_subtype_val⟩

theorem unitCircleCoordLp_def :
    unitCircleCoordLp =
      ContinuousMap.toLp ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) ℂ
        ⟨fun ζ : sphere (0 : ℂ) 1 ↦ (ζ : ℂ), continuous_subtype_val⟩ := by
  rw [unitCircleCoordLp]

/-- The conjugate coordinate function $\zeta \mapsto \overline{\zeta}$ on the unit circle
$\mathbb{T}$, viewed as an element of $L^\infty(\mathbb{T}) =
L^\infty(\mathbb{S}^1, \sigma; \mathbb{C})$. -/
def unitCircleConjLp : Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) :=
  ContinuousMap.toLp ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) ℂ
    ⟨fun ζ : sphere (0 : ℂ) 1 ↦ star (ζ : ℂ), continuous_star.comp continuous_subtype_val⟩

theorem unitCircleConjLp_def :
    unitCircleConjLp =
      ContinuousMap.toLp ∞ (TauCeti.Probability.uniformSphereMeasure ℂ) ℂ
        ⟨fun ζ : sphere (0 : ℂ) 1 ↦ star (ζ : ℂ), continuous_star.comp continuous_subtype_val⟩ := by
  rw [unitCircleConjLp]

/-- In $L^\infty(\mathbb{T})$, the product of $\zeta \mapsto \zeta$ and $\zeta \mapsto
\overline{\zeta}$ is the multiplicative identity $1$. -/
@[simp, grind =]
theorem unitCircleCoordLp_mul_unitCircleConjLp :
    unitCircleCoordLp * unitCircleConjLp = 1 := by
  let μ := TauCeti.Probability.uniformSphereMeasure ℂ
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul unitCircleCoordLp unitCircleConjLp,
    ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℂ)
      ⟨fun ζ : sphere (0 : ℂ) 1 ↦ (ζ : ℂ), continuous_subtype_val⟩,
    ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℂ)
      ⟨fun ζ : sphere (0 : ℂ) 1 ↦ star (ζ : ℂ), continuous_star.comp continuous_subtype_val⟩,
    Lp.coeFn_one (E := ℂ) (μ := μ)] with ζ hmul hf hg hone
  rw [hmul, Pi.mul_apply, unitCircleCoordLp_def, unitCircleConjLp_def] at *
  rw [hf, hg, hone, ContinuousMap.coe_mk, ContinuousMap.coe_mk, Pi.one_apply,
    mul_star_eq_ofReal_norm_sq, mem_sphere_zero_iff_norm.mp ζ.2, one_pow, ofReal_one]

private def unitSphereExp (t : ℝ) : sphere (0 : ℂ) 1 :=
  ⟨exp ((t : ℂ) * I), mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I t)⟩

private lemma continuous_unitSphereExp : Continuous unitSphereExp :=
  Continuous.subtype_mk (by fun_prop) _

private lemma integral_uniformSphereMeasure_eq_circleAverage {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere (0 : ℂ) 1)) :
    (∫ ζ : sphere (0 : ℂ) 1, F (ζ : ℂ) ∂TauCeti.Probability.uniformSphereMeasure ℂ) =
      Real.circleAverage F 0 1 := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hmap : AddCircle.haarAddCircle.map h = TauCeti.Probability.uniformSphereMeasure ℂ :=
    TauCeti.Probability.map_homeomorphCircle'_haarAddCircle
  rw [← hmap]
  have hcont : Continuous (fun ζ : sphere (0 : ℂ) 1 ↦ F (ζ : ℂ)) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  rw [integral_map h.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hcoe : ∀ t : AddCircle (2 * Real.pi),
      (h t : ℂ) = (1 : ℝ) * (AddCircle.toCircle t : ℂ) + 0 := by
    intro t
    cases t using QuotientAddGroup.induction_on with | _ x =>
    change ((AddCircle.homeomorphCircle' (x : AddCircle (2 * Real.pi)) : Circle) : ℂ) = _
    rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.toCircle_apply_mk,
      div_self Real.two_pi_pos.ne', one_mul]
    simp
  simp_rw [hcoe]
  exact AddCircle.integral_haarAddCircle_comp_toCircle F 0 1

private lemma map_unitSphereExp_restrict_neg_pi_pi :
    (volume.restrict (Ioc (-Real.pi) Real.pi)).map unitSphereExp =
      ENNReal.ofReal (2 * Real.pi) • TauCeti.Probability.uniformSphereMeasure ℂ := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hmap : AddCircle.haarAddCircle.map h = TauCeti.Probability.uniformSphereMeasure ℂ :=
    TauCeti.Probability.map_homeomorphCircle'_haarAddCircle
  have hexp : unitSphereExp = h ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) := by
    ext t
    exact (Circle.coe_exp t).symm
  have hIoc : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    congr 1; ring
  rw [hexp, hIoc, ← Measure.map_map h.continuous.measurable AddCircle.measurable_mk',
    (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).map_eq,
    AddCircle.volume_eq_smul_haarAddCircle, Measure.map_smul (f := h), hmap]
  exact h.continuous.measurable.aemeasurable

private lemma integral_uniformSphereMeasure_eq_angular {G : sphere (0 : ℂ) 1 → ℂ}
    (hG : AEStronglyMeasurable G (TauCeti.Probability.uniformSphereMeasure ℂ)) :
    (∫ ζ : sphere (0 : ℂ) 1, G ζ ∂TauCeti.Probability.uniformSphereMeasure ℂ) =
      (1 / (2 * Real.pi)) • ∫ t in -Real.pi..Real.pi, G (unitSphereExp t) := by
  have hmap := map_unitSphereExp_restrict_neg_pi_pi
  have hG_smul : AEStronglyMeasurable G
      ((volume.restrict (Ioc (-Real.pi) Real.pi)).map unitSphereExp) := by
    rw [hmap]
    exact hG.smul_measure _
  have hint := integral_map continuous_unitSphereExp.measurable.aemeasurable hG_smul
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le] at hint
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← hint, one_div,
    inv_smul_smul₀ Real.two_pi_pos.ne']

private lemma continuousOn_poissonKernel_zero_sphere {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) 1) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  have hw : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.mp hz).ne
  simpa only [abs_one] using
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)

/-- The Poisson integral on $\mathbb{T}$ of `unitCircleCoordLp` ($\zeta \mapsto \zeta$) recovers
$z$ at every point $z \in \mathbb{D}$. -/
theorem poisson_integral_unitCircleCoordLp_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ ζ : sphere (0 : ℂ) 1,
        poissonKernel 0 z (ζ : ℂ) • unitCircleCoordLp ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ) = z := by
  have hae :
      (fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • unitCircleCoordLp ζ)
        =ᵐ[TauCeti.Probability.uniformSphereMeasure ℂ]
      fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • (ζ : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞)
      (TauCeti.Probability.uniformSphereMeasure ℂ) (𝕜 := ℂ)
      ⟨fun ζ : sphere (0 : ℂ) 1 ↦ (ζ : ℂ), continuous_subtype_val⟩] with ζ hζ
    rw [unitCircleCoordLp_def, hζ, ContinuousMap.coe_mk]
  rw [integral_congr_ae hae,
    integral_uniformSphereMeasure_eq_circleAverage (F := fun w : ℂ ↦ poissonKernel 0 z w • w)
      ((continuousOn_poissonKernel_zero_sphere hz).smul continuousOn_id)]
  exact differentiable_id.diffContOnCl.circleAverage_poissonKernel_smul hz

/-- The Poisson integral on $\mathbb{T}$ of `unitCircleConjLp` ($\zeta \mapsto \overline{\zeta}$)
recovers $\overline{z}$ at every point $z \in \mathbb{D}$. -/
theorem poisson_integral_unitCircleConjLp_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ ζ : sphere (0 : ℂ) 1,
        poissonKernel 0 z (ζ : ℂ) • unitCircleConjLp ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ) = star z := by
  have hae :
      (fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • unitCircleConjLp ζ)
        =ᵐ[TauCeti.Probability.uniformSphereMeasure ℂ]
      fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • star (ζ : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞)
      (TauCeti.Probability.uniformSphereMeasure ℂ) (𝕜 := ℂ)
      ⟨fun ζ : sphere (0 : ℂ) 1 ↦ star (ζ : ℂ), continuous_star.comp continuous_subtype_val⟩]
      with ζ hζ
    rw [unitCircleConjLp_def, hζ, ContinuousMap.coe_mk]
  have hcont : ContinuousOn (fun w : ℂ ↦ poissonKernel 0 z w • w) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact (continuousOn_poissonKernel_zero_sphere hz).smul continuousOn_id
  rw [integral_congr_ae hae,
    integral_uniformSphereMeasure_eq_circleAverage (F := fun w : ℂ ↦ poissonKernel 0 z w • star w)
      ((continuousOn_poissonKernel_zero_sphere hz).smul continuous_star.continuousOn)]
  have hcomm := conjCLE.toContinuousLinearMap.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable' hcont)
  have hfun : (conjCLE.toContinuousLinearMap ∘ fun w : ℂ ↦ poissonKernel 0 z w • w) =
      fun w : ℂ ↦ poissonKernel 0 z w • star w := by
    ext w
    simp [Function.comp_apply]
  rw [← hfun, hcomm]
  exact congrArg conjCLE (differentiable_id.diffContOnCl.circleAverage_poissonKernel_smul hz)

/-- The Poisson integral on $\mathbb{T}$ of the $L^\infty(\mathbb{T})$ product
`unitCircleCoordLp * unitCircleConjLp` is identically $1$ throughout $\mathbb{D}$. -/
theorem poisson_integral_unitCircleCoordLp_mul_unitCircleConjLp_eq_one {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ ζ : sphere (0 : ℂ) 1,
        poissonKernel 0 z (ζ : ℂ) • (unitCircleCoordLp * unitCircleConjLp) ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ) = 1 := by
  rw [unitCircleCoordLp_mul_unitCircleConjLp]
  have hae :
      (fun ζ : sphere (0 : ℂ) 1 ↦
        poissonKernel 0 z (ζ : ℂ) •
          (1 : Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ)) ζ)
        =ᵐ[TauCeti.Probability.uniformSphereMeasure ℂ]
      fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • (1 : ℂ) := by
    filter_upwards [Lp.coeFn_one (E := ℂ)
      (μ := TauCeti.Probability.uniformSphereMeasure ℂ)] with ζ hζ
    rw [hζ, Pi.one_apply]
  rw [integral_congr_ae hae,
    integral_uniformSphereMeasure_eq_circleAverage (F := fun w : ℂ ↦ poissonKernel 0 z w • (1 : ℂ))
      ((continuousOn_poissonKernel_zero_sphere hz).smul continuousOn_const)]
  exact (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul hz

/-- At every point $z \in \mathbb{D}$, the Poisson integral of the boundary product
`unitCircleCoordLp * unitCircleConjLp` in $L^\infty(\mathbb{T})$ differs from the pointwise product
$z \overline{z}$ of the Poisson integrals of `unitCircleCoordLp` and `unitCircleConjLp`. -/
theorem poisson_integral_unitCircleCoordLp_mul_ne_mul_star {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ ζ : sphere (0 : ℂ) 1,
        poissonKernel 0 z (ζ : ℂ) • (unitCircleCoordLp * unitCircleConjLp) ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ) ≠
      z * star z := by
  rw [poisson_integral_unitCircleCoordLp_mul_unitCircleConjLp_eq_one hz,
    mul_star_eq_ofReal_norm_sq]
  intro h
  have hnorm : 1 = ‖z‖ ^ 2 := by exact_mod_cast h
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- Polar-coordinate $[-\pi, \pi]$ form of the boundary-product counterexample in
$L^\infty(\mathbb{T})$: `unitCircleCoordLp` and `unitCircleConjLp` represent $z \mapsto z$ and
$z \mapsto \overline{z}$ on $\mathbb{D}$ via the $[-\pi, \pi]$ Poisson integral, their product in
$L^\infty(\mathbb{T})$ is $1$, and the $[-\pi, \pi]$ Poisson integral of their product is $1 \ne
(r e^{i\sigma}) \overline{(r e^{i\sigma})}$ for every $0 \le r < 1$ and $\sigma \in \mathbb{R}$. -/
theorem angular_poisson_integral_unitCircleCoordLp_mul_ne_mul_star {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (σ : ℝ) :
    let z : ℂ := (r : ℂ) * exp ((σ : ℂ) * I)
    let γ : ℝ → sphere (0 : ℂ) 1 := fun t ↦
      ⟨exp ((t : ℂ) * I), mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I t)⟩
    ((1 / (2 * Real.pi)) •
        ∫ t in -Real.pi..Real.pi,
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2)) •
            unitCircleCoordLp (γ t)) = z ∧
      ((1 / (2 * Real.pi)) •
        ∫ t in -Real.pi..Real.pi,
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2)) •
            unitCircleConjLp (γ t)) = star z ∧
      unitCircleCoordLp * unitCircleConjLp = 1 ∧
      ((1 / (2 * Real.pi)) •
        ∫ t in -Real.pi..Real.pi,
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2)) •
            (unitCircleCoordLp * unitCircleConjLp) (γ t)) = 1 ∧
      ((1 / (2 * Real.pi)) •
        ∫ t in -Real.pi..Real.pi,
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2)) •
            (unitCircleCoordLp * unitCircleConjLp) (γ t)) ≠ z * star z := by
  intro z γ
  have hz : z ∈ ball (0 : ℂ) 1 := by
    simpa [z] using polar_mem_ball (a := 0) hr0 hr1 σ
  have hker : ∀ t : ℝ, poissonKernel 0 z (unitSphereExp t : ℂ) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2) := by
    intro t
    have h := poissonKernel_circleMap_eq (a := 0) (R := 1) (ρ := r) zero_lt_one σ t
    simpa [z, circleMap, unitSphereExp] using h
  have hang : ∀ h : Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ),
      ((1 / (2 * Real.pi)) •
          ∫ t in -Real.pi..Real.pi,
            ((1 - r ^ 2) / (1 - 2 * r * Real.cos (σ - t) + r ^ 2)) • h (γ t)) =
        ∫ ζ : sphere (0 : ℂ) 1,
          poissonKernel 0 z (ζ : ℂ) • h ζ ∂TauCeti.Probability.uniformSphereMeasure ℂ := by
    intro h
    have hm : AEStronglyMeasurable
        (fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ) • h ζ)
        (TauCeti.Probability.uniformSphereMeasure ℂ) := by
      have hc : Continuous (fun ζ : sphere (0 : ℂ) 1 ↦ poissonKernel 0 z (ζ : ℂ)) :=
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_poissonKernel_zero_sphere hz)
      exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable h)
    rw [integral_uniformSphereMeasure_eq_angular hm]
    simp_rw [hker]
    rfl
  refine ⟨?_, ?_, unitCircleCoordLp_mul_unitCircleConjLp, ?_, ?_⟩
  · rw [hang, poisson_integral_unitCircleCoordLp_eq hz]
  · rw [hang, poisson_integral_unitCircleConjLp_eq hz]
  · rw [hang, poisson_integral_unitCircleCoordLp_mul_unitCircleConjLp_eq_one hz]
  · rw [hang]
    exact poisson_integral_unitCircleCoordLp_mul_ne_mul_star hz

/-! ### Section 5: Direct Counterexamples on `BoundedHarmonicDisk` and
`hInftyHarmonicBoundaryEquiv` -/

/-- The coordinate function $z \mapsto z$ on $\mathbb{D}$, bundled as an element of
`BoundedHarmonicDisk` ($h^\infty_{\mathbb{C}}(\mathbb{D})$). -/
def boundedHarmonicDisk_coord : BoundedHarmonicDisk :=
  hInftyToBoundedHarmonic hInftyCoord

/-- Explicit definition of `boundedHarmonicDisk_coord`. -/
theorem boundedHarmonicDisk_coord_def :
    boundedHarmonicDisk_coord = hInftyToBoundedHarmonic hInftyCoord := by
  rw [boundedHarmonicDisk_coord]

/-- Pointwise evaluation of `boundedHarmonicDisk_coord` on $\mathbb{D}$. -/
@[simp, grind =]
theorem coe_boundedHarmonicDisk_coord (z : ball (0 : ℂ) 1) :
    boundedHarmonicDisk_coord.1 z = z.1 := by
  rw [boundedHarmonicDisk_coord_def]
  exact (DFunLike.congr_fun (coe_hInftyToBoundedHarmonic hInftyCoord) z).trans
    (coe_hInftyCoord_apply z)

/-- Zero-extension of `boundedHarmonicDisk_coord` at interior points $z \in \mathbb{D}$. -/
theorem bcfZeroExtend_boundedHarmonicDisk_coord_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend boundedHarmonicDisk_coord.1 z = z := by
  rw [bcfZeroExtend_of_mem _ hz, coe_boundedHarmonicDisk_coord]

/-- The conjugate coordinate function $z \mapsto \overline{z}$ on $\mathbb{D}$, bundled as an
element of `BoundedHarmonicDisk` ($h^\infty_{\mathbb{C}}(\mathbb{D})$). -/
def boundedHarmonicDisk_conjCoord : BoundedHarmonicDisk :=
  starBoundedHarmonicDisk boundedHarmonicDisk_coord

/-- Explicit definition of `boundedHarmonicDisk_conjCoord`. -/
theorem boundedHarmonicDisk_conjCoord_def :
    boundedHarmonicDisk_conjCoord = starBoundedHarmonicDisk boundedHarmonicDisk_coord := by
  rw [boundedHarmonicDisk_conjCoord]

/-- Pointwise evaluation of `boundedHarmonicDisk_conjCoord` on $\mathbb{D}$. -/
@[simp, grind =]
theorem coe_boundedHarmonicDisk_conjCoord (z : ball (0 : ℂ) 1) :
    boundedHarmonicDisk_conjCoord.1 z = star z.1 := by
  rw [boundedHarmonicDisk_conjCoord_def, coe_starBoundedHarmonicDisk,
    coe_boundedHarmonicDisk_coord]

/-- Zero-extension of `boundedHarmonicDisk_conjCoord` at interior points $z \in \mathbb{D}$. -/
theorem bcfZeroExtend_boundedHarmonicDisk_conjCoord_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend boundedHarmonicDisk_conjCoord.1 z = star z := by
  rw [bcfZeroExtend_of_mem _ hz, coe_boundedHarmonicDisk_conjCoord]

/-- The pointwise product of `boundedHarmonicDisk_coord` and `boundedHarmonicDisk_conjCoord`
(extended by zero outside $\mathbb{D}$) is not harmonic on $\mathbb{D}$. -/
theorem not_harmonicOnNhd_boundedHarmonicDisk_coord_mul_conj :
    ¬ HarmonicOnNhd
      (fun z ↦ bcfZeroExtend boundedHarmonicDisk_coord.1 z *
        bcfZeroExtend boundedHarmonicDisk_conjCoord.1 z)
      (ball 0 1) := by
  intro hharm
  have heq : (fun z ↦ bcfZeroExtend boundedHarmonicDisk_coord.1 z *
        bcfZeroExtend boundedHarmonicDisk_conjCoord.1 z) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ z * star z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [bcfZeroExtend_boundedHarmonicDisk_coord_of_mem hz,
      bcfZeroExtend_boundedHarmonicDisk_conjCoord_of_mem hz]
  exact not_harmonicAt_mul_star_zero
    ((harmonicAt_congr_nhds heq).mp (hharm 0 (mem_ball_self zero_lt_one)))

/-- No element of `BoundedHarmonicDisk` ($h^\infty_{\mathbb{C}}(\mathbb{D})$) agrees pointwise on
$\mathbb{D}$ with the product of `boundedHarmonicDisk_coord` and
`boundedHarmonicDisk_conjCoord`. -/
theorem not_exists_boundedHarmonicDisk_eq_coord_mul_conj :
    ¬ ∃ u : BoundedHarmonicDisk,
      ∀ z : ball (0 : ℂ) 1,
        u.1 z = boundedHarmonicDisk_coord.1 z * boundedHarmonicDisk_conjCoord.1 z := by
  rintro ⟨u, hu⟩
  apply not_harmonicOnNhd_boundedHarmonicDisk_coord_mul_conj
  intro z hz
  have heq : bcfZeroExtend u.1 =ᶠ[𝓝 z]
      fun w ↦ bcfZeroExtend boundedHarmonicDisk_coord.1 w *
        bcfZeroExtend boundedHarmonicDisk_conjCoord.1 w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw]
    exact hu ⟨w, hw⟩
  exact (harmonicAt_congr_nhds heq).mp ((mem_BoundedHarmonicDisk_iff.mp u.2) z hz)

private lemma integral_diskPoissonKernelCircle_mul_eq_poissonKernel_smul (z : ball (0 : ℂ) 1)
    (g : Lp ℂ ∞ (TauCeti.Probability.uniformSphereMeasure ℂ)) :
    (∫ ζ : Circle,
        (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ) =
      ∫ ζ : sphere (0 : ℂ) 1,
        poissonKernel 0 z.1 (ζ : ℂ) • g ζ
          ∂TauCeti.Probability.uniformSphereMeasure ℂ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ : sphere (0 : ℂ) 1 ↦ ?_)
  let η : Circle := ζ
  change (diskPoissonKernelCircle z.1 η : ℂ) * g ζ = poissonKernel 0 z.1 (ζ : ℂ) • g ζ
  rw [diskPoissonKernelCircle_eq_poissonKernel, Complex.real_smul]

/-- Under the inverse of `hInftyHarmonicBoundaryEquiv`, the unit-circle coordinate function
`unitCircleCoordLp` pulls back to `boundedHarmonicDisk_coord` ($z \mapsto z$). -/
theorem hInftyHarmonicBoundaryEquiv_unitCircleCoordLp_symm :
    hInftyHarmonicBoundaryEquiv.symm unitCircleCoordLp = boundedHarmonicDisk_coord := by
  apply Subtype.ext
  ext z
  rw [hInftyHarmonicBoundaryEquiv_symm_apply, coe_poissonIntegralBoundedHarmonic,
    coe_boundedHarmonicDisk_coord, integral_diskPoissonKernelCircle_mul_eq_poissonKernel_smul]
  exact poisson_integral_unitCircleCoordLp_eq z.2

/-- Forward image of `boundedHarmonicDisk_coord`: `hInftyHarmonicBoundaryEquiv` sends
$z \mapsto z$ to `unitCircleCoordLp`. -/
theorem hInftyHarmonicBoundaryEquiv_boundedHarmonicDisk_coord :
    hInftyHarmonicBoundaryEquiv boundedHarmonicDisk_coord = unitCircleCoordLp := by
  rw [← hInftyHarmonicBoundaryEquiv_unitCircleCoordLp_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- Under the inverse of `hInftyHarmonicBoundaryEquiv`, the conjugate unit-circle coordinate
function `unitCircleConjLp` pulls back to `boundedHarmonicDisk_conjCoord`
($z \mapsto \overline{z}$). -/
theorem hInftyHarmonicBoundaryEquiv_unitCircleConjLp_symm :
    hInftyHarmonicBoundaryEquiv.symm unitCircleConjLp = boundedHarmonicDisk_conjCoord := by
  apply Subtype.ext
  ext z
  rw [hInftyHarmonicBoundaryEquiv_symm_apply, coe_poissonIntegralBoundedHarmonic,
    coe_boundedHarmonicDisk_conjCoord, integral_diskPoissonKernelCircle_mul_eq_poissonKernel_smul]
  exact poisson_integral_unitCircleConjLp_eq z.2

/-- Forward image of `boundedHarmonicDisk_conjCoord`: `hInftyHarmonicBoundaryEquiv` sends
$z \mapsto \overline{z}$ to `unitCircleConjLp`. -/
theorem hInftyHarmonicBoundaryEquiv_boundedHarmonicDisk_conjCoord :
    hInftyHarmonicBoundaryEquiv boundedHarmonicDisk_conjCoord = unitCircleConjLp := by
  rw [← hInftyHarmonicBoundaryEquiv_unitCircleConjLp_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- For every $z \in \mathbb{D}$, the $L^\infty(\mathbb{T})$ product
`unitCircleCoordLp * unitCircleConjLp` pulls back under `hInftyHarmonicBoundaryEquiv.symm` to the
constant function $1$, which differs at $z$ from the pointwise product of the pullbacks of
`unitCircleCoordLp` and `unitCircleConjLp`. -/
theorem hInftyHarmonicBoundaryEquiv_symm_mul_ne_mul (z : ball (0 : ℂ) 1) :
    (hInftyHarmonicBoundaryEquiv.symm (unitCircleCoordLp * unitCircleConjLp)).1 z = 1 ∧
      (hInftyHarmonicBoundaryEquiv.symm (unitCircleCoordLp * unitCircleConjLp)).1 z ≠
        (hInftyHarmonicBoundaryEquiv.symm unitCircleCoordLp).1 z *
          (hInftyHarmonicBoundaryEquiv.symm unitCircleConjLp).1 z := by
  have hone :
      (hInftyHarmonicBoundaryEquiv.symm (unitCircleCoordLp * unitCircleConjLp)).1 z = 1 := by
    rw [hInftyHarmonicBoundaryEquiv_symm_apply, coe_poissonIntegralBoundedHarmonic,
      integral_diskPoissonKernelCircle_mul_eq_poissonKernel_smul]
    exact poisson_integral_unitCircleCoordLp_mul_unitCircleConjLp_eq_one z.2
  refine ⟨hone, ?_⟩
  rw [hone, hInftyHarmonicBoundaryEquiv_unitCircleCoordLp_symm,
    hInftyHarmonicBoundaryEquiv_unitCircleConjLp_symm, coe_boundedHarmonicDisk_coord,
    coe_boundedHarmonicDisk_conjCoord, mul_star_eq_ofReal_norm_sq]
  intro h
  have hnorm : 1 = ‖z.1‖ ^ 2 := by exact_mod_cast h
  have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  nlinarith [norm_nonneg z.1]

end Papers.arxiv_2511_16489
