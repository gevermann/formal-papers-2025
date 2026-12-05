module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayantu Guteta Fite, Hunduma Legesse Geleta,
   "Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a
   simply connected bounded Domain", arXiv:2503.08105, https://arxiv.org/abs/2503.08105.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Papers.arxiv_2503_08105.HarmonicProducts
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Herglotz–Poisson Integrals, Dirichlet Extension, and Boundary Values for `arXiv:2503.08105`

This module formalizes the Poisson–Herglotz integral representations, the complex-valued Dirichlet
problem on the unit disk, counterexamples to the unadjusted boundary-value claims for harmonic
products, and their sharp Herglotz–Poisson harmonic-conjugate repairs under standard Lean axioms,
corresponding to the boundary-value results of Ayantu Guteta Fite and Hunduma Legesse Geleta,
*Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply
connected bounded Domain* (`arXiv:2503.08105`).

## Main declarations

* `Papers.«arxiv-2503.08105».unitDiskHerglotzIntegral`,
  `Papers.«arxiv-2503.08105».unitDiskHerglotzIntegral_def`,
  `Papers.«arxiv-2503.08105».unitDiskHerglotzIntegral_apply`,
  `Papers.«arxiv-2503.08105».intervalIntegrable_herglotz_integrand_neg_pi_pi`,
  `Papers.«arxiv-2503.08105».unitDiskHerglotzIntegral_eq_intervalIntegral_neg_pi_pi`: the
  Herglotz–Riesz integral on the unit circle, integrability of its Rudin kernel integrand on
  $[-\pi, \pi]$, and equivalence with the classical angular integral over $[-\pi, \pi]$.
* `Papers.«arxiv-2503.08105».analyticOnNhd_unitDiskHerglotzIntegral`,
  `Papers.«arxiv-2503.08105».re_unitDiskHerglotzIntegral`,
  `Papers.«arxiv-2503.08105».unitDiskHerglotzIntegral_zero`,
  `Papers.«arxiv-2503.08105».im_unitDiskHerglotzIntegral_zero`,
  `Papers.«arxiv-2503.08105».rudin_poisson_and_herglotz_unitDisk`,
  `Papers.«arxiv-2503.08105».rudin_herglotz_re_intervalIntegral_neg_pi_pi`,
  `Papers.«arxiv-2503.08105».eq_unitDiskHerglotzIntegral_add_im_zero`: Rudin's Poisson and
  Herglotz–Riesz representation on the open unit disk together with uniqueness of holomorphic
  completions up to a purely imaginary constant $i\,\mathrm{Im}\,G(0)$.
* `Papers.«arxiv-2503.08105».unitDiskDirichletExtension`,
  `Papers.«arxiv-2503.08105».unitDiskDirichletExtension_def`,
  `Papers.«arxiv-2503.08105».unitDiskDirichletExtension_of_mem_ball`,
  `Papers.«arxiv-2503.08105».unitDiskDirichletExtension_of_not_mem_ball`,
  `Papers.«arxiv-2503.08105».unitDiskDirichletExtension_of_mem_sphere`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_unitDiskDirichletExtension`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_unitDiskDirichletExtension_of_re_im`,
  `Papers.«arxiv-2503.08105».harmonicContOnCl_unitDiskDirichletExtension`,
  `Papers.«arxiv-2503.08105».eq_unitDiskDirichletExtension_on_closedBall`: existence and uniqueness
  of the continuous harmonic solution to the complex-valued Dirichlet problem on the unit disk.
* `Papers.«arxiv-2503.08105».counterexample_thm33_cor32_remark`,
  `Papers.«arxiv-2503.08105».counterexample_thm33_real_scalar`,
  `Papers.«arxiv-2503.08105».counterexample_cor32_real_scalar`: genuine non-constant counterexample
  $f_0(z) = z + \bar z$, $F_0(z) = z - \bar z$ on the unit disk refuting the unadjusted boundary
  formulas for the harmonic partner, the harmonic product, and the constant-boundary remark.
* `Papers.«arxiv-2503.08105».herglotz_decomp_eq_re_add_im`,
  `Papers.«arxiv-2503.08105».repaired_thm33_boundary_partner`,
  `Papers.«arxiv-2503.08105».repaired_thm33_boundary_partner_sphere`,
  `Papers.«arxiv-2503.08105».repaired_thm33_boundary_partner_real`,
  `Papers.«arxiv-2503.08105».repaired_partner_eq_normalizedHarmonicConjugateDecomp`,
  `Papers.«arxiv-2503.08105».repaired_cor32_boundary_product`,
  `Papers.«arxiv-2503.08105».repaired_cor32_boundary_product_zero`,
  `Papers.«arxiv-2503.08105».repaired_thm33_benchmark_z_add_conj_z`,
  `Papers.«arxiv-2503.08105».harmonicContOnCl_mul_exists_herglotz_boundary`,
  `Papers.«arxiv-2503.08105».harmonicContOnCl_mul_boundary_of_diffContOnCl`,
  `Papers.«arxiv-2503.08105».harmonicContOnCl_mul_boundary_benchmark_z_add_conj_z`: sharp repaired
  constructive and intrinsic forward boundary identities in terms of the boundary harmonic
  conjugates $\tilde\phi_1 = \mathrm{Im}\,G_1$ and $\tilde\phi_2 = \mathrm{Im}\,G_2$ of Herglotz
  completions $G_1, G_2 \in A(\mathbb{D})$ deduced directly from harmonicity of $f, F, fF$, together
  with non-vacuity verification on $f_0(z) = z + \bar z$, $F_0(z) = z - \bar z$.

## Source correspondence

* Section 2, Preliminaries (`First_article_tex-Ayantu.tex`, lines 178–188): Rudin's Poisson and
  Herglotz representation theorem (Theorem 2.3 / Rudin Theorem 11.9) and the planar complex
  Dirichlet problem on the unit disk.
* Section 3.2 (`First_article_tex-Ayantu.tex`, lines 247–306): boundary values of harmonic product
  factors and products on the unit disk (Theorem 3.3, Corollary 3.2, and the concluding Remark).
-/

@[expose] public section

namespace Papers.arxiv_2503_08105

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Herglotz–Riesz integral on the unit disk and Rudin's representation -/

/-- The Herglotz–Riesz integral of real-valued boundary data `φ : ℂ → ℝ` on the unit circle,
defined at `z : ℂ` as the circle average of `ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)`. -/
noncomputable def unitDiskHerglotzIntegral (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1

/-- Function-level unfolding of `unitDiskHerglotzIntegral`. -/
lemma unitDiskHerglotzIntegral_def (φ : ℂ → ℝ) :
    unitDiskHerglotzIntegral φ =
      fun z ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1 :=
  rfl

/-- Pointwise evaluation of `unitDiskHerglotzIntegral`. -/
@[simp, grind =]
lemma unitDiskHerglotzIntegral_apply (φ : ℂ → ℝ) (z : ℂ) :
    unitDiskHerglotzIntegral φ z =
      Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1 :=
  rfl

private lemma not_mem_sphere_abs_one_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
  intro hsp
  rw [abs_one, mem_sphere_zero_iff_norm] at hsp
  rw [mem_ball_zero_iff, hsp] at hz
  exact lt_irrefl (1 : ℝ) hz

private lemma circleIntegrable_ofReal {φ : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hφ : CircleIntegrable φ c R) :
    CircleIntegrable (fun ζ ↦ (φ ζ : ℂ)) c R := by
  simp only [CircleIntegrable, intervalIntegrable_iff] at hφ ⊢
  exact Complex.ofRealCLM.integrable_comp hφ

private lemma circleIntegrable_re_of_complex {fStar : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable fStar c R) :
    CircleIntegrable (fun ζ ↦ (fStar ζ).re) c R := by
  simp only [CircleIntegrable, intervalIntegrable_iff] at hf ⊢
  exact Complex.reCLM.integrable_comp hf

private lemma circleIntegrable_im_of_complex {fStar : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable fStar c R) :
    CircleIntegrable (fun ζ ↦ (fStar ζ).im) c R := by
  simp only [CircleIntegrable, intervalIntegrable_iff] at hf ⊢
  exact Complex.imCLM.integrable_comp hf

private lemma circleMap_zero_one_eq_exp_I_mul (t : ℝ) :
    circleMap (0 : ℂ) 1 t = Complex.exp (Complex.I * (t : ℂ)) := by
  simp only [circleMap, zero_add, ofReal_one, one_mul]
  rw [mul_comm]

private lemma herglotz_integrand_eq_circleMap (φ : ℂ → ℝ) (z : ℂ) (t : ℝ) :
    ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
        (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ) =
      herglotzRieszKernel 0 z (circleMap 0 1 t) • (φ (circleMap 0 1 t) : ℂ) := by
  rw [circleMap_zero_one_eq_exp_I_mul, herglotzRieszKernel_def, sub_zero, sub_zero, smul_eq_mul]

private lemma periodic_herglotz_integrand (φ : ℂ → ℝ) (z : ℂ) :
    Function.Periodic
      (fun t : ℝ ↦
        ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
          (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ))
      (2 * Real.pi) := by
  intro t
  simp only [herglotz_integrand_eq_circleMap, periodic_circleMap 0 1 t]

/-- For circle-integrable real data `φ` on the unit circle and any interior point `z` of the unit
disk, the angular Herglotz–Riesz integrand is interval-integrable on `[-π, π]` and has nonvanishing
denominator `exp (I * t) - z` for all `t : ℝ`. -/
theorem intervalIntegrable_herglotz_integrand_neg_pi_pi {φ : ℂ → ℝ} {z : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) - z ≠ 0) ∧
      IntervalIntegrable
        (fun t : ℝ ↦
          ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
            (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ))
        MeasureTheory.volume (-Real.pi) Real.pi := by
  refine ⟨fun t hsub ↦ ?_, ?_⟩
  · have hnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm, norm_exp_ofReal_mul_I]
    have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [sub_eq_zero] at hsub
    rw [← hsub, hnorm] at hznorm
    exact lt_irrefl (1 : ℝ) hznorm
  · have hci : CircleIntegrable (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1 :=
      (circleIntegrable_ofReal hφ).continuousOn_smul
        (continuousOn_herglotzRieszKernel_sphere (not_mem_sphere_abs_one_of_mem_ball hz))
    have hint_0_2pi : IntervalIntegrable
        (fun t : ℝ ↦
          ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
            (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      simpa only [CircleIntegrable, herglotz_integrand_eq_circleMap] using hci
    exact (periodic_herglotz_integrand φ z).intervalIntegrable₀ Real.two_pi_pos.ne'
      hint_0_2pi (-Real.pi) Real.pi

/-- Explicit angular interval-integral representation of `unitDiskHerglotzIntegral` on `[-π, π]`
for circle-integrable boundary data `φ` and `z` in the open unit disk. -/
theorem unitDiskHerglotzIntegral_eq_intervalIntegral_neg_pi_pi {φ : ℂ → ℝ} {z : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    unitDiskHerglotzIntegral φ z =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
            (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
      (φ (Complex.exp (Complex.I * (t : ℂ))) : ℂ)
  have hper : Function.Periodic g (2 * Real.pi) := periodic_herglotz_integrand φ z
  have hci : CircleIntegrable (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1 :=
    (circleIntegrable_ofReal hφ).continuousOn_smul
      (continuousOn_herglotzRieszKernel_sphere (not_mem_sphere_abs_one_of_mem_ball hz))
  have hint_0_2pi : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa only [g, CircleIntegrable, herglotz_integrand_eq_circleMap] using hci
  have hint_all : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    hper.intervalIntegrable₀ Real.two_pi_pos.ne' hint_0_2pi
  have hsplit₁ : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      (∫ t in (0 : ℝ)..Real.pi, g t) + ∫ t in Real.pi..(2 * Real.pi), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 Real.pi) (hint_all Real.pi (2 * Real.pi))).symm
  have hshift : (∫ t in Real.pi..(2 * Real.pi), g t) = ∫ t in (-Real.pi)..(0 : ℝ), g t := by
    have hcomp := intervalIntegral.integral_comp_add_right g (2 * Real.pi) (a := -Real.pi) (b := 0)
    have hbounds : (-Real.pi + 2 * Real.pi : ℝ) = Real.pi ∧ (0 + 2 * Real.pi : ℝ) = 2 * Real.pi :=
      ⟨by ring, by ring⟩
    rw [hbounds.1, hbounds.2] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ hper t
  have hsplit₂ : (∫ t in (-Real.pi)..(0 : ℝ), g t) + (∫ t in (0 : ℝ)..Real.pi, g t) =
      ∫ t in (-Real.pi)..Real.pi, g t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Real.pi) 0) (hint_all 0 Real.pi)
  have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = ∫ t in (-Real.pi)..Real.pi, g t := by
    rw [hsplit₁, hshift, add_comm, hsplit₂]
  rw [unitDiskHerglotzIntegral_apply, Real.circleAverage_def]
  have hfun : (fun θ : ℝ ↦
      herglotzRieszKernel 0 z (circleMap 0 1 θ) • (φ (circleMap 0 1 θ) : ℂ)) = g := by
    ext θ
    exact (herglotz_integrand_eq_circleMap φ z θ).symm
  rw [hfun, hint_eq, Complex.real_smul, Complex.ofReal_inv]

/-- For circle-integrable real data `φ` on the unit circle, `unitDiskHerglotzIntegral φ` is
complex-analytic on neighborhoods of the open unit disk. -/
theorem analyticOnNhd_unitDiskHerglotzIntegral {φ : ℂ → ℝ} (hφ : CircleIntegrable φ 0 1) :
    AnalyticOnNhd ℂ (unitDiskHerglotzIntegral φ) (Metric.ball (0 : ℂ) 1) := by
  rw [unitDiskHerglotzIntegral_def]
  exact (analyticOnNhd_circleAverage_herglotzRieszKernel_smul (circleIntegrable_ofReal hφ)).mono
    fun z hz ↦ not_mem_sphere_abs_one_of_mem_ball hz

/-- On the open unit disk, the real part of `unitDiskHerglotzIntegral φ z` equals the planar
Poisson integral `TauCeti.planarPoissonIntegral φ 0 1 z` for circle-integrable `φ`. -/
theorem re_unitDiskHerglotzIntegral {φ : ℂ → ℝ} {z : ℂ}
    (hφ : CircleIntegrable φ 0 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (unitDiskHerglotzIntegral φ z).re = TauCeti.planarPoissonIntegral φ 0 1 z := by
  rw [unitDiskHerglotzIntegral_apply,
    re_circleAverage_herglotzRieszKernel_smul hφ (not_mem_sphere_abs_one_of_mem_ball hz),
    ← poissonKernel_eq_re_herglotzRieszKernel, ← TauCeti.planarPoissonIntegral_def]

/-- At the center `0` of the unit disk, `unitDiskHerglotzIntegral φ 0` equals the real circle
average of `φ` coerced to `ℂ` whenever `φ` is circle-integrable. -/
theorem unitDiskHerglotzIntegral_zero {φ : ℂ → ℝ} (hφ : CircleIntegrable φ 0 1) :
    unitDiskHerglotzIntegral φ 0 = ((Real.circleAverage φ 0 1 : ℝ) : ℂ) := by
  rw [unitDiskHerglotzIntegral_apply]
  have hcongr : Set.EqOn
      (fun ζ : ℂ ↦ herglotzRieszKernel 0 0 ζ • (φ ζ : ℂ))
      (Complex.ofRealCLM ∘ φ)
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro ζ hζ
    have hζ_ne : ζ ≠ 0 := by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      intro h0
      rw [h0, norm_zero] at hζ
      exact zero_ne_one hζ
    simp [herglotzRieszKernel_def, div_self hζ_ne]
  rw [Real.circleAverage_congr_sphere hcongr, Complex.ofRealCLM.circleAverage_comp_comm hφ]
  rfl

/-- At `0`, the imaginary part of `unitDiskHerglotzIntegral φ 0` vanishes for circle-integrable
real boundary data `φ`. -/
theorem im_unitDiskHerglotzIntegral_zero {φ : ℂ → ℝ} (hφ : CircleIntegrable φ 0 1) :
    (unitDiskHerglotzIntegral φ 0).im = 0 := by
  rw [unitDiskHerglotzIntegral_zero hφ, Complex.ofReal_im]

private lemma circleIntegrable_of_harmonicContOnCl_unitDisk {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (Metric.ball (0 : ℂ) 1)) :
    CircleIntegrable u 0 1 := by
  refine (hu.continuousOn_ball.mono ?_).circleIntegrable'
  rw [abs_one]
  exact sphere_subset_closedBall

/-- Poisson and Herglotz–Riesz representation on the unit disk (Walter Rudin): if `u : ℂ → ℝ` is
continuous on the closed unit disk and harmonic on the open unit disk, then inside the open unit
disk `u` equals its planar Poisson integral, `unitDiskHerglotzIntegral u` is complex-analytic on
the open unit disk with real part equal to `u`, and `(unitDiskHerglotzIntegral u 0).im = 0`. -/
theorem rudin_poisson_and_herglotz_unitDisk {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (Metric.ball (0 : ℂ) 1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, u z = TauCeti.planarPoissonIntegral u 0 1 z) ∧
      AnalyticOnNhd ℂ (unitDiskHerglotzIntegral u) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (unitDiskHerglotzIntegral u z).re = u z) ∧
      (unitDiskHerglotzIntegral u 0).im = 0 := by
  have hci : CircleIntegrable u 0 1 := circleIntegrable_of_harmonicContOnCl_unitDisk hu
  have hpoisson : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = TauCeti.planarPoissonIntegral u 0 1 z := by
    intro z hz
    rw [TauCeti.planarPoissonIntegral_def]
    exact (hu.circleAverage_poissonKernel_smul hz).symm
  refine ⟨hpoisson, analyticOnNhd_unitDiskHerglotzIntegral hci, fun z hz ↦ ?_,
    im_unitDiskHerglotzIntegral_zero hci⟩
  rw [re_unitDiskHerglotzIntegral hci hz, ← hpoisson z hz]

/-- Explicit angular integral corollary of Rudin's representation: if `u : ℂ → ℝ` is harmonic on
the open unit disk and continuous on its closure, then for every `z` in the open unit disk `u z`
equals the real part of the Herglotz integral over `[-π, π]`. -/
theorem rudin_herglotz_re_intervalIntegral_neg_pi_pi {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    u z =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          ((Complex.exp (Complex.I * (t : ℂ)) + z) / (Complex.exp (Complex.I * (t : ℂ)) - z)) *
            (u (Complex.exp (Complex.I * (t : ℂ))) : ℂ)).re := by
  have hci : CircleIntegrable u 0 1 := circleIntegrable_of_harmonicContOnCl_unitDisk hu
  obtain ⟨_, _, hre, _⟩ := rudin_poisson_and_herglotz_unitDisk hu
  rw [← hre z hz, unitDiskHerglotzIntegral_eq_intervalIntegral_neg_pi_pi hci hz]

private lemma harmonicContOnCl_re_of_diffContOnCl_ball {G : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hG : DiffContOnCl ℂ G (Metric.ball c R)) :
    InnerProductSpace.HarmonicContOnCl (fun z ↦ (G z).re) (Metric.ball c R) :=
  ⟨fun z hz ↦ ((hG.differentiableOn.analyticOnNhd isOpen_ball) z hz).harmonicAt_re,
    Complex.continuous_re.comp_continuousOn hG.continuousOn⟩

/-- Uniqueness of the Herglotz–Riesz holomorphic completion up to a purely imaginary constant: if
`G` is complex-differentiable on the open unit disk and continuous on its closure, and `(G z).re`
agrees with `φ z` on the unit circle, then on the open unit disk
`G z = unitDiskHerglotzIntegral φ z + I * (G 0).im`. -/
theorem eq_unitDiskHerglotzIntegral_add_im_zero {G : ℂ → ℂ} {φ : ℂ → ℝ}
    (hG : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) 1))
    (hφ_bdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (G z).re = φ z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      G z = unitDiskHerglotzIntegral φ z + Complex.I * ((G 0).im : ℂ) := by
  have hGre : InnerProductSpace.HarmonicContOnCl (fun z ↦ (G z).re) (Metric.ball (0 : ℂ) 1) :=
    harmonicContOnCl_re_of_diffContOnCl_ball hG
  have heq_sp : Set.EqOn φ (fun z ↦ (G z).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact fun z hz ↦ (hφ_bdry z hz).symm
  have hφ_cont : ContinuousOn φ (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
    (hGre.continuousOn_ball.mono (by rw [abs_one]; exact sphere_subset_closedBall)).congr heq_sp
  have hφ_ci : CircleIntegrable φ 0 1 := hφ_cont.circleIntegrable'
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1) :=
    hG.differentiableOn.analyticOnNhd isOpen_ball
  have hH_an : AnalyticOnNhd ℂ (unitDiskHerglotzIntegral φ) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_unitDiskHerglotzIntegral hφ_ci
  have hre_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((fun w ↦ G w - unitDiskHerglotzIntegral φ w) z).re = 0 := by
    intro z hz
    simp only [sub_re]
    rw [re_unitDiskHerglotzIntegral hφ_ci hz, TauCeti.planarPoissonIntegral_congr_sphere heq_sp,
      TauCeti.planarPoissonIntegral_def, hGre.circleAverage_poissonKernel_smul hz, sub_self]
  have hball_conn : IsConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  obtain ⟨c, hc⟩ := (hG_an.sub hH_an).eq_const_of_re_eq_const hre_diff isOpen_ball hball_conn
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc_val : c = Complex.I * ((G 0).im : ℂ) := by
    have h0_eq : G 0 - unitDiskHerglotzIntegral φ 0 = c := hc 0 h0_mem
    have h0_re : (G 0 - unitDiskHerglotzIntegral φ 0).re = 0 := hre_diff 0 h0_mem
    have h0_im : (G 0 - unitDiskHerglotzIntegral φ 0).im = (G 0).im := by
      rw [sub_im, im_unitDiskHerglotzIntegral_zero hφ_ci, sub_zero]
    rw [← h0_eq]
    apply Complex.ext
    · rw [h0_re]
      simp
    · rw [h0_im]
      simp
  intro z hz
  have hz_eq : G z - unitDiskHerglotzIntegral φ z = Complex.I * ((G 0).im : ℂ) :=
    (hc z hz).trans hc_val
  linear_combination hz_eq

/-! ### Section 2: Planar complex Dirichlet problem on the unit disk -/

/-- The planar Dirichlet extension of complex-valued boundary data `fStar : ℂ → ℂ` on the unit disk:
inside `Metric.ball (0 : ℂ) 1` it evaluates the planar Poisson integrals of the real and imaginary
parts of `fStar`, and outside `Metric.ball (0 : ℂ) 1` (in particular on `Metric.sphere (0 : ℂ) 1`)
it coincides with `fStar`. -/
noncomputable def unitDiskDirichletExtension (fStar : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then
    (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1 z : ℂ) +
      Complex.I * (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1 z : ℂ)
  else
    fStar z

/-- Function-level unfolding of `unitDiskDirichletExtension`. -/
lemma unitDiskDirichletExtension_def (fStar : ℂ → ℂ) :
    unitDiskDirichletExtension fStar =
      fun z ↦ by
        classical
        exact if z ∈ Metric.ball (0 : ℂ) 1 then
          (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1 z : ℂ) +
            Complex.I * (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1 z : ℂ)
        else
          fStar z :=
  rfl

/-- Evaluation of `unitDiskDirichletExtension` at interior points `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma unitDiskDirichletExtension_of_mem_ball {fStar : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    unitDiskDirichletExtension fStar z =
      (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1 z : ℂ) +
        Complex.I * (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1 z : ℂ) := by
  classical
  rw [unitDiskDirichletExtension_def]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `unitDiskDirichletExtension` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma unitDiskDirichletExtension_of_not_mem_ball {fStar : ℂ → ℂ} {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    unitDiskDirichletExtension fStar z = fStar z := by
  classical
  rw [unitDiskDirichletExtension_def]
  dsimp only
  split_ifs
  rfl

/-- On the unit circle `Metric.sphere (0 : ℂ) 1`, `unitDiskDirichletExtension fStar` agrees with the
prescribed boundary function `fStar`. -/
lemma unitDiskDirichletExtension_of_mem_sphere {fStar : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    unitDiskDirichletExtension fStar z = fStar z := by
  apply unitDiskDirichletExtension_of_not_mem_ball
  rw [← abs_one] at hz
  exact fun hb ↦ not_mem_sphere_abs_one_of_mem_ball hb hz

private lemma harmonicOnNhd_ofReal_add_I_mul {u v : ℂ → ℝ} {Ω : Set ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hv : InnerProductSpace.HarmonicOnNhd v Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)) Ω := by
  let L₁ : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let L₂ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hu_c : InnerProductSpace.HarmonicOnNhd (L₁ ∘ u) Ω := hu.comp_CLM L₁
  have hv_c : InnerProductSpace.HarmonicOnNhd (L₂ ∘ v) Ω := hv.comp_CLM L₂
  have hsum : (fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)) = (L₁ ∘ u) + (L₂ ∘ v) := by
    ext z
    simp [L₁, L₂]
  rw [hsum]
  exact hu_c.add hv_c

/-- If the real and imaginary parts of `fStar : ℂ → ℂ` are circle-integrable on the unit circle,
then `unitDiskDirichletExtension fStar` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_unitDiskDirichletExtension_of_re_im {fStar : ℂ → ℂ}
    (hre : CircleIntegrable (fun ζ ↦ (fStar ζ).re) 0 1)
    (him : CircleIntegrable (fun ζ ↦ (fStar ζ).im) 0 1) :
    InnerProductSpace.HarmonicOnNhd (unitDiskDirichletExtension fStar) (Metric.ball (0 : ℂ) 1) := by
  have hu : InnerProductSpace.HarmonicOnNhd
      (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1) (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hre).mono
      fun z hz ↦ not_mem_sphere_abs_one_of_mem_ball hz
  have hv : InnerProductSpace.HarmonicOnNhd
      (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1) (Metric.ball (0 : ℂ) 1) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral him).mono
      fun z hz ↦ not_mem_sphere_abs_one_of_mem_ball hz
  have hcomb := harmonicOnNhd_ofReal_add_I_mul hu hv
  intro x hx
  have hev : unitDiskDirichletExtension fStar =ᶠ[𝓝 x]
      fun z ↦ (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1 z : ℂ) +
        Complex.I * (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1 z : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact unitDiskDirichletExtension_of_mem_ball hz
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hcomb x hx)

/-- For circle-integrable complex boundary data `fStar : ℂ → ℂ` on the unit circle,
`unitDiskDirichletExtension fStar` is harmonic on neighborhoods of the open unit disk. -/
theorem harmonicOnNhd_unitDiskDirichletExtension {fStar : ℂ → ℂ}
    (hf : CircleIntegrable fStar 0 1) :
    InnerProductSpace.HarmonicOnNhd (unitDiskDirichletExtension fStar) (Metric.ball (0 : ℂ) 1) :=
  harmonicOnNhd_unitDiskDirichletExtension_of_re_im
    (circleIntegrable_re_of_complex hf) (circleIntegrable_im_of_complex hf)

private lemma closedBall_zero_one_eq_ball_union_sphere :
    Metric.closedBall (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_closedBall, mem_union, mem_ball, mem_sphere]
  exact le_iff_lt_or_eq

/-- Solution of the complex-valued Dirichlet problem on the unit disk: for any continuous boundary
function `fStar : ℂ → ℂ` on `Metric.sphere (0 : ℂ) 1`, `unitDiskDirichletExtension fStar` is
harmonic on `Metric.ball (0 : ℂ) 1`, continuous on `closure (Metric.ball (0 : ℂ) 1)`, and agrees
with `fStar` everywhere on `Metric.sphere (0 : ℂ) 1`. -/
theorem harmonicContOnCl_unitDiskDirichletExtension {fStar : ℂ → ℂ}
    (hf : ContinuousOn fStar (Metric.sphere (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicContOnCl (unitDiskDirichletExtension fStar) (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, unitDiskDirichletExtension fStar z = fStar z := by
  have hf_abs : ContinuousOn fStar (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    rwa [abs_one]
  have hd : InnerProductSpace.HarmonicOnNhd
      (unitDiskDirichletExtension fStar) (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_unitDiskDirichletExtension hf_abs.circleIntegrable'
  refine ⟨InnerProductSpace.HarmonicContOnCl.mk_ball hd ?_,
    fun z hz ↦ unitDiskDirichletExtension_of_mem_sphere hz⟩
  intro z hz
  rcases (closedBall_zero_one_eq_ball_union_sphere ▸ hz :
      z ∈ Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1) with hz_ball | hz_sp
  · exact (hd z hz_ball).1.continuousAt.continuousWithinAt
  · rw [ContinuousWithinAt, closedBall_zero_one_eq_ball_union_sphere, nhdsWithin_union,
      tendsto_sup, unitDiskDirichletExtension_of_mem_sphere hz_sp]
    have hz_sp_abs : z ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
    have hre_cont : ContinuousOn (fun ζ ↦ (fStar ζ).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
      Complex.continuous_re.comp_continuousOn hf_abs
    have him_cont : ContinuousOn (fun ζ ↦ (fStar ζ).im) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
      Complex.continuous_im.comp_continuousOn hf_abs
    constructor
    · have hlim_re := TauCeti.tendsto_planarPoissonIntegral hre_cont hz_sp_abs
      have hlim_im := TauCeti.tendsto_planarPoissonIntegral him_cont hz_sp_abs
      rw [abs_one] at hlim_re hlim_im
      have hlim_comb : Tendsto
          (fun w ↦ (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).re) 0 1 w : ℂ) +
            Complex.I * (TauCeti.planarPoissonIntegral (fun ζ ↦ (fStar ζ).im) 0 1 w : ℂ))
          (𝓝[Metric.ball (0 : ℂ) 1] z)
          (𝓝 (((fStar z).re : ℂ) + Complex.I * ((fStar z).im : ℂ))) :=
        (Complex.continuous_ofReal.tendsto _ |>.comp hlim_re).add
          (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hlim_im))
      rw [mul_comm Complex.I, Complex.re_add_im] at hlim_comb
      refine hlim_comb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (unitDiskDirichletExtension_of_mem_ball hw).symm
    · refine (hf z hz_sp).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (unitDiskDirichletExtension_of_mem_sphere hw).symm

/-- Uniqueness of the complex-valued Dirichlet solution on the closed unit disk: any function `f`
that is harmonic on `Metric.ball (0 : ℂ) 1`, continuous on its closure, and equal to `fStar` on
`Metric.sphere (0 : ℂ) 1` coincides everywhere on `Metric.closedBall (0 : ℂ) 1` with
`unitDiskDirichletExtension fStar`. -/
theorem eq_unitDiskDirichletExtension_on_closedBall {f fStar : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicContOnCl f (Metric.ball (0 : ℂ) 1))
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z = fStar z) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z = unitDiskDirichletExtension fStar z := by
  have hfre : InnerProductSpace.HarmonicContOnCl (fun z ↦ (f z).re) (Metric.ball (0 : ℂ) 1) :=
    ⟨hf.1.comp_CLM Complex.reCLM, Complex.continuous_re.comp_continuousOn hf.2⟩
  have hfim : InnerProductSpace.HarmonicContOnCl (fun z ↦ (f z).im) (Metric.ball (0 : ℂ) 1) :=
    ⟨hf.1.comp_CLM Complex.imCLM, Complex.continuous_im.comp_continuousOn hf.2⟩
  have hcongr_re : Set.EqOn (fun ζ ↦ (f ζ).re) (fun ζ ↦ (fStar ζ).re)
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact fun ζ hζ ↦ congrArg Complex.re (hbdry ζ hζ)
  have hcongr_im : Set.EqOn (fun ζ ↦ (f ζ).im) (fun ζ ↦ (fStar ζ).im)
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact fun ζ hζ ↦ congrArg Complex.im (hbdry ζ hζ)
  intro z hz
  rcases (closedBall_zero_one_eq_ball_union_sphere ▸ hz :
      z ∈ Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1) with hz_ball | hz_sp
  · rw [unitDiskDirichletExtension_of_mem_ball hz_ball,
      ← TauCeti.planarPoissonIntegral_congr_sphere hcongr_re,
      ← TauCeti.planarPoissonIntegral_congr_sphere hcongr_im,
      ← (rudin_poisson_and_herglotz_unitDisk hfre).1 z hz_ball,
      ← (rudin_poisson_and_herglotz_unitDisk hfim).1 z hz_ball,
      mul_comm Complex.I, Complex.re_add_im]
  · rw [unitDiskDirichletExtension_of_mem_sphere hz_sp, hbdry z hz_sp]

/-! ### Section 3: Counterexample to the unadjusted boundary formulas on the unit disk -/

private lemma harmonicContOnCl_add_conj_of_diffContOnCl {A B : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hA : DiffContOnCl ℂ A (Metric.ball c R)) (hB : DiffContOnCl ℂ B (Metric.ball c R)) :
    InnerProductSpace.HarmonicContOnCl (fun z ↦ A z + starRingEnd ℂ (B z)) (Metric.ball c R) :=
  ⟨Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (hA.differentiableOn.analyticOnNhd isOpen_ball)
      (hB.differentiableOn.analyticOnNhd isOpen_ball),
    hA.continuousOn.add (Complex.continuous_conj.comp_continuousOn hB.continuousOn)⟩

/-- Genuine non-constant harmonic counterexample on the unit disk: for `f₀(z) = z + conj z`,
`F₀(z) = z - conj z`, `ϕ₁(z) = 2 * z.re`, and `ϕ₂(z) = 0`, all three functions `f₀`, `F₀`, and
`f₀ * F₀` are non-constant on `Metric.ball (0 : ℂ) 1`, harmonic on `Metric.ball (0 : ℂ) 1`, and
continuous on `closure (Metric.ball (0 : ℂ) 1)`, with `f₀ = ϕ₁ + I * ϕ₂` on
`Metric.sphere (0 : ℂ) 1`, yet:
1. for no nonzero `α : ℂ` does `F₀ = α * ϕ₂ + I * α * ϕ₁` hold on `Metric.sphere (0 : ℂ) 1`;
2. for no nonzero `α : ℂ` does `f₀ * F₀ = I * α * (ϕ₁ ^ 2 + ϕ₂ ^ 2)` hold on
   `Metric.sphere (0 : ℂ) 1`;
3. `f₀ * F₀` is non-constant on `Metric.sphere (0 : ℂ) 1` (in particular not identically `±I`). -/
theorem counterexample_thm33_cor32_remark :
    let f₀ : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
    let F₀ : ℂ → ℂ := fun z ↦ z - starRingEnd ℂ z
    let ϕ₁ : ℂ → ℝ := fun z ↦ 2 * z.re
    let ϕ₂ : ℂ → ℝ := fun _ ↦ 0
    InnerProductSpace.HarmonicContOnCl f₀ (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl F₀ (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl (fun z ↦ f₀ z * F₀ z) (Metric.ball (0 : ℂ) 1) ∧
      (¬ ∃ c : ℂ, Set.EqOn f₀ (fun _ ↦ c) (Metric.ball (0 : ℂ) 1)) ∧
      (¬ ∃ c : ℂ, Set.EqOn F₀ (fun _ ↦ c) (Metric.ball (0 : ℂ) 1)) ∧
      (¬ ∃ c : ℂ, Set.EqOn (fun z ↦ f₀ z * F₀ z) (fun _ ↦ c) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, f₀ z = (ϕ₁ z : ℂ) + Complex.I * (ϕ₂ z : ℂ)) ∧
      (¬ ∃ α : ℂ, α ≠ 0 ∧ ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        F₀ z = α * (ϕ₂ z : ℂ) + Complex.I * α * (ϕ₁ z : ℂ)) ∧
      (¬ ∃ α : ℂ, α ≠ 0 ∧ ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        f₀ z * F₀ z = Complex.I * α * ((ϕ₁ z : ℂ) ^ 2 + (ϕ₂ z : ℂ) ^ 2)) ∧
      (¬ ∃ c : ℂ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, f₀ z * F₀ z = c) := by
  dsimp only
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhalf_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hIhalf_ball : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_I]
    norm_num
  have hdiag_ball : (1 + Complex.I) / 3 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div]
    have hle : ‖(1 : ℂ) + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le 1 Complex.I
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [norm_one, norm_I] at hle
    rw [h3]
    linarith
  have h1_sphere : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hpyth_sphere : (3 + 4 * Complex.I) / 5 ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_def]
    have hns : Complex.normSq ((3 + 4 * Complex.I) / 5) = 1 := by
      simp [Complex.normSq_apply]
      norm_num
    rw [hns, Real.sqrt_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact harmonicContOnCl_add_conj_of_diffContOnCl
      differentiable_id.diffContOnCl differentiable_id.diffContOnCl
  · have hF₀_eq : (fun z : ℂ ↦ z - starRingEnd ℂ z) =
        fun z : ℂ ↦ z + starRingEnd ℂ (-z) := by
      ext z
      simp [sub_eq_add_neg]
    rw [hF₀_eq]
    exact harmonicContOnCl_add_conj_of_diffContOnCl
      differentiable_id.diffContOnCl differentiable_id.neg.diffContOnCl
  · have hprod_eq : (fun z : ℂ ↦ (z + starRingEnd ℂ z) * (z - starRingEnd ℂ z)) =
        fun z : ℂ ↦ z ^ 2 + starRingEnd ℂ (-(z ^ 2)) := by
      ext z
      simp only [map_neg, map_pow]
      ring
    rw [hprod_eq]
    exact harmonicContOnCl_add_conj_of_diffContOnCl
      (differentiable_id.pow 2).diffContOnCl (differentiable_id.pow 2).neg.diffContOnCl
  · rintro ⟨c, hc⟩
    have hc0 : (0 : ℂ) + starRingEnd ℂ 0 = c := hc h0_ball
    have hc1 : (1 / 2 : ℂ) + starRingEnd ℂ (1 / 2 : ℂ) = c := hc hhalf_ball
    simp only [map_zero, add_zero, map_div₀, map_one, map_ofNat] at hc0 hc1
    have hne : ((1 / 2 : ℂ) + 1 / 2) ≠ 0 := by norm_num
    exact hne (hc1.trans hc0.symm)
  · rintro ⟨c, hc⟩
    have hc0 : (0 : ℂ) - starRingEnd ℂ 0 = c := hc h0_ball
    have hc1 : Complex.I / 2 - starRingEnd ℂ (Complex.I / 2) = c := hc hIhalf_ball
    simp only [map_zero, sub_zero, map_div₀, conj_I, map_ofNat] at hc0 hc1
    have hI0 : Complex.I = 0 := by
      have hcomb := hc1.trans hc0.symm
      linear_combination hcomb
    exact Complex.I_ne_zero hI0
  · rintro ⟨c, hc⟩
    have hc0 : ((0 : ℂ) + starRingEnd ℂ 0) * ((0 : ℂ) - starRingEnd ℂ 0) = c := hc h0_ball
    have hc1 : ((1 + Complex.I) / 3 + starRingEnd ℂ ((1 + Complex.I) / 3)) *
        ((1 + Complex.I) / 3 - starRingEnd ℂ ((1 + Complex.I) / 3)) = c := hc hdiag_ball
    simp only [map_zero, add_zero, sub_zero, mul_zero, map_div₀, map_add, map_one, conj_I,
      map_ofNat] at hc0 hc1
    have hI0 : Complex.I = 0 := by
      have hcomb := hc1.trans hc0.symm
      linear_combination (9 / 4 : ℂ) * hcomb
    exact Complex.I_ne_zero hI0
  · intro z _
    apply Complex.ext <;> simp [two_mul]
  · rintro ⟨α, hα, hbdry⟩
    have h1 := hbdry 1 h1_sphere
    simp only [map_one, sub_self, ofReal_zero, mul_zero, zero_add, one_re, mul_one,
      ofReal_ofNat] at h1
    have hα0 : α = 0 := by
      have hmul : (2 * Complex.I) * α = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp hmul with h2I | hα0
      · exfalso
        have hI0 : Complex.I = 0 := by linear_combination h2I / 2
        exact Complex.I_ne_zero hI0
      · exact hα0
    exact hα hα0
  · rintro ⟨α, hα, hbdry⟩
    have h1 := hbdry 1 h1_sphere
    simp only [map_one, sub_self, mul_zero, one_re, mul_one, ofReal_ofNat, ofReal_zero] at h1
    have hα0 : α = 0 := by
      have hmul : (4 * Complex.I) * α = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp hmul with h4I | hα0
      · exfalso
        have hI0 : Complex.I = 0 := by linear_combination h4I / 4
        exact Complex.I_ne_zero hI0
      · exact hα0
    exact hα hα0
  · rintro ⟨c, hc⟩
    have hc1 := hc 1 h1_sphere
    have hc2 := hc ((3 + 4 * Complex.I) / 5) hpyth_sphere
    simp only [map_one, sub_self, mul_zero, map_div₀, map_add, map_mul, conj_I,
      map_ofNat] at hc1 hc2
    have hI0 : Complex.I = 0 := by
      have hcomb := hc2.trans hc1.symm
      linear_combination (25 / 48 : ℂ) * hcomb
    exact Complex.I_ne_zero hI0

/-- Specialization of the boundary-partner counterexample to nonzero real scalars `α : ℝ`: for
`f₀(z) = z + conj z` and `F₀(z) = z - conj z`, no `α : ℝ` (`α ≠ 0`) satisfies
`F₀(z) = α * ϕ₂(z) + I * α * ϕ₁(z)` on `Metric.sphere (0 : ℂ) 1`. -/
theorem counterexample_thm33_real_scalar :
    let F₀ : ℂ → ℂ := fun z ↦ z - starRingEnd ℂ z
    let ϕ₁ : ℂ → ℝ := fun z ↦ 2 * z.re
    let ϕ₂ : ℂ → ℝ := fun _ ↦ 0
    ¬ ∃ α : ℝ, α ≠ 0 ∧ ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      F₀ z = (α : ℂ) * (ϕ₂ z : ℂ) + Complex.I * (α : ℂ) * (ϕ₁ z : ℂ) := by
  dsimp only
  rintro ⟨α, hα, hbdry⟩
  exact counterexample_thm33_cor32_remark.2.2.2.2.2.2.2.1
    ⟨(α : ℂ), Complex.ofReal_ne_zero.mpr hα, hbdry⟩

/-- Specialization of the boundary-product counterexample to nonzero real scalars `α : ℝ`: for
`f₀(z) = z + conj z` and `F₀(z) = z - conj z`, no `α : ℝ` (`α ≠ 0`) satisfies
`(f₀ * F₀)(z) = I * α * (ϕ₁(z) ^ 2 + ϕ₂(z) ^ 2)` on `Metric.sphere (0 : ℂ) 1`. -/
theorem counterexample_cor32_real_scalar :
    let f₀ : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
    let F₀ : ℂ → ℂ := fun z ↦ z - starRingEnd ℂ z
    let ϕ₁ : ℂ → ℝ := fun z ↦ 2 * z.re
    let ϕ₂ : ℂ → ℝ := fun _ ↦ 0
    ¬ ∃ α : ℝ, α ≠ 0 ∧ ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      f₀ z * F₀ z = Complex.I * (α : ℂ) * ((ϕ₁ z : ℂ) ^ 2 + (ϕ₂ z : ℂ) ^ 2) := by
  dsimp only
  rintro ⟨α, hα, hbdry⟩
  exact counterexample_thm33_cor32_remark.2.2.2.2.2.2.2.2.1
    ⟨(α : ℂ), Complex.ofReal_ne_zero.mpr hα, hbdry⟩

/-! ### Section 4: Sharp Herglotz–Poisson harmonic-conjugate boundary repairs -/

private lemma diffContOnCl_herglotz_h {G₁ G₂ : ℂ → ℂ} {s : Set ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ s) (hG₂ : DiffContOnCl ℂ G₂ s) :
    DiffContOnCl ℂ (fun z ↦ (G₁ z + Complex.I * G₂ z) / 2) s :=
  ⟨(hG₁.differentiableOn.add (hG₂.differentiableOn.const_mul Complex.I)).div_const 2,
    (hG₁.continuousOn.add (continuousOn_const.mul hG₂.continuousOn)).div_const 2⟩

private lemma diffContOnCl_herglotz_g {G₁ G₂ : ℂ → ℂ} {s : Set ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ s) (hG₂ : DiffContOnCl ℂ G₂ s) :
    DiffContOnCl ℂ (fun z ↦ (G₁ z - Complex.I * G₂ z) / 2) s :=
  ⟨(hG₁.differentiableOn.sub (hG₂.differentiableOn.const_mul Complex.I)).div_const 2,
    (hG₁.continuousOn.sub (continuousOn_const.mul hG₂.continuousOn)).div_const 2⟩

private lemma herglotz_add_conj_eq_re_add_I_re (G₁ G₂ : ℂ → ℂ) (z : ℂ) :
    (G₁ z + Complex.I * G₂ z) / 2 + starRingEnd ℂ ((G₁ z - Complex.I * G₂ z) / 2) =
      ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ) := by
  rw [map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  apply Complex.ext <;>
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, conj_re, conj_im, I_re, I_im, neg_re, neg_im, ofReal_re, ofReal_im] <;>
    ring

private lemma herglotz_sub_conj_eq_neg_im_add_I_im (G₁ G₂ : ℂ → ℂ) (z : ℂ) :
    (G₁ z + Complex.I * G₂ z) / 2 - starRingEnd ℂ ((G₁ z - Complex.I * G₂ z) / 2) =
      -((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ) := by
  rw [map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  apply Complex.ext <;>
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, conj_re, conj_im, I_re, I_im, neg_re, neg_im, ofReal_re, ofReal_im] <;>
    ring

/-- Canonical analytic/co-analytic decomposition of a complex harmonic function whose real and
imaginary parts are the real parts of `G₁, G₂ ∈ A(𝔻)`: setting `h = (G₁ + I * G₂) / 2` and
`g = (G₁ - I * G₂) / 2`, the sum `f = h + conj g` satisfies `f(z) = (G₁ z).re + I * (G₂ z).re`
everywhere, lies in `HarmonicContOnCl` on the unit disk, and `G₁, G₂` are uniquely recovered on
`Metric.ball (0 : ℂ) 1` from their boundary real parts via `unitDiskHerglotzIntegral`. -/
theorem herglotz_decomp_eq_re_add_im {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    (∀ z : ℂ, f z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) ∧
      InnerProductSpace.HarmonicContOnCl f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        G₁ z = unitDiskHerglotzIntegral (fun ζ ↦ (G₁ ζ).re) z +
          Complex.I * ((G₁ 0).im : ℂ)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        G₂ z = unitDiskHerglotzIntegral (fun ζ ↦ (G₂ ζ).re) z +
          Complex.I * ((G₂ 0).im : ℂ)) := by
  dsimp only
  refine ⟨herglotz_add_conj_eq_re_add_I_re G₁ G₂,
    harmonicContOnCl_add_conj_of_diffContOnCl
      (diffContOnCl_herglotz_h hG₁ hG₂) (diffContOnCl_herglotz_g hG₁ hG₂),
    eq_unitDiskHerglotzIntegral_add_im_zero hG₁ (fun _ _ ↦ rfl),
    eq_unitDiskHerglotzIntegral_add_im_zero hG₂ (fun _ _ ↦ rfl)⟩

/-- Bridge between the harmonic-product partner `α * (h - conj g) + β` and the canonical
`normalizedHarmonicConjugateDecomp h g = -I * (h - conj g)`. -/
theorem repaired_partner_eq_normalizedHarmonicConjugateDecomp (h g : ℂ → ℂ) (α β z : ℂ) :
    α * (h z - starRingEnd ℂ (g z)) + β =
      (Complex.I * α) * normalizedHarmonicConjugateDecomp h g z + β := by
  rw [normalizedHarmonicConjugateDecomp_apply]
  ring_nf
  simp only [I_sq]
  ring

/-- Sharp repaired boundary formula for the harmonic-product partner on the closed unit disk: if
`G₁, G₂` are holomorphic on `Metric.ball (0 : ℂ) 1` and continuous on its closure,
`h = (G₁ + I * G₂) / 2`, `g = (G₁ - I * G₂) / 2`, `f = h + conj g`, and `F = α * (h - conj g) + β`,
then both `F` and the product `f * F` belong to `HarmonicContOnCl` on `Metric.ball (0 : ℂ) 1`, and
for every `z ∈ Metric.closedBall (0 : ℂ) 1`, `F z = α * (-(G₂ z).im + I * (G₁ z).im) + β` in terms
of the harmonic conjugates `(G₁ z).im` and `(G₂ z).im` of `(G₁ z).re` and `(G₂ z).re`. -/
theorem repaired_thm33_boundary_partner {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) (α β : ℂ) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ α * (h z - starRingEnd ℂ (g z)) + β
    InnerProductSpace.HarmonicContOnCl F (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β) := by
  dsimp only
  let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
  let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
  have hh : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) := diffContOnCl_herglotz_h hG₁ hG₂
  have hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) := diffContOnCl_herglotz_g hG₁ hG₂
  refine ⟨?_, ?_, fun z _ ↦ ?_⟩
  · have hF_decomp : (fun z ↦ α * (h z - starRingEnd ℂ (g z)) + β) =
        fun z ↦ (α * h z + β) + starRingEnd ℂ (-(starRingEnd ℂ α) * g z) := by
      ext z
      simp only [map_mul, map_neg, conj_conj]
      ring
    rw [hF_decomp]
    have hA : DiffContOnCl ℂ (fun z ↦ α * h z + β) (Metric.ball (0 : ℂ) 1) :=
      ⟨(hh.differentiableOn.const_mul α).add_const β,
        (continuousOn_const.mul hh.continuousOn).add continuousOn_const⟩
    have hB : DiffContOnCl ℂ (fun z ↦ -(starRingEnd ℂ α) * g z) (Metric.ball (0 : ℂ) 1) :=
      ⟨hg.differentiableOn.const_mul (-(starRingEnd ℂ α)),
        continuousOn_const.mul hg.continuousOn⟩
    exact harmonicContOnCl_add_conj_of_diffContOnCl hA hB
  · have hprod_decomp :
        (fun z ↦ (h z + starRingEnd ℂ (g z)) * (α * (h z - starRingEnd ℂ (g z)) + β)) =
          fun z ↦ (α * h z ^ 2 + β * h z) +
            starRingEnd ℂ (-(starRingEnd ℂ α) * g z ^ 2 + starRingEnd ℂ β * g z) := by
      ext z
      simp only [map_add, map_mul, map_neg, map_pow, conj_conj]
      ring
    rw [hprod_decomp]
    have hA : DiffContOnCl ℂ (fun z ↦ α * h z ^ 2 + β * h z) (Metric.ball (0 : ℂ) 1) :=
      ⟨((hh.differentiableOn.pow 2).const_mul α).add (hh.differentiableOn.const_mul β),
        (continuousOn_const.mul (hh.continuousOn.pow 2)).add
          (continuousOn_const.mul hh.continuousOn)⟩
    have hB : DiffContOnCl ℂ
        (fun z ↦ -(starRingEnd ℂ α) * g z ^ 2 + starRingEnd ℂ β * g z)
        (Metric.ball (0 : ℂ) 1) :=
      ⟨((hg.differentiableOn.pow 2).const_mul (-(starRingEnd ℂ α))).add
          (hg.differentiableOn.const_mul (starRingEnd ℂ β)),
        (continuousOn_const.mul (hg.continuousOn.pow 2)).add
          (continuousOn_const.mul hg.continuousOn)⟩
    exact harmonicContOnCl_add_conj_of_diffContOnCl hA hB
  · rw [herglotz_sub_conj_eq_neg_im_add_I_im G₁ G₂ z]

/-- Unit-circle specialization of `repaired_thm33_boundary_partner` on `Metric.sphere (0 : ℂ) 1`. -/
theorem repaired_thm33_boundary_partner_sphere {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) (α β : ℂ) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let F : ℂ → ℂ := fun z ↦ α * (h z - starRingEnd ℂ (g z)) + β
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β := by
  dsimp only
  intro z hz
  exact (repaired_thm33_boundary_partner hG₁ hG₂ α β).2.2 z (sphere_subset_closedBall hz)

/-- Real-scalar, zero-offset specialization (`α : ℝ`, `β = 0`) of the repaired boundary-partner
formula: for `F(z) = α * (h(z) - conj (g(z)))`, its real and imaginary parts on the unit circle are
`-(α * (G₂ z).im)` and `α * (G₁ z).im`. -/
theorem repaired_thm33_boundary_partner_real {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) (α : ℝ) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let F : ℂ → ℂ := fun z ↦ (α : ℂ) * (h z - starRingEnd ℂ (g z))
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      F z = ((-(α * (G₂ z).im) : ℝ) : ℂ) + Complex.I * (((α * (G₁ z).im) : ℝ) : ℂ) := by
  dsimp only
  intro z hz
  have hgen := repaired_thm33_boundary_partner_sphere hG₁ hG₂ (α : ℂ) 0 z hz
  dsimp only at hgen
  rw [add_zero] at hgen
  rw [hgen]
  push_cast
  ring

/-- Sharp repaired boundary-product formula on `Metric.sphere (0 : ℂ) 1` for `f = h + conj g` and
`F = α * (h - conj g) + β`, together with the explicit real/imaginary expansion when `β = 0`. -/
theorem repaired_cor32_boundary_product {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) (α β : ℂ) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ α * (h z - starRingEnd ℂ (g z)) + β
    (∀ z ∈ Metric.sphere (0 : ℂ) 1,
      f z * F z =
        (((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) *
          (α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β)) ∧
      (β = 0 → ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        f z * F z =
          α * (-(((G₁ z).re * (G₂ z).im + (G₂ z).re * (G₁ z).im : ℝ) : ℂ) +
            Complex.I * (((G₁ z).re * (G₁ z).im - (G₂ z).re * (G₂ z).im : ℝ) : ℂ))) := by
  dsimp only
  have hf_eq := (herglotz_decomp_eq_re_add_im hG₁ hG₂).1
  have hF_eq := repaired_thm33_boundary_partner_sphere hG₁ hG₂ α β
  dsimp only at hf_eq hF_eq
  refine ⟨fun z hz ↦ ?_, fun hβ z hz ↦ ?_⟩
  · rw [hf_eq z, hF_eq z hz]
  · rw [hf_eq z, hF_eq z hz, hβ, add_zero]
    push_cast
    ring_nf
    simp only [I_sq]
    ring

/-- Direct zero-offset (`β = 0`) boundary-product formula for `F = α * (h - conj g)` on
`Metric.sphere (0 : ℂ) 1`. -/
theorem repaired_cor32_boundary_product_zero {G₁ G₂ : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1)) (α : ℂ) :
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ α * (h z - starRingEnd ℂ (g z))
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      f z * F z =
        α * (-(((G₁ z).re * (G₂ z).im + (G₂ z).re * (G₁ z).im : ℝ) : ℂ) +
          Complex.I * (((G₁ z).re * (G₁ z).im - (G₂ z).re * (G₂ z).im : ℝ) : ℂ)) := by
  dsimp only
  intro z hz
  have h0 := (repaired_cor32_boundary_product hG₁ hG₂ α 0).2 rfl z hz
  simpa only [add_zero] using h0

/-- Intended-domain benchmark verification for the repaired Herglotz–Poisson boundary theorems:
instantiating `G₁(z) = 2 * z`, `G₂(z) = 0`, `α = 1`, `β = 0` yields `f(z) = z + conj z`,
`F(z) = z - conj z = 2 * I * z.im`, and `(f * F)(z) = 4 * I * z.re * z.im` on
`Metric.sphere (0 : ℂ) 1`, confirming joint satisfiability of the hypotheses and exact agreement
with the counterexample pair. -/
theorem repaired_thm33_benchmark_z_add_conj_z :
    let G₁ : ℂ → ℂ := fun z ↦ 2 * z
    let G₂ : ℂ → ℂ := fun _ ↦ 0
    let h : ℂ → ℂ := fun z ↦ (G₁ z + Complex.I * G₂ z) / 2
    let g : ℂ → ℂ := fun z ↦ (G₁ z - Complex.I * G₂ z) / 2
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    let F : ℂ → ℂ := fun z ↦ (1 : ℂ) * (h z - starRingEnd ℂ (g z)) + 0
    DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1) ∧
      DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl f (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl F (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z : ℂ, f z = z + starRingEnd ℂ z) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        F z = z - starRingEnd ℂ z ∧ F z = 2 * Complex.I * (z.im : ℂ)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        f z * F z = 4 * Complex.I * (z.re : ℂ) * (z.im : ℂ)) := by
  dsimp only
  have hG₁ : DiffContOnCl ℂ (fun z : ℂ ↦ 2 * z) (Metric.ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul (2 : ℂ)).diffContOnCl
  have hG₂ : DiffContOnCl ℂ (fun _ : ℂ ↦ (0 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    (differentiable_const (0 : ℂ)).diffContOnCl
  have hdecomp := herglotz_decomp_eq_re_add_im hG₁ hG₂
  have hpart := repaired_thm33_boundary_partner hG₁ hG₂ 1 0
  have hprod := repaired_cor32_boundary_product hG₁ hG₂ 1 0
  dsimp only at hdecomp hpart hprod
  refine ⟨hG₁, hG₂, hdecomp.2.1, hpart.1, hpart.2.1, fun z ↦ ?_, fun z hz ↦ ⟨?_, ?_⟩,
    fun z hz ↦ ?_⟩
  · simp only [mul_zero, add_zero, sub_zero, map_div₀, map_mul, map_ofNat]
    ring
  · simp only [mul_zero, add_zero, sub_zero, map_div₀, map_mul, map_ofNat]
    ring
  · have hFz := hpart.2.2 z (sphere_subset_closedBall hz)
    rw [hFz]
    simp only [zero_im, ofReal_zero, neg_zero, zero_add, add_zero, one_mul, mul_im,
      re_ofNat, im_ofNat, zero_mul, ofReal_mul, ofReal_ofNat]
    ring
  · have hprod_z := hprod.2 rfl z hz
    rw [hprod_z]
    simp only [zero_re, zero_im, mul_zero, add_zero, sub_zero, ofReal_zero, neg_zero, zero_add,
      one_mul, mul_re, mul_im, re_ofNat, im_ofNat, zero_mul, ofReal_mul, ofReal_ofNat]
    ring

/-! ### Section 5: Intrinsic forward Herglotz–Poisson boundary representations -/

private lemma eq_const_on_sphere_of_diffContOnCl_sub_eq {A B : ℂ → ℂ} {c : ℂ}
    (hA : DiffContOnCl ℂ A (Metric.ball (0 : ℂ) 1))
    (hB : DiffContOnCl ℂ B (Metric.ball (0 : ℂ) 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, A z - B z = c) :
    ∀ z ∈ Metric.sphere (0 : ℂ) 1, A z - B z = c := by
  intro z hz
  have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sphere_subset_closedBall hz
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  have hcont : Tendsto (fun w ↦ A w - B w) (𝓝[Metric.ball (0 : ℂ) 1] z) (𝓝 (A z - B z)) :=
    ((hA.continuousOn.sub hB.continuousOn) z hz_cl).mono subset_closure
  have hlim : Tendsto (fun w ↦ A w - B w) (𝓝[Metric.ball (0 : ℂ) 1] z) (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (heq w hw).symm)
  exact tendsto_nhds_unique hcont hlim

/-- Intrinsic forward boundary theorem for harmonic products on the unit disk: if `f` and `F` are
harmonic on `Metric.ball (0 : ℂ) 1` and continuous on its closure, `f` is neither holomorphic nor
antiholomorphic on `Metric.ball (0 : ℂ) 1`, `F` is non-constant on `Metric.ball (0 : ℂ) 1`, and
the pointwise product `f * F` is harmonic on `Metric.ball (0 : ℂ) 1`, then `f * F` lies in
`HarmonicContOnCl` on `Metric.ball (0 : ℂ) 1` and there exist holomorphic completions
`G₁, G₂` in `DiffContOnCl ℂ · (Metric.ball (0 : ℂ) 1)` and constants `α, β : ℂ` with `α ≠ 0`
such that `G₁` and `G₂` are given on `Metric.ball (0 : ℂ) 1` by the Herglotz–Riesz integrals of
`Re f` and `Im f` (up to `I * Im (Gᵢ 0)`), while on `Metric.sphere (0 : ℂ) 1`,
`f = Re G₁ + I * Re G₂`, `F = α * (-Im G₂ + I * Im G₁) + β`, and `f * F` equals their product. -/
theorem harmonicContOnCl_mul_exists_herglotz_boundary {f F : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicContOnCl f (Metric.ball (0 : ℂ) 1))
    (hF : InnerProductSpace.HarmonicContOnCl F (Metric.ball (0 : ℂ) 1))
    (hf_nholo : ¬ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_nanti : ¬ DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f z)) (Metric.ball (0 : ℂ) 1))
    (hF_nc : ¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) (Metric.ball (0 : ℂ) 1))
    (hprod : InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicContOnCl (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1) ∧
      ∃ G₁ G₂ : ℂ → ℂ, ∃ α β : ℂ,
        DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1) ∧
        DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1) ∧
        α ≠ 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          G₁ z = unitDiskHerglotzIntegral (fun ζ ↦ (f ζ).re) z +
            Complex.I * ((G₁ 0).im : ℂ)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          G₂ z = unitDiskHerglotzIntegral (fun ζ ↦ (f ζ).im) z +
            Complex.I * ((G₂ 0).im : ℂ)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f z * F z =
            (((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) *
              (α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β)) := by
  have hprod_cl :
      InnerProductSpace.HarmonicContOnCl (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1) :=
    ⟨hprod, hf.2.mul hF.2⟩
  obtain ⟨h, g, hh_an, hg_an, _, hf_decomp⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf.1
  have hg_nc : ¬ ∃ c : ℂ, Set.EqOn g (fun _ ↦ c) (Metric.ball (0 : ℂ) 1) := by
    rintro ⟨c, hc⟩
    refine hf_nholo ((hh_an.differentiableOn.add_const (starRingEnd ℂ c)).congr fun z hz ↦ ?_)
    rw [hf_decomp z hz, hc hz]
  have hh_nc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) (Metric.ball (0 : ℂ) 1) := by
    rintro ⟨c, hc⟩
    refine hf_nanti ((hg_an.differentiableOn.add_const (starRingEnd ℂ c)).congr fun z hz ↦ ?_)
    rw [hf_decomp z hz, hc hz, map_add, conj_conj, add_comm]
  have hprod_decomp : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) (Metric.ball (0 : ℂ) 1) := by
    intro x hx
    have hev : (fun z ↦ (h z + starRingEnd ℂ (g z)) * F z) =ᶠ[𝓝 x] fun z ↦ f z * F z := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      rw [hf_decomp z hz]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hprod x hx)
  obtain ⟨α, β, hF_eq⟩ := (harmonicOnNhd_mul_nonconst_iff_partner
    isOpen_ball (Metric.isConnected_ball one_pos) hh_an hg_an hF.1 hh_nc hg_nc).mp hprod_decomp
  have hα : α ≠ 0 := by
    intro hα0
    refine hF_nc ⟨β, fun z hz ↦ ?_⟩
    rw [hF_eq z hz, hα0, zero_mul, zero_add]
  let h_ext : ℂ → ℂ := fun z ↦ (f z + α⁻¹ * (F z - β)) / 2
  let g_ext : ℂ → ℂ := fun z ↦ starRingEnd ℂ ((f z - α⁻¹ * (F z - β)) / 2)
  have hh_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, h_ext z = h z := fun z hz ↦ by
    dsimp only [h_ext]
    rw [hf_decomp z hz, hF_eq z hz, add_sub_cancel_right, inv_mul_cancel_left₀ hα]
    ring
  have hg_ext_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, g_ext z = g z := fun z hz ↦ by
    dsimp only [g_ext]
    rw [hf_decomp z hz, hF_eq z hz, add_sub_cancel_right, inv_mul_cancel_left₀ hα]
    have hsub : (h z + starRingEnd ℂ (g z) - (h z - starRingEnd ℂ (g z))) / 2 =
        starRingEnd ℂ (g z) := by ring
    rw [hsub, conj_conj]
  have hh_ext : DiffContOnCl ℂ h_ext (Metric.ball (0 : ℂ) 1) :=
    ⟨hh_an.differentiableOn.congr hh_ext_ball,
      (hf.2.add (continuousOn_const.mul (hF.2.sub continuousOn_const))).div_const 2⟩
  have hg_ext : DiffContOnCl ℂ g_ext (Metric.ball (0 : ℂ) 1) :=
    ⟨hg_an.differentiableOn.congr hg_ext_ball,
      Complex.continuous_conj.comp_continuousOn
        ((hf.2.sub (continuousOn_const.mul (hF.2.sub continuousOn_const))).div_const 2)⟩
  let G₁ : ℂ → ℂ := fun z ↦ h_ext z + g_ext z
  let G₂ : ℂ → ℂ := fun z ↦ -Complex.I * (h_ext z - g_ext z)
  have hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1) :=
    ⟨hh_ext.differentiableOn.add hg_ext.differentiableOn,
      hh_ext.continuousOn.add hg_ext.continuousOn⟩
  have hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1) :=
    ⟨(hh_ext.differentiableOn.sub hg_ext.differentiableOn).const_mul (-Complex.I),
      continuousOn_const.mul (hh_ext.continuousOn.sub hg_ext.continuousOn)⟩
  have hG_half_add : ∀ z : ℂ, (G₁ z + Complex.I * G₂ z) / 2 = h_ext z := fun z ↦ by
    dsimp only [G₁, G₂]
    ring_nf
    simp only [I_sq]
    ring
  have hG_half_sub : ∀ z : ℂ, (G₁ z - Complex.I * G₂ z) / 2 = g_ext z := fun z ↦ by
    dsimp only [G₁, G₂]
    ring_nf
    simp only [I_sq]
    ring
  have hf_all : ∀ z : ℂ, f z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ) := fun z ↦ by
    rw [← herglotz_add_conj_eq_re_add_I_re G₁ G₂ z, hG_half_add z, hG_half_sub z]
    dsimp only [h_ext, g_ext]
    rw [conj_conj]
    ring
  have hF_all : ∀ z : ℂ,
      F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β := fun z ↦ by
    rw [← herglotz_sub_conj_eq_neg_im_add_I_im G₁ G₂ z, hG_half_add z, hG_half_sub z]
    dsimp only [h_ext, g_ext]
    rw [conj_conj]
    have hdiff : (f z + α⁻¹ * (F z - β)) / 2 - (f z - α⁻¹ * (F z - β)) / 2 =
        α⁻¹ * (F z - β) := by ring
    rw [hdiff, mul_inv_cancel_left₀ hα, sub_add_cancel]
  have hG₁_re : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (G₁ z).re = (f z).re := fun z _ ↦ by
    have hre := congrArg Complex.re (hf_all z)
    simpa using hre.symm
  have hG₂_re : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (G₂ z).re = (f z).im := fun z _ ↦ by
    have him := congrArg Complex.im (hf_all z)
    simpa using him.symm
  refine ⟨hprod_cl, G₁, G₂, α, β, hG₁, hG₂, hα,
    eq_unitDiskHerglotzIntegral_add_im_zero hG₁ hG₁_re,
    eq_unitDiskHerglotzIntegral_add_im_zero hG₂ hG₂_re,
    fun z _ ↦ hf_all z,
    fun z _ ↦ hF_all z,
    fun z _ ↦ by rw [hf_all z, hF_all z]⟩

/-- Intrinsic forward boundary theorem for prescribed holomorphic completions
`G₁, G₂ ∈ DiffContOnCl ℂ · (Metric.ball (0 : ℂ) 1)`: if `f` and `F` are harmonic on
`Metric.ball (0 : ℂ) 1` and continuous on its closure, `f` agrees with `Re G₁ + I * Re G₂` on
`Metric.sphere (0 : ℂ) 1`, `f` is neither holomorphic nor antiholomorphic on
`Metric.ball (0 : ℂ) 1`, `F` is non-constant on `Metric.ball (0 : ℂ) 1`, and `f * F` is harmonic
on `Metric.ball (0 : ℂ) 1`, then `f * F` lies in `HarmonicContOnCl` on `Metric.ball (0 : ℂ) 1`
and there exist constants `α, β : ℂ` with `α ≠ 0` giving the boundary representations of `F` and
`f * F` on `Metric.sphere (0 : ℂ) 1` in terms of `Im G₁` and `Im G₂`. -/
theorem harmonicContOnCl_mul_boundary_of_diffContOnCl {G₁ G₂ f F : ℂ → ℂ}
    (hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1))
    (hf : InnerProductSpace.HarmonicContOnCl f (Metric.ball (0 : ℂ) 1))
    (hF : InnerProductSpace.HarmonicContOnCl F (Metric.ball (0 : ℂ) 1))
    (hf_bdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      f z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ))
    (hf_nholo : ¬ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_nanti : ¬ DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f z)) (Metric.ball (0 : ℂ) 1))
    (hF_nc : ¬ ∃ c : ℂ, Set.EqOn F (fun _ ↦ c) (Metric.ball (0 : ℂ) 1))
    (hprod : InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicContOnCl (fun z ↦ f z * F z) (Metric.ball (0 : ℂ) 1) ∧
      ∃ α β : ℂ,
        α ≠ 0 ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f z * F z =
            (((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) *
              (α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β)) := by
  obtain ⟨hprod_cl, G₁_c, G₂_c, α, β₀, hG₁_c, hG₂_c, hα, hG₁_c_herg, hG₂_c_herg, _,
    hF_bdry_c, _⟩ :=
    harmonicContOnCl_mul_exists_herglotz_boundary hf hF hf_nholo hf_nanti hF_nc hprod
  have hG₁_re : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (G₁ z).re = (f z).re := fun z hz ↦ by
    have hre := congrArg Complex.re (hf_bdry z hz)
    simpa using hre.symm
  have hG₂_re : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (G₂ z).re = (f z).im := fun z hz ↦ by
    have him := congrArg Complex.im (hf_bdry z hz)
    simpa using him.symm
  have hG₁_herg := eq_unitDiskHerglotzIntegral_add_im_zero hG₁ hG₁_re
  have hG₂_herg := eq_unitDiskHerglotzIntegral_add_im_zero hG₂ hG₂_re
  let c₁ : ℝ := (G₁ 0).im - (G₁_c 0).im
  let c₂ : ℝ := (G₂ 0).im - (G₂_c 0).im
  have hdiff₁_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, G₁ z - G₁_c z = Complex.I * (c₁ : ℂ) :=
    fun z hz ↦ by
      rw [hG₁_herg z hz, hG₁_c_herg z hz]
      dsimp only [c₁]
      push_cast
      ring
  have hdiff₂_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, G₂ z - G₂_c z = Complex.I * (c₂ : ℂ) :=
    fun z hz ↦ by
      rw [hG₂_herg z hz, hG₂_c_herg z hz]
      dsimp only [c₂]
      push_cast
      ring
  have hdiff₁_sp := eq_const_on_sphere_of_diffContOnCl_sub_eq hG₁ hG₁_c hdiff₁_ball
  have hdiff₂_sp := eq_const_on_sphere_of_diffContOnCl_sub_eq hG₂ hG₂_c hdiff₂_ball
  let β : ℂ := α * ((c₂ : ℂ) - Complex.I * (c₁ : ℂ)) + β₀
  have hF_sp : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      F z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β := fun z hz ↦ by
    have him₁ : (G₁_c z).im = (G₁ z).im - c₁ := by
      have him := congrArg Complex.im (hdiff₁_sp z hz)
      simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        zero_add] at him
      linarith
    have him₂ : (G₂_c z).im = (G₂ z).im - c₂ := by
      have him := congrArg Complex.im (hdiff₂_sp z hz)
      simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        zero_add] at him
      linarith
    rw [hF_bdry_c z hz, him₁, him₂]
    dsimp only [β]
    push_cast
    ring
  refine ⟨hprod_cl, α, β, hα, hF_sp, fun z hz ↦ ?_⟩
  rw [hf_bdry z hz, hF_sp z hz]

/-- Intended-domain non-vacuity benchmark for the intrinsic forward boundary theorems: on
`f₀(z) = z + conj z` and `F₀(z) = z - conj z` with `G₁(z) = 2 * z` and `G₂(z) = 0`, all hypotheses
of `harmonicContOnCl_mul_exists_herglotz_boundary` and
`harmonicContOnCl_mul_boundary_of_diffContOnCl` hold jointly, yielding the intrinsic boundary
representations of `F₀` and `f₀ * F₀` on `Metric.sphere (0 : ℂ) 1`. -/
theorem harmonicContOnCl_mul_boundary_benchmark_z_add_conj_z :
    let f₀ : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
    let F₀ : ℂ → ℂ := fun z ↦ z - starRingEnd ℂ z
    let G₁ : ℂ → ℂ := fun z ↦ 2 * z
    let G₂ : ℂ → ℂ := fun _ ↦ 0
    DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1) ∧
      DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl f₀ (Metric.ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicContOnCl F₀ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        f₀ z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) ∧
      (¬ DifferentiableOn ℂ f₀ (Metric.ball (0 : ℂ) 1)) ∧
      (¬ DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f₀ z)) (Metric.ball (0 : ℂ) 1)) ∧
      (¬ ∃ c : ℂ, Set.EqOn F₀ (fun _ ↦ c) (Metric.ball (0 : ℂ) 1)) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ f₀ z * F₀ z) (Metric.ball (0 : ℂ) 1) ∧
      (∃ H₁ H₂ : ℂ → ℂ, ∃ α β : ℂ,
        DiffContOnCl ℂ H₁ (Metric.ball (0 : ℂ) 1) ∧
        DiffContOnCl ℂ H₂ (Metric.ball (0 : ℂ) 1) ∧
        α ≠ 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          H₁ z = unitDiskHerglotzIntegral (fun ζ ↦ (f₀ ζ).re) z +
            Complex.I * ((H₁ 0).im : ℂ)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          H₂ z = unitDiskHerglotzIntegral (fun ζ ↦ (f₀ ζ).im) z +
            Complex.I * ((H₂ 0).im : ℂ)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f₀ z = ((H₁ z).re : ℂ) + Complex.I * ((H₂ z).re : ℂ)) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          F₀ z = α * (-((H₂ z).im : ℂ) + Complex.I * ((H₁ z).im : ℂ)) + β) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f₀ z * F₀ z =
            (((H₁ z).re : ℂ) + Complex.I * ((H₂ z).re : ℂ)) *
              (α * (-((H₂ z).im : ℂ) + Complex.I * ((H₁ z).im : ℂ)) + β))) ∧
      (∃ α β : ℂ,
        α ≠ 0 ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          F₀ z = α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) 1,
          f₀ z * F₀ z =
            (((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ)) *
              (α * (-((G₂ z).im : ℂ) + Complex.I * ((G₁ z).im : ℂ)) + β))) := by
  dsimp only
  let f₀ : ℂ → ℂ := fun z ↦ z + starRingEnd ℂ z
  let F₀ : ℂ → ℂ := fun z ↦ z - starRingEnd ℂ z
  let G₁ : ℂ → ℂ := fun z ↦ 2 * z
  let G₂ : ℂ → ℂ := fun _ ↦ 0
  have hG₁ : DiffContOnCl ℂ G₁ (Metric.ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul (2 : ℂ)).diffContOnCl
  have hG₂ : DiffContOnCl ℂ G₂ (Metric.ball (0 : ℂ) 1) :=
    (differentiable_const (0 : ℂ)).diffContOnCl
  have hce := counterexample_thm33_cor32_remark
  dsimp only at hce
  have hf₀ : InnerProductSpace.HarmonicContOnCl f₀ (Metric.ball (0 : ℂ) 1) := hce.1
  have hF₀ : InnerProductSpace.HarmonicContOnCl F₀ (Metric.ball (0 : ℂ) 1) := hce.2.1
  have hprod : InnerProductSpace.HarmonicOnNhd (fun z ↦ f₀ z * F₀ z) (Metric.ball (0 : ℂ) 1) :=
    hce.2.2.1.1
  have hF₀_nc : ¬ ∃ c : ℂ, Set.EqOn F₀ (fun _ ↦ c) (Metric.ball (0 : ℂ) 1) := hce.2.2.2.2.1
  have hf₀_bdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      f₀ z = ((G₁ z).re : ℂ) + Complex.I * ((G₂ z).re : ℂ) := by
    intro z _
    dsimp only [f₀, G₁, G₂]
    apply Complex.ext <;> simp [two_mul]
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf₀_nholo : ¬ DifferentiableOn ℂ f₀ (Metric.ball (0 : ℂ) 1) := by
    intro hd
    have hbar0 : Complex.planarWirtingerDerivBar f₀ 0 = 0 :=
      (differentiableOn_iff_planarWirtingerDerivBar_eq_zero isOpen_ball hf₀.1).mp hd 0 h0_ball
    have hbar1 : Complex.planarWirtingerDerivBar f₀ 0 = 1 := by
      have h := Complex.planarWirtingerDerivBar_add_conj (h := id) (g := id)
        differentiableAt_id differentiableAt_id (z := 0)
      simpa [f₀] using h
    exact one_ne_zero (hbar1.symm.trans hbar0)
  have hf₀_nanti : ¬ DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f₀ z)) (Metric.ball (0 : ℂ) 1) := by
    intro hd
    have hdz0 : Complex.planarWirtingerDeriv f₀ 0 = 0 :=
      (differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero isOpen_ball hf₀.1).mp hd 0 h0_ball
    have hdz1 : Complex.planarWirtingerDeriv f₀ 0 = 1 := by
      have h := Complex.planarWirtingerDeriv_add_conj (h := id) (g := id)
        differentiableAt_id differentiableAt_id (z := 0)
      simpa [f₀] using h
    exact one_ne_zero (hdz1.symm.trans hdz0)
  exact ⟨hG₁, hG₂, hf₀, hF₀, hf₀_bdry, hf₀_nholo, hf₀_nanti, hF₀_nc, hprod,
    (harmonicContOnCl_mul_exists_herglotz_boundary hf₀ hF₀ hf₀_nholo hf₀_nanti hF₀_nc hprod).2,
    (harmonicContOnCl_mul_boundary_of_diffContOnCl
      hG₁ hG₂ hf₀ hF₀ hf₀_bdry hf₀_nholo hf₀_nanti hF₀_nc hprod).2⟩

end Papers.arxiv_2503_08105
