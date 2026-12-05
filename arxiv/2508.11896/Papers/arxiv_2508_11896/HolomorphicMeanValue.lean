module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arina Oberoi, "Solving the Laplace Equation
   and Applications in Imaging", arXiv:2508.11896, https://arxiv.org/abs/2508.11896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_11896/README.md.
-/

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Holomorphic Functions, Mean Value Property, and Maximum Principles for the Laplace Equation

This file formalizes under standard Lean axioms the analytical foundations connecting
holomorphic functions, the Cauchy-Riemann equations, the mean value property and its converse,
and the weak and strong maximum principles (together with Dirichlet boundary uniqueness and strict
interior positivity) for harmonic functions.

## Main declarations

* `Papers.arxiv_2508_11896.SatisfiesCauchyRiemannAt`,
  `Papers.arxiv_2508_11896.SatisfiesCauchyRiemannOn`,
  `Papers.arxiv_2508_11896.satisfiesCauchyRiemannAt_iff_partialDeriv`: the Cauchy-Riemann
  system for real-valued functions on `ℂ` and its equivalence with coordinate partial derivatives.
* `Papers.arxiv_2508_11896.satisfiesCauchyRiemannOn_re_im_of_differentiableOn`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_re_of_differentiableOn`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_im_of_differentiableOn`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_of_contDiffOn_satisfiesCauchyRiemannOn`: complex
  differentiability (or `C²` Cauchy-Riemann regularity) implies harmonicity and vanishing
  Laplacian for both real and imaginary parts.
* `Papers.arxiv_2508_11896.quadDiffHarmonic`,
  `Papers.arxiv_2508_11896.quadConjHarmonic`,
  `Papers.arxiv_2508_11896.exists_harmonicConjugate_quadDiffHarmonic`,
  `Papers.arxiv_2508_11896.not_differentiableAt_ofReal_quadDiffHarmonic`,
  `Papers.arxiv_2508_11896.logNormHarmonic`,
  `Papers.arxiv_2508_11896.not_exists_holomorphic_re_eq_logNormHarmonic`,
  `Papers.arxiv_2508_11896.not_exists_cauchyRiemann_logNormHarmonic`,
  `Papers.arxiv_2508_11896.exists_holomorphic_re_eq_on_ball`: the quadratic harmonic function
  `x² - y²`, its global harmonic conjugate `2xy`, and sharp converse-failure theorems contrasting
  complex-valued harmonic maps, multiply-connected domains (`ℂ \ {0}`), and open discs.
* `Papers.arxiv_2508_11896.sphericalMeanValue_euclidean`,
  `Papers.arxiv_2508_11896.ballMeanValue_euclidean`,
  `Papers.arxiv_2508_11896.hasDerivAt_sphericalMeanValue_euclidean`,
  `Papers.arxiv_2508_11896.circleAverage_eq_of_harmonicOnNhd`,
  `Papers.arxiv_2508_11896.integral_angle_eq_of_harmonicOnNhd`,
  `Papers.arxiv_2508_11896.integral_cos_nat_mul_sub_eq_zero`,
  `Papers.arxiv_2508_11896.circleAverage_poissonKernel_eq_one`: the spherical, solid-ball, and
  planar circle-average mean value properties, radial constancy of spherical averages, angular
  trigonometric orthogonality, and unit mass of the Poisson kernel.
* `Papers.arxiv_2508_11896.harmonicOnNhd_of_sphericalMeanValue_euclidean`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_of_contDiffOn_sphericalMeanValue_euclidean`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_of_circleAverage_eq`: converses to the spherical and
  planar circle-average mean value properties.
* `Papers.arxiv_2508_11896.exists_eq_const_of_exists_eq_sSup_closure`,
  `Papers.arxiv_2508_11896.sSup_image_eq_sSup_image_frontier`,
  `Papers.arxiv_2508_11896.eq_zero_on_closure_of_harmonicOnNhd_zero_frontier`,
  `Papers.arxiv_2508_11896.eqOn_closure_of_harmonicOnNhd_eqOn_frontier`,
  `Papers.arxiv_2508_11896.eqOn_closedBall_of_harmonicOnNhd_ball_eqOn_sphere`,
  `Papers.arxiv_2508_11896.pos_on_of_harmonicOnNhd_nonneg_frontier_exists_pos`: the strong and
  weak maximum and minimum principles, zero-boundary vanishing, uniqueness for the Dirichlet
  problem on bounded open sets and discs, and strict interior positivity.

## Source correspondence

* Arina Oberoi, *Solving the Laplace Equation and Applications in Imaging*, `arXiv:2508.11896v1`:
  Section 1.2 (lines 214–315) and Section 2 (lines 389–543).

## Formalization Notes

* In Section 2 (`main.tex` line 397 of `arXiv:2508.11896v1`), the paper writes that the harmonic
  polynomial `u(x, y) = x² - y²` does not correspond to the real part of a holomorphic function
  and admits no function `v(x, y)` satisfying the Cauchy-Riemann equations alongside `u`. On the
  contrary, `f(z) = z²` is entire with `(z²).re = x² - y²` and `(z²).im = 2xy`, so `v(x, y) = 2xy`
  satisfies the Cauchy-Riemann equations with `u` everywhere on `ℂ`
  (`exists_harmonicConjugate_quadDiffHarmonic`); indeed, on any open disc or on all of `ℂ`, every
  real-valued harmonic function is the real part of a holomorphic function
  (`exists_holomorphic_re_eq_on_ball`, `exists_holomorphic_re_eq_on_univ`). We formalize both the
  refutation on `x² - y²` and the two mathematically sharp converse-failure statements that capture
  the distinction between harmonic and holomorphic functions:
  1. Viewing `z ↦ (x² - y² : ℂ)` (or `z ↦ conj z`) as a `ℂ`-valued harmonic map, it is nowhere
     `ℂ`-differentiable away from `0` (respectively nowhere on `ℂ`), hence not holomorphic on any
     nonempty open subset of `ℂ` (`not_differentiableOn_ofReal_quadDiffHarmonic`,
     `not_differentiableAt_conj`).
  2. On the punctured plane `ℂ \ {0}`, the real-valued harmonic function `z ↦ log ‖z‖` admits no
     global holomorphic lift `F` with `Re F = log ‖·‖` and no global real-differentiable harmonic
     conjugate `v` satisfying the Cauchy-Riemann equations on `ℂ \ {0}`
     (`not_exists_holomorphic_re_eq_logNormHarmonic`, `not_exists_cauchyRiemann_logNormHarmonic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_11896

open Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology

/-! ## Holomorphic Functions, Cauchy-Riemann Equations, and Converse Failure -/

/-- Two real-valued functions `u, v : ℂ → ℝ` satisfy the Cauchy-Riemann equations at `z : ℂ` when
their directional Fréchet derivatives along `1` and `I` satisfy `∂u/∂x = ∂v/∂y` and
`∂u/∂y = -∂v/∂x`. -/
def SatisfiesCauchyRiemannAt (u v : ℂ → ℝ) (z : ℂ) : Prop :=
  fderiv ℝ u z 1 = fderiv ℝ v z Complex.I ∧ fderiv ℝ u z Complex.I = -fderiv ℝ v z 1

/-- Unfolding lemma for `SatisfiesCauchyRiemannAt`. -/
theorem satisfiesCauchyRiemannAt_def (u v : ℂ → ℝ) (z : ℂ) :
    SatisfiesCauchyRiemannAt u v z =
      (fderiv ℝ u z 1 = fderiv ℝ v z Complex.I ∧
        fderiv ℝ u z Complex.I = -fderiv ℝ v z 1) := by rfl

/-- Characterization of `SatisfiesCauchyRiemannAt` in terms of directional Fréchet derivatives. -/
@[simp, grind =] theorem satisfiesCauchyRiemannAt_iff {u v : ℂ → ℝ} {z : ℂ} :
    SatisfiesCauchyRiemannAt u v z ↔
      fderiv ℝ u z 1 = fderiv ℝ v z Complex.I ∧
        fderiv ℝ u z Complex.I = -fderiv ℝ v z 1 := by rfl

/-- Two real-valued functions `u, v : ℂ → ℝ` satisfy the Cauchy-Riemann equations on `Ω ⊆ ℂ` when
they satisfy `SatisfiesCauchyRiemannAt u v z` at every `z ∈ Ω`. -/
def SatisfiesCauchyRiemannOn (u v : ℂ → ℝ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, SatisfiesCauchyRiemannAt u v z

/-- Unfolding lemma for `SatisfiesCauchyRiemannOn`. -/
theorem satisfiesCauchyRiemannOn_def (u v : ℂ → ℝ) (Ω : Set ℂ) :
    SatisfiesCauchyRiemannOn u v Ω = ∀ z ∈ Ω, SatisfiesCauchyRiemannAt u v z := by rfl

/-- Pointwise characterization of `SatisfiesCauchyRiemannOn` via `SatisfiesCauchyRiemannAt`. -/
theorem satisfiesCauchyRiemannOn_iff_forall {u v : ℂ → ℝ} {Ω : Set ℂ} :
    SatisfiesCauchyRiemannOn u v Ω ↔ ∀ z ∈ Ω, SatisfiesCauchyRiemannAt u v z := by rfl

/-- Characterization of `SatisfiesCauchyRiemannOn` expanded in directional Fréchet derivatives. -/
@[simp, grind =] theorem satisfiesCauchyRiemannOn_iff {u v : ℂ → ℝ} {Ω : Set ℂ} :
    SatisfiesCauchyRiemannOn u v Ω ↔
      ∀ z ∈ Ω, fderiv ℝ u z 1 = fderiv ℝ v z Complex.I ∧
        fderiv ℝ u z Complex.I = -fderiv ℝ v z 1 := by rfl

/-- If `u : ℂ → ℝ` is real-differentiable at `x + y * I`, then its partial derivative with respect
to the first Cartesian coordinate equals `fderiv ℝ u (x + y * I) 1`. -/
theorem deriv_re_coord_eq_fderiv_one {u : ℂ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (x + y * Complex.I)) :
    deriv (fun s : ℝ ↦ u (s + y * Complex.I)) x = fderiv ℝ u (x + y * Complex.I) 1 := by
  have hcoord : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  exact (hu.hasFDerivAt.comp_hasDerivAt x hcoord).deriv

/-- If `u : ℂ → ℝ` is real-differentiable at `x + y * I`, then its partial derivative with respect
to the second Cartesian coordinate equals `fderiv ℝ u (x + y * I) I`. -/
theorem deriv_im_coord_eq_fderiv_I {u : ℂ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (x + y * Complex.I)) :
    deriv (fun t : ℝ ↦ u (x + t * Complex.I)) y =
      fderiv ℝ u (x + y * Complex.I) Complex.I := by
  have hcoord : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) y :=
      (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
    simpa using hmul.const_add (x : ℂ)
  exact (hu.hasFDerivAt.comp_hasDerivAt y hcoord).deriv

/-- For real-differentiable functions `u, v : ℂ → ℝ` at `x + y * I`, `SatisfiesCauchyRiemannAt` is
equivalent to the classical Cartesian partial-derivative Cauchy-Riemann system
`∂u/∂x = ∂v/∂y` and `∂u/∂y = -∂v/∂x`. -/
theorem satisfiesCauchyRiemannAt_iff_partialDeriv {u v : ℂ → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (x + y * Complex.I))
    (hv : DifferentiableAt ℝ v (x + y * Complex.I)) :
    SatisfiesCauchyRiemannAt u v (x + y * Complex.I) ↔
      deriv (fun s : ℝ ↦ u (s + y * Complex.I)) x =
        deriv (fun t : ℝ ↦ v (x + t * Complex.I)) y ∧
      deriv (fun t : ℝ ↦ u (x + t * Complex.I)) y =
        -deriv (fun s : ℝ ↦ v (s + y * Complex.I)) x := by
  rw [satisfiesCauchyRiemannAt_iff, deriv_re_coord_eq_fderiv_one hu,
    deriv_im_coord_eq_fderiv_I hv, deriv_im_coord_eq_fderiv_I hu,
    deriv_re_coord_eq_fderiv_one hv]

/-- Real Fréchet derivative of `w ↦ (u w : ℂ) + (v w : ℂ) * I` from real differentiability of `u`
and `v`. -/
private lemma hasFDerivAt_re_im_add {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt (fun w : ℂ ↦ (u w : ℂ) + (v w : ℂ) * Complex.I)
      (Complex.ofRealCLM.comp (fderiv ℝ u z) +
        Complex.I • Complex.ofRealCLM.comp (fderiv ℝ v z)) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ (u w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ ↦ (v w : ℂ) * Complex.I)
      (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ v z)) z :=
    ((Complex.ofRealCLM.hasFDerivAt.comp z hv.hasFDerivAt).const_smul
      Complex.I).congr_of_eventuallyEq (.of_forall fun w ↦ by simp [mul_comm])
  exact h1.add h2

/-- Complex differentiability of `z ↦ (u z : ℂ) + (v z : ℂ) * I` at `z` is equivalent to real
differentiability of `u` and `v` at `z` together with `SatisfiesCauchyRiemannAt u v z`. -/
theorem differentiableAt_complex_re_im_iff_cauchyRiemann {u v : ℂ → ℝ} {z : ℂ} :
    DifferentiableAt ℂ (fun w : ℂ ↦ (u w : ℂ) + (v w : ℂ) * Complex.I) z ↔
      DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ v z ∧ SatisfiesCauchyRiemannAt u v z := by
  set F : ℂ → ℂ := fun w ↦ (u w : ℂ) + (v w : ℂ) * Complex.I
  constructor
  · intro hF
    have hF_real : DifferentiableAt ℝ F z := hF.restrictScalars ℝ
    have hu : DifferentiableAt ℝ u z := by
      have heq : u = Complex.reCLM ∘ F := funext fun w ↦ by simp [F]
      rw [heq]; exact Complex.reCLM.differentiableAt.comp z hF_real
    have hv : DifferentiableAt ℝ v z := by
      have heq : v = Complex.imCLM ∘ F := funext fun w ↦ by simp [F]
      rw [heq]; exact Complex.imCLM.differentiableAt.comp z hF_real
    have hdf := (hasFDerivAt_re_im_add hu hv).fderiv
    have hcrF := (differentiableAt_complex_iff_differentiableAt_real.mp hF).2
    rw [hdf, Complex.ext_iff] at hcrF
    simp only [add_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_apply, smul_eq_mul,
      add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, one_mul, zero_sub, mul_zero,
      sub_self, add_zero, add_im, mul_im, zero_add] at hcrF
    exact ⟨hu, hv, hcrF.2.symm, by linarith [hcrF.1]⟩
  · rintro ⟨hu, hv, hcr1, hcr2⟩
    have hdf := hasFDerivAt_re_im_add hu hv
    rw [differentiableAt_complex_iff_differentiableAt_real]
    refine ⟨hdf.differentiableAt, ?_⟩
    rw [hdf.fderiv, Complex.ext_iff]
    simp [hcr1, hcr2]

/-- A function `f : ℂ → ℂ` is complex-differentiable at `z` if and only if its real and imaginary
parts are real-differentiable at `z` and satisfy the Cauchy-Riemann equations at `z`. -/
theorem differentiableAt_complex_iff_cauchyRiemann {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔
      DifferentiableAt ℝ (fun w ↦ (f w).re) z ∧
        DifferentiableAt ℝ (fun w ↦ (f w).im) z ∧
        SatisfiesCauchyRiemannAt (fun w ↦ (f w).re) (fun w ↦ (f w).im) z := by
  have hf_eq : f = fun w : ℂ ↦ ((f w).re : ℂ) + ((f w).im : ℂ) * Complex.I :=
    funext fun w ↦ (Complex.re_add_im (f w)).symm
  conv_lhs => rw [hf_eq]
  exact differentiableAt_complex_re_im_iff_cauchyRiemann

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω`, then its real and imaginary parts
satisfy the Cauchy-Riemann equations throughout `Ω`. -/
theorem satisfiesCauchyRiemannOn_re_im_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    SatisfiesCauchyRiemannOn (fun z ↦ (f z).re) (fun z ↦ (f z).im) Ω :=
  fun _ hz ↦ (differentiableAt_complex_iff_cauchyRiemann.mp
    (hf.differentiableAt (hΩ.mem_nhds hz))).2.2

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω`, then its real part is harmonic on
`Ω`. -/
theorem harmonicOnNhd_re_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (f z).re) Ω :=
  fun z hz ↦ ((hf.analyticOnNhd hΩ) z hz).harmonicAt_re

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω`, then the Laplacian of its real
part vanishes at every point of `Ω`. -/
theorem laplacian_re_eq_zero_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∀ z ∈ Ω, Δ (fun w ↦ (f w).re) z = 0 :=
  fun z hz ↦ (harmonicOnNhd_re_of_differentiableOn hΩ hf z hz).2.self_of_nhds

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω`, then its imaginary part is
harmonic on `Ω`. -/
theorem harmonicOnNhd_im_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (f z).im) Ω :=
  fun z hz ↦ ((hf.analyticOnNhd hΩ) z hz).harmonicAt_im

/-- If `f : ℂ → ℂ` is complex-differentiable on an open set `Ω`, then the Laplacian of its
imaginary part vanishes at every point of `Ω`. -/
theorem laplacian_im_eq_zero_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ∀ z ∈ Ω, Δ (fun w ↦ (f w).im) z = 0 :=
  fun z hz ↦ (harmonicOnNhd_im_of_differentiableOn hΩ hf z hz).2.self_of_nhds

/-- Helper expressing the directional second iterated Fréchet derivative of a `C²` function `g` at
`w` as the directional derivative of `ζ ↦ fderiv ℝ g ζ e₂` along `e₁`. -/
private lemma iteratedFDeriv_two_eq_fderiv_apply {g : ℂ → ℝ} {w : ℂ}
    (hg : ContDiffAt ℝ 2 g w) (e₁ e₂ : ℂ) :
    iteratedFDeriv ℝ 2 g w ![e₁, e₂] = fderiv ℝ (fun ζ ↦ fderiv ℝ g ζ e₂) w e₁ := by
  rw [fderiv_clm_apply (by fun_prop) (by fun_prop)]
  simp [iteratedFDeriv_two_apply]

/-- Direct `C²` derivation of harmonicity from the Cauchy-Riemann equations via symmetry of mixed
second Fréchet derivatives: if `u, v : ℂ → ℝ` are `C²` on an open set `Ω` and satisfy the
Cauchy-Riemann equations on `Ω`, then `u` is harmonic on `Ω`. -/
theorem harmonicOnNhd_fst_of_contDiffOn_satisfiesCauchyRiemannOn {u v : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hcr : SatisfiesCauchyRiemannOn u v Ω) :
    InnerProductSpace.HarmonicOnNhd u Ω := by
  intro z hz
  have hΩz : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
  refine ⟨hu.contDiffAt hΩz, ?_⟩
  filter_upwards [hΩz] with w hw
  have hΩw : Ω ∈ 𝓝 w := hΩ.mem_nhds hw
  have huw : ContDiffAt ℝ 2 u w := hu.contDiffAt hΩw
  have hvw : ContDiffAt ℝ 2 v w := hv.contDiffAt hΩw
  have heq1 : (fun ζ ↦ fderiv ℝ u ζ 1) =ᶠ[𝓝 w] fun ζ ↦ fderiv ℝ v ζ Complex.I :=
    Filter.eventually_of_mem hΩw fun ζ hζ ↦ (hcr ζ hζ).1
  have heq2 : (fun ζ ↦ fderiv ℝ u ζ Complex.I) =ᶠ[𝓝 w] fun ζ ↦ -fderiv ℝ v ζ 1 :=
    Filter.eventually_of_mem hΩw fun ζ hζ ↦ (hcr ζ hζ).2
  have hxx : iteratedFDeriv ℝ 2 u w ![1, 1] = iteratedFDeriv ℝ 2 v w ![1, Complex.I] := by
    rw [iteratedFDeriv_two_eq_fderiv_apply huw 1 1, heq1.fderiv_eq,
      ← iteratedFDeriv_two_eq_fderiv_apply hvw 1 Complex.I]
  have hyy : iteratedFDeriv ℝ 2 u w ![Complex.I, Complex.I] =
      -iteratedFDeriv ℝ 2 v w ![Complex.I, 1] := by
    have hneg : fderiv ℝ (fun ζ ↦ -fderiv ℝ v ζ 1) w Complex.I =
        -fderiv ℝ (fun ζ ↦ fderiv ℝ v ζ 1) w Complex.I := by
      change fderiv ℝ (-(fun ζ ↦ fderiv ℝ v ζ 1)) w Complex.I = _
      rw [fderiv_neg]; rfl
    rw [iteratedFDeriv_two_eq_fderiv_apply huw Complex.I Complex.I, heq2.fderiv_eq, hneg,
      ← iteratedFDeriv_two_eq_fderiv_apply hvw Complex.I 1]
  have hsymm : iteratedFDeriv ℝ 2 v w ![1, Complex.I] =
      iteratedFDeriv ℝ 2 v w ![Complex.I, 1] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact hvw.isSymmSndFDerivAt (by simp) 1 Complex.I
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane u) w, hxx, hyy, hsymm, add_neg_cancel]
  rfl

/-- If `u, v : ℂ → ℝ` are `C²` on an open set `Ω` and satisfy the Cauchy-Riemann equations on `Ω`,
then both `u` and `v` are harmonic on `Ω`. -/
theorem harmonicOnNhd_of_contDiffOn_satisfiesCauchyRiemannOn {u v : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hcr : SatisfiesCauchyRiemannOn u v Ω) :
    InnerProductSpace.HarmonicOnNhd u Ω ∧ InnerProductSpace.HarmonicOnNhd v Ω := by
  refine ⟨harmonicOnNhd_fst_of_contDiffOn_satisfiesCauchyRiemannOn hΩ hu hv hcr, ?_⟩
  refine harmonicOnNhd_fst_of_contDiffOn_satisfiesCauchyRiemannOn hΩ hv hu.neg fun z hz ↦ ?_
  have h := hcr z hz
  rw [satisfiesCauchyRiemannAt_iff]
  change fderiv ℝ v z 1 = fderiv ℝ (-u) z Complex.I ∧
    fderiv ℝ v z Complex.I = -fderiv ℝ (-u) z 1
  rw [fderiv_neg]
  simp [h.1, h.2]

/-- The quadratic harmonic polynomial `u(x + iy) = x² - y²` on `ℂ`. -/
def quadDiffHarmonic (z : ℂ) : ℝ := z.re ^ 2 - z.im ^ 2

/-- Unfolding lemma for `quadDiffHarmonic`. -/
theorem quadDiffHarmonic_def (z : ℂ) : quadDiffHarmonic z = z.re ^ 2 - z.im ^ 2 := by rfl

/-- Evaluation simp lemma for `quadDiffHarmonic`. -/
@[simp, grind =] theorem quadDiffHarmonic_apply (z : ℂ) :
    quadDiffHarmonic z = z.re ^ 2 - z.im ^ 2 := by rfl

/-- The harmonic conjugate `v(x + iy) = 2xy` of `quadDiffHarmonic` on `ℂ`. -/
def quadConjHarmonic (z : ℂ) : ℝ := 2 * z.re * z.im

/-- Unfolding lemma for `quadConjHarmonic`. -/
theorem quadConjHarmonic_def (z : ℂ) : quadConjHarmonic z = 2 * z.re * z.im := by rfl

/-- Evaluation simp lemma for `quadConjHarmonic`. -/
@[simp, grind =] theorem quadConjHarmonic_apply (z : ℂ) :
    quadConjHarmonic z = 2 * z.re * z.im := by rfl

/-- The complex squaring map `z ↦ z²` is entire, with real part `quadDiffHarmonic` and imaginary
part `quadConjHarmonic`. -/
theorem differentiable_sq_complex_and_re_im :
    Differentiable ℂ (fun z : ℂ ↦ z ^ 2) ∧
      ∀ z : ℂ, (z ^ 2).re = quadDiffHarmonic z ∧ (z ^ 2).im = quadConjHarmonic z :=
  ⟨differentiable_id.pow 2, fun z ↦
    ⟨by simp [quadDiffHarmonic, sq], by simp [quadConjHarmonic, sq]; ring⟩⟩

/-- The quadratic polynomial `quadDiffHarmonic` (`x² - y²`) is harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_quadDiffHarmonic :
    InnerProductSpace.HarmonicOnNhd quadDiffHarmonic Set.univ := by
  obtain ⟨hsq, hre_im⟩ := differentiable_sq_complex_and_re_im
  have heq : quadDiffHarmonic = fun z : ℂ ↦ (z ^ 2).re := funext fun z ↦ (hre_im z).1.symm
  rw [heq]
  exact harmonicOnNhd_re_of_differentiableOn isOpen_univ hsq.differentiableOn

/-- The Laplacian of `quadDiffHarmonic` vanishes everywhere on `ℂ`. -/
theorem laplacian_quadDiffHarmonic (z : ℂ) : Δ quadDiffHarmonic z = 0 :=
  (harmonicOnNhd_quadDiffHarmonic z (mem_univ z)).2.self_of_nhds

/-- The conjugate polynomial `quadConjHarmonic` (`2xy`) is real-differentiable on `ℂ`. -/
theorem differentiable_quadConjHarmonic : Differentiable ℝ quadConjHarmonic := by
  obtain ⟨hsq, hre_im⟩ := differentiable_sq_complex_and_re_im
  have heq : quadConjHarmonic = Complex.imCLM ∘ fun z : ℂ ↦ z ^ 2 :=
    funext fun z ↦ (hre_im z).2.symm
  rw [heq]
  exact Complex.imCLM.differentiable.comp (hsq.restrictScalars ℝ)

/-- The polynomials `quadDiffHarmonic` (`x² - y²`) and `quadConjHarmonic` (`2xy`) satisfy the
Cauchy-Riemann equations on all of `ℂ`. -/
theorem satisfiesCauchyRiemannOn_quadDiffHarmonic_quadConjHarmonic :
    SatisfiesCauchyRiemannOn quadDiffHarmonic quadConjHarmonic Set.univ := by
  obtain ⟨hsq, hre_im⟩ := differentiable_sq_complex_and_re_im
  have hre : quadDiffHarmonic = fun z : ℂ ↦ (z ^ 2).re := funext fun z ↦ (hre_im z).1.symm
  have him : quadConjHarmonic = fun z : ℂ ↦ (z ^ 2).im := funext fun z ↦ (hre_im z).2.symm
  rw [hre, him]
  exact satisfiesCauchyRiemannOn_re_im_of_differentiableOn isOpen_univ hsq.differentiableOn

/-- The quadratic harmonic polynomial `quadDiffHarmonic` (`x² - y²`) admits a global
real-differentiable harmonic conjugate on `ℂ` and is the real part of an entire holomorphic
function (`z ↦ z²`). -/
theorem exists_harmonicConjugate_quadDiffHarmonic :
    (∃ v : ℂ → ℝ, Differentiable ℝ v ∧ SatisfiesCauchyRiemannOn quadDiffHarmonic v Set.univ) ∧
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z : ℂ, (F z).re = quadDiffHarmonic z :=
  ⟨⟨quadConjHarmonic, differentiable_quadConjHarmonic,
      satisfiesCauchyRiemannOn_quadDiffHarmonic_quadConjHarmonic⟩,
    ⟨fun z ↦ z ^ 2, differentiable_sq_complex_and_re_im.1,
      fun z ↦ (differentiable_sq_complex_and_re_im.2 z).1⟩⟩

/-- Viewed as a `ℂ`-valued map `z ↦ (quadDiffHarmonic z : ℂ)`, `x² - y²` is harmonic on `ℂ`. -/
theorem harmonicOnNhd_ofReal_quadDiffHarmonic :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ (quadDiffHarmonic z : ℂ)) Set.univ :=
  harmonicOnNhd_quadDiffHarmonic.comp_CLM Complex.ofRealCLM

/-- Directional Fréchet derivatives of `quadDiffHarmonic` along `1` and `I`. -/
private lemma fderiv_quadDiffHarmonic_one_and_I (z : ℂ) :
    fderiv ℝ quadDiffHarmonic z 1 = 2 * z.re ∧
      fderiv ℝ quadDiffHarmonic z Complex.I = -2 * z.im := by
  have hdiff : DifferentiableAt ℝ quadDiffHarmonic z :=
    (harmonicOnNhd_quadDiffHarmonic z (mem_univ z)).1.differentiableAt two_ne_zero
  have hz : z.re + z.im * Complex.I = z := Complex.re_add_im z
  have hdiff' : DifferentiableAt ℝ quadDiffHarmonic (z.re + z.im * Complex.I) := by rwa [hz]
  have h1 := deriv_re_coord_eq_fderiv_one hdiff'
  have hI := deriv_im_coord_eq_fderiv_I hdiff'
  rw [hz] at h1 hI
  have hd1 : HasDerivAt (fun s : ℝ ↦ quadDiffHarmonic (s + z.im * Complex.I)) (2 * z.re) z.re := by
    have heq : (fun s : ℝ ↦ quadDiffHarmonic (s + z.im * Complex.I)) =
        fun s : ℝ ↦ s ^ 2 - z.im ^ 2 := funext fun s ↦ by simp [quadDiffHarmonic]
    rw [heq]
    simpa using (hasDerivAt_pow 2 z.re).sub_const (z.im ^ 2)
  have hdI : HasDerivAt (fun t : ℝ ↦ quadDiffHarmonic (z.re + t * Complex.I))
      (-2 * z.im) z.im := by
    have heq : (fun t : ℝ ↦ quadDiffHarmonic (z.re + t * Complex.I)) =
        fun t : ℝ ↦ z.re ^ 2 - t ^ 2 := funext fun t ↦ by simp [quadDiffHarmonic]
    rw [heq]
    convert (hasDerivAt_const z.im (z.re ^ 2)).sub (hasDerivAt_pow 2 z.im) using 1
    ring
  exact ⟨h1.symm.trans hd1.deriv, hI.symm.trans hdI.deriv⟩

/-- At every nonzero point `z ≠ 0`, the complex-valued harmonic function
`w ↦ (quadDiffHarmonic w : ℂ)` is not complex-differentiable. -/
theorem not_differentiableAt_ofReal_quadDiffHarmonic {z : ℂ} (hz : z ≠ 0) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ (quadDiffHarmonic w : ℂ)) z := by
  intro hdiff
  have hcr := (differentiableAt_complex_iff_cauchyRiemann.mp hdiff).2.2
  have h0 : fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) z = 0 := fderiv_const_apply 0
  simp only [ofReal_re, ofReal_im, satisfiesCauchyRiemannAt_iff, h0, zero_apply, neg_zero] at hcr
  obtain ⟨hd1, hdI⟩ := fderiv_quadDiffHarmonic_one_and_I z
  apply hz
  apply Complex.ext <;> simp only [zero_re, zero_im] <;> linarith [hcr.1, hcr.2, hd1, hdI]

/-- On every nonempty open set `U ⊆ ℂ`, the complex-valued harmonic function
`w ↦ (quadDiffHarmonic w : ℂ)` fails to be holomorphic (`DifferentiableOn ℂ`). -/
theorem not_differentiableOn_ofReal_quadDiffHarmonic {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ DifferentiableOn ℂ (fun w : ℂ ↦ (quadDiffHarmonic w : ℂ)) U := by
  intro hdiff
  obtain ⟨z₀, hz₀⟩ := hne
  by_cases hz : z₀ = 0
  · subst hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hz₀
    have hw_mem : ((ε / 2 : ℝ) : ℂ) ∈ U := hball (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith)
    have hw_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
    exact not_differentiableAt_ofReal_quadDiffHarmonic hw_ne
      (hdiff.differentiableAt (hU.mem_nhds hw_mem))
  · exact not_differentiableAt_ofReal_quadDiffHarmonic hz
      (hdiff.differentiableAt (hU.mem_nhds hz₀))

/-- Complex conjugation `starRingEnd ℂ` is harmonic everywhere on `ℂ`. -/
theorem harmonicOnNhd_conj_univ :
    InnerProductSpace.HarmonicOnNhd (starRingEnd ℂ) Set.univ :=
  fun _ _ ↦ (analyticAt_id (𝕜 := ℂ)).harmonicAt_conj

/-- Complex conjugation `starRingEnd ℂ` is nowhere complex-differentiable on `ℂ`. -/
theorem not_differentiableAt_conj (z : ℂ) :
    ¬ DifferentiableAt ℂ (starRingEnd ℂ) z := by
  intro hdiff
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hdiff).2
  change fderiv ℝ (⇑Complex.conjCLE) z Complex.I =
    Complex.I • fderiv ℝ (⇑Complex.conjCLE) z 1 at hcr
  rw [Complex.conjCLE.fderiv] at hcr
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, smul_eq_mul, mul_one,
    conj_I] at hcr
  have hzero : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr hcr.symm
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hzero

/-- The logarithmic potential `z ↦ log ‖z‖` on `ℂ`. -/
def logNormHarmonic (z : ℂ) : ℝ := Real.log ‖z‖

/-- Unfolding lemma for `logNormHarmonic`. -/
theorem logNormHarmonic_def (z : ℂ) : logNormHarmonic z = Real.log ‖z‖ := by rfl

/-- Evaluation simp lemma for `logNormHarmonic`. -/
@[simp, grind =] theorem logNormHarmonic_apply (z : ℂ) : logNormHarmonic z = Real.log ‖z‖ := by rfl

/-- The logarithmic potential `logNormHarmonic` is harmonic on the punctured plane `ℂ \ {0}`. -/
theorem harmonicOnNhd_logNormHarmonic :
    InnerProductSpace.HarmonicOnNhd logNormHarmonic ({0}ᶜ) :=
  fun _ hz ↦ (analyticAt_id (𝕜 := ℂ)).harmonicAt_log_norm hz

/-- The Laplacian of `logNormHarmonic` vanishes at every nonzero complex number. -/
theorem laplacian_logNormHarmonic {z : ℂ} (hz : z ≠ 0) : Δ logNormHarmonic z = 0 :=
  (harmonicOnNhd_logNormHarmonic z hz).2.self_of_nhds

/-- On the multiply-connected punctured plane `ℂ \ {0}`, the real-valued harmonic function
`logNormHarmonic` (`z ↦ log ‖z‖`) is not the real part of any holomorphic function. -/
theorem not_exists_holomorphic_re_eq_logNormHarmonic :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F ({0}ᶜ) ∧
        ∀ z : ℂ, z ≠ 0 → (F z).re = logNormHarmonic z := by
  rintro ⟨F, hF, hre⟩
  let G : ℂ → ℂ := fun w ↦ F (Complex.exp w) - w
  have hG_diff : Differentiable ℂ G := fun w ↦
    ((hF.differentiableAt (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero w))).comp w
      Complex.differentiable_exp.differentiableAt).sub differentiableAt_id
  have hG_re : ∀ w : ℂ, (G w).re = 0 := fun w ↦ by
    simp [G, hre (Complex.exp w) (Complex.exp_ne_zero w), Complex.norm_exp, Real.log_exp]
  have hG_deriv : ∀ w : ℂ, deriv G w = 0 := by
    intro w
    obtain ⟨hre_d, him_d, hcr⟩ := differentiableAt_complex_iff_cauchyRiemann.mp (hG_diff w)
    have hre_zero : (fun z : ℂ ↦ (G z).re) = fun _ ↦ 0 := funext hG_re
    have h0 : fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) w = 0 := fderiv_const_apply 0
    rw [hre_zero, satisfiesCauchyRiemannAt_iff, h0] at hcr
    simp only [zero_apply] at hcr
    have him1 : fderiv ℝ (fun z : ℂ ↦ (G z).im) w 1 = 0 := by linarith [hcr.2]
    have hcrG := (differentiableAt_complex_iff_differentiableAt_real.mp (hG_diff w)).2
    rw [complexOfReal_deriv ((hG_diff w).restrictScalars (𝕜 := ℝ)) hcrG]
    have hG_eq : G = fun z : ℂ ↦ ((G z).re : ℂ) + ((G z).im : ℂ) * Complex.I :=
      funext fun z ↦ (Complex.re_add_im (G z)).symm
    have hdf := (hasFDerivAt_re_im_add hre_d him_d).fderiv
    rw [← hG_eq] at hdf
    rw [hdf]
    simp [hre_zero, h0, him1]
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * (2 * Real.pi * Complex.I)
  have hγ_deriv : ∀ t : ℝ, deriv (G ∘ γ) t = 0 := fun t ↦ by
    have hγt : HasDerivAt γ (2 * Real.pi * Complex.I) t := by
      simpa [γ] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (2 * Real.pi * Complex.I)
    rw [((hG_diff (γ t)).hasDerivAt.comp t hγt).deriv, hG_deriv (γ t), zero_mul]
  have hγ_diff : Differentiable ℝ (G ∘ γ) := fun t ↦
    ((hG_diff (γ t)).restrictScalars (𝕜 := ℝ)).comp t (by dsimp [γ]; fun_prop)
  have hconst := is_const_of_deriv_eq_zero hγ_diff hγ_deriv 1 0
  simp only [Function.comp_apply, γ, ofReal_one, one_mul, ofReal_zero, zero_mul, G,
    Complex.exp_two_pi_mul_I, Complex.exp_zero, sub_zero] at hconst
  have hperiod : (2 : ℂ) * Real.pi * Complex.I = 0 :=
    sub_eq_zero.mp (by linear_combination -hconst)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero hperiod

/-- On the punctured plane `ℂ \ {0}`, there is no real-differentiable function `v : ℂ → ℝ`
satisfying the Cauchy-Riemann equations alongside `logNormHarmonic`. -/
theorem not_exists_cauchyRiemann_logNormHarmonic :
    ¬ ∃ v : ℂ → ℝ, DifferentiableOn ℝ v ({0}ᶜ) ∧
        SatisfiesCauchyRiemannOn logNormHarmonic v ({0}ᶜ) := by
  rintro ⟨v, hv, hcr⟩
  apply not_exists_holomorphic_re_eq_logNormHarmonic
  refine ⟨fun z ↦ (logNormHarmonic z : ℂ) + (v z : ℂ) * Complex.I, ?_, fun z _ ↦ by simp⟩
  intro z hz
  exact (differentiableAt_complex_re_im_iff_cauchyRiemann.mpr
    ⟨(harmonicOnNhd_logNormHarmonic z hz).1.differentiableAt two_ne_zero,
      hv.differentiableAt (isOpen_compl_singleton.mem_nhds hz), hcr z hz⟩).differentiableWithinAt

/-- Simply-connected contrast on open discs: every real-valued harmonic function on
`Metric.ball c R` is the real part of a holomorphic (analytic) function `F` whose imaginary part
satisfies the Cauchy-Riemann equations alongside `u` on the disc. -/
theorem exists_holomorphic_re_eq_on_ball {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball c R) ∧
      DifferentiableOn ℂ F (Metric.ball c R) ∧
      Set.EqOn (fun z ↦ (F z).re) u (Metric.ball c R) ∧
      SatisfiesCauchyRiemannOn u (fun z ↦ (F z).im) (Metric.ball c R) := by
  obtain ⟨F, hFa, hFeq⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hFd : DifferentiableOn ℂ F (Metric.ball c R) := hFa.differentiableOn
  refine ⟨F, hFa, hFd, hFeq, fun z hz ↦ ?_⟩
  have hcr := satisfiesCauchyRiemannOn_re_im_of_differentiableOn isOpen_ball hFd z hz
  have hev : (fun w ↦ (F w).re) =ᶠ[𝓝 z] u :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hFeq hw
  rwa [satisfiesCauchyRiemannAt_iff, ← hev.fderiv_eq]

/-- Simply-connected contrast on all of `ℂ`: every real-valued function harmonic on `ℂ` is the real
part of an entire holomorphic function whose imaginary part satisfies the Cauchy-Riemann equations
globally. -/
theorem exists_holomorphic_re_eq_on_univ {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Set.univ) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      Differentiable ℂ F ∧
      (fun z ↦ (F z).re) = u ∧
      SatisfiesCauchyRiemannOn u (fun z ↦ (F z).im) Set.univ := by
  obtain ⟨F, hFa, hFeq⟩ := hu.exists_analyticOnNhd_univ_re_eq
  have hFd : Differentiable ℂ F := fun z ↦ (hFa z (mem_univ z)).differentiableAt
  refine ⟨F, hFa, hFd, hFeq, ?_⟩
  rw [← hFeq]
  exact satisfiesCauchyRiemannOn_re_im_of_differentiableOn isOpen_univ hFd.differentiableOn

/-! ## Mean Value Property in `ℝ^n` and `ℝ^2` and Radial Constancy -/

/-- Nontriviality of `EuclideanSpace ℝ (Fin n)` for `n ≠ 0`. -/
private lemma nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [Nat.pos_of_ne_zero (NeZero.ne n)])

/-- **Spherical mean value property in `ℝ^n`.** If `u` is harmonic on
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) and `closedBall x₀ r ⊆ Ω` (`0 < r`), then the spherical
average of `u` over the sphere of radius `r` centered at `x₀` equals `u x₀`. -/
theorem sphericalMeanValue_euclidean {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ Ω) :
    ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin n))) ∂MeasureTheory.volume.toSphere = u x₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  exact (hu.mono hball).average_toSphere_eq hr.le

/-- **Solid-ball mean value property in `ℝ^n`.** If `u` is harmonic on
`Ω ⊆ EuclideanSpace ℝ (Fin n)` and `closedBall x₀ r ⊆ Ω` (`0 < r`), then the average of `u` over
`ball x₀ r` equals `u x₀`. -/
theorem ballMeanValue_euclidean {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ Ω) :
    ⨍ y in Metric.ball x₀ r, u y = u x₀ :=
  (hu.mono hball).setAverage_ball_eq hr

/-- **Radial constancy of the spherical average.** For `u` harmonic on an open set `Ω ⊆ ℝ^n`
(`n ≠ 0`) containing `closedBall x₀ r` (`0 < r`), the radial derivative of the spherical average
`s ↦ ⨍ θ ∈ S^{n-1}, u (x₀ + s • θ)` vanishes at `r`. -/
theorem hasDerivAt_sphericalMeanValue_euclidean {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hΩ : IsOpen Ω) (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ Ω) :
    HasDerivAt
      (fun s : ℝ ↦ ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (x₀ + s • (θ : EuclideanSpace ℝ (Fin n))) ∂MeasureTheory.volume.toSphere) 0 r := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall x₀ r).exists_thickening_subset_open hΩ hball
  rw [thickening_closedBall hε hr.le] at hthick
  have hmem : Set.Ioo 0 (ε + r) ∈ 𝓝 r := Ioo_mem_nhds hr (lt_add_of_pos_left r hε)
  refine (hasDerivAt_const r (u x₀)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with s hs
  exact sphericalMeanValue_euclidean hu hs.1 ((closedBall_subset_ball hs.2).trans hthick)

/-- **Planar circle-average mean value property on `ℂ`.** If `u : ℂ → ℝ` is harmonic on `Ω` and
`closedBall z₀ r ⊆ Ω` (`0 < r`), then `Real.circleAverage u z₀ r = u z₀`. -/
theorem circleAverage_eq_of_harmonicOnNhd {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ Ω) :
    Real.circleAverage u z₀ r = u z₀ :=
  (hu.mono (by rwa [abs_of_pos hr])).circleAverage_eq

/-- **Planar angular-integral mean value property on `ℂ`.** If `u : ℂ → ℝ` is harmonic on `Ω` and
`closedBall z₀ r ⊆ Ω` (`0 < r`), then `(2π)⁻¹ ∫_0^{2π} u(z₀ + r e^{iθ}) dθ = u(z₀)`. -/
theorem integral_angle_eq_of_harmonicOnNhd {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ Ω) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      u (z₀ + r * Complex.exp (θ * Complex.I)) = u z₀ := by
  simpa [Real.circleAverage_def, circleMap] using circleAverage_eq_of_harmonicOnNhd hu hr hball

/-- **Radial constancy of the planar circle average.** For `u : ℂ → ℝ` harmonic on an open set `Ω`
containing `closedBall z₀ r` (`0 < r`), the radial derivative of `s ↦ Real.circleAverage u z₀ s`
at `r` is zero. -/
theorem hasDerivAt_circleAverage_of_harmonicOnNhd {Ω : Set ℂ} {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ Ω) :
    HasDerivAt (fun s : ℝ ↦ Real.circleAverage u z₀ s) 0 r := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall z₀ r).exists_thickening_subset_open hΩ hball
  rw [thickening_closedBall hε hr.le] at hthick
  have hmem : Set.Ioo 0 (ε + r) ∈ 𝓝 r := Ioo_mem_nhds hr (lt_add_of_pos_left r hε)
  refine (hasDerivAt_const r (u z₀)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with s hs
  exact circleAverage_eq_of_harmonicOnNhd hu hs.1 ((closedBall_subset_ball hs.2).trans hthick)

/-- **Planar angular-integral mean value property on `EuclideanSpace ℝ (Fin 2)`.** If `u` is
harmonic on `Ω ⊆ ℝ²` and `closedBall p₀ r ⊆ Ω` (`0 < r`), then
`(2π)⁻¹ ∫_0^{2π} u(p₀ + r (cos θ, sin θ)) dθ = u(p₀)`. -/
theorem integral_angle_eq_of_harmonicOnNhd_euclideanTwo
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall p₀ r ⊆ Ω) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      u (p₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = u p₀ := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hu_c : InnerProductSpace.HarmonicOnNhd (u ∘ e) (e ⁻¹' Ω) :=
    (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).mpr hu
  have hball_c : Metric.closedBall (e.symm p₀) r ⊆ e ⁻¹' Ω := fun z hz ↦ by
    rw [mem_closedBall, ← e.dist_map, e.apply_symm_apply] at hz; exact hball hz
  have hmain := integral_angle_eq_of_harmonicOnNhd hu_c hr hball_c
  simp only [Function.comp_apply, e.apply_symm_apply] at hmain
  convert hmain using 2
  refine intervalIntegral.integral_congr fun θ _ ↦ congrArg u ?_
  ext i
  fin_cases i <;>
    simp [e, Complex.orthonormalBasisOneI, Complex.exp_ofReal_mul_I,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Angular orthogonality of cosines: for every integer mode `n ≥ 1` and angle `θ : ℝ`,
`∫_0^{2π} cos(n(θ - φ)) dφ = 0`. -/
theorem integral_cos_nat_mul_sub_eq_zero {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * (θ - φ)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  let F : ℝ → ℝ := fun φ ↦ -((n : ℝ)⁻¹ * Real.sin ((n : ℝ) * (θ - φ)))
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos ((n : ℝ) * (θ - φ))) φ := by
    intro φ _
    have hsub : HasDerivAt (fun t : ℝ ↦ θ - t) (0 - 1) φ :=
      (hasDerivAt_const φ θ).sub (hasDerivAt_id φ)
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (θ - t)) (-(n : ℝ)) φ :=
      (hsub.const_mul (n : ℝ)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * (θ - t)))
        (Real.cos ((n : ℝ) * (θ - φ)) * -(n : ℝ)) φ := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin ((n : ℝ) * (θ - φ))).comp φ hlin
    refine ((hsin.const_mul (n : ℝ)⁻¹).neg).congr_deriv ?_
    field_simp [hn0]
  have hint : IntervalIntegrable (fun φ : ℝ ↦ Real.cos ((n : ℝ) * (θ - φ)))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun φ : ℝ ↦ Real.cos ((n : ℝ) * (θ - φ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin ((n : ℝ) * (θ - 2 * Real.pi)) = Real.sin ((n : ℝ) * θ) := by
    rw [show (n : ℝ) * (θ - 2 * Real.pi) = (n : ℝ) * θ - n * (2 * Real.pi) by ring]
    exact Real.sin_periodic.sub_nat_mul_eq n
  simp [F, hper]

/-- Angular orthogonality of sines: for every integer mode `n ≥ 1` and angle `θ : ℝ`,
`∫_0^{2π} sin(n(θ - φ)) dφ = 0`. -/
theorem integral_sin_nat_mul_sub_eq_zero {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * (θ - φ)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  let G : ℝ → ℝ := fun φ ↦ (n : ℝ)⁻¹ * Real.cos ((n : ℝ) * (θ - φ))
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt G (Real.sin ((n : ℝ) * (θ - φ))) φ := by
    intro φ _
    have hsub : HasDerivAt (fun t : ℝ ↦ θ - t) (0 - 1) φ :=
      (hasDerivAt_const φ θ).sub (hasDerivAt_id φ)
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (θ - t)) (-(n : ℝ)) φ :=
      (hsub.const_mul (n : ℝ)).congr_deriv (by ring)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * (θ - t)))
        (-Real.sin ((n : ℝ) * (θ - φ)) * -(n : ℝ)) φ := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos ((n : ℝ) * (θ - φ))).comp φ hlin
    refine (hcos.const_mul (n : ℝ)⁻¹).congr_deriv ?_
    field_simp [hn0]
  have hint : IntervalIntegrable (fun φ : ℝ ↦ Real.sin ((n : ℝ) * (θ - φ)))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun φ : ℝ ↦ Real.sin ((n : ℝ) * (θ - φ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.cos ((n : ℝ) * (θ - 2 * Real.pi)) = Real.cos ((n : ℝ) * θ) := by
    rw [show (n : ℝ) * (θ - 2 * Real.pi) = (n : ℝ) * θ - n * (2 * Real.pi) by ring]
    exact Real.cos_periodic.sub_nat_mul_eq n
  simp [G, hper]

/-- Polar-coordinate expression of the planar Poisson kernel: for `0 ≤ r < R`,
`poissonKernel c (c + r e^{iθ}) (circleMap c R φ)` equals
`(R² - r²) / (R² - 2 r R cos(θ - φ) + r²)`. -/
theorem poissonKernel_polar_eq (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (θ φ : ℝ) :
    poissonKernel c (c + r * Complex.exp (θ * Complex.I)) (circleMap c R φ) =
      (R ^ 2 - r ^ 2) / (R ^ 2 - 2 * r * R * Real.cos (θ - φ) + r ^ 2) := by
  have hR : 0 < R := hr.trans_lt hrR
  rw [poissonKernel_def, circleMap]
  simp only [add_sub_cancel_left]
  have hn1 : ‖(R : ℂ) * Complex.exp (φ * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hR.le]
  have hn2 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr]
  have hdenom : ‖(R : ℂ) * Complex.exp (φ * Complex.I) -
      (r : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 =
      R ^ 2 - 2 * r * R * Real.cos (θ - φ) + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.exp_ofReal_mul_I, sub_re, mul_re, ofReal_re, ofReal_im, I_re, mul_zero,
      sub_zero, add_re, I_im, mul_one, zero_add, sub_im, mul_im, add_im, Real.cos_sub]
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ + r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hn1, hn2, hdenom]

/-- **Unit circle average of the Poisson kernel.** For every interior point `w ∈ Metric.ball c R`,
the circle average of `poissonKernel c w` on `sphere c R` equals `1`. -/
theorem circleAverage_poissonKernel_eq_one {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) :
    Real.circleAverage (poissonKernel c w) c R = 1 :=
  TauCeti.circleAverage_poissonKernel (by rwa [abs_of_pos (pos_of_mem_ball hw)])

/-- **Arc-length integral of the Poisson kernel.** For every `w ∈ Metric.ball c R`, integrating
`poissonKernel c w` with respect to circular arc length `R dφ` over `[0, 2π]` yields the
circumference `2πR` of `∂B_R`. -/
theorem arcLength_integral_poissonKernel_eq {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) :
    R * ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel c w (circleMap c R φ) =
      2 * Real.pi * R := by
  have havg := circleAverage_poissonKernel_eq_one hw
  rw [Real.circleAverage_def, smul_eq_mul] at havg
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel c w (circleMap c R φ) =
      2 * Real.pi := by
    calc ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel c w (circleMap c R φ)
      _ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), poissonKernel c w (circleMap c R φ)) := by
          field_simp [h2pi]
      _ = 2 * Real.pi := by rw [havg, mul_one]
  rw [hint, mul_comm]

/-- **Polar-coordinate arc-length integral of the Poisson kernel.** For `0 ≤ r < R` and `θ : ℝ`,
`R ∫_0^{2π} (R² - r²) / (R² - 2rR cos(θ - φ) + r²) dφ = 2πR`. -/
theorem arcLength_integral_poissonKernel_polar_eq {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (θ : ℝ) :
    R * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (R ^ 2 - r ^ 2) / (R ^ 2 - 2 * r * R * Real.cos (θ - φ) + r ^ 2) =
      2 * Real.pi * R := by
  have hw : (0 : ℂ) + r * Complex.exp (θ * Complex.I) ∈ Metric.ball (0 : ℂ) R := by
    rw [zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg hr]
    exact hrR
  convert arcLength_integral_poissonKernel_eq hw using 2
  exact intervalIntegral.integral_congr fun φ _ ↦ (poissonKernel_polar_eq 0 hr hrR θ φ).symm

/-!
## Converse to the Mean Value Theorem
-/

/-- **Converse to the spherical mean value property** on any nontrivial finite-dimensional real
inner product space `E` equipped with its Borel additive Haar measure `μ`: if `U ⊆ E` is open, `u`
is continuous on `U`, and the spherical average of `u` over `sphere x r` equals `u x` whenever
`x ∈ U`, `0 < r`, and `closedBall x r ⊆ U`, then `u` is harmonic on `U`. -/
theorem harmonicOnNhd_of_average_toSphere_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {u : E → ℝ} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hmean : ∀ x ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ U →
      ⨍ θ : Metric.sphere (0 : E) 1, u (x + r • (θ : E)) ∂μ.toSphere = u x) :
    InnerProductSpace.HarmonicOnNhd u U := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := μ) hU hu fun x hx ↦ ?_
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦ ?_).frequently
  have hrU : Metric.closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hRU
  let g : E → ℝ := fun y ↦ u (y + x)
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : E) r) :=
    hu.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦
      hrU (by simpa [mem_closedBall, dist_eq_norm] using hy)
  have hg_int : IntegrableOn g (Metric.ball (0 : E) r) μ :=
    (hg_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hball_int : ∫ y in Metric.ball x r, u y ∂μ = μ.real (Metric.ball x r) * u x := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add u x r]
    change ∫ y in Metric.ball (0 : E) r, g y ∂μ = μ.real (Metric.ball x r) * u x
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hg_int]
    have hsphere : ∀ s ∈ Set.Ioo 0 r,
        s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂μ.toSphere =
        (s ^ (Module.finrank ℝ E - 1) * μ.toSphere.real Set.univ) * u x := by
      intro s hs
      have havg := hmean x hx s hs.1 ((closedBall_subset_closedBall hs.2.le).trans hrU)
      rw [average_eq, smul_eq_mul] at havg
      have hcomm : (fun θ : Metric.sphere (0 : E) 1 ↦ g (s • (θ : E))) =
          fun θ : Metric.sphere (0 : E) 1 ↦ u (x + s • (θ : E)) :=
        funext fun _ ↦ by simp [g, add_comm]
      have hint_s : ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂μ.toSphere =
          μ.toSphere.real Set.univ * u x := by
        rw [hcomm, ← havg, ← mul_assoc, mul_inv_cancel₀ measureReal_univ_ne_zero, one_mul]
      rw [hint_s, smul_eq_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_mul_const, integral_mul_const,
      TauCeti.integral_Ioo_pow_mul_toSphere_real_univ, ← Measure.addHaar_real_ball_center μ x r]
  have hpos : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos μ x hr.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, hball_int, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Converse to the spherical mean value theorem in `ℝ^n`** (continuous version): if `U ⊆ ℝ^n`
(`n ≠ 0`) is open, `u` is continuous on `U`, and the spherical average of `u` over every closed
ball `closedBall x r ⊆ U` (`0 < r`) equals `u x`, then `u` is harmonic on `U`. -/
theorem harmonicOnNhd_of_sphericalMeanValue_euclidean {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U)
    (hmean : ∀ x ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ U →
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (x + r • (θ : EuclideanSpace ℝ (Fin n))) ∂MeasureTheory.volume.toSphere = u x) :
    InnerProductSpace.HarmonicOnNhd u U := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  exact harmonicOnNhd_of_average_toSphere_eq hU hu hmean

/-- **Converse to the spherical mean value theorem in `ℝ^n` for `C²` functions:** if `U ⊆ ℝ^n`
(`n ≠ 0`) is open, `u` is `C²` on `U`, and `u` satisfies the spherical mean value property on every
`closedBall x r ⊆ U` (`0 < r`), then `u` is harmonic on `U`. -/
theorem harmonicOnNhd_of_contDiffOn_sphericalMeanValue_euclidean {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hmean : ∀ x ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ U →
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (x + r • (θ : EuclideanSpace ℝ (Fin n))) ∂MeasureTheory.volume.toSphere = u x) :
    InnerProductSpace.HarmonicOnNhd u U :=
  harmonicOnNhd_of_sphericalMeanValue_euclidean hU hu.continuousOn hmean

/-- If a continuous nonnegative function on `ℝ` has vanishing integral over `[0, 2π]`, then it
vanishes at every point of `(0, 2π]`. -/
private lemma eq_zero_on_Ioc_two_pi_of_integral_eq_zero {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hnonneg : ∀ t : ℝ, 0 ≤ φ t)
    (hint : ∫ t in (0 : ℝ)..(2 * Real.pi), φ t = 0) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)) :
    φ θ₀ = 0 := by
  by_contra hne
  have hpos : 0 < φ θ₀ := lt_of_le_of_ne (hnonneg θ₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (φ θ₀ / 2) (half_pos hpos)
  let a : ℝ := max 0 (θ₀ - δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have haθ : a < θ₀ := max_lt hθ₀.1 (by linarith)
  have hlow : ∀ t ∈ Set.Icc a θ₀, φ θ₀ / 2 ≤ φ t := by
    intro t ht
    have hdist : dist t θ₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [(le_max_right 0 (θ₀ - δ / 2)).trans ht.1]
    have hlt := hclose hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hi1 : IntervalIntegrable φ volume 0 a := hcont.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable φ volume a θ₀ := hcont.intervalIntegrable a θ₀
  have hi3 : IntervalIntegrable φ volume θ₀ (2 * Real.pi) :=
    hcont.intervalIntegrable θ₀ (2 * Real.pi)
  have hsplit : (∫ t in (0 : ℝ)..a, φ t) + (∫ t in a..θ₀, φ t) +
      (∫ t in θ₀..(2 * Real.pi), φ t) = ∫ t in (0 : ℝ)..(2 * Real.pi), φ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, φ t :=
    intervalIntegral.integral_nonneg ha0 fun t _ ↦ hnonneg t
  have h3 : 0 ≤ ∫ t in θ₀..(2 * Real.pi), φ t :=
    intervalIntegral.integral_nonneg hθ₀.2 fun t _ ↦ hnonneg t
  have h2 : (θ₀ - a) * (φ θ₀ / 2) ≤ ∫ t in a..θ₀, φ t := by
    calc (θ₀ - a) * (φ θ₀ / 2)
      _ = ∫ _ in a..θ₀, (φ θ₀ / 2) := by simp [smul_eq_mul, mul_div_assoc]
      _ ≤ ∫ t in a..θ₀, φ t :=
          intervalIntegral.integral_mono_on haθ.le intervalIntegrable_const hi2 hlow
  have hstrict : 0 < (θ₀ - a) * (φ θ₀ / 2) := mul_pos (sub_pos.mpr haθ) (half_pos hpos)
  linarith

/-- Maximum principle for the planar circle-average property on a closed disc: if `w` is continuous
on `closedBall c R` (`0 < R`), satisfies `w ≤ 0` on `sphere c R`, and satisfies the circle-average
property on every subdisc `closedBall y ρ ⊆ ball c R` (`0 < ρ`), then `w ≤ 0` on `closedBall c R`.
-/
private lemma nonpos_on_closedBall_of_circleAverage_eq {w : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hw_cont : ContinuousOn w (Metric.closedBall c R))
    (hw_bdry : ∀ z ∈ Metric.sphere c R, w z ≤ 0)
    (hw_mean : ∀ y ∈ Metric.ball c R, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall y ρ ⊆ Metric.ball c R →
      Real.circleAverage w y ρ = w y) :
    ∀ z ∈ Metric.closedBall c R, w z ≤ 0 := by
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    (isCompact_closedBall c R).exists_isMaxOn ⟨c, mem_closedBall_self hR.le⟩ hw_cont
  set M : ℝ := w z_max
  suffices hM : M ≤ 0 by exact fun z hz ↦ (hz_max hz).trans hM
  by_contra! hMpos
  let S : Set ℂ := {z ∈ Metric.closedBall c R | w z = M}
  have hS_sub_ball : S ⊆ Metric.ball c R := by
    intro z ⟨hz_cb, hzw⟩
    rcases (mem_closedBall.mp hz_cb).lt_or_eq with hlt | heq
    · exact mem_ball.mpr hlt
    · linarith [hw_bdry z (mem_sphere.mpr heq), hzw]
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro y hy
    have hy_ball : y ∈ Metric.ball c R := hS_sub_ball hy
    obtain ⟨ε, hε, hε_sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy_ball)
    refine ⟨ε, hε, fun z hz ↦ ⟨ball_subset_closedBall (hε_sub (ball_subset_closedBall hz)), ?_⟩⟩
    by_cases hzy : z = y
    · exact hzy ▸ hy.2
    · let ρ : ℝ := dist z y
      have hρ_pos : 0 < ρ := dist_pos.mpr hzy
      have hρ_sub : Metric.closedBall y ρ ⊆ Metric.ball c R :=
        (closedBall_subset_closedBall (mem_ball.mp hz).le).trans hε_sub
      have hmap_mem : ∀ θ : ℝ, circleMap y ρ θ ∈ Metric.closedBall c R := fun θ ↦
        ball_subset_closedBall (hρ_sub (sphere_subset_closedBall
          (by simp [abs_of_pos hρ_pos])))
      let φ : ℝ → ℝ := fun θ ↦ M - w (circleMap y ρ θ)
      have hφ_cont : Continuous φ :=
        continuous_const.sub (hw_cont.comp_continuous (continuous_circleMap y ρ) hmap_mem)
      have hφ_nonneg : ∀ θ : ℝ, 0 ≤ φ θ := fun θ ↦ sub_nonneg.mpr (hz_max (hmap_mem θ))
      have hsph_cb : Metric.sphere y |ρ| ⊆ Metric.closedBall c R := by
        rw [abs_of_pos hρ_pos]
        exact sphere_subset_closedBall.trans (hρ_sub.trans ball_subset_closedBall)
      have hw_ci : CircleIntegrable w y ρ := (hw_cont.mono hsph_cb).circleIntegrable'
      have havg_φ : Real.circleAverage (fun ζ ↦ M - w ζ) y ρ = 0 := by
        rw [circleAverage_fun_sub continuousOn_const.circleIntegrable' hw_ci,
          circleAverage_const, hw_mean y hy_ball ρ hρ_pos hρ_sub, hy.2, sub_self]
      rw [Real.circleAverage_def, smul_eq_mul] at havg_φ
      have h2pi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have hint_φ : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = 0 :=
        (mul_eq_zero.mp havg_φ).resolve_left h2pi
      have hz_sph : z ∈ Metric.sphere y |ρ| := by rw [abs_of_pos hρ_pos, mem_sphere]
      rw [← image_circleMap_Ioc y ρ] at hz_sph
      obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := hz_sph
      have hφ0 := eq_zero_on_Ioc_two_pi_of_integral_eq_zero hφ_cont hφ_nonneg hint_φ hθ₀
      dsimp only [φ] at hφ0
      rw [hθ₀_eq] at hφ0
      linarith
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hS_empty | hS_univ
  · exact Set.notMem_empty z_max (hS_empty ▸ ⟨hz_max_mem, rfl⟩)
  · have hlt : dist (c + (R : ℂ)) c < R := mem_ball.mp (hS_sub_ball (hS_univ ▸ mem_univ _))
    rw [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hR.le] at hlt
    exact lt_irrefl R hlt

/-- **Converse to the planar circle-average mean value property** (continuous version): if `U ⊆ ℂ`
is open, `u` is continuous on `U`, and `Real.circleAverage u z r = u z` whenever `z ∈ U`, `0 < r`,
and `closedBall z r ⊆ U`, then `u` is harmonic on `U`. -/
theorem harmonicOnNhd_of_circleAverage_eq {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U)
    (hmean : ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ U →
      Real.circleAverage u z r = u z) :
    InnerProductSpace.HarmonicOnNhd u U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hu_cb : ContinuousOn u (Metric.closedBall x r) := hu.mono hrU
  have hu_sph : ContinuousOn u (Metric.sphere x |r|) := by
    rw [abs_of_pos hr]
    exact hu_cb.mono sphere_subset_closedBall
  classical
  let P : ℂ → ℝ := TauCeti.planarPoissonIntegral u x r
  let h : ℂ → ℝ := fun z ↦ if z ∈ Metric.ball x r then P z else u z
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball x r) := by
    refine (TauCeti.harmonicOnNhd_planarPoissonIntegral hu_sph.circleIntegrable').mono fun z hz ↦ ?_
    rw [mem_compl_iff, abs_of_pos hr]
    exact Set.disjoint_right.mp sphere_disjoint_ball hz
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball x r) := by
    intro z hz
    have hev : h =ᶠ[𝓝 z] P :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        dsimp only [h]
        split_ifs
        rfl
    exact (harmonicAt_congr_nhds hev).mpr (hP_harm z hz)
  have hh_cont : ContinuousOn h (Metric.closedBall x r) := by
    intro z hz
    by_cases hzb : z ∈ Metric.ball x r
    · exact (hh_harm z hzb).1.continuousAt.continuousWithinAt
    · have hz_sph : z ∈ Metric.sphere x |r| := by
        rw [abs_of_pos hr, mem_sphere]
        exact le_antisymm (mem_closedBall.mp hz) (not_lt.mp (mt mem_ball.mpr hzb))
      have hz_eq : h z = u z := by dsimp only [h]; split_ifs; rfl
      rw [ContinuousWithinAt, hz_eq]
      have hunion : Metric.closedBall x r =
          Metric.ball x r ∪ (Metric.closedBall x r \ Metric.ball x r) :=
        (Set.union_sdiff_cancel ball_subset_closedBall).symm
      rw [hunion, nhdsWithin_union, Filter.tendsto_sup]
      refine ⟨?_, ?_⟩
      · have htend := TauCeti.tendsto_planarPoissonIntegral hu_sph hz_sph
        rw [abs_of_pos hr] at htend
        exact htend.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ by
          dsimp only [h]; split_ifs; rfl)
      · exact ((hu_cb z hz).mono Set.sdiff_subset).congr'
          (eventually_nhdsWithin_of_forall fun w hw ↦ by
            dsimp only [h]; have : w ∉ Metric.ball x r := hw.2; split_ifs; rfl)
  have hh_mean : ∀ y ∈ Metric.ball x r, ∀ ρ : ℝ, 0 < ρ →
      Metric.closedBall y ρ ⊆ Metric.ball x r → Real.circleAverage h y ρ = h y :=
    fun _ _ _ hρ hsub ↦ circleAverage_eq_of_harmonicOnNhd hh_harm hρ hsub
  have hu_mean_ball : ∀ y ∈ Metric.ball x r, ∀ ρ : ℝ, 0 < ρ →
      Metric.closedBall y ρ ⊆ Metric.ball x r → Real.circleAverage u y ρ = u y :=
    fun y hy ρ hρ hsub ↦ hmean y (hrU (ball_subset_closedBall hy)) ρ hρ
      (hsub.trans (ball_subset_closedBall.trans hrU))
  have hdiff_mean : ∀ (f₁ f₂ : ℂ → ℝ),
      ContinuousOn f₁ (Metric.closedBall x r) → ContinuousOn f₂ (Metric.closedBall x r) →
      (∀ y ∈ Metric.ball x r, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall y ρ ⊆ Metric.ball x r →
        Real.circleAverage f₁ y ρ = f₁ y) →
      (∀ y ∈ Metric.ball x r, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall y ρ ⊆ Metric.ball x r →
        Real.circleAverage f₂ y ρ = f₂ y) →
      ∀ y ∈ Metric.ball x r, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall y ρ ⊆ Metric.ball x r →
        Real.circleAverage (f₁ - f₂) y ρ = (f₁ - f₂) y := by
    intro f₁ f₂ hc₁ hc₂ hm₁ hm₂ y hy ρ hρ hsub
    have hsph_cb : Metric.sphere y |ρ| ⊆ Metric.closedBall x r := by
      rw [abs_of_pos hρ]; exact sphere_subset_closedBall.trans (hsub.trans ball_subset_closedBall)
    rw [circleAverage_sub (hc₁.mono hsph_cb).circleIntegrable'
        (hc₂.mono hsph_cb).circleIntegrable',
      hm₁ y hy ρ hρ hsub, hm₂ y hy ρ hρ hsub, Pi.sub_apply]
  have hbdry_eq : ∀ z ∈ Metric.sphere x r, h z = u z := fun z hz ↦ by
    have : z ∉ Metric.ball x r := Set.disjoint_left.mp sphere_disjoint_ball hz
    dsimp only [h]; split_ifs; rfl
  have hle1 : ∀ z ∈ Metric.closedBall x r, (u - h) z ≤ 0 :=
    nonpos_on_closedBall_of_circleAverage_eq hr (hu_cb.sub hh_cont)
      (fun z hz ↦ by simp [hbdry_eq z hz]) (hdiff_mean u h hu_cb hh_cont hu_mean_ball hh_mean)
  have hle2 : ∀ z ∈ Metric.closedBall x r, (h - u) z ≤ 0 :=
    nonpos_on_closedBall_of_circleAverage_eq hr (hh_cont.sub hu_cb)
      (fun z hz ↦ by simp [hbdry_eq z hz]) (hdiff_mean h u hh_cont hu_cb hh_mean hu_mean_ball)
  have hev : u =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have h1 := hle1 z (ball_subset_closedBall hz)
    have h2 := hle2 z (ball_subset_closedBall hz)
    simp only [Pi.sub_apply] at h1 h2
    linarith
  exact (harmonicAt_congr_nhds hev).mpr (hh_harm x (mem_ball_self hr))

/-- **Converse to the planar circle-average mean value property for `C²` functions:** if `U ⊆ ℂ` is
open, `u` is `C²` on `U`, and `Real.circleAverage u z r = u z` on every `closedBall z r ⊆ U`
(`0 < r`), then `u` is harmonic on `U`. -/
theorem harmonicOnNhd_of_contDiffOn_circleAverage_eq {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hmean : ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ U →
      Real.circleAverage u z r = u z) :
    InnerProductSpace.HarmonicOnNhd u U :=
  harmonicOnNhd_of_circleAverage_eq hU hu.continuousOn hmean

/-! ## Maximum Principle, Zero-Boundary Vanishing, Uniqueness, and Strict Positivity -/

/-- Every nonempty bounded subset of a nontrivial real normed space has nonempty frontier. -/
theorem nonempty_frontier_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {U : Set E} (hbdd : Bornology.IsBounded U) (hne : U.Nonempty) :
    (frontier U).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty, frontier, Set.sdiff_eq_empty] at hfr
  have hclosed : IsClosed U :=
    closure_eq_iff_isClosed.mp (Subset.antisymm (hfr.trans interior_subset) subset_closure)
  have hopen : IsOpen U :=
    interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (subset_closure.trans hfr))
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with rfl | rfl
  · exact hne.ne_empty rfl
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : E)
    have hRpos : 0 < R := pos_of_mem_ball (hR (mem_univ (0 : E)))
    have hmem : (R / ‖v‖) • v ∈ Metric.ball (0 : E) R := hR (mem_univ _)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hRpos (norm_pos_iff.mpr hv)).le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hmem
    exact lt_irrefl R hmem

section MaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existential strong maximum principle:** if `u` is harmonic on a connected open set `U ⊆ E` and
attains its maximum over `U` at some interior point, then `u` is constant throughout `U`. -/
theorem exists_const_of_harmonicOnNhd_exists_isMaxOn {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hmax : ∃ x₀ ∈ U, IsMaxOn u U x₀) :
    ∃ c : ℝ, ∀ x ∈ U, u x = c := by
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hmax
  exact ⟨u x₀, fun x hx ↦ TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hU hx₀
    hconn.isPreconnected hu hx₀_max hx⟩

/-- **Existential strong minimum principle:** if `u` is harmonic on a connected open set `U ⊆ E` and
attains its minimum over `U` at some interior point, then `u` is constant throughout `U`. -/
theorem exists_const_of_harmonicOnNhd_exists_isMinOn {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hmin : ∃ x₀ ∈ U, IsMinOn u U x₀) :
    ∃ c : ℝ, ∀ x ∈ U, u x = c := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hmin
  exact ⟨u x₀, fun x hx ↦ TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hU hx₀
    hconn.isPreconnected hu hx₀_min hx⟩

/-- **Strong maximum principle in `sSup` form:** if `U ⊆ E` is connected and open, `u` is continuous
on `closure U` and harmonic on `U` with `u '' closure U` bounded above, and there exists `x₀ ∈ U`
with `u x₀ = sSup (u '' closure U)`, then `u` is constant on `U` and on `closure U`. -/
theorem exists_eq_const_of_exists_eq_sSup_closure {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hcont : ContinuousOn u (closure U))
    (hu : InnerProductSpace.HarmonicOnNhd u U) (hbdd : BddAbove (u '' closure U))
    (hmax : ∃ x₀ ∈ U, u x₀ = sSup (u '' closure U)) :
    ∃ c : ℝ, (∀ x ∈ U, u x = c) ∧ (∀ x ∈ closure U, u x = c) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmax
  have hmax_cl : IsMaxOn u (closure U) x₀ := fun y hy ↦ by
    change u y ≤ u x₀; rw [hx₀_eq]; exact le_csSup hbdd (mem_image_of_mem u hy)
  have heq_cl : Set.EqOn u (Function.const E (u x₀)) (closure U) :=
    TauCeti.eqOn_const_closure_of_laplacian_nonneg_of_isMaxOn hU hx₀ hconn.isPreconnected hcont
      (fun x hx ↦ (hu x hx).1) (fun x hx ↦ (hu x hx).2.self_of_nhds.symm.le) hmax_cl
  exact ⟨u x₀, fun x hx ↦ heq_cl (subset_closure hx), fun x hx ↦ heq_cl hx⟩

/-- **Strong maximum principle in `sSup` form on bounded domains:** if `U ⊆ E` is bounded,
connected, and open, `u` is continuous on `closure U` and harmonic on `U`, and `u` attains
`sSup (u '' closure U)` at some `x₀ ∈ U`, then `u` is constant on `U` and `closure U`. -/
theorem exists_eq_const_of_isBounded_exists_eq_sSup_closure {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hconn : IsConnected U)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hmax : ∃ x₀ ∈ U, u x₀ = sSup (u '' closure U)) :
    ∃ c : ℝ, (∀ x ∈ U, u x = c) ∧ (∀ x ∈ closure U, u x = c) :=
  exists_eq_const_of_exists_eq_sSup_closure hU hconn hcont hu
    (hbdd.isCompact_closure.bddAbove_image hcont) hmax

/-- **Strong minimum principle in `sInf` form:** if `U ⊆ E` is connected and open, `u` is continuous
on `closure U` and harmonic on `U` with `u '' closure U` bounded below, and there exists `x₀ ∈ U`
with `u x₀ = sInf (u '' closure U)`, then `u` is constant on `U` and on `closure U`. -/
theorem exists_eq_const_of_exists_eq_sInf_closure {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hcont : ContinuousOn u (closure U))
    (hu : InnerProductSpace.HarmonicOnNhd u U) (hbdd : BddBelow (u '' closure U))
    (hmin : ∃ x₀ ∈ U, u x₀ = sInf (u '' closure U)) :
    ∃ c : ℝ, (∀ x ∈ U, u x = c) ∧ (∀ x ∈ closure U, u x = c) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmin
  have hmin_cl : IsMinOn u (closure U) x₀ := fun y hy ↦ by
    change u x₀ ≤ u y; rw [hx₀_eq]; exact csInf_le hbdd (mem_image_of_mem u hy)
  have heq_cl : Set.EqOn u (Function.const E (u x₀)) (closure U) :=
    TauCeti.eqOn_const_closure_of_laplacian_nonpos_of_isMinOn hU hx₀ hconn.isPreconnected hcont
      (fun x hx ↦ (hu x hx).1) (fun x hx ↦ (hu x hx).2.self_of_nhds.le) hmin_cl
  exact ⟨u x₀, fun x hx ↦ heq_cl (subset_closure hx), fun x hx ↦ heq_cl hx⟩

/-- **Strong minimum principle in `sInf` form on bounded domains:** if `U ⊆ E` is bounded,
connected, and open, `u` is continuous on `closure U` and harmonic on `U`, and `u` attains
`sInf (u '' closure U)` at some `x₀ ∈ U`, then `u` is constant on `U` and `closure U`. -/
theorem exists_eq_const_of_isBounded_exists_eq_sInf_closure {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hconn : IsConnected U)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hmin : ∃ x₀ ∈ U, u x₀ = sInf (u '' closure U)) :
    ∃ c : ℝ, (∀ x ∈ U, u x = c) ∧ (∀ x ∈ closure U, u x = c) :=
  exists_eq_const_of_exists_eq_sInf_closure hU hconn hcont hu
    (hbdd.isCompact_closure.bddBelow_image hcont) hmin

/-- Nonemptiness and upper-boundedness guards for `u '' U` and `u '' frontier U`. -/
theorem nonempty_and_bddAbove_image_and_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hbdd : Bornology.IsBounded U) (hne : U.Nonempty) (hcont : ContinuousOn u (closure U)) :
    (u '' U).Nonempty ∧ (u '' frontier U).Nonempty ∧
      BddAbove (u '' U) ∧ BddAbove (u '' frontier U) := by
  have hbdd_cl : BddAbove (u '' closure U) := hbdd.isCompact_closure.bddAbove_image hcont
  exact ⟨hne.image u, (nonempty_frontier_of_isBounded hbdd hne).image u,
    hbdd_cl.mono (image_mono subset_closure), hbdd_cl.mono (image_mono frontier_subset_closure)⟩

/-- Nonemptiness and lower-boundedness guards for `u '' U` and `u '' frontier U`. -/
theorem nonempty_and_bddBelow_image_and_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hbdd : Bornology.IsBounded U) (hne : U.Nonempty) (hcont : ContinuousOn u (closure U)) :
    (u '' U).Nonempty ∧ (u '' frontier U).Nonempty ∧
      BddBelow (u '' U) ∧ BddBelow (u '' frontier U) := by
  have hbdd_cl : BddBelow (u '' closure U) := hbdd.isCompact_closure.bddBelow_image hcont
  exact ⟨hne.image u, (nonempty_frontier_of_isBounded hbdd hne).image u,
    hbdd_cl.mono (image_mono subset_closure), hbdd_cl.mono (image_mono frontier_subset_closure)⟩

omit [FiniteDimensional ℝ E] in
/-- For any open set `U ⊆ E` and `x ∈ U`, `frontier (connectedComponentIn U x) ⊆ frontier U`. -/
private lemma frontier_connectedComponentIn_subset_frontier {U : Set E} {x : E}
    (hU : IsOpen U) : frontier (connectedComponentIn U x) ⊆ frontier U := by
  have hCU : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
  have hCopen : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  intro y hy
  have hy_notC : y ∉ connectedComponentIn U x := by rw [← hCopen.interior_eq]; exact hy.2
  have hy_notU : y ∉ U := fun hyU ↦ by
    have hyC' : y ∈ connectedComponentIn U y := mem_connectedComponentIn hyU
    obtain ⟨z, hzC', hzC⟩ :=
      mem_closure_iff.mp hy.1 (connectedComponentIn U y) hU.connectedComponentIn hyC'
    have heq : connectedComponentIn U y = connectedComponentIn U x :=
      (connectedComponentIn_eq hzC').trans (connectedComponentIn_eq hzC).symm
    exact hy_notC (heq ▸ hyC')
  rw [frontier, hU.interior_eq]
  exact ⟨closure_mono hCU hy.1, hy_notU⟩

/-- Boundary maximum attainment on `closure U` for harmonic functions on a nonempty bounded open
set `U`. -/
private lemma exists_mem_frontier_isMaxOn_closure_of_harmonicOnNhd [Nontrivial E]
    {U : Set E} {u : E → ℝ} (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∃ y₀ ∈ frontier U, IsMaxOn u (closure U) y₀ := by
  obtain ⟨x_max, hx_max_cl, hmax⟩ :=
    hbdd.isCompact_closure.exists_isMaxOn (hne.mono subset_closure) hcont
  by_cases hx_max : x_max ∈ U
  · let C := connectedComponentIn U x_max
    have hxC : x_max ∈ C := mem_connectedComponentIn hx_max
    have hCU : C ⊆ U := connectedComponentIn_subset U x_max
    have hconst_C : Set.EqOn u (Function.const E (u x_max)) C :=
      TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hU.connectedComponentIn hxC
        isPreconnected_connectedComponentIn (hu.mono hCU)
        (hmax.of_subset (hCU.trans subset_closure))
    have hconst_clC : Set.EqOn u (Function.const E (u x_max)) (closure C) :=
      hconst_C.of_subset_closure (hcont.mono (closure_mono hCU)) continuousOn_const
        subset_closure Subset.rfl
    obtain ⟨y₀, hy₀_frC⟩ := nonempty_frontier_of_isBounded (hbdd.subset hCU) ⟨x_max, hxC⟩
    have hy₀_eq : u y₀ = u x_max := hconst_clC (frontier_subset_closure hy₀_frC)
    exact ⟨y₀, frontier_connectedComponentIn_subset_frontier hU hy₀_frC,
      fun z hz ↦ hy₀_eq.symm ▸ hmax hz⟩
  · exact ⟨x_max, by rw [frontier, hU.interior_eq]; exact ⟨hx_max_cl, hx_max⟩, hmax⟩

/-- Boundary minimum attainment on `closure U` for harmonic functions on a nonempty bounded open
set `U`. -/
private lemma exists_mem_frontier_isMinOn_closure_of_harmonicOnNhd [Nontrivial E]
    {U : Set E} {u : E → ℝ} (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∃ y₀ ∈ frontier U, IsMinOn u (closure U) y₀ := by
  obtain ⟨y₀, hy₀_fr, hy₀_max⟩ :=
    exists_mem_frontier_isMaxOn_closure_of_harmonicOnNhd hU hbdd hne hcont.neg hu.neg
  refine ⟨y₀, hy₀_fr, fun z hz ↦ ?_⟩
  change u y₀ ≤ u z
  have h : -u z ≤ -u y₀ := hy₀_max hz
  linarith

/-- **Weak maximum principle supremum identity:** if `U ⊆ E` is a nonempty bounded open set in a
nontrivial finite-dimensional real inner product space, `u` is continuous on `closure U`, and `u`
is harmonic on `U`, then `sSup (u '' U) = sSup (u '' frontier U)`. -/
theorem sSup_image_eq_sSup_image_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    sSup (u '' U) = sSup (u '' frontier U) := by
  obtain ⟨hneU, hneFr, hbddU, hbddFr⟩ := nonempty_and_bddAbove_image_and_frontier hbdd hne hcont
  refine le_antisymm ?_ ?_
  · obtain ⟨y₀, hy₀_fr, hy₀_max⟩ :=
      exists_mem_frontier_isMaxOn_closure_of_harmonicOnNhd hU hbdd hne hcont hu
    refine csSup_le hneU ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hy₀_max (subset_closure hx)).trans (le_csSup hbddFr (mem_image_of_mem u hy₀_fr))
  · refine csSup_le hneFr ?_
    rintro _ ⟨y, hy_fr, rfl⟩
    have hy_cl : y ∈ closure U := frontier_subset_closure hy_fr
    have hne_nhds : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    exact le_of_tendsto ((hcont y hy_cl).mono subset_closure)
      (eventually_nhdsWithin_of_forall fun x hx ↦ le_csSup hbddU (mem_image_of_mem u hx))

/-- The supremum of `u` over `closure U` also agrees with `sSup (u '' frontier U)`. -/
theorem sSup_image_closure_eq_sSup_image_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    sSup (u '' closure U) = sSup (u '' frontier U) := by
  obtain ⟨_, hneFr, _, hbddFr⟩ := nonempty_and_bddAbove_image_and_frontier hbdd hne hcont
  have hbdd_cl : BddAbove (u '' closure U) := hbdd.isCompact_closure.bddAbove_image hcont
  refine le_antisymm ?_ (csSup_le_csSup hbdd_cl hneFr (image_mono frontier_subset_closure))
  obtain ⟨y₀, hy₀_fr, hy₀_max⟩ :=
    exists_mem_frontier_isMaxOn_closure_of_harmonicOnNhd hU hbdd hne hcont hu
  refine csSup_le ((hne.mono subset_closure).image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hy₀_max hx).trans (le_csSup hbddFr (mem_image_of_mem u hy₀_fr))

/-- **Weak minimum principle infimum identity:** if `U ⊆ E` is a nonempty bounded open set in a
nontrivial finite-dimensional real inner product space, `u` is continuous on `closure U`, and `u`
is harmonic on `U`, then `sInf (u '' U) = sInf (u '' frontier U)`. -/
theorem sInf_image_eq_sInf_image_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    sInf (u '' U) = sInf (u '' frontier U) := by
  obtain ⟨hneU, hneFr, hbddU, hbddFr⟩ := nonempty_and_bddBelow_image_and_frontier hbdd hne hcont
  refine le_antisymm ?_ ?_
  · refine le_csInf hneFr ?_
    rintro _ ⟨y, hy_fr, rfl⟩
    have hy_cl : y ∈ closure U := frontier_subset_closure hy_fr
    have hne_nhds : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    exact ge_of_tendsto ((hcont y hy_cl).mono subset_closure)
      (eventually_nhdsWithin_of_forall fun x hx ↦ csInf_le hbddU (mem_image_of_mem u hx))
  · obtain ⟨y₀, hy₀_fr, hy₀_min⟩ :=
      exists_mem_frontier_isMinOn_closure_of_harmonicOnNhd hU hbdd hne hcont hu
    refine le_csInf hneU ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hbddFr (mem_image_of_mem u hy₀_fr)).trans (hy₀_min (subset_closure hx))

/-- The infimum of `u` over `closure U` also agrees with `sInf (u '' frontier U)`. -/
theorem sInf_image_closure_eq_sInf_image_frontier [Nontrivial E] {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hne : U.Nonempty)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    sInf (u '' closure U) = sInf (u '' frontier U) := by
  obtain ⟨_, hneFr, _, hbddFr⟩ := nonempty_and_bddBelow_image_and_frontier hbdd hne hcont
  have hbdd_cl : BddBelow (u '' closure U) := hbdd.isCompact_closure.bddBelow_image hcont
  refine le_antisymm (csInf_le_csInf hbdd_cl hneFr (image_mono frontier_subset_closure)) ?_
  obtain ⟨y₀, hy₀_fr, hy₀_min⟩ :=
    exists_mem_frontier_isMinOn_closure_of_harmonicOnNhd hU hbdd hne hcont hu
  refine le_csInf ((hne.mono subset_closure).image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbddFr (mem_image_of_mem u hy₀_fr)).trans (hy₀_min hx)

/-- Pointwise weak maximum bound by a frontier upper bound on a bounded open set. -/
theorem le_of_harmonicOnNhd_le_frontier [Nontrivial E] {U : Set E} {u : E → ℝ} {M : ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hbdry : ∀ y ∈ frontier U, u y ≤ M) :
    ∀ x ∈ closure U, u x ≤ M := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨y₀, hy₀_fr, hy₀_max⟩ :=
      exists_mem_frontier_isMaxOn_closure_of_harmonicOnNhd hU hbdd hne hcont hu
    exact fun x hx ↦ (hy₀_max hx).trans (hbdry y₀ hy₀_fr)

/-- Pointwise weak minimum bound by a frontier lower bound on a bounded open set. -/
theorem ge_of_harmonicOnNhd_ge_frontier [Nontrivial E] {U : Set E} {u : E → ℝ} {m : ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hbdry : ∀ y ∈ frontier U, m ≤ u y) :
    ∀ x ∈ closure U, m ≤ u x := by
  intro x hx
  have h := le_of_harmonicOnNhd_le_frontier (u := -u) (M := -m) hU hbdd hcont.neg hu.neg
    (fun y hy ↦ neg_le_neg (hbdry y hy)) x hx
  simp only [Pi.neg_apply] at h
  linarith

/-- **Zero-boundary vanishing (`w ≡ 0`):** if `w` is continuous on `closure U`, harmonic on a
bounded open set `U ⊆ E` in a nontrivial finite-dimensional real inner product space, and vanishes
on `frontier U`, then `w` vanishes identically on `closure U` and on `U`. -/
theorem eq_zero_on_closure_of_harmonicOnNhd_zero_frontier [Nontrivial E] {U : Set E}
    {w : E → ℝ} (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn w (closure U)) (hw : InnerProductSpace.HarmonicOnNhd w U)
    (hbdry : ∀ y ∈ frontier U, w y = 0) :
    (∀ x ∈ closure U, w x = 0) ∧ (∀ x ∈ U, w x = 0) := by
  have hcl : ∀ x ∈ closure U, w x = 0 := fun x hx ↦
    le_antisymm
      (le_of_harmonicOnNhd_le_frontier hU hbdd hcont hw (fun y hy ↦ (hbdry y hy).le) x hx)
      (ge_of_harmonicOnNhd_ge_frontier hU hbdd hcont hw (fun y hy ↦ (hbdry y hy).ge) x hx)
  exact ⟨hcl, fun x hx ↦ hcl x (subset_closure hx)⟩

/-- **Uniqueness of solutions to the Dirichlet problem** on a bounded open set `U ⊆ E`: two
functions continuous on `closure U` and harmonic on `U` that agree on `frontier U` agree throughout
`closure U`. -/
theorem eqOn_closure_of_harmonicOnNhd_eqOn_frontier [Nontrivial E] {U : Set E}
    {u₁ u₂ : E → ℝ} (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont₁ : ContinuousOn u₁ (closure U)) (hcont₂ : ContinuousOn u₂ (closure U))
    (hu₁ : InnerProductSpace.HarmonicOnNhd u₁ U)
    (hu₂ : InnerProductSpace.HarmonicOnNhd u₂ U)
    (hbdry : Set.EqOn u₁ u₂ (frontier U)) :
    Set.EqOn u₁ u₂ (closure U) := by
  have hzero := (eq_zero_on_closure_of_harmonicOnNhd_zero_frontier hU hbdd (hcont₁.sub hcont₂)
    (hu₁.sub hu₂) fun y hy ↦ sub_eq_zero.mpr (hbdry hy)).1
  exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)

/-- Interior uniqueness corollary on `U`: two functions continuous on `closure U` and harmonic on a
bounded open set `U` that agree on `frontier U` agree throughout `U`. -/
theorem eqOn_of_harmonicOnNhd_eqOn_frontier [Nontrivial E] {U : Set E}
    {u₁ u₂ : E → ℝ} (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont₁ : ContinuousOn u₁ (closure U)) (hcont₂ : ContinuousOn u₂ (closure U))
    (hu₁ : InnerProductSpace.HarmonicOnNhd u₁ U)
    (hu₂ : InnerProductSpace.HarmonicOnNhd u₂ U)
    (hbdry : Set.EqOn u₁ u₂ (frontier U)) :
    Set.EqOn u₁ u₂ U :=
  (eqOn_closure_of_harmonicOnNhd_eqOn_frontier hU hbdd hcont₁ hcont₂ hu₁ hu₂ hbdry).mono
    subset_closure

/-- **Uniqueness of solutions to the Dirichlet problem on a ball / disc:** if `0 < R`, `u₁` and `u₂`
are continuous on `closedBall x₀ R`, harmonic on `ball x₀ R`, and equal on the boundary sphere
`sphere x₀ R`, then `u₁` and `u₂` agree throughout `closedBall x₀ R`. -/
theorem eqOn_closedBall_of_harmonicOnNhd_ball_eqOn_sphere [Nontrivial E]
    {x₀ : E} {R : ℝ} {u₁ u₂ : E → ℝ} (hR : 0 < R)
    (hcont₁ : ContinuousOn u₁ (Metric.closedBall x₀ R))
    (hcont₂ : ContinuousOn u₂ (Metric.closedBall x₀ R))
    (hu₁ : InnerProductSpace.HarmonicOnNhd u₁ (Metric.ball x₀ R))
    (hu₂ : InnerProductSpace.HarmonicOnNhd u₂ (Metric.ball x₀ R))
    (hbdry : Set.EqOn u₁ u₂ (Metric.sphere x₀ R)) :
    Set.EqOn u₁ u₂ (Metric.closedBall x₀ R) := by
  have hcl : closure (Metric.ball x₀ R) = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (Metric.ball x₀ R) = Metric.sphere x₀ R := frontier_ball x₀ hR.ne'
  rw [← hcl]
  exact eqOn_closure_of_harmonicOnNhd_eqOn_frontier isOpen_ball isBounded_ball
    (hcl.symm ▸ hcont₁) (hcl.symm ▸ hcont₂) hu₁ hu₂ (hfr.symm ▸ hbdry)

/-- **Strict interior positivity under nonnegative boundary data positive somewhere:** if `U ⊆ E`
is a bounded connected open set, `u` is continuous on `closure U` and harmonic on `U`, `u ≥ 0` on
`frontier U`, and `u y₀ > 0` at some boundary point `y₀ ∈ frontier U`, then `0 < u x` for every
`x ∈ U`. -/
theorem pos_on_of_harmonicOnNhd_nonneg_frontier_exists_pos {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) (hconn : IsConnected U)
    (hcont : ContinuousOn u (closure U)) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hnonneg : ∀ y ∈ frontier U, 0 ≤ u y) (hpos : ∃ y₀ ∈ frontier U, 0 < u y₀) :
    ∀ x ∈ U, 0 < u x := by
  obtain ⟨y₀, hy₀_fr, hy₀_pos⟩ := hpos
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · intro x hx
    exfalso
    have hyx : y₀ = x := Subsingleton.elim y₀ x
    have hy₀_int : y₀ ∈ interior U := by rwa [hU.interior_eq, hyx]
    exact hy₀_fr.2 hy₀_int
  · have hge : ∀ z ∈ closure U, 0 ≤ u z :=
      ge_of_harmonicOnNhd_ge_frontier hU hbdd hcont hu hnonneg
    rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hU hconn.isPreconnected hu
      (fun z hz ↦ hge z (subset_closure hz)) with hzero | hstrict
    · exfalso
      have hzero_cl : Set.EqOn u 0 (closure U) :=
        hzero.of_subset_closure hcont continuousOn_const subset_closure Subset.rfl
      have hy₀_zero : u y₀ = 0 := hzero_cl (frontier_subset_closure hy₀_fr)
      linarith
    · exact hstrict

end MaximumPrinciple

end Papers.arxiv_2508_11896

end
