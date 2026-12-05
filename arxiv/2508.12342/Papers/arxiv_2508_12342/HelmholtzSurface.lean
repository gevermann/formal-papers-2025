module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PolarHarmonic
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Two-Dimensional Helmholtz Green's Function and Rough-Surface L-R Splitting

Formalizes the continuous physical scattering formulation in Section 2 of Barbone, Spivack, and
Rath Spivack (*Convergence analysis of Left-Right splitting surface scattering method*,
`arXiv:2508.12342v1`) under standard Lean axioms:

1. **Hankel function of the first kind and zero-order Bessel ODE**: Defines `hankelH1 ν x` via
   Watson's exact complex amplitude `Complex.hankelAmplitude`, establishes the real-part and
   conjugate-sum bridges to `Real.besselJ`, `C^∞` regularity on `(0, ∞)`, exact spherical closed
   forms at `ν = 1 / 2`, and the zero-order Bessel differential equation
   `x² (H_0^{(1)})''(x) + x (H_0^{(1)})'(x) + x² H_0^{(1)}(x) = 0` for `0 < x`.
2. **Two-dimensional Helmholtz equation and free-space Green's function**: Defines the planar
   Helmholtz operator `helmholtzOp2D` and solution predicate `SatisfiesHelmholtz2D` directly on
   `EuclideanSpace ℝ (Fin 2) → ℂ` via `Laplacian.laplacian`, proves plane-wave solutions
   `incidentPlaneWave2D`, derives the radial planar Laplacian formula away from `r'`, and proves
   that `helmholtzGreen2D k r r' = (1 / (4 i)) H_0^{(1)}(k ‖r - r'‖)` satisfies the homogeneous
   two-dimensional Helmholtz equation on `{r'}ᶜ` for `0 < k`.
3. **Rough-surface normal-derivative kernel and Left-Right boundary integral splitting**: Models
   extended one-dimensional surface graphs `surfacePoint h x = (x, h x)` with arclength Jacobian
   `surfaceJacobian` and downward unit normal `downwardNormal`, proves exact Jacobian cancellation
   in the normal-derivative double-layer kernel `roughSurfaceKernel`, proves identical vanishing of
   `roughSurfaceKernel` on flat surfaces `h ≡ c`, and establishes the repaired Left-Right operator
   decomposition `leftSurfaceOp + rightSurfaceOp = totalSurfaceOp` together with exact single-term
   flat-surface inversion.

## Main declarations

* `Papers.arxiv_2508_12342.hankelH1`,
  `Papers.arxiv_2508_12342.re_hankelH1_eq_besselJ`,
  `Papers.arxiv_2508_12342.hankelH1_add_conj_eq_two_mul_besselJ`,
  `Papers.arxiv_2508_12342.contDiffOn_hankelH1`,
  `Papers.arxiv_2508_12342.hankelH1_one_half`,
  `Papers.arxiv_2508_12342.sq_mul_deriv_deriv_hankelH1_zero_add`.
* `Papers.arxiv_2508_12342.helmholtzOp2D`,
  `Papers.arxiv_2508_12342.SatisfiesHelmholtz2D`,
  `Papers.arxiv_2508_12342.incidentPlaneWave2D`,
  `Papers.arxiv_2508_12342.satisfiesHelmholtz2D_incidentPlaneWave2D`,
  `Papers.arxiv_2508_12342.helmholtzGreen2D`,
  `Papers.arxiv_2508_12342.satisfiesHelmholtz2D_helmholtzGreen2D`.
* `Papers.arxiv_2508_12342.surfacePoint`,
  `Papers.arxiv_2508_12342.surfaceJacobian`,
  `Papers.arxiv_2508_12342.downwardNormal`,
  `Papers.arxiv_2508_12342.helmholtzDoubleLayerDensity`,
  `Papers.arxiv_2508_12342.roughSurfaceKernel`,
  `Papers.arxiv_2508_12342.roughSurfaceKernel_eq_of_ne`,
  `Papers.arxiv_2508_12342.roughSurfaceKernel_const_eq_zero`,
  `Papers.arxiv_2508_12342.totalSurfaceOp`,
  `Papers.arxiv_2508_12342.leftSurfaceOp`,
  `Papers.arxiv_2508_12342.rightSurfaceOp`,
  `Papers.arxiv_2508_12342.scatteredFieldIntegral`,
  `Papers.arxiv_2508_12342.leftSurfaceOp_add_rightSurfaceOp`.
* `Papers.arxiv_2508_12342.literalEq34LeftOp`,
  `Papers.arxiv_2508_12342.literalEq34RightOp`,
  `Papers.arxiv_2508_12342.literalEq34_flat_surface_ne_totalSurfaceOp`,
  `Papers.arxiv_2508_12342.exists_smooth_roughSurface_literalEq34_sign_mismatch`.

## Source correspondence

* `convergence-new.tex`, Section 2 (`\label{math}`, lines 246–329):
  - Lines 259–290 (planar Helmholtz equation and free-space Green's function
    $G(\mathbf{r}, \mathbf{r}') = \frac{1}{4 i} H_0^{(1)}(k |\mathbf{r} - \mathbf{r}'|)$):
    `hankelH1`, `sq_mul_deriv_deriv_hankelH1_zero_add`, `helmholtzOp2D`, `SatisfiesHelmholtz2D`,
    `incidentPlaneWave2D`, `satisfiesHelmholtz2D_incidentPlaneWave2D`, `helmholtzGreen2D`,
    `satisfiesHelmholtz2D_helmholtzGreen2D`.
  - Lines 294–329, Equations `(3.1)`–`(3.4)` (TM / Neumann boundary integral equation over rough
    surface $z = h(x)$ with downward normal $n$, scattered field integral, and Left-Right
    splitting): `surfacePoint`, `surfaceJacobian`, `downwardNormal`, `helmholtzDoubleLayerDensity`,
    `roughSurfaceKernel`, `totalSurfaceOp`, `leftSurfaceOp`, `rightSurfaceOp`,
    `scatteredFieldIntegral`, `leftSurfaceOp_add_rightSurfaceOp`,
    `leftSurfaceOp_roughSurfaceKernel_const`, `rightSurfaceOp_roughSurfaceKernel_const`,
    `totalSurfaceOp_roughSurfaceKernel_const`.

## Formalization Notes

* `arXiv:2508.12342v1`, Section 2, Equation `(3.4)` (lines 321–326) vs. Equations `(3.1)`–`(3.2)`
  (lines 294–312): Equation `(3.1)` defines the total surface operator $(L + R) H$ as
  $H(\mathbf{r}_s) - \int_{-\infty}^\infty \frac{\partial G(\mathbf{r}_s, \mathbf{r}')}{\partial n}
  H(\mathbf{r}')\,\mathrm{d}S$, whereas Equation `(3.4)` writes
  $L f = -\int_{-\infty}^x \frac{\partial G}{\partial n} f\,\mathrm{d}S$ (omitting the identity term
  $f(x)$ written outside the integral in `(3.1)`) and writes
  $R f = +\int_x^\infty \frac{\partial G}{\partial n} f\,\mathrm{d}S$ with a plus sign rather than
  a minus sign. Counterexamples on a flat surface (`literalEq34_flat_surface_ne_totalSurfaceOp`) and
  on a smooth sinusoidal rough surface (`exists_smooth_roughSurface_literalEq34_sign_mismatch`)
  verify both discrepancies; `leftSurfaceOp` and `rightSurfaceOp` formalize the repaired operators
  satisfying `leftSurfaceOp_add_rightSurfaceOp`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_12342

open Filter Laplacian MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

/-! ### Hankel function of the first kind and zero-order Bessel differential equation -/

/-- Hankel function of the first kind $H_\nu^{(1)}(x)$ for real order $\nu$ and argument $x$,
defined via Watson's exact oscillatory phase and complex amplitude representation
$\sqrt{2 / (\pi x)}\,\exp(i(x - \nu\pi/2 - \pi/4))\,A_\nu(x)$. -/
def hankelH1 (ν x : ℝ) : ℂ :=
  ((Real.sqrt (2 / (Real.pi * x)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * Complex.hankelAmplitude ν x

/-- Unfolding formula for `hankelH1`. -/
theorem hankelH1_def (ν x : ℝ) :
    hankelH1 ν x =
      ((Real.sqrt (2 / (Real.pi * x)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * Complex.hankelAmplitude ν x := rfl

/-- For $\nu > -1/2$ and $x > 0$, the real part of $H_\nu^{(1)}(x)$ is $J_\nu(x)$. -/
theorem re_hankelH1_eq_besselJ {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    (hankelH1 ν x).re = Real.besselJ ν x := by
  rw [hankelH1_def, mul_assoc, Complex.re_ofReal_mul,
    Real.besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx]

/-- Conjugate-sum identity $H_\nu^{(1)}(x) + \overline{H_\nu^{(1)}(x)} = 2 J_\nu(x)$ for
$\nu > -1/2$ and $x > 0$. -/
theorem hankelH1_add_conj_eq_two_mul_besselJ {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    hankelH1 ν x + conj (hankelH1 ν x) = 2 * (Real.besselJ ν x : ℂ) := by
  rw [Complex.add_conj, re_hankelH1_eq_besselJ hν hx]; push_cast; ring

/-- Smoothness (`C^∞`) of `hankelH1 ν` on `(0, ∞)` for every order $\nu > -1/2$. -/
@[fun_prop]
theorem contDiffOn_hankelH1 {ν : ℝ} (hν : -1 / 2 < ν) :
    ContDiffOn ℝ ∞ (hankelH1 ν) (Ioi 0) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun x : ℝ ↦ ((Real.sqrt (2 / (Real.pi * x)) : ℝ) : ℂ)) (Ioi 0) := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn fun x (hx : 0 < x) ↦ ?_
    have hdiv : ContDiffAt ℝ ∞ (fun y : ℝ ↦ 2 / (Real.pi * y)) x :=
      contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
    exact ((Real.contDiffAt_sqrt (by positivity)).comp x hdiv).contDiffWithinAt
  have hexp : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ))) := by
    have hph : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.hankelPhase ν x) := by
      simp_rw [Real.hankelPhase_def]; fun_prop
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hph))
  exact (hsqrt.mul hexp.contDiffOn).mul (Complex.contDiffOn_hankelAmplitude hν)

/-- Exact half-integer closed form $H_{1/2}^{(1)}(x) = \sqrt{2 / (\pi x)}\,(-i)\,e^{i x}$. -/
theorem hankelH1_one_half (x : ℝ) :
    hankelH1 (1 / 2) x =
      ((Real.sqrt (2 / (Real.pi * x)) : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp (Complex.I * (x : ℂ)) := by
  rw [hankelH1_def, Complex.hankelAmplitude_one_half, mul_one, Real.hankelPhase_def,
    show x - 1 / 2 * Real.pi / 2 - Real.pi / 4 = x - Real.pi / 2 by ring]
  have hexp : Complex.exp (Complex.I * ((x - Real.pi / 2 : ℝ) : ℂ)) =
      (-Complex.I) * Complex.exp (Complex.I * (x : ℂ)) := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I, mul_comm]
  rw [hexp, mul_assoc]

/-- Decomposition $H_{1/2}^{(1)}(x) = J_{1/2}(x) - i J_{-1/2}(x)$ for positive arguments $x > 0$. -/
theorem hankelH1_one_half_eq_besselJ {x : ℝ} (hx : 0 < x) :
    hankelH1 (1 / 2) x =
      (Real.besselJ (1 / 2) x : ℂ) - Complex.I * (Real.besselJ (-1 / 2) x : ℂ) := by
  rw [hankelH1_one_half, Real.besselJ_one_half hx, Real.besselJ_neg_one_half hx,
    show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  push_cast
  linear_combination -((Real.sqrt (2 / (Real.pi * x)) : ℝ) : ℂ) * Complex.sin (x : ℂ) * Complex.I_sq

/-- For $\nu > -1/2$ and $x > 0$, $\mathrm{Re}((H_\nu^{(1)})'(x)) = J_\nu'(x)$. -/
theorem re_deriv_hankelH1_eq_deriv_besselJ {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    (deriv (hankelH1 ν) x).re = deriv (Real.besselJ ν) x := by
  have hd : DifferentiableAt ℝ (hankelH1 ν) x :=
    ((contDiffOn_hankelH1 hν).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
  have hre : HasDerivAt (fun y : ℝ ↦ (hankelH1 ν y).re) (deriv (hankelH1 ν) x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
  have hev : (fun y : ℝ ↦ (hankelH1 ν y).re) =ᶠ[𝓝 x] Real.besselJ ν := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using re_hankelH1_eq_besselJ hν hy
  exact (hre.congr_of_eventuallyEq hev.symm).deriv.symm

private def watsonShiftedIntegrand (α y u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * ((Real.sqrt u)⁻¹ : ℂ) * ((y : ℂ) + Complex.I * (u : ℂ) / 2) ^ (α : ℂ)

private def watsonShiftedIntegral (α y : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), watsonShiftedIntegrand α y u

private lemma add_I_mul_div_two_mem_slitPlane {y : ℝ} (hy : 0 < y) (u : ℝ) :
    (y : ℂ) + Complex.I * (u : ℂ) / 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hy]))

private lemma add_I_mul_div_two_ne_zero {y : ℝ} (hy : 0 < y) (u : ℝ) :
    (y : ℂ) + Complex.I * (u : ℂ) / 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (add_I_mul_div_two_mem_slitPlane hy u)

private lemma norm_add_I_mul_div_two_cpow_le {α y : ℝ} (hα : α ≤ 0) (hy : 0 < y) (u : ℝ) :
    ‖((y : ℂ) + Complex.I * (u : ℂ) / 2) ^ (α : ℂ)‖ ≤ y ^ α := by
  rw [Complex.norm_cpow_of_ne_zero (add_I_mul_div_two_ne_zero hy u)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  have hy_le : y ≤ ‖(y : ℂ) + Complex.I * (u : ℂ) / 2‖ := by
    calc y = |((y : ℂ) + Complex.I * (u : ℂ) / 2).re| := by simp [abs_of_pos hy]
      _ ≤ ‖(y : ℂ) + Complex.I * (u : ℂ) / 2‖ := Complex.abs_re_le_norm _
  exact Real.rpow_le_rpow_of_nonpos hy hy_le hα

private lemma integrableOn_exp_neg_mul_inv_sqrt :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (Real.sqrt u)⁻¹) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).congr_fun
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]

private lemma integrableOn_watsonShiftedIntegrand {α y : ℝ} (hα : α ≤ 0) (hy : 0 < y) :
    IntegrableOn (watsonShiftedIntegrand α y) (Ioi 0) := by
  have hcont : ContinuousOn (watsonShiftedIntegrand α y) (Ioi 0) := fun u (hu : 0 < u) ↦ by
    unfold watsonShiftedIntegrand
    have hs : ContinuousAt (fun t : ℝ ↦ ((Real.sqrt t)⁻¹ : ℂ)) u :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.inv₀
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne')
    have hc : ContinuousAt (fun t : ℝ ↦ ((y : ℂ) + Complex.I * (t : ℂ) / 2) ^ (α : ℂ)) u :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (add_I_mul_div_two_mem_slitPlane hy u)
    exact (((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).continuousAt.mul hs).mul hc).continuousWithinAt
  refine (integrableOn_exp_neg_mul_inv_sqrt.const_mul (y ^ α)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  unfold watsonShiftedIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hu),
    mul_comm (y ^ α)]
  exact mul_le_mul_of_nonneg_left (norm_add_I_mul_div_two_cpow_le hα hy u)
    (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))

private lemma hasDerivAt_watsonShiftedIntegral {α x : ℝ} (hα : α ≤ 0) (hx : 0 < x) :
    HasDerivAt (watsonShiftedIntegral α) ((α : ℂ) * watsonShiftedIntegral (α - 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hα1 : α - 1 ≤ 0 := by linarith
  let F' : ℝ → ℝ → ℂ := fun y u ↦ (α : ℂ) * watsonShiftedIntegrand (α - 1) y u
  let bound : ℝ → ℝ := fun u ↦ (|α| * (x / 2) ^ (α - 1)) * (Real.exp (-u) * (Real.sqrt u)⁻¹)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2))
    (F := watsonShiftedIntegrand α) (F' := F') (bound := bound)
    (isOpen_Ioi.mem_nhds (half_lt_self hx))
    (by
      filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self hx)] with y (hy : x / 2 < y)
      exact (integrableOn_watsonShiftedIntegrand hα (hx2.trans hy)).aestronglyMeasurable)
    (integrableOn_watsonShiftedIntegrand hα hx)
    (((integrableOn_watsonShiftedIntegrand hα1 hx).const_mul (α : ℂ)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) y (hy : x / 2 < y)
      dsimp only [F', bound, watsonShiftedIntegrand]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hu)]
      have hcp := (norm_add_I_mul_div_two_cpow_le hα1 (hx2.trans hy) u).trans
        (Real.rpow_le_rpow_of_nonpos hx2 hy.le hα1)
      calc |α| * (Real.exp (-u) * (Real.sqrt u)⁻¹ *
              ‖((y : ℂ) + Complex.I * (u : ℂ) / 2) ^ (((α - 1 : ℝ) : ℂ))‖)
          ≤ |α| * (Real.exp (-u) * (Real.sqrt u)⁻¹ * (x / 2) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcp
              (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (abs_nonneg α)
        _ = |α| * (x / 2) ^ (α - 1) * (Real.exp (-u) * (Real.sqrt u)⁻¹) := by ring)
    (integrableOn_exp_neg_mul_inv_sqrt.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ y (hy : x / 2 < y)
      have hw : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (u : ℂ) / 2) 1 y :=
        ((Complex.ofRealCLM.hasDerivAt (x := y)).add_const
          (Complex.I * (u : ℂ) / 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hcp := ((hasDerivAt_id ((y : ℂ) + Complex.I * (u : ℂ) / 2)).cpow_const (c := (α : ℂ))
        (add_I_mul_div_two_mem_slitPlane (hx2.trans hy) u)).comp y hw
      refine ((hcp.const_mul ((Real.exp (-u) : ℂ) * ((Real.sqrt u)⁻¹ : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [F', watsonShiftedIntegrand, id_eq]
      rw [show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; ring]; ring)).2
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [watsonShiftedIntegral, F', integral_const_mul])

private lemma watsonShiftedIntegral_ode {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * ((3 / 4 : ℂ) * watsonShiftedIntegral (-5 / 2) x) +
      (2 * Complex.I * (x : ℂ) + 1) * ((-1 / 2 : ℂ) * watsonShiftedIntegral (-3 / 2) x) +
      Complex.I * watsonShiftedIntegral (-1 / 2) x = 0 := by
  let P : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) * (Real.exp (-u) : ℂ) * (Real.sqrt u : ℂ) *
    ((x : ℂ) + Complex.I * (u : ℂ) / 2) ^ ((-3 / 2 : ℝ) : ℂ)
  let P' : ℝ → ℂ := fun u ↦
    ((x : ℂ) * (3 / 4 : ℂ)) * watsonShiftedIntegrand (-5 / 2) x u +
      ((2 * Complex.I * (x : ℂ) + 1) * (-1 / 2 : ℂ)) * watsonShiftedIntegrand (-3 / 2) x u +
      Complex.I * watsonShiftedIntegrand (-1 / 2) x u
  have hP0 : P 0 = 0 := by simp [P]
  have hcont : ContinuousWithinAt P (Ici 0) 0 := by
    have hc1 : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℂ) * (Real.exp (-u) : ℂ) * (Real.sqrt u : ℂ)) 0 :=
      by fun_prop
    have hc2 : ContinuousAt
        (fun u : ℝ ↦ ((x : ℂ) + Complex.I * (u : ℂ) / 2) ^ ((-3 / 2 : ℝ) : ℂ)) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (add_I_mul_div_two_mem_slitPlane hx 0)
    exact (hc1.mul hc2).continuousWithinAt
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt P (P' u) u := fun u (hu : 0 < u) ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-(Real.exp (-u) : ℂ)) u :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hsq : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ))
        (((1 / (2 * Real.sqrt u) : ℝ) : ℂ)) u :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
        (Real.hasDerivAt_sqrt hu.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hw_lin : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + Complex.I * (t : ℂ) / 2) (Complex.I / 2) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Complex.I / 2) * (t : ℂ)) (Complex.I / 2) u :=
        ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I / 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
      exact ((h1.const_add (x : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
    have hcp := ((hasDerivAt_id ((x : ℂ) + Complex.I * (u : ℂ) / 2)).cpow_const
      (c := ((-3 / 2 : ℝ) : ℂ)) (add_I_mul_div_two_mem_slitPlane hx u)).comp u hw_lin
    refine ((((hexp.const_mul (1 / 2 : ℂ)).mul hsq).mul hcp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        dsimp only [P, Pi.mul_apply, Function.comp_apply, id_eq])).congr_deriv ?_
    set w : ℂ := (x : ℂ) + Complex.I * (u : ℂ) / 2
    have hw_ne : w ≠ 0 := add_I_mul_div_two_ne_zero hx u
    have hw3 : w ^ ((-3 / 2 : ℝ) : ℂ) = w * w ^ ((-5 / 2 : ℝ) : ℂ) := by
      rw [show ((-3 / 2 : ℝ) : ℂ) = 1 + ((-5 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hw_ne, Complex.cpow_one]
    have hw1 : w ^ ((-1 / 2 : ℝ) : ℂ) = w ^ 2 * w ^ ((-5 / 2 : ℝ) : ℂ) := by
      rw [show ((-1 / 2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) + ((-5 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hw_ne, Complex.cpow_natCast]
    have hsqrt_ne : (Real.sqrt u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
    dsimp only [P', watsonShiftedIntegrand, Pi.mul_apply, Function.comp_apply, id_eq]
    rw [show ((1 / (2 * Real.sqrt u) : ℝ) : ℂ) = (1 / 2 : ℂ) * ((Real.sqrt u)⁻¹ : ℂ) by
        push_cast; ring]
    set si : ℂ := ((Real.sqrt u)⁻¹ : ℂ)
    have hsqrt_mul : (Real.sqrt u : ℂ) = (u : ℂ) * si := by
      have hsq_u : (Real.sqrt u : ℂ) * (Real.sqrt u : ℂ) = (u : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hu.le
      rw [← hsq_u, mul_assoc]
      dsimp only [si]
      rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
    rw [show (x : ℂ) + Complex.I * (u : ℂ) / 2 = w from rfl,
      show ((-3 / 2 : ℝ) : ℂ) - 1 = ((-5 / 2 : ℝ) : ℂ) by push_cast; ring,
      hw3, hw1, show ((-3 / 2 : ℝ) : ℂ) = -3 / 2 by push_cast; ring, hsqrt_mul]
    dsimp only [w]
    linear_combination
      -(1 / 4 : ℂ) * (Real.exp (-u) : ℂ) * si *
        ((x : ℂ) + Complex.I * (u : ℂ) / 2) ^ ((-5 / 2 : ℝ) : ℂ) *
        (2 * (x : ℂ) * (u : ℂ) + Complex.I * (u : ℂ) ^ 2) * Complex.I_sq
  have hint1 := (integrableOn_watsonShiftedIntegrand (by norm_num : (-5 / 2 : ℝ) ≤ 0) hx).const_mul
    ((x : ℂ) * (3 / 4 : ℂ))
  have hint2 := (integrableOn_watsonShiftedIntegrand (by norm_num : (-3 / 2 : ℝ) ≤ 0) hx).const_mul
    ((2 * Complex.I * (x : ℂ) + 1) * (-1 / 2 : ℂ))
  have hint3 := (integrableOn_watsonShiftedIntegrand (by norm_num : (-1 / 2 : ℝ) ≤ 0) hx).const_mul
    Complex.I
  have hint_P' : IntegrableOn P' (Ioi 0) := (hint1.fun_add hint2).fun_add hint3
  have htend : Tendsto P atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdec : Tendsto (fun u : ℝ ↦ (1 / 2 * x ^ (-3 / 2 : ℝ)) * (u ^ 1 * Real.exp (-u)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ 1 * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h0.const_mul (1 / 2 * x ^ (-3 / 2 : ℝ))
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [P]
    rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsu : Real.sqrt u ≤ u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
      have h1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
      nlinarith
    have hcp := norm_add_I_mul_div_two_cpow_le (by norm_num : (-3 / 2 : ℝ) ≤ 0) hx u
    calc 1 / 2 * Real.exp (-u) * Real.sqrt u *
            ‖((x : ℂ) + Complex.I * (u : ℂ) / 2) ^ ((-3 / 2 : ℝ) : ℂ)‖
        ≤ 1 / 2 * Real.exp (-u) * u * x ^ (-3 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsu (by positivity)) hcp
            (by positivity) (by positivity)
      _ = 1 / 2 * x ^ (-3 / 2 : ℝ) * (u ^ 1 * Real.exp (-u)) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_P' htend
  dsimp only [P'] at hftc
  rw [hP0, sub_zero, integral_add (hint1.fun_add hint2) hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hftc
  simpa only [watsonShiftedIntegral, mul_assoc] using hftc

private lemma hankelH1_zero_eq_const_mul_watsonShifted {y : ℝ} (hy : 0 < y) :
    hankelH1 0 y =
      (((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * (Complex.Gamma (1 / 2))⁻¹) *
        (Complex.exp (Complex.I * (y : ℂ)) * watsonShiftedIntegral (-1 / 2) y) := by
  rw [hankelH1_def, Complex.hankelAmplitude_def, Real.hankelPhase_def]
  simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero, zero_add]
  have hsq : Real.sqrt (2 / (Real.pi * y)) = Real.sqrt (2 / Real.pi) * (Real.sqrt y)⁻¹ := by
    rw [show 2 / (Real.pi * y) = (2 / Real.pi) * y⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hexp : Complex.exp (Complex.I * ((y - Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  have hint_eq : ∫ u in Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ ((0 : ℂ) - 1 / 2) *
        (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ))) ^ ((0 : ℂ) - 1 / 2) =
      ((Real.sqrt y : ℝ) : ℂ) * watsonShiftedIntegral (-1 / 2) y := by
    rw [watsonShiftedIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [watsonShiftedIntegrand]
    have hu_cpow : (u : ℂ) ^ ((0 : ℂ) - 1 / 2) = (((Real.sqrt u)⁻¹ : ℝ) : ℂ) := by
      rw [show (0 : ℂ) - 1 / 2 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hu.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    have hw_ne : 1 + Complex.I * (u : ℂ) / (2 * (y : ℂ)) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      have : (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ))).re = 1 := by
        rw [show 1 + Complex.I * (u : ℂ) / (2 * (y : ℂ)) =
            1 + ((u / (2 * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
      linarith [show (0 : ℂ).re = 0 from Complex.zero_re]
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hmul_cpow : ((y : ℂ) * (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ)))) ^ ((-1 / 2 : ℝ) : ℂ) =
        (y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) *
          (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ))) ^ ((-1 / 2 : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hyC hw_ne), mul_comm (y : ℂ),
        Complex.log_mul_ofReal y hy _ hw_ne, add_mul, Complex.exp_add,
        Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hw_ne,
        Complex.ofReal_log hy.le]
    have hy_prod : ((Real.sqrt y : ℝ) : ℂ) * (y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne', Complex.ofReal_one]
    have hyw : (y : ℂ) * (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ))) =
        (y : ℂ) + Complex.I * (u : ℂ) / 2 := by field_simp [hyC]
    rw [hu_cpow, Complex.ofReal_inv,
      show (0 : ℂ) - 1 / 2 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← hyw, hmul_cpow]
    linear_combination (Real.exp (-u) : ℂ) * ((Real.sqrt u)⁻¹ : ℂ) *
      (1 + Complex.I * (u : ℂ) / (2 * (y : ℂ))) ^ ((-1 / 2 : ℝ) : ℂ) * hy_prod.symm
  rw [hsq, hexp, hint_eq]
  have hsq_ne : ((Real.sqrt y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  push_cast; field_simp [hsq_ne]

/-- Zero-order Bessel differential equation
$x^2 (H_0^{(1)})''(x) + x (H_0^{(1)})'(x) + x^2 H_0^{(1)}(x) = 0$ for all $x > 0$. -/
theorem sq_mul_deriv_deriv_hankelH1_zero_add {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv (hankelH1 0)) x + (x : ℂ) * deriv (hankelH1 0) x +
      (x : ℂ) ^ 2 * hankelH1 0 x = 0 := by
  let C₀ : ℂ := ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * (Complex.Gamma (1 / 2))⁻¹
  let G : ℝ → ℂ := fun y ↦
    C₀ * (Complex.exp (Complex.I * (y : ℂ)) * watsonShiftedIntegral (-1 / 2) y)
  have hevG : hankelH1 0 =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      using hankelH1_zero_eq_const_mul_watsonShifted hy
  have hd_exp : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := fun y ↦ by
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).cexp
  have hd_B1 : ∀ y : ℝ, 0 < y → HasDerivAt (watsonShiftedIntegral (-1 / 2))
      ((-1 / 2 : ℂ) * watsonShiftedIntegral (-3 / 2) y) y := fun y hy ↦ by
    simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring] using
      hasDerivAt_watsonShiftedIntegral (by norm_num : (-1 / 2 : ℝ) ≤ 0) hy
  have hd_B2 : HasDerivAt (watsonShiftedIntegral (-3 / 2))
      ((-3 / 2 : ℂ) * watsonShiftedIntegral (-5 / 2) x) x := by
    simpa [show (-3 / 2 : ℝ) - 1 = -5 / 2 by ring] using
      hasDerivAt_watsonShiftedIntegral (by norm_num : (-3 / 2 : ℝ) ≤ 0) hx
  let G' : ℝ → ℂ := fun y ↦ C₀ * (Complex.exp (Complex.I * (y : ℂ)) *
    ((-1 / 2 : ℂ) * watsonShiftedIntegral (-3 / 2) y +
      Complex.I * watsonShiftedIntegral (-1 / 2) y))
  have hd_G : ∀ y : ℝ, 0 < y → HasDerivAt G (G' y) y := fun y hy ↦
    (((hd_exp y).mul (hd_B1 y hy)).const_mul C₀).congr_deriv (by dsimp only [G']; ring)
  have hev_deriv : deriv (hankelH1 0) =ᶠ[𝓝 x] G' := by
    filter_upwards [hevG.deriv, isOpen_Ioi.mem_nhds hx] with y hy1 hy2
    rw [hy1, (hd_G y hy2).deriv]
  have hd_G' : HasDerivAt G'
      (C₀ * (Complex.exp (Complex.I * (x : ℂ)) *
        ((3 / 4 : ℂ) * watsonShiftedIntegral (-5 / 2) x +
          2 * Complex.I * ((-1 / 2 : ℂ) * watsonShiftedIntegral (-3 / 2) x) -
          watsonShiftedIntegral (-1 / 2) x))) x := by
    have hinner := (hd_B2.const_mul (-1 / 2 : ℂ)).add ((hd_B1 x hx).const_mul Complex.I)
    refine (((hd_exp x).mul hinner).const_mul C₀).congr_deriv ?_
    dsimp only [Pi.add_apply]
    linear_combination C₀ * Complex.exp (Complex.I * (x : ℂ)) *
      watsonShiftedIntegral (-1 / 2) x * Complex.I_sq
  rw [(hd_G'.congr_of_eventuallyEq hev_deriv).deriv, hev_deriv.self_of_nhds, hevG.self_of_nhds]
  dsimp only [G, G']
  linear_combination C₀ * Complex.exp (Complex.I * (x : ℂ)) * (x : ℂ) * watsonShiftedIntegral_ode hx

/-! ### Two-dimensional Helmholtz equation, plane waves, and free-space Green's function -/

/-- Two-dimensional Helmholtz differential operator $(\Delta + k^2) u(r)$ on
`EuclideanSpace ℝ (Fin 2) → ℂ`. -/
def helmholtzOp2D (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Laplacian.laplacian u r + (k : ℂ) ^ 2 * u r

/-- Unfolding formula for `helmholtzOp2D`. -/
theorem helmholtzOp2D_def (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp2D k u r = Laplacian.laplacian u r + (k : ℂ) ^ 2 * u r := rfl

/-- Real and imaginary part decomposition of `helmholtzOp2D` at any point of `C^2` regularity. -/
theorem helmholtzOp2D_eq_re_im {k : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {r : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u r) :
    helmholtzOp2D k u r =
      (Laplacian.laplacian (fun y ↦ (u y).re) r : ℂ) +
        Complex.I * (Laplacian.laplacian (fun y ↦ (u y).im) r : ℂ) + (k : ℂ) ^ 2 * u r := by
  rw [helmholtzOp2D_def]
  have hre : (Laplacian.laplacian u r).re = Laplacian.laplacian (fun y ↦ (u y).re) r :=
    (hu.laplacian_CLM_comp_left (l := Complex.reCLM)).symm
  have him : (Laplacian.laplacian u r).im = Laplacian.laplacian (fun y ↦ (u y).im) r :=
    (hu.laplacian_CLM_comp_left (l := Complex.imCLM)).symm
  rw [← hre, ← him, mul_comm Complex.I, Complex.re_add_im]

/-- Classical $C^2$ solution predicate for the homogeneous two-dimensional Helmholtz equation
$(\Delta + k^2) u = 0$ on a set $s \subseteq \mathbb{R}^2$. -/
def SatisfiesHelmholtz2D (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ContDiffOn ℝ 2 u s ∧ ∀ r ∈ s, helmholtzOp2D k u r = 0

/-- Unfolding formula for `SatisfiesHelmholtz2D`. -/
theorem satisfiesHelmholtz2D_def (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesHelmholtz2D k u s ↔ ContDiffOn ℝ 2 u s ∧ ∀ r ∈ s, helmholtzOp2D k u r = 0 := Iff.rfl

/-- Simp characterization of `SatisfiesHelmholtz2D`. -/
@[simp, grind =]
theorem satisfiesHelmholtz2D_iff (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesHelmholtz2D k u s ↔ ContDiffOn ℝ 2 u s ∧ ∀ r ∈ s, helmholtzOp2D k u r = 0 := Iff.rfl

/-- Time-reduced incident plane wave $\exp(i k (\cos\theta\,x - \sin\theta\,z))$ at grazing angle
$\theta$ and wavenumber $k$ on `EuclideanSpace ℝ (Fin 2)`. -/
def incidentPlaneWave2D (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((k * (Real.cos θ * r 0 - Real.sin θ * r 1) : ℝ) : ℂ))

/-- Unfolding formula for `incidentPlaneWave2D`. -/
theorem incidentPlaneWave2D_def (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave2D k θ r =
      Complex.exp (Complex.I * ((k * (Real.cos θ * r 0 - Real.sin θ * r 1) : ℝ) : ℂ)) := rfl

/-- Every incident plane wave has unit modulus everywhere on $\mathbb{R}^2$. -/
@[simp, grind =]
theorem norm_incidentPlaneWave2D (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖incidentPlaneWave2D k θ r‖ = 1 := by
  rw [incidentPlaneWave2D_def, Complex.norm_exp]; simp

/-- The incident plane wave vanishes nowhere on $\mathbb{R}^2$. -/
theorem incidentPlaneWave2D_ne_zero (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave2D k θ r ≠ 0 :=
  Complex.exp_ne_zero _

private lemma iteratedFDeriv_two_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : EuclideanSpace ℝ (Fin 2) → V} {r : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u r)
    (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (r + s • v)) t)
      (iteratedFDeriv ℝ 2 u r ![v, v]) 0 := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ r + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add r
  have hud : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (r + s • v)) t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ u (r + t • v) v := by
    have h0 : r + (0 : ℝ) • v = r := by simp
    filter_upwards [(hγ 0).continuousAt.eventually (h0.symm ▸ hud)] with t hut
    exact (hut.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have hu_fd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) r) (r + (0 : ℝ) • v) := by
    have h : DifferentiableAt ℝ (fderiv ℝ u) r :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa using h.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (r + t • v)) (fderiv ℝ (fderiv ℝ u) r v) 0 :=
    (hu_fd.comp_hasDerivAt 0 (hγ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (r + t • v) v)
      (iteratedFDeriv ℝ 2 u r ![v, v]) 0 := by
    simpa [iteratedFDeriv_two_apply] using h1.clm_apply (hasDerivAt_const 0 v)
  exact h2.congr_of_eventuallyEq hev

/-- Every incident plane wave satisfies the two-dimensional Helmholtz equation globally on
$\mathbb{R}^2$. -/
theorem satisfiesHelmholtz2D_incidentPlaneWave2D (k θ : ℝ) :
    SatisfiesHelmholtz2D k (incidentPlaneWave2D k θ) univ := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsmooth : ContDiff ℝ ∞ (incidentPlaneWave2D k θ) := by
    have hlin : ContDiff ℝ ∞
        (fun r : EuclideanSpace ℝ (Fin 2) ↦ k * (Real.cos θ * p₀ r - Real.sin θ * p₁ r)) :=
      contDiff_const.mul ((contDiff_const.mul p₀.contDiff).sub (contDiff_const.mul p₁.contDiff))
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin))
  refine ⟨(hsmooth.of_le (by simp)).contDiffOn, fun r _ ↦ ?_⟩
  rw [helmholtzOp2D_def,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_polarFrame (incidentPlaneWave2D k θ) (-θ) r]
  have hu2 : ContDiffAt ℝ 2 (incidentPlaneWave2D k θ) r := (hsmooth.of_le (by simp)).contDiffAt
  have hline1 := iteratedFDeriv_two_line hu2 (InnerProductSpace.polarUnitVec (-θ))
  have hline2 := iteratedFDeriv_two_line hu2 (InnerProductSpace.polarTanVec (-θ))
  have heq1 : ∀ s : ℝ, incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarUnitVec (-θ)) =
      incidentPlaneWave2D k θ r * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) := fun s ↦ by
    rw [incidentPlaneWave2D_def, incidentPlaneWave2D_def, ← Complex.exp_add]; congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, InnerProductSpace.polarUnitVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg]
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    push_cast at hcs ⊢
    linear_combination Complex.I * (k : ℂ) * (s : ℂ) * hcs
  have heq2 : ∀ s : ℝ, incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarTanVec (-θ)) =
      incidentPlaneWave2D k θ r := fun s ↦ by
    rw [incidentPlaneWave2D_def, incidentPlaneWave2D_def]; congr 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, InnerProductSpace.polarTanVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hd1_1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarUnitVec (-θ)))
      (incidentPlaneWave2D k θ r * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := fun t ↦ by
    simp_rw [heq1]
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
        ((Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      simpa [mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))).cexp
    exact (he.const_mul (incidentPlaneWave2D k θ r)).congr_deriv (by ring)
  have hd1_2 : HasDerivAt
      (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarUnitVec (-θ))) t)
      (-((k : ℂ) ^ 2 * incidentPlaneWave2D k θ r)) 0 := by
    have hfun : (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarUnitVec (-θ))) t) =
        fun t : ℝ ↦ incidentPlaneWave2D k θ r * (Complex.I * (k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := funext fun t ↦ (hd1_1 t).deriv
    rw [hfun]
    have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        (Complex.I * (k : ℂ)) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (Complex.I * (k : ℂ))).cexp
    refine (he.const_mul (incidentPlaneWave2D k θ r * (Complex.I * (k : ℂ)))).congr_deriv ?_
    linear_combination (k : ℂ) ^ 2 * incidentPlaneWave2D k θ r * Complex.I_sq
  have hd2_2 : HasDerivAt
      (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarTanVec (-θ))) t)
      0 0 := by
    have hfun : (fun t : ℝ ↦ deriv
        (fun s : ℝ ↦ incidentPlaneWave2D k θ (r + s • InnerProductSpace.polarTanVec (-θ))) t) =
        fun _ : ℝ ↦ 0 := funext fun t ↦ by simp_rw [heq2]; exact deriv_const t _
    rw [hfun]; exact hasDerivAt_const 0 0
  rw [hline1.unique hd1_2, hline2.unique hd2_2, add_zero, neg_add_cancel]

private def orthoRot2D (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 1, u 0]

private lemma norm_orthoRot2D (u : EuclideanSpace ℝ (Fin 2)) : ‖orthoRot2D u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [orthoRot2D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, neg_sq, add_comm]

private lemma inner_self_orthoRot2D (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, orthoRot2D u⟫_ℝ = 0 := by
  simp only [orthoRot2D, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private def unitOrthonormalBasis2D {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrthonormalBasis.mk (v := ![u, orthoRot2D u])
    (by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [hu, norm_orthoRot2D, inner_self_orthoRot2D,
        real_inner_comm])
    (by
      intro x _
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu
        rw [EuclideanSpace.norm_eq] at h
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h
        rwa [Real.sq_sqrt (by positivity), one_pow] at h
      have hx : x = (u 0 * x 0 + u 1 * x 1) • u + (-u 1 * x 0 + u 0 * x 1) • orthoRot2D u := by
        ext i; fin_cases i <;> simp only [orthoRot2D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · change x 0 = (u 0 * x 0 + u 1 * x 1) * u 0 + (-u 1 * x 0 + u 0 * x 1) * -u 1
          linear_combination -x 0 * hsq
        · change x 1 = (u 0 * x 0 + u 1 * x 1) * u 1 + (-u 1 * x 0 + u 0 * x 1) * u 0
          linear_combination -x 1 * hsq
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private lemma differentiableAt_deriv_of_contDiffAt_two {g : ℝ → ℂ} {ρ : ℝ}
    (hg : ContDiffAt ℝ 2 g ρ) : DifferentiableAt ℝ (deriv g) ρ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) ρ :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hfd.clm_apply (differentiableAt_const (1 : ℝ))

/-- Radial planar Laplacian formula: for $r \neq r'$ and a function $g : \mathbb{R} \to \mathbb{C}$
that is $C^2$ at $\rho = \|r - r'\|$,
$\Delta(y \mapsto g(\|y - r'\|))(r) = g''(\rho) + \rho^{-1} g'(\rho)$. -/
theorem laplacian_comp_norm_sub {g : ℝ → ℂ} {r r' : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ r')
    (hg : ContDiffAt ℝ 2 g ‖r - r'‖) :
    Laplacian.laplacian (fun y ↦ g ‖y - r'‖) r =
      deriv (deriv g) ‖r - r'‖ + (‖r - r'‖⁻¹ : ℂ) * deriv g ‖r - r'‖ := by
  set ρ : ℝ := ‖r - r'‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  let e_r : EuclideanSpace ℝ (Fin 2) := ρ⁻¹ • (r - r')
  have hr_sub : r - r' = ρ • e_r := by
    dsimp only [e_r]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have he_r_norm : ‖e_r‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), inv_mul_cancel₀ hρ.ne']
  let b := unitOrthonormalBasis2D he_r_norm
  have hF_smooth : ContDiffAt ℝ 2 (fun y ↦ g ‖y - r'‖) r :=
    hg.comp r ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hr))
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y ↦ g ‖y - r'‖) b) r, Fin.sum_univ_two]
  have hb0 : b 0 = e_r := by simp [b, unitOrthonormalBasis2D]
  have hb1 : b 1 = orthoRot2D e_r := by simp [b, unitOrthonormalBasis2D]
  rw [hb0, hb1]
  have hline_r := iteratedFDeriv_two_line hF_smooth e_r
  have hline_t := iteratedFDeriv_two_line hF_smooth (orthoRot2D e_r)
  have hrad_eq : (fun s : ℝ ↦ g ‖(r + s • e_r) - r'‖) =ᶠ[𝓝 0] fun s : ℝ ↦ g (ρ + s) := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hρ)] with s (hs : -ρ < s)
    have hvec : (r + s • e_r) - r' = (ρ + s) • e_r := by
      calc (r + s • e_r) - r' = (r - r') + s • e_r := by abel
        _ = ρ • e_r + s • e_r := by rw [hr_sub]
        _ = (ρ + s) • e_r := (add_smul ρ s e_r).symm
    rw [hvec, norm_smul, he_r_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hg_d1 : ∀ᶠ t in 𝓝 ρ, DifferentiableAt ℝ g t :=
    (hg.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hg_d2 : DifferentiableAt ℝ (deriv g) ρ := differentiableAt_deriv_of_contDiffAt_two hg
  have hadd_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ρ + s) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_add ρ
  have hrad_d1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ g ‖(r + s • e_r) - r'‖) t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ deriv g (ρ + t) := by
    have hd_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (ρ + t) :=
      (hadd_deriv 0).continuousAt.eventually (by simpa using hg_d1)
    filter_upwards [hrad_eq.deriv, hd_near] with t ht1 ht2
    rw [ht1]
    exact (((ht2.hasDerivAt.scomp t (hadd_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul _ _)).deriv
  have hrad_d2 : HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ g ‖(r + s • e_r) - r'‖) t)
      (deriv (deriv g) ρ) 0 := by
    have hg_d2' : DifferentiableAt ℝ (deriv g) (ρ + 0) := by simpa using hg_d2
    have h := (hg_d2'.hasDerivAt.scomp 0 (hadd_deriv 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [add_zero, one_smul] at h
    exact h.congr_of_eventuallyEq hrad_d1
  have htan_norm : ∀ s : ℝ,
      ‖(r + s • orthoRot2D e_r) - r'‖ = Real.sqrt (ρ ^ 2 + s ^ 2) := fun s ↦ by
    have hvec : (r + s • orthoRot2D e_r) - r' = ρ • e_r + s • orthoRot2D e_r := by
      calc (r + s • orthoRot2D e_r) - r' = (r - r') + s • orthoRot2D e_r := by abel
        _ = ρ • e_r + s • orthoRot2D e_r := by rw [hr_sub]
    have hsq : ‖ρ • e_r + s • orthoRot2D e_r‖ ^ 2 = ρ ^ 2 + s ^ 2 := by
      rw [norm_add_sq_real, norm_smul ρ e_r, norm_smul s (orthoRot2D e_r), he_r_norm,
        norm_orthoRot2D, he_r_norm, inner_smul_left, inner_smul_right, inner_self_orthoRot2D]
      simp [sq]
    rw [hvec, ← Real.sqrt_sq (norm_nonneg _), hsq]
  let σ : ℝ → ℝ := fun s ↦ Real.sqrt (ρ ^ 2 + s ^ 2)
  have hσ_pos : ∀ s : ℝ, 0 < ρ ^ 2 + s ^ 2 := fun s ↦ by positivity
  have hσ_deriv : ∀ s : ℝ, HasDerivAt σ (s / σ s) s := fun s ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ ρ ^ 2 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (ρ ^ 2)
    refine ((Real.hasDerivAt_sqrt (hσ_pos s).ne').comp s hq).congr_deriv ?_
    dsimp only [σ]; field_simp [(Real.sqrt_pos.mpr (hσ_pos s)).ne']
  have hσ0 : σ 0 = ρ := by dsimp only [σ]; rw [sq 0, mul_zero, add_zero, Real.sqrt_sq hρ.le]
  have htan_d1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ g ‖(r + s • orthoRot2D e_r) - r'‖) t = (t / σ t) • deriv g (σ t) := by
    have hd_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (σ t) :=
      (hσ_deriv 0).continuousAt.eventually (hσ0.symm ▸ hg_d1)
    filter_upwards [hd_near] with t ht
    simp_rw [htan_norm]
    exact ((ht.hasDerivAt.scomp t (hσ_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have htan_d2 : HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ g ‖(r + s • orthoRot2D e_r) - r'‖) t)
      ((ρ⁻¹ : ℂ) * deriv g ρ) 0 := by
    have hquot : HasDerivAt (fun t : ℝ ↦ t / σ t) ρ⁻¹ 0 :=
      ((hasDerivAt_id (0 : ℝ)).div (hσ_deriv 0) (by rw [hσ0]; exact hρ.ne')).congr_deriv
        (by rw [id_eq, hσ0]; simp [sq])
    have hdg_σ : HasDerivAt (fun t : ℝ ↦ deriv g (σ t)) 0 0 :=
      (((hσ0 ▸ hg_d2).hasDerivAt.scomp 0 (hσ_deriv 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hsmul := (hquot.smul hdg_σ).congr_deriv
      (by rw [hσ0, zero_div, zero_smul, zero_add, Complex.real_smul, Complex.ofReal_inv])
    exact hsmul.congr_of_eventuallyEq htan_d1
  rw [hline_r.unique hrad_d2, hline_t.unique htan_d2]

/-- Two-dimensional free-space Helmholtz Green's function
$G_k(r, r') = \frac{1}{4 i} H_0^{(1)}(k \|r - r'\|)$. -/
def helmholtzGreen2D (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (1 / (4 * Complex.I)) * hankelH1 0 (k * ‖r - r'‖)

/-- Unfolding formula for `helmholtzGreen2D`. -/
theorem helmholtzGreen2D_def (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k r r' = (1 / (4 * Complex.I)) * hankelH1 0 (k * ‖r - r'‖) := rfl

/-- Symmetry $G_k(r, r') = G_k(r', r)$ of the two-dimensional free-space Green's function. -/
theorem helmholtzGreen2D_comm (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k r r' = helmholtzGreen2D k r' r := by
  rw [helmholtzGreen2D_def, helmholtzGreen2D_def, norm_sub_rev]

/-- Pointwise homogeneous two-dimensional Helmholtz PDE $(\Delta + k^2) G_k(\cdot, r')(r) = 0$
for $k > 0$ and $r \neq r'$. -/
theorem helmholtzOp2D_helmholtzGreen2D {k : ℝ} (hk : 0 < k)
    {r r' : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ r') :
    helmholtzOp2D k (fun y ↦ helmholtzGreen2D k y r') r = 0 := by
  set ρ : ℝ := ‖r - r'‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hkρ : 0 < k * ρ := mul_pos hk hρ
  let g : ℝ → ℂ := fun s ↦ (1 / (4 * Complex.I)) * hankelH1 0 (k * s)
  have hH_smooth := contDiffOn_hankelH1 (by norm_num : (-1 / 2 : ℝ) < 0)
  have hg_smooth : ContDiffOn ℝ ∞ g (Ioi 0) :=
    contDiffOn_const.mul (hH_smooth.comp (contDiff_const.mul contDiff_id).contDiffOn
      fun _ (hs : 0 < _) ↦ mul_pos hk hs)
  have hg_c2 : ContDiffAt ℝ 2 g ρ :=
    (hg_smooth.contDiffAt (isOpen_Ioi.mem_nhds hρ)).of_le (by simp)
  have hmul_k : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ k * t) k s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul k
  have hH_d1 : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ hankelH1 0 (k * t)) ((k : ℂ) * deriv (hankelH1 0) (k * s)) s :=
    fun s hs ↦ by
      have hd : DifferentiableAt ℝ (hankelH1 0) (k * s) :=
        (hH_smooth.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hk hs))).differentiableAt (by simp)
      exact ((hd.hasDerivAt.scomp s (hmul_k s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [Complex.real_smul])
  have hg_d1_near : deriv g =ᶠ[𝓝 ρ]
      fun s : ℝ ↦ (1 / (4 * Complex.I)) * ((k : ℂ) * deriv (hankelH1 0) (k * s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with s hs
    exact ((hH_d1 s hs).const_mul (1 / (4 * Complex.I))).deriv
  have hH_d2 : DifferentiableAt ℝ (deriv (hankelH1 0)) (k * ρ) :=
    differentiableAt_deriv_of_contDiffAt_two
      ((hH_smooth.contDiffAt (isOpen_Ioi.mem_nhds hkρ)).of_le (by simp))
  have hg_d2_at : HasDerivAt (deriv g)
      ((1 / (4 * Complex.I)) * ((k : ℂ) ^ 2 * deriv (deriv (hankelH1 0)) (k * ρ))) ρ := by
    have hd := (((hH_d2.hasDerivAt.scomp ρ (hmul_k ρ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).const_mul (k : ℂ) |>.const_mul (1 / (4 * Complex.I)))
    refine (hd.congr_of_eventuallyEq hg_d1_near).congr_deriv ?_
    rw [Complex.real_smul]; ring
  rw [helmholtzOp2D_def]
  change Laplacian.laplacian (fun y ↦ g ‖y - r'‖) r + (k : ℂ) ^ 2 * g ρ = 0
  rw [laplacian_comp_norm_sub hr hg_c2]
  change deriv (deriv g) ρ + (ρ : ℂ)⁻¹ * deriv g ρ + (k : ℂ) ^ 2 * g ρ = 0
  rw [hg_d2_at.deriv, hg_d1_near.self_of_nhds]
  dsimp only [g]
  have hode := sq_mul_deriv_deriv_hankelH1_zero_add hkρ
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  rw [Complex.ofReal_mul] at hode
  field_simp [hρC, Complex.I_ne_zero]
  refine mul_left_cancel₀ hρC ?_
  rw [mul_zero]
  linear_combination hode

/-- The two-dimensional free-space Green's function $r \mapsto G_k(r, r')$ is a $C^2$ solution of
the homogeneous two-dimensional Helmholtz equation on $\{r'\}^c$ for every $k > 0$. -/
theorem satisfiesHelmholtz2D_helmholtzGreen2D {k : ℝ} (hk : 0 < k)
    (r' : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesHelmholtz2D k (fun r ↦ helmholtzGreen2D k r r') {r'}ᶜ := by
  refine ⟨fun r (hr : r ≠ r') ↦ ?_, fun r (hr : r ≠ r') ↦ helmholtzOp2D_helmholtzGreen2D hk hr⟩
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ k * ‖y - r'‖) r :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hr))
  have hkρ : 0 < k * ‖r - r'‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hr))
  have hH : ContDiffAt ℝ 2 (hankelH1 0) (k * ‖r - r'‖) :=
    ((contDiffOn_hankelH1 (by norm_num : (-1 / 2 : ℝ) < 0)).contDiffAt
      (isOpen_Ioi.mem_nhds hkρ)).of_le (by simp)
  exact (contDiffAt_const.mul (hH.comp r hnorm)).contDiffWithinAt

/-! ### Rough-surface geometry, normal-derivative kernel, and L-R integral splitting -/

/-- Point $(x, h(x)) \in \mathbb{R}^2$ on the one-dimensional surface graph $z = h(x)$. -/
def surfacePoint (h : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, h x]

/-- Unfolding formula for `surfacePoint`. -/
theorem surfacePoint_def (h : ℝ → ℝ) (x : ℝ) : surfacePoint h x = !₂[x, h x] := rfl

/-- Coordinate access for `surfacePoint`. -/
@[simp, grind =]
theorem surfacePoint_apply (h : ℝ → ℝ) (x : ℝ) (i : Fin 2) :
    surfacePoint h x i = ![x, h x] i := rfl

/-- Two graph points on $z = h(x)$ agree if and only if their horizontal coordinates agree. -/
@[simp, grind =]
theorem surfacePoint_inj {h : ℝ → ℝ} {x x' : ℝ} :
    surfacePoint h x = surfacePoint h x' ↔ x = x' :=
  ⟨fun heq ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq,
    fun hxx' ↦ hxx' ▸ rfl⟩

/-- Arclength Jacobian factor $\mathrm{d}S / \mathrm{d}x = \sqrt{1 + h'(x)^2}$ of $z = h(x)$. -/
def surfaceJacobian (h : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 + deriv h x ^ 2)

/-- Unfolding formula for `surfaceJacobian`. -/
theorem surfaceJacobian_def (h : ℝ → ℝ) (x : ℝ) :
    surfaceJacobian h x = Real.sqrt (1 + deriv h x ^ 2) := rfl

/-- Strict positivity $\sqrt{1 + h'(x)^2} > 0$ of the surface arclength Jacobian. -/
theorem surfaceJacobian_pos (h : ℝ → ℝ) (x : ℝ) : 0 < surfaceJacobian h x :=
  Real.sqrt_pos.mpr (by positivity)

/-- Nonvanishing of the surface arclength Jacobian. -/
theorem surfaceJacobian_ne_zero (h : ℝ → ℝ) (x : ℝ) : surfaceJacobian h x ≠ 0 :=
  (surfaceJacobian_pos h x).ne'

/-- On any flat horizontal surface $h \equiv c$, the arclength Jacobian is identically $1$. -/
@[simp]
theorem surfaceJacobian_const (c x : ℝ) : surfaceJacobian (fun _ ↦ c) x = 1 := by
  rw [surfaceJacobian_def, deriv_const]; norm_num

/-- Outward (downward) unit normal vector
$n(x) = (1 + h'(x)^2)^{-1/2}\,(h'(x), -1)$ along the surface graph $z = h(x)$. -/
def downwardNormal (h : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (surfaceJacobian h x)⁻¹ • !₂[deriv h x, -1]

/-- Unfolding formula for `downwardNormal`. -/
theorem downwardNormal_def (h : ℝ → ℝ) (x : ℝ) :
    downwardNormal h x = (surfaceJacobian h x)⁻¹ • !₂[deriv h x, -1] := rfl

/-- Unit-length normalization $\|n(x)\| = 1$ of `downwardNormal`. -/
@[simp, grind =]
theorem norm_downwardNormal (h : ℝ → ℝ) (x : ℝ) : ‖downwardNormal h x‖ = 1 := by
  rw [downwardNormal_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (surfaceJacobian_pos h x)), EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs, neg_sq, one_pow, add_comm (deriv h x ^ 2) 1]
  exact inv_mul_cancel₀ (surfaceJacobian_ne_zero h x)

/-- Exact orthogonality $\langle n(x), (1, h'(x)) \rangle_{\mathbb{R}} = 0$ between the downward
unit normal and the surface tangent vector. -/
@[simp, grind =]
theorem inner_downwardNormal_tangent (h : ℝ → ℝ) (x : ℝ) :
    ⟪downwardNormal h x, !₂[(1 : ℝ), deriv h x]⟫_ℝ = 0 := by
  rw [downwardNormal_def, inner_smul_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Downward orientation $n_z(x) < 0$ of `downwardNormal`. -/
theorem downwardNormal_snd_neg (h : ℝ → ℝ) (x : ℝ) : downwardNormal h x 1 < 0 := by
  change (surfaceJacobian h x)⁻¹ * (-1 : ℝ) < 0
  linarith [inv_pos.mpr (surfaceJacobian_pos h x)]

/-- Normal-derivative double-layer surface kernel pulled back to horizontal coordinate $x' \in
\mathbb{R}$: $\frac{\partial G_k(r, r'(x'))}{\partial n(x')} \frac{\mathrm{d}S}{\mathrm{d}x'}$. -/
def helmholtzDoubleLayerDensity (k : ℝ) (h : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (x' : ℝ) : ℂ :=
  fderiv ℝ (fun y ↦ helmholtzGreen2D k r y) (surfacePoint h x') (downwardNormal h x') *
    (surfaceJacobian h x' : ℂ)

/-- Unfolding formula for `helmholtzDoubleLayerDensity`. -/
theorem helmholtzDoubleLayerDensity_def (k : ℝ) (h : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (x' : ℝ) :
    helmholtzDoubleLayerDensity k h r x' =
      fderiv ℝ (fun y ↦ helmholtzGreen2D k r y) (surfacePoint h x') (downwardNormal h x') *
        (surfaceJacobian h x' : ℂ) := rfl

private lemma hasFDerivAt_norm_sub_right {r y : EuclideanSpace ℝ (Fin 2)} (hry : r ≠ y) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖r - z‖)
      (‖r - y‖⁻¹ • innerSL ℝ (y - r)) y := by
  have hyr : y - r ≠ 0 := sub_ne_zero.mpr hry.symm
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - r)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
    (hasFDerivAt_id y).sub_const r
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_pos_iff.mpr hyr).ne')).comp_hasFDerivAt
    y hsub.norm_sq
  refine (hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev])).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_id,
    add_apply, innerSL_apply_apply, smul_eq_mul, two_smul,
    Real.sqrt_sq (norm_nonneg _), norm_sub_rev r y]
  field_simp [(norm_pos_iff.mpr hyr).ne']
  ring

/-- Explicit Jacobian-cancellation formula for `helmholtzDoubleLayerDensity` at any observation
point $r \neq (x', h(x'))$ when $k > 0$. -/
theorem helmholtzDoubleLayerDensity_eq_of_ne {k : ℝ} (hk : 0 < k) (h : ℝ → ℝ)
    {r : EuclideanSpace ℝ (Fin 2)} {x' : ℝ} (hr : r ≠ surfacePoint h x') :
    helmholtzDoubleLayerDensity k h r x' =
      (1 / (4 * Complex.I)) * ((k / ‖r - surfacePoint h x'‖ : ℝ) : ℂ) *
        deriv (hankelH1 0) (k * ‖r - surfacePoint h x'‖) *
        (((x' - r 0) * deriv h x' - (h x' - r 1) : ℝ) : ℂ) := by
  set y₀ := surfacePoint h x'
  set ρ := ‖r - y₀‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hH_diff : DifferentiableAt ℝ (hankelH1 0) (k * ‖r - y₀‖) :=
    ((contDiffOn_hankelH1 (by norm_num : (-1 / 2 : ℝ) < 0)).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hk hρ))).differentiableAt (by simp)
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ k * ‖r - y‖)
      ((k * ρ⁻¹) • innerSL ℝ (y₀ - r)) y₀ := by
    simpa [smul_smul] using (hasFDerivAt_norm_sub_right hr).const_mul k
  let g₁ : ℝ → ℂ := fun t ↦ (1 / (4 * Complex.I)) * hankelH1 0 t
  have hg₁ : HasDerivAt g₁ ((1 / (4 * Complex.I)) * deriv (hankelH1 0) (k * ρ)) (k * ‖r - y₀‖) :=
    ((hH_diff.hasDerivAt.const_mul (1 / (4 * Complex.I))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hG : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ helmholtzGreen2D k r y)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          ((1 / (4 * Complex.I)) * deriv (hankelH1 0) (k * ρ))).comp
        ((k * ρ⁻¹) • innerSL ℝ (y₀ - r))) y₀ :=
    (hg₁.hasFDerivAt.comp y₀ harg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [helmholtzDoubleLayerDensity_def, hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, Complex.real_smul, smul_eq_mul]
  set ip : ℝ := ⟪y₀ - r, downwardNormal h x'⟫_ℝ
  have hinner : ip * surfaceJacobian h x' = (x' - r 0) * deriv h x' - (h x' - r 1) := by
    dsimp only [ip]
    rw [downwardNormal_def, inner_smul_right, mul_comm (surfaceJacobian h x')⁻¹,
      mul_assoc, inv_mul_cancel₀ (surfaceJacobian_ne_zero h x'), mul_one]
    simp only [y₀, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, surfacePoint_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hinnerC : (ip : ℂ) * (surfaceJacobian h x' : ℂ) =
      (((x' - r 0) * deriv h x' - (h x' - r 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hinner]
  calc (((k * ρ⁻¹ * ip : ℝ) : ℂ) *
          ((1 / (4 * Complex.I)) * deriv (hankelH1 0) (k * ρ))) * (surfaceJacobian h x' : ℂ)
      = (1 / (4 * Complex.I)) * ((k * ρ⁻¹ : ℝ) : ℂ) * deriv (hankelH1 0) (k * ρ) *
          ((ip : ℂ) * (surfaceJacobian h x' : ℂ)) := by push_cast; ring
    _ = (1 / (4 * Complex.I)) * ((k / ρ : ℝ) : ℂ) * deriv (hankelH1 0) (k * ρ) *
          (((x' - r 0) * deriv h x' - (h x' - r 1) : ℝ) : ℂ) := by
          rw [hinnerC, ← div_eq_mul_inv]

/-- On-surface double-layer integral kernel
$K_{k, h}(x, x') = \frac{\partial G_k((x, h(x)), (x', h(x')))}{\partial n(x')}
\frac{\mathrm{d}S}{\mathrm{d}x'}$. -/
def roughSurfaceKernel (k : ℝ) (h : ℝ → ℝ) (x x' : ℝ) : ℂ :=
  helmholtzDoubleLayerDensity k h (surfacePoint h x) x'

/-- Unfolding formula for `roughSurfaceKernel`. -/
theorem roughSurfaceKernel_def (k : ℝ) (h : ℝ → ℝ) (x x' : ℝ) :
    roughSurfaceKernel k h x x' = helmholtzDoubleLayerDensity k h (surfacePoint h x) x' := rfl

/-- Explicit Jacobian-cancellation formula for `roughSurfaceKernel` when $k > 0$ and $x \neq x'$,
showing that `surfaceJacobian` cancels its inverse so the geometric numerator equals
$(x' - x) h'(x') - (h(x') - h(x))$. -/
theorem roughSurfaceKernel_eq_of_ne {k : ℝ} (hk : 0 < k) (h : ℝ → ℝ)
    {x x' : ℝ} (hxx' : x ≠ x') :
    roughSurfaceKernel k h x x' =
      (1 / (4 * Complex.I)) *
        ((k / ‖surfacePoint h x - surfacePoint h x'‖ : ℝ) : ℂ) *
        deriv (hankelH1 0) (k * ‖surfacePoint h x - surfacePoint h x'‖) *
        (((x' - x) * deriv h x' - (h x' - h x) : ℝ) : ℂ) := by
  rw [roughSurfaceKernel_def,
    helmholtzDoubleLayerDensity_eq_of_ne hk h (surfacePoint_inj.not.mpr hxx')]
  simp

/-- Flat-surface exact vanishing theorem: on any horizontal plane $h \equiv c$, the normal
derivative surface kernel `roughSurfaceKernel k (fun _ ↦ c) x x'` vanishes identically for all
$k, c, x, x' \in \mathbb{R}$. -/
@[simp]
theorem roughSurfaceKernel_const_eq_zero (k c x x' : ℝ) :
    roughSurfaceKernel k (fun _ ↦ c) x x' = 0 := by
  rw [roughSurfaceKernel_def, helmholtzDoubleLayerDensity_def]
  set r := surfacePoint (fun _ ↦ c) x
  set y₀ := surfacePoint (fun _ ↦ c) x'
  set n₀ := downwardNormal (fun _ ↦ c) x'
  by_cases hd : DifferentiableAt ℝ (fun y ↦ helmholtzGreen2D k r y) y₀
  · let φ : ℝ → ℂ := fun t ↦ helmholtzGreen2D k r (y₀ + t • n₀)
    have heven : ∀ t : ℝ, φ (-t) = φ t := fun t ↦ by
      dsimp only [φ, helmholtzGreen2D]; congr 2
      have hsq : ‖r - (y₀ + (-t) • n₀)‖ ^ 2 = ‖r - (y₀ + t • n₀)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two, r, y₀, n₀, surfacePoint_def, downwardNormal_def, deriv_const]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (r - (y₀ + t • n₀))), hsq]
    let L : ℂ := fderiv ℝ (fun y ↦ helmholtzGreen2D k r y) y₀ n₀
    have hγ : HasDerivAt (fun t : ℝ ↦ y₀ + t • n₀) n₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n₀).const_add y₀
    have h1 : HasDerivAt φ L 0 := by
      have hd0 : HasFDerivAt (fun y ↦ helmholtzGreen2D k r y)
          (fderiv ℝ (fun y ↦ helmholtzGreen2D k r y) y₀) (y₀ + (0 : ℝ) • n₀) := by
        simpa using hd.hasFDerivAt
      exact (hd0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt φ (-L) 0 := by
      have h1' : HasDerivAt φ L (-(0 : ℝ)) := by simpa using h1
      have hc : HasDerivAt (fun t : ℝ ↦ φ (-t)) (-L) 0 :=
        (((h1'.scomp 0 (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp))
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (heven t).symm)
    have hL0 : L = 0 := by linear_combination (1 / 2 : ℂ) * (h1.unique h2)
    change L * (surfaceJacobian (fun _ ↦ c) x' : ℂ) = 0
    rw [hL0, zero_mul]
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

/-- Total boundary integral surface operator
$(A f)(x) = f(x) - \int_{-\infty}^\infty K(x, x') f(x')\,\mathrm{d}x'$. -/
def totalSurfaceOp (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f x - ∫ x' : ℝ, K x x' * f x'

/-- Unfolding formula for `totalSurfaceOp`. -/
theorem totalSurfaceOp_def (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    totalSurfaceOp K f x = f x - ∫ x' : ℝ, K x x' * f x' := rfl

/-- Repaired left half-line surface operator
$(L f)(x) = f(x) - \int_{(-\infty, x]} K(x, x') f(x')\,\mathrm{d}x'$. -/
def leftSurfaceOp (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f x - ∫ x' in Iic x, K x x' * f x'

/-- Unfolding formula for `leftSurfaceOp`. -/
theorem leftSurfaceOp_def (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    leftSurfaceOp K f x = f x - ∫ x' in Iic x, K x x' * f x' := rfl

/-- Repaired right half-line surface operator
$(R f)(x) = -\int_{(x, \infty)} K(x, x') f(x')\,\mathrm{d}x'$. -/
def rightSurfaceOp (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -∫ x' in Ioi x, K x x' * f x'

/-- Unfolding formula for `rightSurfaceOp`. -/
theorem rightSurfaceOp_def (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    rightSurfaceOp K f x = -∫ x' in Ioi x, K x x' * f x' := rfl

/-- Off-surface scattered wavefield boundary integral
$H_{\mathrm{s}}(r) = \int_{-\infty}^\infty \frac{\partial G_k(r, r'(x'))}{\partial n(x')}
f(x')\,\mathrm{d}S(x')$. -/
def scatteredFieldIntegral (k : ℝ) (h : ℝ → ℝ) (f : ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x' : ℝ, helmholtzDoubleLayerDensity k h r x' * f x'

/-- Unfolding formula for `scatteredFieldIntegral`. -/
theorem scatteredFieldIntegral_def (k : ℝ) (h : ℝ → ℝ) (f : ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    scatteredFieldIntegral k h f r =
      ∫ x' : ℝ, helmholtzDoubleLayerDensity k h r x' * f x' := rfl

/-- Additive Left-Right splitting of the off-surface scattered wavefield integral across any cut
point $x \in \mathbb{R}$. -/
theorem scatteredFieldIntegral_eq_add_Iic_Ioi {k : ℝ} {h : ℝ → ℝ} {f : ℝ → ℂ}
    (r : EuclideanSpace ℝ (Fin 2)) (x : ℝ)
    (hf : Integrable (fun x' ↦ helmholtzDoubleLayerDensity k h r x' * f x')) :
    scatteredFieldIntegral k h f r =
      (∫ x' in Iic x, helmholtzDoubleLayerDensity k h r x' * f x') +
        (∫ x' in Ioi x, helmholtzDoubleLayerDensity k h r x' * f x') := by
  rw [scatteredFieldIntegral_def, ← setIntegral_univ, ← Iic_union_Ioi (a := x),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]

/-- Exact Left-Right operator splitting $(L f)(x) + (R f)(x) = (A f)(x)$ whenever
$x' \mapsto K(x, x') f(x')$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem leftSurfaceOp_add_rightSurfaceOp {K : ℝ → ℝ → ℂ} {f : ℝ → ℂ} (x : ℝ)
    (hf : Integrable (fun x' ↦ K x x' * f x')) :
    leftSurfaceOp K f x + rightSurfaceOp K f x = totalSurfaceOp K f x := by
  have hunion : (∫ x' : ℝ, K x x' * f x') =
      (∫ x' in Iic x, K x x' * f x') + (∫ x' in Ioi x, K x x' * f x') := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := x),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  rw [leftSurfaceOp_def, rightSurfaceOp_def, totalSurfaceOp_def, hunion]
  ring

/-- On any flat horizontal surface $h \equiv c$, `leftSurfaceOp` is the identity operator. -/
@[simp]
theorem leftSurfaceOp_roughSurfaceKernel_const (k c : ℝ) (f : ℝ → ℂ) :
    leftSurfaceOp (roughSurfaceKernel k (fun _ ↦ c)) f = f := by ext x; simp [leftSurfaceOp_def]

/-- On any flat horizontal surface $h \equiv c$, `rightSurfaceOp` vanishes identically. -/
@[simp]
theorem rightSurfaceOp_roughSurfaceKernel_const (k c : ℝ) (f : ℝ → ℂ) :
    rightSurfaceOp (roughSurfaceKernel k (fun _ ↦ c)) f = 0 := by ext x; simp [rightSurfaceOp_def]

/-- On any flat horizontal surface $h \equiv c$, `totalSurfaceOp` is the identity operator, so the
first term $L^{-1} H_{\mathrm{inc}} = H_{\mathrm{inc}}$ of the L-R series is already the exact
surface field for every incident wave. -/
@[simp]
theorem totalSurfaceOp_roughSurfaceKernel_const (k c : ℝ) (f : ℝ → ℂ) :
    totalSurfaceOp (roughSurfaceKernel k (fun _ ↦ c)) f = f := by ext x; simp [totalSurfaceOp_def]

/-! ### Literal Equation `(3.4)` operators and counterexample witnesses -/

/-- Literal left integral operator $-\int_{(-\infty, x]} K(x, x') f(x')\,\mathrm{d}x'$ omitting the
identity term $f(x)$. -/
def literalEq34LeftOp (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -∫ x' in Iic x, K x x' * f x'

/-- Unfolding formula for `literalEq34LeftOp`. -/
theorem literalEq34LeftOp_def (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    literalEq34LeftOp K f x = -∫ x' in Iic x, K x x' * f x' := rfl

/-- Literal right integral operator $+\int_{(x, \infty)} K(x, x') f(x')\,\mathrm{d}x'$ carrying the
positive sign printed in the source formula. -/
def literalEq34RightOp (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ x' in Ioi x, K x x' * f x'

/-- Unfolding formula for `literalEq34RightOp`. -/
theorem literalEq34RightOp_def (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) :
    literalEq34RightOp K f x = ∫ x' in Ioi x, K x x' * f x' := rfl

/-- Flat-surface counterexample: on $h \equiv 0$ with nonzero incident plane wave
$f(x) = \psi_{\mathrm{inc}}(x, 0)$ at wavenumber $k = 1$ and any angle $\theta$, the kernel product
is integrable everywhere, yet `literalEq34LeftOp + literalEq34RightOp = 0` while `totalSurfaceOp`
equals `f ≠ 0`. -/
theorem literalEq34_flat_surface_ne_totalSurfaceOp (θ : ℝ) :
    let K := roughSurfaceKernel 1 (fun _ ↦ 0)
    let f := fun x : ℝ ↦ incidentPlaneWave2D 1 θ (surfacePoint (fun _ ↦ 0) x)
    (∀ x : ℝ, Integrable (fun x' ↦ K x x' * f x')) ∧
      literalEq34LeftOp K f + literalEq34RightOp K f = 0 ∧
      literalEq34LeftOp K f + literalEq34RightOp K f ≠ totalSurfaceOp K f := by
  intro K f
  have hint : ∀ x : ℝ, Integrable (fun x' ↦ K x x' * f x') := fun _ ↦ by simp [K]
  have hzero : literalEq34LeftOp K f + literalEq34RightOp K f = 0 := by
    ext x; simp [K, literalEq34LeftOp_def, literalEq34RightOp_def]
  refine ⟨hint, hzero, ?_⟩
  rw [hzero]
  intro heq
  have h0 := congrFun heq 0
  rw [Pi.zero_apply, totalSurfaceOp_roughSurfaceKernel_const] at h0
  exact incidentPlaneWave2D_ne_zero 1 θ (surfacePoint (fun _ ↦ 0) 0) h0.symm

/-- Smooth rough-surface sign counterexample: on the smooth sinusoidal surface $h(x) = \sin x$,
there exist a positive wavenumber $k > 0$ and a compactly supported $C^\infty$ surface density $f$
vanishing on $(-\infty, 0]$ such that $x' \mapsto K_{k, \sin}(0, x') f(x')$ is integrable on
$\mathbb{R}$, `totalSurfaceOp` is nonzero at $0$, and `literalEq34LeftOp + literalEq34RightOp` at
$0$ equals the exact opposite `-totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0`. -/
theorem exists_smooth_roughSurface_literalEq34_sign_mismatch :
    ∃ (k : ℝ) (f : ℝ → ℂ),
      0 < k ∧
        ContDiff ℝ ∞ f ∧
        HasCompactSupport f ∧
        (∀ x' ≤ 0, f x' = 0) ∧
        Integrable (fun x' ↦ roughSurfaceKernel k Real.sin 0 x' * f x') ∧
        totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 ≠ 0 ∧
        literalEq34LeftOp (roughSurfaceKernel k Real.sin) f 0 +
            literalEq34RightOp (roughSurfaceKernel k Real.sin) f 0 =
          -totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 ∧
        literalEq34LeftOp (roughSurfaceKernel k Real.sin) f 0 +
            literalEq34RightOp (roughSurfaceKernel k Real.sin) f 0 ≠
          totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 := by
  set z₁ : ℝ := Real.besselJZero 1
  have hz₁_pos : 0 < z₁ := Real.besselJZero_pos le_rfl
  have hJ'_ne : deriv (Real.besselJ 0) z₁ ≠ 0 :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero hz₁_pos (Real.besselJ_besselJZero le_rfl)
  let k : ℝ := z₁ / Real.pi
  have hk_pos : 0 < k := div_pos hz₁_pos Real.pi_pos
  let K0 : ℝ → ℂ := roughSurfaceKernel k Real.sin 0
  have hdist_pi : ‖surfacePoint Real.sin 0 - surfacePoint Real.sin Real.pi‖ = Real.pi := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, surfacePoint_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sin_zero, Real.sin_pi, sub_zero, Real.norm_eq_abs, sq_abs,
      zero_sub, neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq Real.pi_pos.le]
  have hk_pi : k * ‖surfacePoint Real.sin 0 - surfacePoint Real.sin Real.pi‖ = z₁ := by
    rw [hdist_pi]; exact div_mul_cancel₀ z₁ Real.pi_pos.ne'
  have hK0_pi_im : (K0 Real.pi).im ≠ 0 := by
    have hval := roughSurfaceKernel_eq_of_ne hk_pos Real.sin Real.pi_pos.ne
    rw [hk_pi, hdist_pi, Real.deriv_sin, Real.cos_pi, Real.sin_pi, Real.sin_zero,
      show (Real.pi - 0) * (-1 : ℝ) - (0 - 0) = -Real.pi by ring] at hval
    have him_eq : (K0 Real.pi).im = (k / 4) * deriv (Real.besselJ 0) z₁ := by
      change (roughSurfaceKernel k Real.sin 0 Real.pi).im = _
      rw [hval]
      have h14 : (1 : ℂ) / (4 * Complex.I) = -(1 / 4 : ℂ) * Complex.I := by
        field_simp [Complex.I_ne_zero]; linear_combination Complex.I_sq
      have hreal : ((k / Real.pi : ℝ) : ℂ) * ((-Real.pi : ℝ) : ℂ) = ((-k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; field_simp [Real.pi_pos.ne']
      have hre_d := re_deriv_hankelH1_eq_deriv_besselJ (by norm_num : (-1 / 2 : ℝ) < 0) hz₁_pos
      have rearr : (1 / (4 * Complex.I)) * ((k / Real.pi : ℝ) : ℂ) * deriv (hankelH1 0) z₁ *
            ((-Real.pi : ℝ) : ℂ) = (((k / 4 : ℝ) : ℂ) * Complex.I) * deriv (hankelH1 0) z₁ := by
        calc (1 / (4 * Complex.I)) * ((k / Real.pi : ℝ) : ℂ) * deriv (hankelH1 0) z₁ *
                ((-Real.pi : ℝ) : ℂ)
            = (1 / (4 * Complex.I)) * (((k / Real.pi : ℝ) : ℂ) * ((-Real.pi : ℝ) : ℂ)) *
                deriv (hankelH1 0) z₁ := by ring
          _ = (-(1 / 4 : ℂ) * Complex.I) * ((-k : ℝ) : ℂ) * deriv (hankelH1 0) z₁ := by
                rw [h14, hreal]
          _ = (((k / 4 : ℝ) : ℂ) * Complex.I) * deriv (hankelH1 0) z₁ := by push_cast; ring
      rw [rearr, Complex.mul_im]; simp [hre_d]
    rw [him_eq]; exact mul_ne_zero (by positivity) hJ'_ne
  have hK0_cont : ContinuousOn K0 (Ioi 0) := by
    have hsp : ContDiff ℝ ∞ (surfacePoint Real.sin) :=
      contDiff_euclidean.mpr fun i ↦ by fin_cases i; exacts [contDiff_id, Real.contDiff_sin]
    have hnorm_on : ContinuousOn (fun x' : ℝ ↦ ‖surfacePoint Real.sin 0 - surfacePoint Real.sin x'‖)
        (Ioi 0) := (continuous_const.sub hsp.continuous).norm.continuousOn
    have hpos_norm : ∀ x' ∈ Ioi (0 : ℝ),
        0 < ‖surfacePoint Real.sin 0 - surfacePoint Real.sin x'‖ := fun x' hx' ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (surfacePoint_inj.not.mpr hx'.out.ne))
    have hdH_cont : ContinuousOn (deriv (hankelH1 0)) (Ioi 0) := fun y (hy : 0 < y) ↦ by
      have hc : ContDiffAt ℝ 2 (hankelH1 0) y :=
        ((contDiffOn_hankelH1 (by norm_num : (-1 / 2 : ℝ) < 0)).contDiffAt
          (isOpen_Ioi.mem_nhds hy)).of_le (by simp)
      exact (differentiableAt_deriv_of_contDiffAt_two hc).continuousAt.continuousWithinAt
    have hc1 : ContinuousOn
        (fun x' : ℝ ↦ ((k / ‖surfacePoint Real.sin 0 - surfacePoint Real.sin x'‖ : ℝ) : ℂ))
        (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div hnorm_on fun x' hx' ↦ (hpos_norm x' hx').ne')
    have hc2 : ContinuousOn
        (fun x' : ℝ ↦ deriv (hankelH1 0)
          (k * ‖surfacePoint Real.sin 0 - surfacePoint Real.sin x'‖)) (Ioi 0) :=
      hdH_cont.comp (continuousOn_const.mul hnorm_on) fun x' hx' ↦
        mul_pos hk_pos (hpos_norm x' hx')
    have hc3 : ContinuousOn
        (fun x' : ℝ ↦ (((x' - 0) * deriv Real.sin x' - (Real.sin x' - Real.sin 0) : ℝ) : ℂ))
        (Ioi 0) := by simp_rw [Real.deriv_sin]; fun_prop
    exact (((continuousOn_const.mul hc1).mul hc2).mul hc3).congr fun x' (hx' : 0 < x') ↦
      roughSurfaceKernel_eq_of_ne hk_pos Real.sin hx'.ne
  have hg_contAt : ContinuousAt (fun x' : ℝ ↦ (K0 x').im) Real.pi :=
    Complex.continuous_im.continuousAt.comp
      (hK0_cont.continuousAt (isOpen_Ioi.mem_nhds Real.pi_pos))
  set m : ℝ := |(K0 Real.pi).im| / 2
  have hm_pos : 0 < m := half_pos (abs_pos.mpr hK0_pi_im)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.continuousAt_iff.mp hg_contAt m hm_pos
  let δ : ℝ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := min_le_right _ _
  let χ : ContDiffBump Real.pi := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let f : ℝ → ℂ := fun x' ↦ (χ x' : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hf_supp : HasCompactSupport f := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_zero_outside : ∀ x' : ℝ, x' ∉ Icc (Real.pi - δ) (Real.pi + δ) → f x' = 0 := by
    intro x' hx'
    have hdist : δ ≤ dist x' Real.pi := by
      rw [Real.dist_eq]; by_contra! hlt; rw [abs_lt] at hlt; exact hx' ⟨by linarith, by linarith⟩
    simp [f, χ.zero_of_le_dist hdist]
  have hf_le_zero : ∀ x' ≤ 0, f x' = 0 := fun x' hx' ↦
    hf_zero_outside x' fun hmem ↦ by linarith [hmem.1, hδ_le_pi2]
  have hIcc_sub : Icc (Real.pi - δ) (Real.pi + δ) ⊆ Ioi 0 := fun x' hx' ↦ by
    change 0 < x'; linarith [hx'.1, hδ_le_pi2, Real.pi_pos]
  have hint : Integrable (fun x' ↦ K0 x' * f x') := by
    have hint_on : IntegrableOn (fun x' ↦ K0 x' * f x') (Icc (Real.pi - δ) (Real.pi + δ)) :=
      ((hK0_cont.mono hIcc_sub).mul hf_smooth.continuous.continuousOn).integrableOn_compact
        isCompact_Icc
    rw [← integrableOn_univ]
    refine (integrableOn_iff_integrable_of_support_subset (s := Icc (Real.pi - δ) (Real.pi + δ))
      ?_).mp hint_on |>.integrableOn
    intro x' hx'; by_contra hnot; exact hx' (by simp [hf_zero_outside x' hnot])
  have hIic_zero : ∫ x' in Iic (0 : ℝ), K0 x' * f x' = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x' (hx' : x' ≤ 0) ↦ by
      rw [hf_le_zero x' hx', mul_zero]
  have hIoi_ne : ∫ x' in Ioi (0 : ℝ), K0 x' * f x' ≠ 0 := by
    intro h0
    have him_comm : (∫ x' in Ioi (0 : ℝ), K0 x' * f x').im =
        ∫ x' in Ioi (0 : ℝ), (K0 x' * f x').im :=
      (Complex.imCLM.integral_comp_comm hint.integrableOn).symm
    have him0 : ∫ x' in Ioi (0 : ℝ), (K0 x' * f x').im = 0 := by
      rw [← him_comm, h0, Complex.zero_im]
    have heq_Icc : ∫ x' in Ioi (0 : ℝ), (K0 x' * f x').im =
        ∫ x' in Icc (Real.pi - δ) (Real.pi + δ), (K0 x').im * χ x' := by
      have h1 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        (f := fun x' : ℝ ↦ (K0 x' * f x').im)
        measurableSet_Ioi.nullMeasurableSet hIcc_sub
        (Eventually.of_forall fun x' hx' ↦ by rw [hf_zero_outside x' hx'.2, mul_zero]; rfl)
      rw [h1]
      exact setIntegral_congr_fun measurableSet_Icc fun x' _ ↦ by simp [f]
    rw [heq_Icc] at him0
    let s : ℝ := if 0 < (K0 Real.pi).im then 1 else -1
    have hs_mul : s * (K0 Real.pi).im = 2 * m := by
      dsimp only [s, m]; split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hK0_pi_im)]; ring
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> simp
    have hpt_lb : ∀ x' ∈ Icc (Real.pi - δ) (Real.pi + δ),
        m * χ x' ≤ s * ((K0 x').im * χ x') := fun x' hx' ↦ by
      have hd : dist x' Real.pi < δ₀ :=
        (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ :
          dist x' Real.pi ≤ δ).trans_lt hδ_lt_δ₀
      have hclose : |(K0 x').im - (K0 Real.pi).im| < m := by simpa [Real.dist_eq] using hball hd
      have hdiff : |s * ((K0 x').im - (K0 Real.pi).im)| < m := by rwa [abs_mul, hs_abs, one_mul]
      have hlo : m ≤ s * (K0 x').im := by
        have := neg_abs_le (s * ((K0 x').im - (K0 Real.pi).im))
        linarith [hs_mul, show s * ((K0 x').im - (K0 Real.pi).im) =
          s * (K0 x').im - s * (K0 Real.pi).im by ring]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hlo (χ.nonneg' x')
    have hint_g : IntegrableOn (fun x' : ℝ ↦ s * ((K0 x').im * χ x'))
        (Icc (Real.pi - δ) (Real.pi + δ)) :=
      (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn
        (hK0_cont.mono hIcc_sub)).mul χ.continuous.continuousOn)).integrableOn_compact isCompact_Icc
    have hint_m : IntegrableOn (fun x' : ℝ ↦ m * χ x') (Icc (Real.pi - δ) (Real.pi + δ)) :=
      (continuous_const.mul χ.continuous).continuousOn.integrableOn_compact isCompact_Icc
    have hmono1 := setIntegral_mono_on hint_m hint_g measurableSet_Icc hpt_lb
    have hsub_in : Icc (Real.pi - δ / 2) (Real.pi + δ / 2) ⊆ Icc (Real.pi - δ) (Real.pi + δ) :=
      fun x' hx' ↦ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hmono2 := setIntegral_mono_set hint_m
      (Eventually.of_forall fun x' ↦ mul_nonneg hm_pos.le (χ.nonneg' x')) hsub_in.eventuallySubset
    have hinner_eval : ∫ x' in Icc (Real.pi - δ / 2) (Real.pi + δ / 2), m * χ x' = m * δ := by
      have hone : ∀ x' ∈ Icc (Real.pi - δ / 2) (Real.pi + δ / 2), m * χ x' = m := fun x' hx' ↦ by
        have hmem : x' ∈ Metric.closedBall Real.pi χ.rIn := by
          change dist x' Real.pi ≤ δ / 2
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        rw [χ.one_of_mem_closedBall hmem, mul_one]
      rw [setIntegral_congr_fun measurableSet_Icc hone, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have hrhs0 : ∫ x' in Icc (Real.pi - δ) (Real.pi + δ), s * ((K0 x').im * χ x') = 0 := by
      rw [integral_const_mul, him0, mul_zero]
    linarith [mul_pos hm_pos hδ_pos]
  have htot_eq : totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 =
      -∫ x' in Ioi (0 : ℝ), K0 x' * f x' := by
    rw [totalSurfaceOp_def, hf_le_zero 0 le_rfl, zero_sub, ← setIntegral_univ,
      ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, hIic_zero, zero_add]
  have hlit_eq : literalEq34LeftOp (roughSurfaceKernel k Real.sin) f 0 +
      literalEq34RightOp (roughSurfaceKernel k Real.sin) f 0 =
      ∫ x' in Ioi (0 : ℝ), K0 x' * f x' := by
    rw [literalEq34LeftOp_def, literalEq34RightOp_def]
    change -(∫ x' in Iic (0 : ℝ), K0 x' * f x') + ∫ x' in Ioi (0 : ℝ), K0 x' * f x' = _
    rw [hIic_zero, neg_zero, zero_add]
  have htot_ne : totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 ≠ 0 := by
    rw [htot_eq, neg_ne_zero]; exact hIoi_ne
  have hsign : literalEq34LeftOp (roughSurfaceKernel k Real.sin) f 0 +
      literalEq34RightOp (roughSurfaceKernel k Real.sin) f 0 =
      -totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 := by rw [hlit_eq, htot_eq, neg_neg]
  have hne : literalEq34LeftOp (roughSurfaceKernel k Real.sin) f 0 +
      literalEq34RightOp (roughSurfaceKernel k Real.sin) f 0 ≠
      totalSurfaceOp (roughSurfaceKernel k Real.sin) f 0 := by
    rw [hsign]; intro heq; apply htot_ne; linear_combination -(1 / 2 : ℂ) * heq
  exact ⟨k, f, hk_pos, hf_smooth, hf_supp, hf_le_zero, hint, htot_ne, hsign, hne⟩

end Papers.arxiv_2508_12342

end
