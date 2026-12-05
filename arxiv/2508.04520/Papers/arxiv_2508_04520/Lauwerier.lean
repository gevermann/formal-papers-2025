module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.Coefficients
public import Papers.arxiv_2508_04520.OuterPhase
public import TauCeti.Analysis.Contour.StarConvex

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Lauwerier Contour-Residue Bridge for Jacobi Asymptotic Coefficients

Formalizes the saddle-circle and star-convex contour-to-Laplace residue bridge connecting the
contour-integral definition of the Jacobi asymptotic expansion coefficients $\mathcal{A}_j(t_0)$ to
Lauwerier's recursive polynomials $Q_m(\tau)$ and Gamma-weighted Laplace integrals under standard
Lean axioms.

The main theorem is proved uniformly for any non-degenerate complex parameter
$t_0 \in \mathbb{C} \setminus \{0, 1, -1\}$, so that both the outer saddle $t_0 = e^\gamma$
(specialized here to `outerAmplitude` and `outerW`) and the oscillatory saddle $t_0 = e^{i \gamma}$
instantiate the bridge directly.

## Main declarations

* `Papers.«arxiv-2508.04520».localAmp`, `Papers.«arxiv-2508.04520».localPsi`,
  `Papers.«arxiv-2508.04520».localPhaseRatio`, `Papers.«arxiv-2508.04520».localB`: normalized local
  amplitude and logarithmic phase remainder around $v = u - 1 = 0$.
* `Papers.«arxiv-2508.04520».iteratedDeriv_localAmp_zero`,
  `Papers.«arxiv-2508.04520».iteratedDeriv_localB_zero`: Taylor coefficients $(-1)^k a_k(t_0)$ and
  $(-1)^k b_{k+2}(t_0)$ of the local amplitude and phase remainder.
* `Papers.«arxiv-2508.04520».iteratedDeriv_localAmp_mul_exp_localB`: Lauwerier's generating
  identity equating the $m$-th Taylor coefficient of $A(v) e^{-\tau B(v)}$ to $(-1)^m Q_m(\tau)$.
* `Papers.«arxiv-2508.04520».asymptoticCoeff_eq_iteratedDeriv_dslope`,
  `Papers.«arxiv-2508.04520».asymptoticCoeff_eq_contourIntegral_of_starConvex`: general residue and
  star-convex contour-integral representations of $\mathcal{A}_j(t_0)$.
* `Papers.«arxiv-2508.04520».asymptoticCoeffReal_exp_eq_contourIntegral`,
  `Papers.«arxiv-2508.04520».asymptoticCoeffReal_exp_eq_iteratedDeriv`: outer-region
  specializations at $t_0 = e^\gamma$ (`0 < γ`).

## Source correspondence

* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`),
  Section 2 (`Eq:Aj1`) and Section 4 (`APP:A`, `Eq:aju`, `Eq:Ag1`,
  `Eq:ajuh`, `Eq:Ajga`, `Eq:Ajga2`, `Eq:Ag2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Normalized Local Amplitude, Phase, and Slit-Plane Splitting -/

/-- Normalized local amplitude factor around $v = u - 1 = 0$ for parameter $t_0 \in \mathbb{C}$. -/
noncomputable def localAmp (α β : ℝ) (t₀ v : ℂ) : ℂ :=
  (1 + t₀ / (t₀ - 1) * v) ^ (α : ℂ) * (1 + t₀ / (t₀ + 1) * v) ^ (β : ℂ) /
    (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v)

theorem localAmp_def (α β : ℝ) (t₀ v : ℂ) :
    localAmp α β t₀ v = (1 + t₀ / (t₀ - 1) * v) ^ (α : ℂ) *
      (1 + t₀ / (t₀ + 1) * v) ^ (β : ℂ) / (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v) := by rfl

@[simp] theorem localAmp_zero (α β : ℝ) (t₀ : ℂ) : localAmp α β t₀ 0 = 1 := by simp [localAmp]

/-- Normalized local logarithmic phase around $v = u - 1 = 0$ for parameter $t_0 \in \mathbb{C}$. -/
noncomputable def localPsi (t₀ v : ℂ) : ℂ :=
  Complex.log (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v) -
    Complex.log (1 + t₀ / (t₀ - 1) * v) - Complex.log (1 + t₀ / (t₀ + 1) * v)

theorem localPsi_def (t₀ v : ℂ) :
    localPsi t₀ v = Complex.log (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v) -
      Complex.log (1 + t₀ / (t₀ - 1) * v) - Complex.log (1 + t₀ / (t₀ + 1) * v) := by rfl

@[simp] theorem localPsi_zero (t₀ : ℂ) : localPsi t₀ 0 = 0 := by simp [localPsi]

/-- Normalized analytic quadratic quotient of `localPsi t₀` around $v = 0$. -/
noncomputable def localPhaseRatio (t₀ v : ℂ) : ℂ :=
  dslope (dslope (localPsi t₀) 0) 0 v / (-t₀ ^ 2 / (t₀ ^ 2 - 1))

theorem localPhaseRatio_def (t₀ v : ℂ) :
    localPhaseRatio t₀ v = dslope (dslope (localPsi t₀) 0) 0 v / (-t₀ ^ 2 / (t₀ ^ 2 - 1)) := by rfl

/-- Normalized higher-order logarithmic phase remainder $B(v)$ around $v = 0$. -/
noncomputable def localB (t₀ v : ℂ) : ℂ :=
  (t₀ ^ 2 / (t₀ ^ 2 - 1)) * (localPhaseRatio t₀ v - 1)

theorem localB_def (t₀ v : ℂ) :
    localB t₀ v = (t₀ ^ 2 / (t₀ ^ 2 - 1)) * (localPhaseRatio t₀ v - 1) := by rfl

private theorem sq_sub_one_ne_zero {t₀ : ℂ} (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) :
    t₀ ^ 2 - 1 ≠ 0 := by
  rw [show t₀ ^ 2 - 1 = (t₀ - 1) * (t₀ + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr ht1) (by grind)

private noncomputable def localSlitRadius (t₀ : ℂ) : ℝ :=
  (1 + max ‖t₀ / (t₀ - 1)‖ (max ‖t₀ / (t₀ + 1)‖ ‖2 * t₀ ^ 2 / (t₀ ^ 2 - 1)‖))⁻¹

private theorem localSlitRadius_pos (t₀ : ℂ) : 0 < localSlitRadius t₀ := by
  rw [localSlitRadius]; positivity

private theorem one_add_mul_mem_slitPlane_of_mem_localBall {t₀ c v : ℂ}
    (hc : ‖c‖ ≤ max ‖t₀ / (t₀ - 1)‖ (max ‖t₀ / (t₀ + 1)‖ ‖2 * t₀ ^ 2 / (t₀ ^ 2 - 1)‖))
    (hv : v ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀)) : 1 + c * v ∈ Complex.slitPlane := by
  set M := max ‖t₀ / (t₀ - 1)‖ (max ‖t₀ / (t₀ + 1)‖ ‖2 * t₀ ^ 2 / (t₀ ^ 2 - 1)‖)
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hv' : ‖v‖ < (1 + M)⁻¹ := by simpa [Metric.mem_ball, localSlitRadius, M] using hv
  have hlt : ‖c‖ * ‖v‖ < 1 := calc
    ‖c‖ * ‖v‖ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
    _ < (1 + M) * (1 + M)⁻¹ := by nlinarith [norm_nonneg v, inv_pos.mpr (by linarith : 0 < 1 + M)]
    _ = 1 := mul_inv_cancel₀ (by linarith)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -(‖c‖ * ‖v‖) ≤ (c * v).re := by
    rw [← norm_mul]; exact neg_le.mp ((neg_le_abs _).trans (Complex.abs_re_le_norm (c * v)))
  rw [Complex.add_re, Complex.one_re]; linarith

private theorem c1_slit {t₀ v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀)) :
    1 + t₀ / (t₀ - 1) * v ∈ Complex.slitPlane :=
  one_add_mul_mem_slitPlane_of_mem_localBall (le_max_left _ _) hv

private theorem c2_slit {t₀ v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀)) :
    1 + t₀ / (t₀ + 1) * v ∈ Complex.slitPlane :=
  one_add_mul_mem_slitPlane_of_mem_localBall ((le_max_left _ _).trans (le_max_right _ _)) hv

private theorem c3_slit {t₀ v : ℂ} (hv : v ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀)) :
    1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v ∈ Complex.slitPlane :=
  one_add_mul_mem_slitPlane_of_mem_localBall ((le_max_right _ _).trans (le_max_right _ _)) hv

/-- Local additive splitting of `Complex.log (a * (1 + c * v))` near $v = 0$ for
$a \in \mathrm{slitPlane}$. -/
theorem eventually_log_mul_one_add {a : ℂ} (ha : a ∈ Complex.slitPlane) (c : ℂ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), Complex.log (a * (1 + c * v)) =
      Complex.log a + Complex.log (1 + c * v) := by
  have ha_ne : a ≠ 0 := Complex.slitPlane_ne_zero ha
  have hopen : IsOpen ({v : ℂ | a * (1 + c * v) ∈ Complex.slitPlane} ∩
      {v : ℂ | 1 + c * v ∈ Complex.slitPlane}) :=
    (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
      (Complex.isOpen_slitPlane.preimage (by fun_prop))
  have h0 : (0 : ℂ) ∈ {v : ℂ | a * (1 + c * v) ∈ Complex.slitPlane} ∩
      {v : ℂ | 1 + c * v ∈ Complex.slitPlane} := ⟨by simpa using ha, by simp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
  let L : ℂ → ℂ := fun v ↦ Complex.log (a * (1 + c * v)) - Complex.log a - Complex.log (1 + c * v)
  have hd : ∀ v ∈ Metric.ball (0 : ℂ) r, HasDerivAt L 0 v := fun v hv ↦ by
    obtain ⟨hs1, hs2⟩ := hsub hv
    have hd1 : HasDerivAt (fun w ↦ a * (1 + c * w)) (a * c) v := by
      simpa using (((hasDerivAt_id v).const_mul c).const_add (1 : ℂ)).const_mul a
    have hd2 : HasDerivAt (fun w ↦ 1 + c * w) c v := by
      simpa using ((hasDerivAt_id v).const_mul c).const_add (1 : ℂ)
    refine (((hd1.clog hs1).sub_const (Complex.log a)).sub (hd2.clog hs2)).congr_deriv ?_
    field_simp [ha_ne, Complex.slitPlane_ne_zero hs2]; ring
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with v hv
  have h0 : L v = L 0 := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hv (Metric.mem_ball_self hr)
  have hL0 : L 0 = 0 := by simp [L]
  linear_combination h0 + hL0

/-- Local multiplicative splitting of `(a * (1 + c * v)) ^ w` near $v = 0$ for
$a \in \mathrm{slitPlane}$. -/
theorem eventually_cpow_mul_one_add {a : ℂ} (ha : a ∈ Complex.slitPlane) (c w : ℂ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), (a * (1 + c * v)) ^ w = a ^ w * (1 + c * v) ^ w := by
  have ha_ne : a ≠ 0 := Complex.slitPlane_ne_zero ha
  have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + c * v ∈ Complex.slitPlane :=
    (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun v : ℂ ↦ 1 + c * v)).mem_nhds
      (by simp)
  filter_upwards [eventually_log_mul_one_add ha c, h2] with v hlog hs2
  have hne2 : 1 + c * v ≠ 0 := Complex.slitPlane_ne_zero hs2
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hne2), Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hne2, hlog, add_mul, Complex.exp_add]

private theorem hasDerivAt_localPsi {t₀ v : ℂ}
    (hv : v ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀)) :
    HasDerivAt (localPsi t₀)
      ((2 * t₀ ^ 2 / (t₀ ^ 2 - 1)) * (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v)⁻¹ -
        (t₀ / (t₀ - 1)) * (1 + t₀ / (t₀ - 1) * v)⁻¹ -
        (t₀ / (t₀ + 1)) * (1 + t₀ / (t₀ + 1) * v)⁻¹) v := by
  have hd (c : ℂ) : HasDerivAt (fun w ↦ 1 + c * w) c v := by
    simpa using ((hasDerivAt_id v).const_mul c).const_add (1 : ℂ)
  exact ((((hd _).clog (c3_slit hv)).sub ((hd _).clog (c1_slit hv))).sub
    ((hd _).clog (c2_slit hv))).congr_deriv (by ring)

private theorem differentiableOn_localPsi (t₀ : ℂ) :
    DifferentiableOn ℂ (localPsi t₀) (Metric.ball 0 (localSlitRadius t₀)) :=
  fun _ hv ↦ (hasDerivAt_localPsi hv).differentiableAt.differentiableWithinAt

private theorem differentiableOn_localAmp (α β : ℝ) (t₀ : ℂ) :
    DifferentiableOn ℂ (localAmp α β t₀) (Metric.ball 0 (localSlitRadius t₀)) := fun v hv ↦ by
  have hd (c : ℂ) : DifferentiableAt ℂ (fun w ↦ 1 + c * w) v := by fun_prop
  exact ((((hd _).cpow_const (c1_slit hv)).mul ((hd _).cpow_const (c2_slit hv))).div (hd _)
    (Complex.slitPlane_ne_zero (c3_slit hv))).differentiableWithinAt

private theorem differentiableOn_dslope_two_localPsi (t₀ : ℂ) :
    DifferentiableOn ℂ (dslope (dslope (localPsi t₀) 0) 0)
      (Metric.ball 0 (localSlitRadius t₀)) := by
  have hnhds := Metric.ball_mem_nhds (0 : ℂ) (localSlitRadius_pos t₀)
  rw [Complex.differentiableOn_dslope hnhds, Complex.differentiableOn_dslope hnhds]
  exact differentiableOn_localPsi t₀

private theorem differentiableOn_localPhaseRatio (t₀ : ℂ) :
    DifferentiableOn ℂ (localPhaseRatio t₀) (Metric.ball 0 (localSlitRadius t₀)) :=
  (differentiableOn_dslope_two_localPsi t₀).div_const _

private theorem differentiableOn_localB (t₀ : ℂ) :
    DifferentiableOn ℂ (localB t₀) (Metric.ball 0 (localSlitRadius t₀)) :=
  ((differentiableOn_localPhaseRatio t₀).sub (differentiableOn_const 1)).const_mul _

/-- Vanishing of the first derivative of `localPsi t₀` at $v = 0$ for $t_0 \neq \pm 1$. -/
theorem deriv_localPsi_zero {t₀ : ℂ} (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) :
    deriv (localPsi t₀) 0 = 0 := by
  have h2 : t₀ + 1 ≠ 0 := by grind
  rw [(hasDerivAt_localPsi (Metric.mem_ball_self (localSlitRadius_pos t₀))).deriv]
  simp only [mul_zero, add_zero, inv_one, mul_one]
  field_simp [sub_ne_zero.mpr ht1, h2, sq_sub_one_ne_zero ht1 ht2]; ring

private theorem sq_mul_dslope_two_localPsi {t₀ : ℂ} (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) (v : ℂ) :
    v ^ 2 * dslope (dslope (localPsi t₀) 0) 0 v = localPsi t₀ v := by
  have hd0 : dslope (localPsi t₀) 0 0 = 0 := by rw [dslope_same, deriv_localPsi_zero ht1 ht2]
  have h1 := sub_smul_dslope (dslope (localPsi t₀) 0) 0 v
  rw [sub_zero, smul_eq_mul, hd0, sub_zero] at h1
  have h2 := sub_smul_dslope (localPsi t₀) 0 v
  rw [sub_zero, smul_eq_mul, localPsi_zero, sub_zero] at h2
  calc v ^ 2 * dslope (dslope (localPsi t₀) 0) 0 v
      = v * (v * dslope (dslope (localPsi t₀) 0) 0 v) := by ring
    _ = localPsi t₀ v := by rw [h1, h2]

/-- Factorization `localPsi t₀ v = -(t₀ ^ 2 / (t₀ ^ 2 - 1)) * v ^ 2 * localPhaseRatio t₀ v`. -/
theorem localPsi_eq_mul_localPhaseRatio {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    (v : ℂ) : localPsi t₀ v = -(t₀ ^ 2 / (t₀ ^ 2 - 1)) * v ^ 2 * localPhaseRatio t₀ v := by
  rw [localPhaseRatio, ← sq_mul_dslope_two_localPsi ht1 ht2 v]
  field_simp [pow_ne_zero 2 ht0, sq_sub_one_ne_zero ht1 ht2]

/-- Expansion of `localPsi t₀ v` in terms of `localB t₀ v`. -/
theorem localPsi_eq_localB {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) (v : ℂ) :
    localPsi t₀ v = -(t₀ ^ 2 / (t₀ ^ 2 - 1)) * v ^ 2 *
      (1 + ((t₀ ^ 2 - 1) / t₀ ^ 2) * localB t₀ v) := by
  rw [localPsi_eq_mul_localPhaseRatio ht0 ht1 ht2 v, localB]
  congr 1; field_simp [pow_ne_zero 2 ht0, sq_sub_one_ne_zero ht1 ht2]; ring

/-! ### Section 2: Cauchy Circle Formula and Taylor Coefficients of `localAmp` and `localB` -/

private theorem two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem circleMap_iteratedDeriv_eq {f : ℂ → ℂ} {z₀ : ℂ} {r r₀ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r₀)) (hr : 0 < r) (hr₀ : r < r₀) (k : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap z₀ r) θ • (f (circleMap z₀ r θ) / (circleMap z₀ r θ - z₀) ^ (k + 1))) =
      iteratedDeriv k f z₀ / (k.factorial : ℂ) := by
  have hpw := TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap z₀ r).contDiffOn
    (a := 0) (b := 2 * Real.pi)
  have hmem : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), circleMap z₀ r θ ∈ Metric.ball z₀ r₀ := fun θ _ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    exact hr₀
  have hcl : circleMap z₀ r 0 = circleMap z₀ r (2 * Real.pi) := by
    simpa using ((periodic_circleMap z₀ r) 0).symm
  rw [TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_ball hf hpw hmem hcl
      (fun _ _ ↦ circleMap_ne_center hr.ne') k,
    TauCeti.Contour.windingNumber_circleMap_center_eq_one hr.ne', mul_one,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

private theorem eventually_iteratedDeriv_one_add_mul_cpow (c w : ℂ) :
    ∀ i : ℕ, ∀ᶠ v in 𝓝 (0 : ℂ), iteratedDeriv i (fun z : ℂ ↦ (1 + c * z) ^ w) v =
      (-1 : ℂ) ^ i * (ascPochhammer ℂ i).eval (-w) * c ^ i * (1 + c * v) ^ (w - i)
  | 0 => Eventually.of_forall fun _ ↦ by simp
  | i + 1 => by
      have hslit : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + c * v ∈ Complex.slitPlane :=
        (Complex.isOpen_slitPlane.preimage
          (by fun_prop : Continuous fun v : ℂ ↦ 1 + c * v)).mem_nhds (by simp)
      filter_upwards [(eventually_iteratedDeriv_one_add_mul_cpow c w i).eventually_nhds, hslit]
        with v hih hv
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hih]
      have hlin : HasDerivAt (fun z ↦ 1 + c * z) c v := by
        simpa using ((hasDerivAt_id v).const_mul c).const_add (1 : ℂ)
      have hd := (hlin.cpow_const (c := w - (i : ℂ)) hv).const_mul
        ((-1 : ℂ) ^ i * (ascPochhammer ℂ i).eval (-w) * c ^ i)
      rw [hd.deriv, ascPochhammer_succ_eval,
        show w - (i : ℂ) - 1 = w - ((i + 1 : ℕ) : ℂ) by push_cast; ring]
      ring

private theorem eventually_iteratedDeriv_one_add_mul_inv (c : ℂ) :
    ∀ m : ℕ, ∀ᶠ v in 𝓝 (0 : ℂ), iteratedDeriv m (fun z : ℂ ↦ (1 + c * z)⁻¹) v =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * c ^ m / (1 + c * v) ^ (m + 1)
  | 0 => Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]
  | m + 1 => by
      have hne0 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + c * v ≠ 0 :=
        (isOpen_ne.preimage (by fun_prop : Continuous fun v : ℂ ↦ 1 + c * v)).mem_nhds (by simp)
      filter_upwards [(eventually_iteratedDeriv_one_add_mul_inv c m).eventually_nhds, hne0]
        with v hih hv
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hih]
      have hlin : HasDerivAt (fun z ↦ 1 + c * z) c v := by
        simpa using ((hasDerivAt_id v).const_mul c).const_add (1 : ℂ)
      have hd := (((hlin.fun_pow (m + 1)).fun_inv (pow_ne_zero _ hv)).const_mul
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) * c ^ m))
      have heq : (fun z : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * c ^ m / (1 + c * z) ^ (m + 1)) =
          fun z : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * c ^ m * ((1 + c * z) ^ (m + 1))⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [heq, hd.deriv, Nat.factorial_succ]; push_cast
      field_simp [hv]; ring

/-- Taylor coefficients of `localAmp α β t₀` at $v = 0$ match $(-1)^k a_k(t_0)$. -/
theorem iteratedDeriv_localAmp_zero (α β : ℝ) (t₀ : ℂ) (k : ℕ) :
    iteratedDeriv k (localAmp α β t₀) 0 / (k.factorial : ℂ) = (-1 : ℂ) ^ k * coeffA α β k t₀ := by
  let f1 : ℂ → ℂ := fun v ↦ (1 + t₀ / (t₀ - 1) * v) ^ (α : ℂ)
  let f2 : ℂ → ℂ := fun v ↦ (1 + t₀ / (t₀ + 1) * v) ^ (β : ℂ)
  let f3 : ℂ → ℂ := fun v ↦ (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v)⁻¹
  have han1 : AnalyticAt ℂ f1 0 :=
    (DifferentiableOn.analyticOnNhd (fun v hv ↦ (((by fun_prop : DifferentiableAt ℂ
      (fun w ↦ 1 + t₀ / (t₀ - 1) * w) v).cpow_const (c1_slit hv)).differentiableWithinAt))
      Metric.isOpen_ball) 0 (Metric.mem_ball_self (localSlitRadius_pos t₀))
  have han2 : AnalyticAt ℂ f2 0 :=
    (DifferentiableOn.analyticOnNhd (fun v hv ↦ (((by fun_prop : DifferentiableAt ℂ
      (fun w ↦ 1 + t₀ / (t₀ + 1) * w) v).cpow_const (c2_slit hv)).differentiableWithinAt))
      Metric.isOpen_ball) 0 (Metric.mem_ball_self (localSlitRadius_pos t₀))
  have han3 : AnalyticAt ℂ f3 0 :=
    (DifferentiableOn.analyticOnNhd (fun v hv ↦ (((by fun_prop : DifferentiableAt ℂ
      (fun w ↦ 1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * w) v).inv
      (Complex.slitPlane_ne_zero (c3_slit hv))).differentiableWithinAt))
      Metric.isOpen_ball) 0 (Metric.mem_ball_self (localSlitRadius_pos t₀))
  have heq : localAmp α β t₀ = f1 * (f2 * f3) := by
    ext v; simp [localAmp, f1, f2, f3, div_eq_mul_inv, mul_assoc]
  rw [heq, iteratedDeriv_mul (han1.contDiffAt.of_le le_top)
    ((han2.mul han3).contDiffAt.of_le le_top), Finset.sum_div, coeffA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_mul (han2.contDiffAt.of_le le_top) (han3.contDiffAt.of_le le_top),
    Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : ((k.choose i : ℂ) * ((k - i).choose j : ℂ) * ((k - i - j).factorial : ℂ)) /
      (k.factorial : ℂ) = 1 / ((i.factorial : ℂ) * (j.factorial : ℂ)) := by
    have hnat : k.choose i * (k - i).choose j * (k - i - j).factorial *
        (i.factorial * j.factorial) = k.factorial := by
      calc _ = k.choose i * i.factorial *
            ((k - i).choose j * j.factorial * (k - i - j).factorial) := by ring
        _ = k.choose i * i.factorial * (k - i).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial hj']
        _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hi'
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))), one_mul]
    exact_mod_cast hnat
  have hsign : (-1 : ℂ) ^ i * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - i - j) = (-1 : ℂ) ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have htpow : t₀ ^ i * t₀ ^ j * (t₀ ^ 2) ^ (k - i - j) = t₀ ^ (2 * k - i - j) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hd1 : iteratedDeriv i f1 0 = (-1 : ℂ) ^ i * (ascPochhammer ℂ i).eval (-↑α) *
      (t₀ / (t₀ - 1)) ^ i := by
    simpa [f1] using (eventually_iteratedDeriv_one_add_mul_cpow _ _ i).self_of_nhds
  have hd2 : iteratedDeriv j f2 0 = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval (-↑β) *
      (t₀ / (t₀ + 1)) ^ j := by
    simpa [f2] using (eventually_iteratedDeriv_one_add_mul_cpow _ _ j).self_of_nhds
  have hd3 : iteratedDeriv (k - i - j) f3 0 = (-1 : ℂ) ^ (k - i - j) *
      ((k - i - j).factorial : ℂ) * (2 * t₀ ^ 2 / (t₀ ^ 2 - 1)) ^ (k - i - j) := by
    simpa [f3] using (eventually_iteratedDeriv_one_add_mul_inv _ (k - i - j)).self_of_nhds
  rw [hd1, hd2, hd3, div_pow, div_pow, div_pow, mul_pow]
  calc (k.choose i : ℂ) * ((-1) ^ i * (ascPochhammer ℂ i).eval (-↑α) * (t₀ ^ i / (t₀ - 1) ^ i)) *
        ((k - i).choose j * ((-1) ^ j * (ascPochhammer ℂ j).eval (-↑β) * (t₀ ^ j / (t₀ + 1) ^ j)) *
          ((-1) ^ (k - i - j) * ↑(k - i - j).factorial *
            (2 ^ (k - i - j) * (t₀ ^ 2) ^ (k - i - j) / (t₀ ^ 2 - 1) ^ (k - i - j)))) / ↑k.factorial
      = (((k.choose i : ℂ) * ((k - i).choose j : ℂ) * ((k - i - j).factorial : ℂ)) / ↑k.factorial) *
        ((-1 : ℂ) ^ i * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - i - j)) *
        (2 ^ (k - i - j) * (ascPochhammer ℂ i).eval (-↑α) * (ascPochhammer ℂ j).eval (-↑β) *
          (t₀ ^ i * t₀ ^ j * (t₀ ^ 2) ^ (k - i - j)) /
          ((t₀ - 1) ^ i * (t₀ + 1) ^ j * (t₀ ^ 2 - 1) ^ (k - i - j))) := by ring
    _ = (-1) ^ k * (2 ^ (k - i - j) * (ascPochhammer ℂ i).eval (-↑α) *
          (ascPochhammer ℂ j).eval (-↑β) * t₀ ^ (2 * k - i - j) /
          (↑i.factorial * ↑j.factorial * (t₀ - 1) ^ i * (t₀ + 1) ^ j *
            (t₀ ^ 2 - 1) ^ (k - i - j))) := by rw [hfac, hsign, htpow]; ring

private theorem iteratedDeriv_succ_localPsi_zero {t₀ : ℂ} (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) (n : ℕ) :
    iteratedDeriv (n + 1) (localPsi t₀) 0 / ((n + 1).factorial : ℂ) =
      (-1 : ℂ) ^ n * coeffB (n + 1) t₀ := by
  have h1 : t₀ - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h2 : t₀ + 1 ≠ 0 := by grind
  let c1 := t₀ / (t₀ - 1); let c2 := t₀ / (t₀ + 1); let c3 := 2 * t₀ ^ 2 / (t₀ ^ 2 - 1)
  let g : ℂ → ℂ → ℂ := fun c v ↦ c * (1 + c * v)⁻¹
  have hev : deriv (localPsi t₀) =ᶠ[𝓝 (0 : ℂ)] (g c3 - g c1) - g c2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (localSlitRadius_pos t₀)] with v hv
    exact (hasDerivAt_localPsi hv).deriv
  have han (c : ℂ) : ContDiffAt ℂ n (g c) 0 := by
    have hd : DifferentiableOn ℂ (fun v : ℂ ↦ (1 + c * v)⁻¹) {v : ℂ | 1 + c * v ≠ 0} :=
      fun v hv ↦ ((by fun_prop : DifferentiableAt ℂ (fun w ↦ 1 + c * w) v).inv hv)
        |>.differentiableWithinAt
    have ha : AnalyticAt ℂ (fun v : ℂ ↦ (1 + c * v)⁻¹) 0 :=
      (hd.analyticOnNhd (isOpen_ne.preimage (by fun_prop))) 0 (by simp)
    exact contDiffAt_const.mul (ha.contDiffAt.of_le le_top)
  have h31 : ContDiffAt ℂ n (g c3 - g c1) 0 := (han c3).sub (han c1)
  have hinv (c : ℂ) : iteratedDeriv n (g c) 0 = (-1 : ℂ) ^ n * (n.factorial : ℂ) * c ^ (n + 1) := by
    have h0 := (eventually_iteratedDeriv_one_add_mul_inv c n).self_of_nhds
    simp only [mul_zero, add_zero, one_pow, div_one] at h0
    rw [show g c = fun v ↦ c * (1 + c * v)⁻¹ from rfl, iteratedDeriv_const_mul_field, h0,
      pow_succ']; ring
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_sub h31 (han c2),
    iteratedDeriv_sub (han c3) (han c1), hinv c3, hinv c1, hinv c2, Nat.factorial_succ, coeffB_def]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast; dsimp only [c1, c2, c3]
  rw [div_pow, div_pow, div_pow, mul_pow, ← pow_mul, show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
    pow_add, show t₀ ^ 2 - 1 = (t₀ - 1) * (t₀ + 1) by ring, mul_pow]
  field_simp [hnf, hn1, pow_ne_zero (n + 1) h1, pow_ne_zero (n + 1) h2]; ring

private theorem iteratedDeriv_dslope_two_localPsi_zero {t₀ : ℂ} (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    (k : ℕ) :
    iteratedDeriv k (dslope (dslope (localPsi t₀) 0) 0) 0 / (k.factorial : ℂ) =
      (-1 : ℂ) ^ (k + 1) * coeffB (k + 2) t₀ := by
  let r₀ := localSlitRadius t₀
  have hr : 0 < r₀ / 2 := half_pos (localSlitRadius_pos t₀)
  have hr₀ : r₀ / 2 < r₀ := half_lt_self (localSlitRadius_pos t₀)
  have h1 := circleMap_iteratedDeriv_eq (differentiableOn_dslope_two_localPsi t₀) hr hr₀ k
  have h2 := circleMap_iteratedDeriv_eq (differentiableOn_localPsi t₀) hr hr₀ (k + 2)
  have hcongr : ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 (r₀ / 2)) θ •
        (dslope (dslope (localPsi t₀) 0) 0 (circleMap 0 (r₀ / 2) θ) /
          (circleMap 0 (r₀ / 2) θ - 0) ^ (k + 1)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 (r₀ / 2)) θ •
        (localPsi t₀ (circleMap 0 (r₀ / 2) θ) / (circleMap 0 (r₀ / 2) θ - 0) ^ (k + 3)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set v := circleMap 0 (r₀ / 2) θ
    simp only [sub_zero]; congr 1
    rw [← sq_mul_dslope_two_localPsi ht1 ht2 v, show v ^ (k + 3) = v ^ 2 * v ^ (k + 1) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 (circleMap_ne_center hr.ne'))]
  rw [← h1, hcongr, h2]
  exact iteratedDeriv_succ_localPsi_zero ht1 ht2 (k + 1)

@[simp] theorem localPhaseRatio_zero {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) :
    localPhaseRatio t₀ 0 = 1 := by
  have hd0 := iteratedDeriv_dslope_two_localPsi_zero ht1 ht2 0
  have hb2 : coeffB 2 t₀ = t₀ ^ 2 / (t₀ ^ 2 - 1) := by
    rw [coeffB_def]; field_simp [sq_sub_one_ne_zero ht1 ht2]; ring
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    hb2] at hd0
  rw [localPhaseRatio, hd0]; field_simp [pow_ne_zero 2 ht0, sq_sub_one_ne_zero ht1 ht2]

@[simp] theorem localB_zero {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) :
    localB t₀ 0 = 0 := by simp [localB, localPhaseRatio_zero ht0 ht1 ht2]

/-- Taylor coefficients of `localB t₀` at $v = 0$ match $(-1)^k b_{k+2}(t_0)$ for $k \ge 1$. -/
theorem iteratedDeriv_localB_zero {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (localB t₀) 0 / (k.factorial : ℂ) = (-1 : ℂ) ^ k * coeffB (k + 2) t₀ := by
  have heq : localB t₀ = (fun v ↦ (-1 : ℂ) * dslope (dslope (localPsi t₀) 0) 0 v) -
      fun _ ↦ t₀ ^ 2 / (t₀ ^ 2 - 1) := by
    ext v; simp only [localB, localPhaseRatio, Pi.sub_apply]
    field_simp [pow_ne_zero 2 ht0, sq_sub_one_ne_zero ht1 ht2]
  have han : ContDiffAt ℂ k (fun v ↦ (-1 : ℂ) * dslope (dslope (localPsi t₀) 0) 0 v) 0 :=
    contDiffAt_const.mul (((differentiableOn_dslope_two_localPsi t₀).analyticOnNhd
      Metric.isOpen_ball 0 (Metric.mem_ball_self (localSlitRadius_pos t₀))).contDiffAt.of_le le_top)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hconst : iteratedDeriv (m + 1) (fun _ : ℂ ↦ t₀ ^ 2 / (t₀ ^ 2 - 1)) 0 = 0 := by
    rw [iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ t₀ ^ 2 / (t₀ ^ 2 - 1)) =
      fun _ ↦ 0 by ext; exact deriv_const _ _]; simp
  rw [heq, iteratedDeriv_sub han contDiffAt_const, hconst, sub_zero,
    iteratedDeriv_const_mul_field, mul_div_assoc, Nat.succ_eq_add_one,
    iteratedDeriv_dslope_two_localPsi_zero ht1 ht2 (m + 1), pow_succ]
  ring

/-! ### Section 3: Lauwerier's Generating Identity for $Q_m(\tau)$ -/

private theorem derivative_lauwerierPoly_succ (α β : ℝ) (t₀ : ℂ) (m : ℕ) :
    Polynomial.derivative (lauwerierPoly α β t₀ (m + 1)) =
      -∑ k ∈ Finset.Icc 1 (m + 1), C (coeffB (k + 2) t₀) * lauwerierPoly α β t₀ (m + 1 - k) := by
  have hdA (P : ℂ[X]) : Polynomial.derivative (polyAntideriv P) = P := by
    ext r; rw [Polynomial.coeff_derivative, coeff_polyAntideriv_succ]
    exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero r)
  rw [lauwerierPoly_succ, map_sub, Polynomial.derivative_C, zero_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, hdA]

private noncomputable def lauwerierGen (α β : ℝ) (t₀ τ v : ℂ) : ℂ :=
  localAmp α β t₀ v * Complex.exp (-τ * localB t₀ v)

private theorem differentiableOn_lauwerierGen (α β : ℝ) (t₀ τ : ℂ) :
    DifferentiableOn ℂ (lauwerierGen α β t₀ τ) (Metric.ball 0 (localSlitRadius t₀)) :=
  (differentiableOn_localAmp α β t₀).mul (((differentiableOn_localB t₀).const_mul (-τ)).cexp)

private theorem hasDerivAt_circle_lauwerierGen (α β : ℝ) (t₀ : ℂ) {r : ℝ}
    (hr : 0 < r) (hr₀ : r < localSlitRadius t₀) (m : ℕ) (τ₀ : ℂ) :
    HasDerivAt (fun τ : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r) θ •
        (lauwerierGen α β t₀ τ (circleMap 0 r θ) / (circleMap 0 r θ) ^ (m + 1)))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r) θ •
          ((-localB t₀ (circleMap 0 r θ) * lauwerierGen α β t₀ τ₀ (circleMap 0 r θ)) /
            (circleMap 0 r θ) ^ (m + 1))) τ₀ := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let γ := circleMap 0 r
  have hγ_mem : ∀ θ, γ θ ∈ Metric.ball (0 : ℂ) (localSlitRadius t₀) := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]; exact hr₀
  have hA_cont : Continuous fun θ : ℝ ↦ localAmp α β t₀ (γ θ) :=
    (differentiableOn_localAmp α β t₀).continuousOn.comp_continuous (continuous_circleMap 0 r)
      hγ_mem
  have hB_cont : Continuous fun θ : ℝ ↦ localB t₀ (γ θ) :=
    (differentiableOn_localB t₀).continuousOn.comp_continuous (continuous_circleMap 0 r) hγ_mem
  have hdγ_cont : Continuous (deriv γ) := Complex.continuous_deriv_circleMap 0 r
  have hpow_cont : Continuous fun θ : ℝ ↦ (γ θ) ^ (m + 1) := (continuous_circleMap 0 r).pow (m + 1)
  obtain ⟨θB, _, hθB⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
    hB_cont.norm.continuousOn
  set MB : ℝ := ‖localB t₀ (γ θB)‖
  let G : ℝ → ℝ := fun θ ↦ ‖deriv γ θ‖ * (‖localB t₀ (γ θ)‖ *
    (‖localAmp α β t₀ (γ θ)‖ * Real.exp ((‖τ₀‖ + 1) * MB)) / r ^ (m + 1))
  let F : ℂ → ℝ → ℂ := fun τ θ ↦ deriv γ θ • (lauwerierGen α β t₀ τ (γ θ) / (γ θ) ^ (m + 1))
  let F' : ℂ → ℝ → ℂ := fun τ θ ↦
    deriv γ θ • ((-localB t₀ (γ θ) * lauwerierGen α β t₀ τ (γ θ)) / (γ θ) ^ (m + 1))
  have hF_cont (τ : ℂ) : Continuous (F τ) :=
    hdγ_cont.smul (((hA_cont.mul ((continuous_const.mul hB_cont).cexp)).div hpow_cont)
      fun _ ↦ pow_ne_zero _ (circleMap_ne_center hr.ne'))
  have hF'_cont (τ : ℂ) : Continuous (F' τ) :=
    hdγ_cont.smul (((hB_cont.neg.mul (hA_cont.mul ((continuous_const.mul hB_cont).cexp))).div
      hpow_cont) fun _ ↦ pow_ne_zero _ (circleMap_ne_center hr.ne'))
  have hdF : ∀ θ, ∀ τ ∈ Metric.ball τ₀ 1, HasDerivAt (fun w ↦ F w θ) (F' τ θ) τ :=
    fun θ τ _ ↦ by
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * localB t₀ (γ θ)) (-localB t₀ (γ θ)) τ := by
        simpa using ((hasDerivAt_id τ).neg).mul_const (localB t₀ (γ θ))
      exact (((hd1.cexp.const_mul (localAmp α β t₀ (γ θ))).div_const
        ((γ θ) ^ (m + 1))).const_smul (deriv γ θ)).congr_deriv
        (by dsimp only [F', lauwerierGen]; simp only [smul_eq_mul]; ring)
  have hbound : ∀ᵐ θ ∂μ, ∀ τ ∈ Metric.ball τ₀ 1, ‖F' τ θ‖ ≤ G θ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun θ hθ τ hτ ↦ ?_
    have hτ_le : ‖τ‖ ≤ ‖τ₀‖ + 1 := by
      have := dist_triangle τ τ₀ 0; rw [dist_zero_right, dist_zero_right] at this
      linarith [Metric.mem_ball.mp hτ]
    have hexp_le : ‖Complex.exp (-τ * localB t₀ (γ θ))‖ ≤ Real.exp ((‖τ₀‖ + 1) * MB) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_neg]
      exact mul_le_mul hτ_le (hθB ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _) (by positivity)
    dsimp only [F', lauwerierGen, G]
    rw [smul_eq_mul, norm_mul, norm_div, norm_mul, norm_neg, norm_mul, norm_pow,
      norm_circleMap_zero, abs_of_pos hr]
    gcongr
  have hint_G : Integrable G μ :=
    (hdγ_cont.norm.mul ((hB_cont.norm.mul (hA_cont.norm.mul continuous_const)).div_const
      _)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hd_mu := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ₀ one_pos)
    (Eventually.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable)
    ((hF_cont τ₀).continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self)
    (hF'_cont τ₀).aestronglyMeasurable hbound hint_G (Eventually.of_forall hdF)).2
  simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le, μ, F, F', γ] using
    hd_mu.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- Lauwerier's generating identity: the $m$-th Taylor coefficient of
`localAmp α β t₀ v * exp (-τ * localB t₀ v)` at $v = 0$ equals $(-1)^m Q_m(\tau)$. -/
theorem iteratedDeriv_localAmp_mul_exp_localB (α β : ℝ) {t₀ : ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1)
    (ht2 : t₀ ≠ -1) (m : ℕ) (τ : ℂ) :
    iteratedDeriv m (fun v ↦ localAmp α β t₀ v * Complex.exp (-τ * localB t₀ v)) 0 /
      (m.factorial : ℂ) = (-1 : ℂ) ^ m * (lauwerierPoly α β t₀ m).eval τ := by
  revert τ
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · intro τ; simp [localB_zero ht0 ht1 ht2]
    · intro τ
      let r₀ := localSlitRadius t₀
      have hr : 0 < r₀ / 2 := half_pos (localSlitRadius_pos t₀)
      have hr₀ : r₀ / 2 < r₀ := half_lt_self (localSlitRadius_pos t₀)
      let coeffC : ℂ → ℂ := fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 (r₀ / 2)) θ •
          (lauwerierGen α β t₀ w (circleMap 0 (r₀ / 2) θ) / (circleMap 0 (r₀ / 2) θ) ^ (m + 2))
      have hC_eq (w : ℂ) : coeffC w =
          iteratedDeriv (m + 1) (lauwerierGen α β t₀ w) 0 / ((m + 1).factorial : ℂ) := by
        simpa [coeffC] using circleMap_iteratedDeriv_eq (differentiableOn_lauwerierGen α β t₀ w)
          hr hr₀ (m + 1)
      have hC0 : coeffC 0 = (-1 : ℂ) ^ (m + 1) * (lauwerierPoly α β t₀ (m + 1)).eval 0 := by
        have hgen0 : lauwerierGen α β t₀ 0 = localAmp α β t₀ := by ext v; simp [lauwerierGen]
        rw [hC_eq 0, hgen0, iteratedDeriv_localAmp_zero α β t₀ (m + 1),
          ← Polynomial.coeff_zero_eq_eval_zero, coeff_lauwerierPoly_zero]
      let diff : ℂ → ℂ :=
        fun w ↦ coeffC w - (-1 : ℂ) ^ (m + 1) * (lauwerierPoly α β t₀ (m + 1)).eval w
      have hdiff_deriv : ∀ w : ℂ, HasDerivAt diff 0 w := fun w ↦ by
        have hdC := hasDerivAt_circle_lauwerierGen α β t₀ hr hr₀ (m + 1) w
        have hprod_diff : DifferentiableOn ℂ
            (fun v ↦ -localB t₀ v * lauwerierGen α β t₀ w v) (Metric.ball 0 r₀) :=
          (differentiableOn_localB t₀).neg.mul (differentiableOn_lauwerierGen α β t₀ w)
        have hcirc_prod := circleMap_iteratedDeriv_eq hprod_diff hr hr₀ (m + 1)
        simp only [sub_zero] at hcirc_prod; rw [hcirc_prod] at hdC
        have hanB : ContDiffAt ℂ (m + 1) (localB t₀) 0 :=
          ((differentiableOn_localB t₀).analyticOnNhd Metric.isOpen_ball 0
            (Metric.mem_ball_self (localSlitRadius_pos t₀))).contDiffAt.of_le le_top
        have hanG : ContDiffAt ℂ (m + 1) (lauwerierGen α β t₀ w) 0 :=
          ((differentiableOn_lauwerierGen α β t₀ w).analyticOnNhd Metric.isOpen_ball 0
            (Metric.mem_ball_self (localSlitRadius_pos t₀))).contDiffAt.of_le le_top
        have hleib : iteratedDeriv (m + 1) (fun v ↦ -localB t₀ v * lauwerierGen α β t₀ w v) 0 /
            ((m + 1).factorial : ℂ) = (-1 : ℂ) ^ (m + 1) *
              (Polynomial.derivative (lauwerierPoly α β t₀ (m + 1))).eval w := by
          have hfn : (fun v ↦ -localB t₀ v * lauwerierGen α β t₀ w v) =
              fun v ↦ (-1 : ℂ) * ((localB t₀ * lauwerierGen α β t₀ w) v) := by
            ext v; simp [Pi.mul_apply]
          rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_mul hanB hanG, neg_one_mul,
            neg_div, Finset.sum_div, Finset.sum_range_succ', iteratedDeriv_zero,
            localB_zero ht0 ht1 ht2, mul_zero, zero_mul, zero_div, add_zero,
            derivative_lauwerierPoly_succ, Polynomial.eval_neg, mul_neg, neg_inj]
          have hbij : (∑ i ∈ Finset.range (m + 1), (((m + 1).choose (i + 1) : ℂ) *
                iteratedDeriv (i + 1) (localB t₀) 0 *
                iteratedDeriv (m + 1 - (i + 1)) (lauwerierGen α β t₀ w) 0) /
                ((m + 1).factorial : ℂ)) =
              ∑ k ∈ Finset.Icc 1 (m + 1), (((m + 1).choose k : ℂ) *
                iteratedDeriv k (localB t₀) 0 *
                iteratedDeriv (m + 1 - k) (lauwerierGen α β t₀ w) 0) /
                ((m + 1).factorial : ℂ) :=
            Finset.sum_bij (fun i _ ↦ i + 1)
              (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
                by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
          have hev_sum : (∑ k ∈ Finset.Icc 1 (m + 1), Polynomial.C (coeffB (k + 2) t₀) *
              lauwerierPoly α β t₀ (m + 1 - k)).eval w =
              ∑ k ∈ Finset.Icc 1 (m + 1), coeffB (k + 2) t₀ *
                (lauwerierPoly α β t₀ (m + 1 - k)).eval w := by
            simpa only [Polynomial.coe_evalRingHom, map_mul, Polynomial.eval_C] using
              map_sum (Polynomial.evalRingHom w)
                (fun k ↦ Polynomial.C (coeffB (k + 2) t₀) * lauwerierPoly α β t₀ (m + 1 - k))
                (Finset.Icc 1 (m + 1))
          rw [hbij, hev_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
          have hchoose : (((m + 1).choose k : ℂ) * iteratedDeriv k (localB t₀) 0 *
              iteratedDeriv (m + 1 - k) (lauwerierGen α β t₀ w) 0) / ((m + 1).factorial : ℂ) =
              (iteratedDeriv k (localB t₀) 0 / (k.factorial : ℂ)) *
              (iteratedDeriv (m + 1 - k) (lauwerierGen α β t₀ w) 0 /
                ((m + 1 - k).factorial : ℂ)) := by
            rw [div_mul_div_comm, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
              (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
            have hcast : ((m + 1).choose k : ℂ) * (k.factorial : ℂ) *
                ((m + 1 - k).factorial : ℂ) = ((m + 1).factorial : ℂ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
            linear_combination iteratedDeriv k (localB t₀) 0 *
              iteratedDeriv (m + 1 - k) (lauwerierGen α β t₀ w) 0 * hcast
          rw [hchoose, iteratedDeriv_localB_zero ht0 ht1 ht2 hk1,
            show lauwerierGen α β t₀ w = fun v ↦ localAmp α β t₀ v *
              Complex.exp (-w * localB t₀ v) from rfl, ih (m + 1 - k) (by omega) w]
          have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m + 1 - k) = (-1 : ℂ) ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          linear_combination coeffB (k + 2) t₀ * (lauwerierPoly α β t₀ (m + 1 - k)).eval w * hsign
        rw [hleib] at hdC
        exact (hdC.sub (((lauwerierPoly α β t₀ (m + 1)).hasDerivAt w).const_mul _)).congr_deriv
          (sub_self _)
      have hconst := is_const_of_deriv_eq_zero (fun w ↦ (hdiff_deriv w).differentiableAt)
        (fun w ↦ (hdiff_deriv w).deriv) τ 0
      have hdiff0 : diff 0 = 0 := by simp [diff, hC0]
      have hgoal : coeffC τ = (-1 : ℂ) ^ (m + 1) * (lauwerierPoly α β t₀ (m + 1)).eval τ := by
        dsimp only [diff] at hconst hdiff0; linear_combination hconst + hdiff0
      rw [hC_eq τ] at hgoal; exact hgoal

/-! ### Section 4: Complex Gamma Laplace Integral and Local Saddle-Circle Identity -/

private theorem re_sq_gt_one_third_of_mem_ball {q : ℂ} (hq : q ∈ Metric.ball (1 : ℂ) (1 / 4)) :
    1 / 3 < (q ^ 2).re := by
  have h1 : ‖q - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have h2 : ‖q + 1‖ ≤ 9 / 4 := by
    calc ‖q + 1‖ = ‖(q - 1) + 2‖ := by ring_nf
      _ ≤ ‖q - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 9 / 4 := by rw [Complex.norm_ofNat]; linarith
  have h3 : ‖q ^ 2 - 1‖ < 9 / 16 := by
    rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by ring, norm_mul]
    nlinarith [norm_nonneg (q - 1), norm_nonneg (q + 1)]
  have hre : -(9 / 16 : ℝ) < (q ^ 2 - 1).re := by
    linarith [neg_le.mp ((neg_le_abs _).trans (Complex.abs_re_le_norm (q ^ 2 - 1)))]
  have heq : (q ^ 2).re = (q ^ 2 - 1).re + 1 := by simp
  linarith

private theorem integrableOn_exp_neg_mul_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * s)) * s ^ (a - 1)) (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (a - 1)
  have hg_comp := ((integrable_indicator_iff measurableSet_Ioi).mpr
    (Real.GammaIntegral_convergent ha)).comp_mul_left' hc.ne'
  have hind : (fun s : ℝ ↦ Set.indicator (Set.Ioi 0) g (c * s)) =
      Set.indicator (Set.Ioi 0) (fun s : ℝ ↦ g (c * s)) := by
    ext s; by_cases hs : 0 < s
    · simp [Set.indicator_of_mem, hs, mul_pos hc hs]
    · have hcs : ¬ 0 < c * s := fun h ↦ hs (pos_of_mul_pos_right h hc.le)
      simp [Set.indicator_of_notMem, hs, hcs]
  rw [hind, integrable_indicator_iff measurableSet_Ioi] at hg_comp
  refine IntegrableOn.congr_fun (hg_comp.const_mul (c ^ (1 - a))) (fun s (hs : 0 < s) ↦ ?_)
    measurableSet_Ioi
  dsimp only [g]
  rw [Real.mul_rpow hc.le hs.le, ← mul_assoc, mul_comm (c ^ (1 - a)), mul_assoc,
    ← mul_assoc (c ^ (1 - a)), ← Real.rpow_add hc, show (1 - a) + (a - 1) = 0 by ring,
    Real.rpow_zero, one_mul]

private theorem complex_laplace_gamma_ball (j : ℕ) {q : ℂ}
    (hq : q ∈ Metric.ball (1 : ℂ) (1 / 4)) :
    (∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-(s : ℂ) * q ^ 2) * ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)) =
      (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / q ^ (2 * j + 1) := by
  let U := Metric.ball (1 : ℂ) (1 / 4)
  let LHS : ℂ → ℂ := fun w ↦ ∫ s in Set.Ioi (0 : ℝ),
    Complex.exp (-(s : ℂ) * w ^ 2) * ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)
  let RHS : ℂ → ℂ := fun w ↦ (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / w ^ (2 * j + 1)
  have hLHS_diff : DifferentiableOn ℂ LHS U := fun w₀ hw₀ ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw₀)
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    let F : ℂ → ℝ → ℂ := fun w s ↦
      Complex.exp (-(s : ℂ) * w ^ 2) * ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)
    let F' : ℂ → ℝ → ℂ := fun w s ↦
      (-2 * w) * Complex.exp (-(s : ℂ) * w ^ 2) * ((s ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)
    let G : ℝ → ℝ := fun s ↦ (5 / 2 : ℝ) * (Real.exp (-(1 / 3 * s)) * s ^ (((j : ℝ) + 3 / 2) - 1))
    have hF_meas (w : ℂ) : AEStronglyMeasurable (F w) μ :=
      (((Continuous.cexp (by fun_prop)).continuousOn).mul
        (Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (ne_of_gt hs))
          (Set.mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
      ((continuousOn_const.mul ((Continuous.cexp (by fun_prop)).continuousOn)).mul
        (Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (ne_of_gt hs))
          (Set.mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi
    have hF_int : Integrable (F w₀) μ := by
      refine (integrableOn_exp_neg_mul_rpow (c := 1 / 3) (a := (j : ℝ) + 1 / 2)
        (by norm_num) (by positivity)).mono' (hF_meas w₀) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
      have hre := re_sq_gt_one_third_of_mem_ball hw₀
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
        show (-(s : ℂ) * w₀ ^ 2).re = -s * (w₀ ^ 2).re by simp,
        show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg hs.le _)
    have hdF : ∀ᵐ s ∂μ, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (fun z ↦ F z s) (F' w s) w := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) w _ ↦ ?_
      have hd1 : HasDerivAt (fun z : ℂ ↦ -(s : ℂ) * z ^ 2) (-(s : ℂ) * (2 * w)) w :=
        ((hasDerivAt_id w).pow 2).const_mul (-(s : ℂ)) |>.congr_deriv (by simp)
      have hrpow : (s : ℝ) * s ^ ((j : ℝ) - 1 / 2) = s ^ ((j : ℝ) + 1 / 2) := by
        nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; congr 1; ring
      refine (hd1.cexp.mul_const ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)).congr_deriv ?_
      dsimp only [F']; rw [← hrpow, Complex.ofReal_mul]; ring
    have hbound : ∀ᵐ s ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖F' w s‖ ≤ G s := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) w hw ↦ ?_
      have hwU : w ∈ U := hsub hw
      have hre := re_sq_gt_one_third_of_mem_ball hwU
      have hnorm_w : ‖w‖ ≤ 5 / 4 := by
        have := dist_triangle w 1 0; rw [dist_zero_right, dist_zero_right, norm_one] at this
        linarith [Metric.mem_ball.mp hwU]
      dsimp only [F', G]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
        show (-(s : ℂ) * w ^ 2).re = -s * (w ^ 2).re by simp,
        show (j : ℝ) + 3 / 2 - 1 = (j : ℝ) + 1 / 2 by ring]
      have hexp : Real.exp (-s * (w ^ 2).re) ≤ Real.exp (-(1 / 3 * s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : 2 * ‖w‖ * Real.exp (-s * (w ^ 2).re) ≤ (5 / 2 : ℝ) * Real.exp (-(1 / 3 * s)) := by
        nlinarith [norm_nonneg w, Real.exp_pos (-s * (w ^ 2).re), Real.exp_pos (-(1 / 3 * s))]
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le ((j : ℝ) + 1 / 2))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall hF_meas) hF_int hF'_meas hbound
      ((integrableOn_exp_neg_mul_rpow (by norm_num) (by positivity)).const_mul (5 / 2))
      hdF).2.differentiableAt.differentiableWithinAt
  have hRHS_diff : DifferentiableOn ℂ RHS U := fun w hw ↦ by
    have hw_ne : w ≠ 0 := by intro h0; subst h0; norm_num [U, Metric.mem_ball] at hw
    have hd : DifferentiableAt ℂ
        (fun z : ℂ ↦ (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / z ^ (2 * j + 1)) w :=
      (differentiableAt_const _).div (differentiableAt_id.pow (2 * j + 1)) (pow_ne_zero _ hw_ne)
    exact hd.differentiableWithinAt
  have hreal : ∀ x : ℝ, 3 / 4 < x → x < 5 / 4 → LHS (x : ℂ) = RHS (x : ℂ) := fun x hx1 _ ↦ by
    have hx_pos : 0 < x := by linarith
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * (t / x ^ 2) ^ ((j : ℝ) - 1 / 2)
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi g 0 hx2_pos
    rw [mul_zero, smul_eq_mul] at hscale
    have hpow_x : (x ^ 2)⁻¹ * (x ^ 2) ^ (-((j : ℝ) - 1 / 2)) = 1 / x ^ (2 * j + 1) := by
      rw [← Real.rpow_neg_one (x ^ 2), ← Real.rpow_add hx2_pos, ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx_pos.le, show (2 : ℕ) * (-1 + -((j : ℝ) - 1 / 2)) =
          -((2 * j + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hx_pos.le, Real.rpow_natCast, one_div]
    have hcongr : Set.EqOn
        (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * (x : ℂ) ^ 2) * ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ))
        (fun s : ℝ ↦ ((Real.exp (-(x ^ 2 * s)) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ))
        (Set.Ioi 0) := fun s _ ↦ by
      dsimp only; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
    have hg1 : Set.EqOn (fun s : ℝ ↦ Real.exp (-(x ^ 2 * s)) * s ^ ((j : ℝ) - 1 / 2))
        (fun s : ℝ ↦ g (x ^ 2 * s)) (Set.Ioi 0) := fun s _ ↦ by
      dsimp only [g]; rw [mul_div_cancel_left₀ s hx2_pos.ne']
    have hg2 : Set.EqOn g (fun t : ℝ ↦ (x ^ 2) ^ (-((j : ℝ) - 1 / 2)) *
        (Real.exp (-t) * t ^ (((j : ℝ) + 1 / 2) - 1))) (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp only [g]
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (inv_nonneg.mpr hx2_pos.le),
        Real.inv_rpow hx2_pos.le, ← Real.rpow_neg hx2_pos.le,
        show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]; ring
    dsimp only [LHS, RHS]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      show (∫ s in Set.Ioi (0 : ℝ), ((Real.exp (-(x ^ 2 * s)) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ)) =
        ((∫ s in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 * s)) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) from
        integral_ofReal,
      setIntegral_congr_fun measurableSet_Ioi hg1, hscale,
      setIntegral_congr_fun measurableSet_Ioi hg2, integral_const_mul,
      ← Real.Gamma_eq_integral (by positivity : 0 < (j : ℝ) + 1 / 2), ← mul_assoc, hpow_x]
    push_cast; ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), LHS z = RHS z := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 5) : ℝ) : ℂ)
    have hseq_tendsto : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 4)).congr fun n ↦ by
              dsimp only [Function.comp_apply]; push_cast; ring_nf
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 5)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add h0
        have h3 := Complex.continuous_ofReal.continuousAt.tendsto.comp h2
        rw [Complex.ofReal_one] at h3; exact h3
      · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact Complex.ofReal_ne_one.mpr (by have : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
                                            linarith)
    refine hseq_tendsto.frequently (Eventually.frequently (Eventually.of_forall fun (n : ℕ) ↦ ?_))
    have hn : (0 : ℝ) < (n : ℝ) + 5 := by positivity
    have hle : 1 / ((n : ℝ) + 5) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hreal (1 + 1 / ((n : ℝ) + 5)) (by linarith [one_div_pos.mpr hn]) (by linarith)
  exact (hLHS_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hRHS_diff.analyticOnNhd Metric.isOpen_ball) (convex_ball (1 : ℂ) (1 / 4)).isPreconnected
    (Metric.mem_ball_self (by norm_num)) hfreq hq

private theorem cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add,
    show Complex.log w * (1 / 2 : ℂ) + Complex.log w * (1 / 2 : ℂ) = Complex.log w by ring,
    Complex.exp_log hw]

private theorem asymptoticCoeff_eq_iteratedDeriv_local (α β : ℝ) (j : ℕ) {t₀ : ℂ}
    (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1) :
    asymptoticCoeff α β j t₀ =
      ((-1 : ℂ) ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * ((t₀ ^ 2 - 1) / t₀ ^ 2) ^ j /
        ((Real.sqrt Real.pi : ℂ) * ((2 * j).factorial : ℂ))) *
      iteratedDeriv (2 * j)
        (fun v ↦ localAmp α β t₀ v / ((localPhaseRatio t₀ v) ^ (1 / 2 : ℂ)) ^ (2 * j + 1)) 0 := by
  set σ : ℂ := (t₀ ^ 2 - 1) / t₀ ^ 2
  let q : ℂ → ℂ := fun v ↦ (localPhaseRatio t₀ v) ^ (1 / 2 : ℂ)
  have hP0 : localPhaseRatio t₀ 0 = 1 := localPhaseRatio_zero ht0 ht1 ht2
  have hP_cont : ContinuousAt (localPhaseRatio t₀) 0 :=
    (differentiableOn_localPhaseRatio t₀).continuousOn.continuousAt
      (Metric.ball_mem_nhds 0 (localSlitRadius_pos t₀))
  have hq_cont : ContinuousAt q 0 :=
    (continuousAt_cpow_const (b := (1 / 2 : ℂ))
      (by rw [hP0]; exact Complex.one_mem_slitPlane)).comp hP_cont
  have hq0 : q 0 = 1 := by simp [q, hP0]
  have hopen_q : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ Metric.ball 0 (localSlitRadius t₀) ∧
      localPhaseRatio t₀ v ∈ Complex.slitPlane ∧ q v ∈ Metric.ball (1 : ℂ) (1 / 4) :=
    Filter.Eventually.and (Metric.ball_mem_nhds 0 (localSlitRadius_pos t₀))
      (Filter.Eventually.and
        (hP_cont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds
          (by rw [hP0]; exact Complex.one_mem_slitPlane)))
        (hq_cont.preimage_mem_nhds (by rw [hq0]; exact Metric.ball_mem_nhds 1 (by norm_num))))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hopen_q
  set r := r₁ / 2; have hr : 0 < r := half_pos hr₁; have hr_lt : r < r₁ := half_lt_self hr₁
  let γ := circleMap 0 r
  have hγ_r₁ : ∀ θ, γ θ ∈ Metric.ball (0 : ℂ) r₁ := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]; exact hr_lt
  have hr_slit : r < localSlitRadius t₀ := by
    have h0 := (hball₁ (hγ_r₁ 0)).1
    rwa [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr] at h0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 r₁) := fun v hv ↦
    (((differentiableOn_localPhaseRatio t₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball₁ hv).1)).cpow_const
      (hball₁ hv).2.1).differentiableWithinAt
  have hquot_diff : DifferentiableOn ℂ
      (fun v ↦ localAmp α β t₀ v / (q v) ^ (2 * j + 1)) (Metric.ball 0 r₁) :=
    ((differentiableOn_localAmp α β t₀).mono fun _ hv ↦ (hball₁ hv).1).div
      (hq_diff.pow (2 * j + 1)) fun v hv ↦ pow_ne_zero _ fun h0 ↦ by
        have hmem := (hball₁ hv).2.2; rw [h0] at hmem; norm_num [Metric.mem_ball] at hmem
  have hq_sq : ∀ v ∈ Metric.ball 0 r₁, (q v) ^ 2 = 1 + σ * localB t₀ v := fun v hv ↦ by
    rw [cpow_half_sq (Complex.slitPlane_ne_zero (hball₁ hv).2.1), localB]
    dsimp only [σ]; field_simp [pow_ne_zero 2 ht0, sq_sub_one_ne_zero ht1 ht2]; ring
  have hQ_circ : ∀ s : ℝ, (lauwerierPoly α β t₀ (2 * j)).eval (σ * (s : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, deriv γ θ •
        (lauwerierGen α β t₀ (σ * (s : ℂ)) (γ θ) / (γ θ) ^ (2 * j + 1)) := fun s ↦ by
    have hid := iteratedDeriv_localAmp_mul_exp_localB α β ht0 ht1 ht2 (2 * j) (σ * (s : ℂ))
    rw [show (-1 : ℂ) ^ (2 * j) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul] at hid
    have hcirc := circleMap_iteratedDeriv_eq (differentiableOn_lauwerierGen α β t₀ (σ * (s : ℂ)))
      hr hr_slit (2 * j)
    simp only [sub_zero] at hcirc
    exact hid.symm.trans hcirc.symm
  let H : ℝ → ℝ → ℂ := fun θ s ↦ (deriv γ θ • (localAmp α β t₀ (γ θ) / (γ θ) ^ (2 * j + 1))) *
    (Complex.exp (-(s : ℂ) * (q (γ θ)) ^ 2) * ((s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ))
  have hH_eq : ∀ (θ : ℝ) {s : ℝ}, 0 < s →
      ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
        (deriv γ θ • (lauwerierGen α β t₀ (σ * (s : ℂ)) (γ θ) / (γ θ) ^ (2 * j + 1))) =
      H θ s := fun θ s _ ↦ by
    have hexp : ((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (-(σ * (s : ℂ)) * localB t₀ (γ θ)) =
        Complex.exp (-(s : ℂ) * (q (γ θ)) ^ 2) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, hq_sq (γ θ) (hγ_r₁ θ)]; congr 1; push_cast; ring
    dsimp only [H, lauwerierGen]; rw [Complex.ofReal_mul, smul_eq_mul, smul_eq_mul]
    calc _ = (deriv γ θ * (localAmp α β t₀ (γ θ) / γ θ ^ (2 * j + 1))) *
          (((Real.exp (-s) : ℂ) * Complex.exp (-(σ * ↑s) * localB t₀ (γ θ))) *
            ↑(s ^ ((j : ℝ) - 1 / 2))) := by ring
      _ = _ := by rw [hexp]
  let μθ := volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))
  let μs := volume.restrict (Set.Ioi (0 : ℝ))
  have hH_prod_int : Integrable (Function.uncurry H) (μθ.prod μs) := by
    let g1 : ℝ → ℝ := fun θ ↦ ‖deriv γ θ‖ * (‖localAmp α β t₀ (γ θ)‖ / r ^ (2 * j + 1))
    let g2 : ℝ → ℝ := fun s ↦ Real.exp (-(1 / 3 * s)) * s ^ (((j : ℝ) + 1 / 2) - 1)
    have hg1_int : Integrable g1 μθ := by
      dsimp only [μθ]; rw [Set.uIoc_of_le Real.two_pi_pos.le]
      exact ((Complex.continuous_deriv_circleMap 0 r).norm.mul
        (((differentiableOn_localAmp α β t₀).continuousOn.comp_continuous (continuous_circleMap 0 r)
          fun θ ↦ (hball₁ (hγ_r₁ θ)).1).norm.div_const _)).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μθ.prod μs) := by
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦
          deriv γ p.1 • (localAmp α β t₀ (γ p.1) / (γ p.1) ^ (2 * j + 1)))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        ((Complex.continuous_deriv_circleMap 0 r).smul
          ((((differentiableOn_localAmp α β t₀).continuousOn.comp_continuous
            (continuous_circleMap 0 r) fun θ ↦ (hball₁ (hγ_r₁ θ)).1).div
            ((continuous_circleMap 0 r).pow _))
            fun _ ↦ pow_ne_zero _ (circleMap_ne_center hr.ne'))).comp continuous_fst
          |>.continuousOn
      have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (-(p.2 : ℂ) * (q (γ p.1)) ^ 2))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        (((Complex.continuous_ofReal.comp continuous_snd).neg.mul
          ((hq_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) hγ_r₁).pow 2
            |>.comp continuous_fst)).cexp).continuousOn
      have hc3 : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.2 ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ))
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
        Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const continuous_snd.continuousOn fun _ hp ↦ Or.inl (ne_of_gt hp.2))
          (Set.mapsTo_univ _ _)
      rw [Measure.prod_restrict]
      exact ((hc1.mul (hc2.mul hc3)).mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
        |>.aestronglyMeasurable (measurableSet_uIoc.prod measurableSet_Ioi)
    have hg2_int : Integrable g2 μs :=
      integrableOn_exp_neg_mul_rpow (by norm_num) (by positivity)
    refine (hg1_int.mul_prod hg2_int).mono' hH_meas ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_Ioi)]
    refine Eventually.of_forall fun ⟨θ, s⟩ ⟨_, (hs : 0 < s)⟩ ↦ ?_
    have hre := re_sq_gt_one_third_of_mem_ball (hball₁ (hγ_r₁ θ)).2.2
    dsimp only [Function.uncurry, H, g1, g2]
    rw [smul_eq_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_circleMap_zero, abs_of_pos hr,
      norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
      show (-(s : ℂ) * (q (γ θ)) ^ 2).re = -s * ((q (γ θ)) ^ 2).re by simp,
      show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg hs.le _)) (by positivity)
  have hlaplace : (∫ s in Set.Ioi (0 : ℝ), ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
        (lauwerierPoly α β t₀ (2 * j)).eval (σ * (s : ℂ))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in Set.Ioi (0 : ℝ), H θ s := by
    have hlap_congr : (∫ s in Set.Ioi (0 : ℝ),
          ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
            (lauwerierPoly α β t₀ (2 * j)).eval (σ * (s : ℂ))) =
        ∫ s in Set.Ioi (0 : ℝ), (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, H θ s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [hQ_circ s, ← mul_assoc, mul_comm _ (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
        mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ hH_eq θ hs
    rw [hlap_congr, integral_const_mul,
      (MeasureTheory.intervalIntegral_integral_swap hH_prod_int).symm]
  have hinner : ∀ θ : ℝ, (∫ s in Set.Ioi (0 : ℝ), H θ s) =
      (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
        (deriv γ θ • ((localAmp α β t₀ (γ θ) / (q (γ θ)) ^ (2 * j + 1)) /
          (γ θ - 0) ^ (2 * j + 1))) := fun θ ↦ by
    dsimp only [H]
    rw [integral_const_mul, complex_laplace_gamma_ball j (hball₁ (hγ_r₁ θ)).2.2]
    simp only [smul_eq_mul, sub_zero]; ring
  have hcirc_quot := circleMap_iteratedDeriv_eq hquot_diff hr hr_lt (2 * j)
  rw [asymptoticCoeff_eq_laplaceIntegral, show (t₀ ^ 2 - 1) / t₀ ^ 2 = σ from rfl, hlaplace,
    intervalIntegral.integral_congr fun θ _ ↦ hinner θ, intervalIntegral.integral_const_mul]
  calc _ = ((-1 : ℂ) ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * σ ^ j / (Real.sqrt Real.pi : ℂ)) *
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, deriv γ θ •
            ((localAmp α β t₀ (γ θ) / q (γ θ) ^ (2 * j + 1)) / (γ θ - 0) ^ (2 * j + 1))) := by
        ring
    _ = ((-1 : ℂ) ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * σ ^ j / (Real.sqrt Real.pi : ℂ)) *
        (iteratedDeriv (2 * j) (fun v ↦ localAmp α β t₀ v / q v ^ (2 * j + 1)) 0 /
          ((2 * j).factorial : ℂ)) := by rw [hcirc_quot]
    _ = _ := by ring

/-! ### Section 5: General Residue and Star-Convex Saddle-Contour Theorem -/

private theorem eventually_dslope_sq_eq {t₀ : ℂ} {Ω : Set ℂ} {W : ℂ → ℂ}
    (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    (hopen : IsOpen Ω) (htΩ : t₀ ∈ Ω) (hW : DifferentiableOn ℂ W Ω) (hW0 : W t₀ = 0)
    (hW_loc : ∀ᶠ v in 𝓝 (0 : ℂ), (W (t₀ * (1 + v))) ^ 2 = localPsi t₀ v) :
    ∀ᶠ v in 𝓝 (0 : ℂ),
      (dslope W t₀ (t₀ * (1 + v))) ^ 2 = -(1 / (t₀ ^ 2 - 1)) * localPhaseRatio t₀ v := by
  have hH_diff : DifferentiableOn ℂ (dslope W t₀) Ω :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds htΩ)).mpr hW
  have hvΩ : ∀ᶠ v in 𝓝 (0 : ℂ), t₀ * (1 + v) ∈ Ω :=
    (hopen.preimage (by fun_prop : Continuous fun v : ℂ ↦ t₀ * (1 + v))).mem_nhds
      (by simpa using htΩ)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hvΩ
    (Filter.Eventually.and hW_loc (Metric.ball_mem_nhds 0 (localSlitRadius_pos t₀))))
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with v hv
  have hLf_an : AnalyticOnNhd ℂ (fun u ↦ (dslope W t₀ (t₀ * (1 + u))) ^ 2) (Metric.ball 0 δ) :=
    DifferentiableOn.analyticOnNhd (fun u hu ↦
      (((hH_diff.differentiableAt (hopen.mem_nhds (hsub hu).1)).comp u
        (by fun_prop)).pow 2).differentiableWithinAt) Metric.isOpen_ball
  have hRf_an : AnalyticOnNhd ℂ
      (fun u ↦ -(1 / (t₀ ^ 2 - 1)) * localPhaseRatio t₀ u) (Metric.ball 0 δ) :=
    DifferentiableOn.analyticOnNhd (fun u hu ↦
      (((differentiableOn_localPhaseRatio t₀).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hsub hu).2.2)).const_mul _).differentiableWithinAt)
      Metric.isOpen_ball
  have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      (dslope W t₀ (t₀ * (1 + u))) ^ 2 = -(1 / (t₀ ^ 2 - 1)) * localPhaseRatio t₀ u := by
    refine Filter.Eventually.frequently ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with u hu hu0
    have hmul := sub_smul_dslope W t₀ (t₀ * (1 + u))
    rw [smul_eq_mul, hW0, sub_zero, show t₀ * (1 + u) - t₀ = t₀ * u by ring] at hmul
    have hsq : t₀ ^ 2 * u ^ 2 * (dslope W t₀ (t₀ * (1 + u))) ^ 2 = (W (t₀ * (1 + u))) ^ 2 := by
      linear_combination (t₀ * u * dslope W t₀ (t₀ * (1 + u)) + W (t₀ * (1 + u))) * hmul
    rw [(hsub hu).2.1, localPsi_eq_mul_localPhaseRatio ht0 ht1 ht2 u] at hsq
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hu0))
    rw [hsq]; ring
  exact hLf_an.eqOn_of_preconnected_of_frequently_eq hRf_an
    (convex_ball 0 δ).isPreconnected (Metric.mem_ball_self hδ) hfreq hv

/-- General residue representation of `asymptoticCoeff α β j t₀` at any saddle point
$t_0 \in \mathbb{C} \setminus \{0, 1, -1\}$ in terms of `iteratedDeriv (2 * j)` of
`z ↦ g z / (dslope W t₀ z) ^ (2 * j + 1)`. -/
theorem asymptoticCoeff_eq_iteratedDeriv_dslope {α β : ℝ} (j : ℕ) {t₀ : ℂ} {Ω : Set ℂ}
    {g W : ℂ → ℂ} (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    (hopen : IsOpen Ω) (htΩ : t₀ ∈ Ω) (hW : DifferentiableOn ℂ W Ω)
    (hg0 : g t₀ ≠ 0) (hW0 : W t₀ = 0)
    (hg_loc : ∀ᶠ v in 𝓝 (0 : ℂ), g (t₀ * (1 + v)) = g t₀ * localAmp α β t₀ v)
    (hW_loc : ∀ᶠ v in 𝓝 (0 : ℂ), (W (t₀ * (1 + v))) ^ 2 = localPsi t₀ v) :
    ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * deriv W t₀ /
        ((Real.sqrt Real.pi : ℂ) * g t₀ * ((2 * j).factorial : ℂ))) *
      iteratedDeriv (2 * j) (fun z ↦ g z / (dslope W t₀ z) ^ (2 * j + 1)) t₀ =
      asymptoticCoeff α β j t₀ := by
  have ht02 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have h12 := sq_sub_one_ne_zero ht1 ht2
  let H := dslope W t₀
  have hH_diff : DifferentiableOn ℂ H Ω :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds htΩ)).mpr hW
  have hH_sq_ev := eventually_dslope_sq_eq ht0 ht1 ht2 hopen htΩ hW hW0 hW_loc
  have hdW_sq : (deriv W t₀) ^ 2 = -(1 / (t₀ ^ 2 - 1)) := by
    simpa [H, dslope_same, localPhaseRatio_zero ht0 ht1 ht2] using hH_sq_ev.self_of_nhds
  have hdW_ne : deriv W t₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdW_sq
    exact (neg_ne_zero.mpr (one_div_ne_zero h12)) hdW_sq.symm
  let q : ℂ → ℂ := fun v ↦ (localPhaseRatio t₀ v) ^ (1 / 2 : ℂ)
  have hH_eq_q : ∀ᶠ v in 𝓝 (0 : ℂ), H (t₀ * (1 + v)) = deriv W t₀ * q v := by
    have hP0 : localPhaseRatio t₀ 0 = 1 := localPhaseRatio_zero ht0 ht1 ht2
    have hP_cont : ContinuousAt (localPhaseRatio t₀) 0 :=
      (differentiableOn_localPhaseRatio t₀).continuousOn.continuousAt
        (Metric.ball_mem_nhds 0 (localSlitRadius_pos t₀))
    have hslit : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ Metric.ball 0 (localSlitRadius t₀) ∧
        localPhaseRatio t₀ v ∈ Complex.slitPlane ∧ t₀ * (1 + v) ∈ Ω :=
      Filter.Eventually.and (Metric.ball_mem_nhds 0 (localSlitRadius_pos t₀))
        (Filter.Eventually.and
          (hP_cont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds
            (by rw [hP0]; exact Complex.one_mem_slitPlane)))
          ((hopen.preimage (by fun_prop : Continuous fun v : ℂ ↦ t₀ * (1 + v))).mem_nhds
            (by simpa using htΩ)))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hH_sq_ev hslit)
    let R : ℂ → ℂ := fun v ↦ H (t₀ * (1 + v)) / (deriv W t₀ * q v)
    have hq_ne : ∀ v ∈ Metric.ball 0 δ, q v ≠ 0 := fun v hv h0 ↦ by
      have hp_ne := Complex.slitPlane_ne_zero (hsub hv).2.2.1
      have hsq : (q v) ^ 2 = localPhaseRatio t₀ v := cpow_half_sq hp_ne
      rw [h0, zero_pow two_ne_zero] at hsq; exact hp_ne hsq.symm
    have hR_sq : ∀ v ∈ Metric.ball 0 δ, (R v) ^ 2 = 1 := fun v hv ↦ by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero hdW_ne (hq_ne v hv))),
        mul_pow, hdW_sq, cpow_half_sq (Complex.slitPlane_ne_zero (hsub hv).2.2.1)]
      exact (hsub hv).1
    have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 δ) := fun v hv ↦
      (((hH_diff.differentiableAt (hopen.mem_nhds (hsub hv).2.2.2)).comp v (by fun_prop)).div
        ((((differentiableOn_localPhaseRatio t₀).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hsub hv).2.1)).cpow_const (hsub hv).2.2.1).const_mul _)
        (mul_ne_zero hdW_ne (hq_ne v hv))).differentiableWithinAt
    have hR_deriv : Set.EqOn (deriv R) 0 (Metric.ball 0 δ) := fun v hv ↦ by
      have hd := (hR_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hv)).hasDerivAt
      have hsq_ev : (fun u ↦ (R u) ^ 2) =ᶠ[𝓝 v] fun _ ↦ (1 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu using hR_sq u hu
      have hd2' : deriv (fun u ↦ (R u) ^ 2) v = 2 * R v * deriv R v := by
        simpa using (hd.fun_pow 2).deriv
      rw [hsq_ev.deriv_eq, deriv_const] at hd2'
      have hRv_ne : R v ≠ 0 := fun h0 ↦ by
        have := hR_sq v hv; rw [h0, zero_pow two_ne_zero] at this; exact zero_ne_one this
      exact (mul_eq_zero.mp hd2'.symm).resolve_left (mul_ne_zero two_ne_zero hRv_ne)
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with v hv
    have h1 : R v = 1 := (IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball 0 δ).isPreconnected hR_diff hR_deriv hv (Metric.mem_ball_self hδ)).trans
      (by dsimp only [R, q]; simp [H, dslope_same, hP0, div_self hdW_ne])
    exact (div_eq_one_iff_eq (mul_ne_zero hdW_ne (hq_ne v hv))).mp h1
  let Fz : ℂ → ℂ := fun z ↦ g z / (H z) ^ (2 * j + 1)
  have hFz_loc : (fun v ↦ localAmp α β t₀ v / (q v) ^ (2 * j + 1)) =ᶠ[𝓝 (0 : ℂ)]
      fun v ↦ ((deriv W t₀) ^ (2 * j + 1) / g t₀) * Fz (t₀ * (1 + v)) := by
    filter_upwards [hg_loc, hH_eq_q] with v hg_v hH_v
    dsimp only [Fz]; rw [hg_v, hH_v, mul_pow]; field_simp [hg0, pow_ne_zero (2 * j + 1) hdW_ne]
  have hit_Fz : iteratedDeriv (2 * j) (fun v ↦ Fz (t₀ * (1 + v))) 0 =
      t₀ ^ (2 * j) * iteratedDeriv (2 * j) Fz t₀ := by
    have hfn : (fun v ↦ Fz (t₀ * (1 + v))) = fun v ↦ (fun w ↦ Fz (w + t₀)) (t₀ * v) := by
      ext v; dsimp only; congr 1; ring
    have h1 := congrFun (TauCeti.iteratedDeriv_comp_mul_left (2 * j) t₀ (fun w ↦ Fz (w + t₀))) 0
    have h2 := congrFun (iteratedDeriv_comp_add_const (n := 2 * j) (f := Fz) (s := t₀)) 0
    rw [hfn, h1, smul_eq_mul, mul_zero, h2, zero_add]
  have hcancel : (-1 : ℂ) ^ j * ((t₀ ^ 2 - 1) / t₀ ^ 2) ^ j *
      ((deriv W t₀) ^ (2 * j + 1) * t₀ ^ (2 * j)) = deriv W t₀ := by
    rw [show (deriv W t₀) ^ (2 * j + 1) = ((deriv W t₀) ^ 2) ^ j * deriv W t₀ by
        rw [pow_add, ← pow_mul, pow_one], pow_mul, hdW_sq]
    have hbase : (-1 : ℂ) * ((t₀ ^ 2 - 1) / t₀ ^ 2) * (-(1 / (t₀ ^ 2 - 1))) * t₀ ^ 2 = 1 := by
      field_simp [ht02, h12]
    calc _ = ((-1 : ℂ) * ((t₀ ^ 2 - 1) / t₀ ^ 2) * (-(1 / (t₀ ^ 2 - 1))) * t₀ ^ 2) ^ j *
            deriv W t₀ := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ = deriv W t₀ := by rw [hbase, one_pow, one_mul]
  rw [asymptoticCoeff_eq_iteratedDeriv_local α β j ht0 ht1 ht2,
    show (fun v ↦ localAmp α β t₀ v / ((localPhaseRatio t₀ v) ^ (1 / 2 : ℂ)) ^ (2 * j + 1)) =
      fun v ↦ localAmp α β t₀ v / (q v) ^ (2 * j + 1) from rfl,
    hFz_loc.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hit_Fz]
  dsimp only [Fz, H]
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hfac_ne : ((2 * j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * deriv W t₀ /
        ((Real.sqrt Real.pi : ℂ) * g t₀ * ↑(2 * j).factorial) *
        iteratedDeriv (2 * j) (fun z ↦ g z / dslope W t₀ z ^ (2 * j + 1)) t₀
      = (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
        ((-1 : ℂ) ^ j * ((t₀ ^ 2 - 1) / t₀ ^ 2) ^ j *
          (deriv W t₀ ^ (2 * j + 1) * t₀ ^ (2 * j))) /
        ((Real.sqrt Real.pi : ℂ) * g t₀ * ↑(2 * j).factorial) *
        iteratedDeriv (2 * j) (fun z ↦ g z / dslope W t₀ z ^ (2 * j + 1)) t₀ := by
        rw [hcancel]
    _ = (-1 : ℂ) ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * ((t₀ ^ 2 - 1) / t₀ ^ 2) ^ j /
        ((Real.sqrt Real.pi : ℂ) * ↑(2 * j).factorial) *
        (deriv W t₀ ^ (2 * j + 1) / g t₀ * (t₀ ^ (2 * j) *
          iteratedDeriv (2 * j) (fun z ↦ g z / dslope W t₀ z ^ (2 * j + 1)) t₀)) := by
        field_simp [hpi_ne, hg0, hfac_ne]

/-- General star-convex contour-integral representation of `asymptoticCoeff α β j t₀` along any
closed piecewise-`C¹` loop in `Ω` winding once around the saddle point
$t_0 \in \mathbb{C} \setminus \{0, 1, -1\}$. -/
theorem asymptoticCoeff_eq_contourIntegral_of_starConvex {α β : ℝ} (j : ℕ) {t₀ z₀ : ℂ}
    {Ω : Set ℂ} {g W : ℂ → ℂ} {c : ℝ → ℂ} {a b : ℝ}
    (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1) (ht2 : t₀ ≠ -1)
    (hstar : StarConvex ℝ z₀ Ω) (hopen : IsOpen Ω) (htΩ : t₀ ∈ Ω)
    (hg : DifferentiableOn ℂ g Ω) (hW : DifferentiableOn ℂ W Ω)
    (hg0 : g t₀ ≠ 0) (hW_zero : ∀ z ∈ Ω, W z = 0 ↔ z = t₀)
    (hg_loc : ∀ᶠ v in 𝓝 (0 : ℂ), g (t₀ * (1 + v)) = g t₀ * localAmp α β t₀ v)
    (hW_loc : ∀ᶠ v in 𝓝 (0 : ℂ), (W (t₀ * (1 + v))) ^ 2 = localPsi t₀ v)
    (hc : TauCeti.IsPiecewiseC1On c a b) (hcΩ : ∀ s ∈ Set.uIcc a b, c s ∈ Ω)
    (hclosed : c a = c b) (hoff : ∀ s ∈ Set.uIcc a b, c s ≠ t₀)
    (hwind : TauCeti.Contour.windingNumber c a b t₀ = 1) :
    ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) * deriv W t₀ /
        (2 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I * g t₀)) *
      (∫ s in a..b, deriv c s • (g (c s) / (W (c s)) ^ (2 * j + 1))) =
      asymptoticCoeff α β j t₀ := by
  have hW0 : W t₀ = 0 := (hW_zero t₀ htΩ).mpr rfl
  let H := dslope W t₀
  have hH_diff : DifferentiableOn ℂ H Ω :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds htΩ)).mpr hW
  have hH_mul : ∀ z : ℂ, (z - t₀) * H z = W z := fun z ↦ by
    have h := sub_smul_dslope W t₀ z; rwa [smul_eq_mul, hW0, sub_zero] at h
  have hdW_ne : deriv W t₀ ≠ 0 := by
    have hsq := (eventually_dslope_sq_eq ht0 ht1 ht2 hopen htΩ hW hW0 hW_loc).self_of_nhds
    simp only [add_zero, mul_one, dslope_same, localPhaseRatio_zero ht0 ht1 ht2, mul_one] at hsq
    intro hd0; rw [hd0, zero_pow two_ne_zero] at hsq
    exact (neg_ne_zero.mpr (one_div_ne_zero (sq_sub_one_ne_zero ht1 ht2))) hsq.symm
  have hH_ne : ∀ z ∈ Ω, H z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzt : z = t₀
    · subst hzt; simp [H, dslope_same, hdW_ne] at h0
    · have hmul := hH_mul z; rw [h0, mul_zero] at hmul; exact hzt ((hW_zero z hz).mp hmul.symm)
  let Fz : ℂ → ℂ := fun z ↦ g z / (H z) ^ (2 * j + 1)
  have hFz_diff : DifferentiableOn ℂ Fz Ω :=
    hg.div (hH_diff.pow (2 * j + 1)) fun z hz ↦ pow_ne_zero _ (hH_ne z hz)
  have hcongr : ∫ s in a..b, deriv c s • (g (c s) / (W (c s)) ^ (2 * j + 1)) =
      ∫ s in a..b, deriv c s • (Fz (c s) / (c s - t₀) ^ (2 * j + 1)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      congr 1; dsimp only [Fz]; rw [div_div, ← mul_pow, mul_comm (H (c s)), hH_mul]
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  rw [hcongr,
    TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex hstar hopen hFz_diff hc hcΩ
      hclosed hoff (2 * j), hwind, mul_one,
    ← asymptoticCoeff_eq_iteratedDeriv_dslope j ht0 ht1 ht2 hopen htΩ hW hg0 hW0 hg_loc hW_loc,
    hpi3, Complex.ofReal_mul]
  dsimp only [Fz, H]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos), Complex.I_ne_zero, hg0,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j))]

/-! ### Section 6: Outer-Region Specialization at $t_0 = e^\gamma$ (`0 < γ`) -/

private theorem exp_two_mul_eq_sq (γ : ℝ) : Real.exp (2 * γ) = Real.exp γ ^ 2 := by
  rw [show 2 * γ = γ + γ by ring, Real.exp_add, sq]

private theorem exp_sub_cosh_eq (γ : ℝ) :
    Real.exp γ - Real.cosh γ = (Real.exp (2 * γ) - 1) / (2 * Real.exp γ) := by
  rw [Real.cosh_eq, exp_two_mul_eq_sq]
  field_simp [(Real.exp_pos γ).ne']
  have h1 : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -h1

private theorem outerAmplitude_exp (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    outerAmplitude α β γ (Real.exp γ) =
      ((2 * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β /
        (Real.exp (2 * γ) - 1) : ℝ) : ℂ) := by
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have he2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [outerAmplitude_def,
    show ((Real.exp γ : ℂ) - 1) = ((Real.exp γ - 1 : ℝ) : ℂ) by push_cast; rfl,
    show ((Real.exp γ : ℂ) + 1) = ((Real.exp γ + 1 : ℝ) : ℂ) by push_cast; rfl,
    show ((Real.exp γ : ℂ) - Real.cosh γ) = ((Real.exp γ - Real.cosh γ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow he1.le, ← Complex.ofReal_cpow he2.le, exp_sub_cosh_eq]
  push_cast; field_simp [(Real.exp_pos γ).ne', he2g.ne']

private theorem outer_local_factors {γ : ℝ} (hγ : 0 < γ) (v : ℂ) :
    let t₀ : ℂ := (Real.exp γ : ℂ)
    t₀ * (1 + v) - 1 = (t₀ - 1) * (1 + t₀ / (t₀ - 1) * v) ∧
    t₀ * (1 + v) + 1 = (t₀ + 1) * (1 + t₀ / (t₀ + 1) * v) ∧
    t₀ * (1 + v) - (Real.cosh γ : ℂ) =
      (t₀ - Real.cosh γ) * (1 + 2 * t₀ ^ 2 / (t₀ ^ 2 - 1) * v) := by
  intro t₀
  have ht0 : t₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos γ).ne'
  have h1ne : t₀ - 1 ≠ 0 :=
    Complex.slitPlane_ne_zero (sub_one_mem_slitPlane (exp_mem_outerSlitDomain hγ))
  have h2ne : t₀ + 1 ≠ 0 :=
    Complex.slitPlane_ne_zero (add_one_mem_slitPlane (exp_mem_outerSlitDomain hγ))
  have ht02 : t₀ ^ 2 - 1 ≠ 0 :=
    (show t₀ ^ 2 - 1 = (t₀ - 1) * (t₀ + 1) by ring) ▸ mul_ne_zero h1ne h2ne
  have hcosh : t₀ - (Real.cosh γ : ℂ) = (t₀ ^ 2 - 1) / (2 * t₀) := by
    dsimp only [t₀]
    have hr : Real.exp γ - Real.cosh γ = (Real.exp γ ^ 2 - 1) / (2 * Real.exp γ) := by
      rw [exp_sub_cosh_eq, exp_two_mul_eq_sq]
    exact_mod_cast hr
  refine ⟨by field_simp [h1ne]; ring, by field_simp [h2ne]; ring, ?_⟩
  rw [show t₀ * (1 + v) - (Real.cosh γ : ℂ) = (t₀ - Real.cosh γ) + t₀ * v by ring, hcosh]
  field_simp [ht0, ht02]

private theorem outerAmplitude_local_eq (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), outerAmplitude α β γ ((Real.exp γ : ℂ) * (1 + v)) =
      outerAmplitude α β γ (Real.exp γ) * localAmp α β (Real.exp γ) v := by
  set t₀ : ℂ := (Real.exp γ : ℂ)
  filter_upwards [eventually_cpow_mul_one_add (sub_one_mem_slitPlane (exp_mem_outerSlitDomain hγ))
      (t₀ / (t₀ - 1)) (α : ℂ),
    eventually_cpow_mul_one_add (add_one_mem_slitPlane (exp_mem_outerSlitDomain hγ))
      (t₀ / (t₀ + 1)) (β : ℂ)] with v hc1 hc2
  obtain ⟨hf1, hf2, hf3⟩ := outer_local_factors hγ v
  rw [outerAmplitude_def, outerAmplitude_def, localAmp_def, hf1, hf2, hf3, hc1, hc2,
    div_mul_div_comm]
  congr 1; ring

private theorem outerW_sq_local_eq {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), (outerW γ ((Real.exp γ : ℂ) * (1 + v))) ^ 2 =
      localPsi (Real.exp γ) v := by
  set t₀ : ℂ := (Real.exp γ : ℂ)
  have ht0_mem := exp_mem_outerSlitDomain hγ
  have hvΩ : ∀ᶠ v in 𝓝 (0 : ℂ), t₀ * (1 + v) ∈ outerSlitDomain γ :=
    ((isOpen_outerSlitDomain γ).preimage
      (by fun_prop : Continuous fun v : ℂ ↦ t₀ * (1 + v))).mem_nhds
      (show t₀ * (1 + 0) ∈ outerSlitDomain γ by rw [add_zero, mul_one]; exact ht0_mem)
  filter_upwards [hvΩ,
    eventually_log_mul_one_add (sub_one_mem_slitPlane ht0_mem) (t₀ / (t₀ - 1)),
    eventually_log_mul_one_add (add_one_mem_slitPlane ht0_mem) (t₀ / (t₀ + 1)),
    eventually_log_mul_one_add (sub_cosh_mem_slitPlane ht0_mem) (2 * t₀ ^ 2 / (t₀ ^ 2 - 1))]
    with v hv hl1 hl2 hl3
  obtain ⟨hf1, hf2, hf3⟩ := outer_local_factors hγ v
  rw [outerW_sq hγ hv, outerPhase_def, outerPhase_def, localPsi_def, hf1, hf2, hf3, hl1, hl2, hl3]
  ring

/-- Outer-region contour-integral representation of `asymptoticCoeffReal α β j (Real.exp γ)` along
any closed piecewise-`C¹` curve in `outerSlitDomain γ` winding once around `Real.exp γ`. -/
theorem asymptoticCoeffReal_exp_eq_contourIntegral (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (j : ℕ)
    {c : ℝ → ℂ} {a b : ℝ} (hc : TauCeti.IsPiecewiseC1On c a b)
    (hcΩ : ∀ s ∈ Set.uIcc a b, c s ∈ outerSlitDomain γ) (hclosed : c a = c b)
    (hoff : ∀ s ∈ Set.uIcc a b, c s ≠ (Real.exp γ : ℂ))
    (hwind : TauCeti.Contour.windingNumber c a b (Real.exp γ) = 1) :
    -(((Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β) : ℝ) : ℂ)) *
      (∫ s in a..b, deriv c s • (outerAmplitude α β γ (c s) / (outerW γ (c s)) ^ (2 * j + 1))) =
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) := by
  have he_pos : 0 < Real.exp γ := Real.exp_pos γ
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have he2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ht0 : (Real.exp γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
  have ht1 : (Real.exp γ : ℂ) ≠ 1 :=
    Complex.ofReal_ne_one.mpr (Real.one_lt_exp_iff.mpr hγ).ne'
  have ht2 : (Real.exp γ : ℂ) ≠ -1 := by exact_mod_cast (by linarith : Real.exp γ ≠ -1)
  have hg0 : outerAmplitude α β γ (Real.exp γ) ≠ 0 := by
    rw [outerAmplitude_exp α β hγ]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hgen := asymptoticCoeff_eq_contourIntegral_of_starConvex j ht0 ht1 ht2
    (starConvex_outerSlitDomain hγ) (isOpen_outerSlitDomain γ) (exp_mem_outerSlitDomain hγ)
    (differentiableOn_outerAmplitude α β γ) (differentiableOn_outerW hγ) hg0
    (fun _ hz ↦ outerW_eq_zero_iff hγ hz) (outerAmplitude_local_eq α β hγ)
    (outerW_sq_local_eq hγ) hc hcΩ hclosed hoff hwind
  rw [← asymptoticCoeff_ofReal, ← hgen]; congr 1
  rw [deriv_outerW_exp hγ]
  have hI_cancel : ∀ a b : ℂ, a * (-Complex.I / b) / (2 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.I * outerAmplitude α β γ (Real.exp γ)) =
      -(a / b / (2 * ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        outerAmplitude α β γ (Real.exp γ))) := fun _ _ ↦ by field_simp [Complex.I_ne_zero]
  rw [hI_cancel, outerAmplitude_exp α β hγ]
  have hreal_pref :
      -(Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β)) =
      -(Real.Gamma ((j : ℝ) + 1 / 2) / Real.sqrt (Real.exp (2 * γ) - 1) /
        (2 * Real.pi ^ (3 / 2 : ℝ) *
          (2 * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β /
            (Real.exp (2 * γ) - 1)))) := by
    field_simp [(Real.sqrt_pos.mpr he2g).ne', (Real.rpow_pos_of_pos Real.pi_pos _).ne', he_pos.ne',
      (Real.rpow_pos_of_pos he1 α).ne', (Real.rpow_pos_of_pos he2 β).ne']
    rw [Real.sq_sqrt he2g.le]; ring
  exact_mod_cast hreal_pref

/-- Outer-region residue representation of `asymptoticCoeffReal α β j (Real.exp γ)` in terms of
`iteratedDeriv (2 * j)` at the saddle point `Real.exp γ`. -/
theorem asymptoticCoeffReal_exp_eq_iteratedDeriv (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    -(Complex.I * ((Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (2 * Real.sqrt Real.pi * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β * ((2 * j).factorial : ℝ)) : ℝ) : ℂ)) *
      iteratedDeriv (2 * j)
        (fun z ↦ outerAmplitude α β γ z / (dslope (outerW γ) (Real.exp γ) z) ^ (2 * j + 1))
        (Real.exp γ) =
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) := by
  have he_pos : 0 < Real.exp γ := Real.exp_pos γ
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have he2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ht0 : (Real.exp γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
  have ht1 : (Real.exp γ : ℂ) ≠ 1 :=
    Complex.ofReal_ne_one.mpr (Real.one_lt_exp_iff.mpr hγ).ne'
  have ht2 : (Real.exp γ : ℂ) ≠ -1 := by exact_mod_cast (by linarith : Real.exp γ ≠ -1)
  have hg0 : outerAmplitude α β γ (Real.exp γ) ≠ 0 := by
    rw [outerAmplitude_exp α β hγ]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hgen := asymptoticCoeff_eq_iteratedDeriv_dslope j ht0 ht1 ht2
    (isOpen_outerSlitDomain γ) (exp_mem_outerSlitDomain hγ) (differentiableOn_outerW hγ) hg0
    (outerW_exp γ) (outerAmplitude_local_eq α β hγ) (outerW_sq_local_eq hγ)
  rw [← asymptoticCoeff_ofReal, ← hgen]; congr 1
  rw [deriv_outerW_exp hγ, outerAmplitude_exp α β hγ]
  have hreal_pref :
      Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
        (2 * Real.sqrt Real.pi * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β * ((2 * j).factorial : ℝ)) =
      Real.Gamma ((j : ℝ) + 1 / 2) / Real.sqrt (Real.exp (2 * γ) - 1) /
        (Real.sqrt Real.pi *
          (2 * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β /
            (Real.exp (2 * γ) - 1)) * ((2 * j).factorial : ℝ)) := by
    field_simp [(Real.sqrt_pos.mpr he2g).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', he_pos.ne',
      (Real.rpow_pos_of_pos he1 α).ne', (Real.rpow_pos_of_pos he2 β).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j))]
    rw [Real.sq_sqrt he2g.le]
  rw [hreal_pref]; push_cast; ring

end Papers.arxiv_2508_04520

end
