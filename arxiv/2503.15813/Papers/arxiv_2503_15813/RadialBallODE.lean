module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import PaperLib.Analysis.ODE.WeightedRadialRobin.Basic
public import PaperLib.Analysis.ODE.WeightedRadialRobin.Eigenvalues
public import PaperLib.Analysis.ODE.WeightedRadialRobin.Volterra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial ODE Analysis for Neumann Eigenfunctions on Gaussian Balls

This module develops the one-dimensional radial Sturm–Liouville ODE analysis on $[0, R]$ for the
first nonzero Neumann eigenvalue $\mu_1(B_R)$ and its radial profile $g(r)$ in $m$-dimensional
Gauss space ($m \ge 1$, $R > 0$):
$$g''(r) + \left(\frac{m - 1}{r} - r\right) g'(r)
  + \left(\mu_1^{\mathrm{ODE}}(B_R) - \frac{m - 1}{r^2}\right) g(r) = 0, \qquad
  g(0) = 0, \quad g'(R) = 0.$$

## Main declarations

* `Papers.arxiv_2503_15813.radialBallEig`,
  `Papers.arxiv_2503_15813.radialBallEigenfun`,
  `Papers.arxiv_2503_15813.radialBallEigenfunFactor`: canonical radial eigenvalue
  $\mu_1^{\mathrm{ODE}}(B_R)$, positive eigenfunction $g(r) = r y(r)$ on $[0, R]$, and
  regular Frobenius factor $y(r) > 0$.
* `Papers.arxiv_2503_15813.radialBallEig_eq_rayleigh`,
  `Papers.arxiv_2503_15813.radialBallEig_mul_le_rayleigh`,
  `Papers.arxiv_2503_15813.radialBallEig_eq_sInf_rayleigh`: Rayleigh quotient identity, Picone
  variational inequality, and infimum characterization on $[0, R]$.
* `Papers.arxiv_2503_15813.radialBallEig_strictAntiOn`: strict anti-monotonicity of
  $\mu_1^{\mathrm{ODE}}(B_R)$ in $R > 0$ for all $m \ge 1$.
* `Papers.arxiv_2503_15813.one_lt_radialBallEig`: strict lower bound
  $\mu_1^{\mathrm{ODE}}(B_R) > 1$ for all $m \ge 1$ and $R > 0$.
* `Papers.arxiv_2503_15813.deriv_radialBallEigenfun_pos`,
  `Papers.arxiv_2503_15813.deriv_radialBallEigenfun_sub_div_neg`,
  `Papers.arxiv_2503_15813.radialExtension`,
  `Papers.arxiv_2503_15813.radialDivExtension`: monotonicity of $g(r)$ ($g'(r) > 0$ on $(0, R)$),
  strict inequality $g'(r) - g(r)/r < 0$ on $(0, R]$, and global $C^1$ radial/quotient extensions
  $G(r)$ and $Y_{\mathrm{ext}}(r)$ for the symmetrization comparison.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 2:
  equations `(2.2)`–`(2.4)`, Lemma 2.1, Lemma 2.2,
  and Lemma 2.3 (`\label{Lemma 2.3}`, `(2.7)`–`(2.8)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2503_15813

/-! ### 1. Gaussian Radial Weight, Canonical Eigenpair, and Rayleigh Quotient -/

section RadialEigenpair

/-- The Gaussian radial exponent $h(r) = -r^2 / 2$ so that $h'(r) = -r$ and
$\exp(h(r)) = \exp(-r^2 / 2)$. -/
@[expose] def gaussianWeight (r : ℝ) : ℝ := -r ^ 2 / 2

theorem gaussianWeight_def (r : ℝ) : gaussianWeight r = -r ^ 2 / 2 := rfl

@[simp]
theorem gaussianWeight_apply (r : ℝ) : gaussianWeight r = -r ^ 2 / 2 := rfl

theorem contDiff_gaussianWeight : ContDiff ℝ ∞ gaussianWeight := by
  unfold gaussianWeight
  fun_prop

theorem contDiffOn_gaussianWeight (R : ℝ) : ContDiffOn ℝ 1 gaussianWeight (Icc 0 R) :=
  (contDiff_gaussianWeight.of_le (by simp)).contDiffOn

@[simp]
theorem deriv_gaussianWeight (r : ℝ) : deriv gaussianWeight r = -r := by
  have hd : HasDerivAt gaussianWeight (-r) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-((2 : ℕ) * r ^ (2 - 1)) / 2) r :=
      (hasDerivAt_pow 2 r).neg.div_const 2
    refine h1.congr_deriv ?_
    ring
  exact hd.deriv

/-- The first nonzero radial Neumann eigenvalue $\mu_1^{\mathrm{ODE}}(B_R)$ on the ball of radius
$R > 0$ in $\mathbb{R}^m$ ($1 \le m$), defined via `ODE.weightedRadialRobinFirstEig` with
angular degree $\ell = 1$, Gaussian weight $h(r) = -r^2 / 2$, and Neumann boundary parameter
$\alpha = 0$. -/
@[expose] def radialBallEig (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) : ℝ :=
  weightedRadialRobinFirstEig m 1 hm hR (contDiffOn_gaussianWeight R) 0

theorem radialBallEig_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEig m hm hR =
      weightedRadialRobinFirstEig m 1 hm hR (contDiffOn_gaussianWeight R) 0 := rfl

/-- The canonical positive radial Neumann eigenfunction $g(r)$ on $[0, R]$ corresponding to
`radialBallEig m hm hR`. -/
@[expose] def radialBallEigenfun (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) : ℝ :=
  weightedRadialShoot m 1 hm hR (contDiffOn_gaussianWeight R) (radialBallEig m hm hR) r

theorem radialBallEigenfun_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialBallEigenfun m hm hR r =
      weightedRadialShoot m 1 hm hR (contDiffOn_gaussianWeight R) (radialBallEig m hm hR) r := rfl

/-- The regular Frobenius factor $y(r)$ ($g(r) = r y(r)$) of `radialBallEigenfun m hm hR`. -/
@[expose] def radialBallEigenfunFactor (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) : ℝ :=
  weightedRadialShootFactor m 1 hm hR (contDiffOn_gaussianWeight R) (radialBallEig m hm hR) r

theorem radialBallEigenfunFactor_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialBallEigenfunFactor m hm hR r =
      weightedRadialShootFactor m 1 hm hR (contDiffOn_gaussianWeight R)
        (radialBallEig m hm hR) r := rfl

theorem radialBallEigenfun_eq_mul_factor (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialBallEigenfun m hm hR r = r * radialBallEigenfunFactor m hm hR r := by
  rw [radialBallEigenfun_def, radialBallEigenfunFactor_def, weightedRadialShoot_apply, pow_one]

@[simp]
theorem radialBallEigenfun_zero (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEigenfun m hm hR 0 = 0 := by
  rw [radialBallEigenfun_eq_mul_factor, zero_mul]

@[simp]
theorem radialBallEigenfunFactor_zero (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEigenfunFactor m hm hR 0 = 1 := by
  rw [radialBallEigenfunFactor_def, weightedRadialShootFactor_zero]

theorem radialBallEigenfunFactor_pos (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∀ r ∈ Icc 0 R, 0 < radialBallEigenfunFactor m hm hR r :=
  (weightedRadialRobinFirstEig_spec m 1 hm hR (contDiffOn_gaussianWeight R) 0).1

theorem radialBallEigenfun_pos (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∀ r ∈ Ioc 0 R, 0 < radialBallEigenfun m hm hR r :=
  (weightedRadialRobinFirstEig_spec m 1 hm hR (contDiffOn_gaussianWeight R) 0).2.1

@[simp]
theorem deriv_radialBallEigenfun_right (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    deriv (radialBallEigenfun m hm hR) R = 0 := by
  have h := (weightedRadialRobinFirstEig_spec m 1 hm hR (contDiffOn_gaussianWeight R) 0).2.2
  rw [zero_mul, add_zero] at h
  exact h

theorem isWeightedRadialSol_radialBallEigenfun (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    IsWeightedRadialSol m 1 gaussianWeight (radialBallEig m hm hR) R
      (radialBallEigenfun m hm hR) :=
  isWeightedRadialSol_weightedRadialShoot m 1 hm hR (contDiffOn_gaussianWeight R)
    (radialBallEig m hm hR)

/-- The radial eigenfunction $g(r)$ satisfies the radial Ornstein–Uhlenbeck differential equation
on $(0, R)$. -/
theorem radialBallEigenfun_ode_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    deriv (deriv (radialBallEigenfun m hm hR)) r +
        ((m - 1 : ℝ) / r - r) * deriv (radialBallEigenfun m hm hR) r +
        (radialBallEig m hm hR - (m - 1 : ℝ) / r ^ 2) * radialBallEigenfun m hm hR r = 0 := by
  have h := (isWeightedRadialSol_radialBallEigenfun m hm hR).ode_eq hr
  rw [deriv_gaussianWeight] at h
  rw [← h]
  ring

/-- `radialBallEigenfunFactor m hm hR` is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_radialBallEigenfunFactor (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (radialBallEigenfunFactor m hm hR) :=
  contDiff_one_weightedRadialShootFactor m 1 hm hR (contDiffOn_gaussianWeight R)
    (radialBallEig m hm hR)

/-- `radialBallEigenfun m hm hR` is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_radialBallEigenfun (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (radialBallEigenfun m hm hR) := by
  have heq : radialBallEigenfun m hm hR =
      fun r ↦ r * radialBallEigenfunFactor m hm hR r :=
    funext (radialBallEigenfun_eq_mul_factor m hm hR)
  rw [heq]
  exact contDiff_id.mul (contDiff_one_radialBallEigenfunFactor m hm hR)

@[simp]
theorem deriv_radialBallEigenfun_zero (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    deriv (radialBallEigenfun m hm hR) 0 = 1 := by
  have hy := contDiff_one_radialBallEigenfunFactor m hm hR
  have hd : HasDerivAt (fun r ↦ r * radialBallEigenfunFactor m hm hR r)
      (1 * radialBallEigenfunFactor m hm hR 0 +
        0 * deriv (radialBallEigenfunFactor m hm hR) 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).mul
      (hy.differentiable (by norm_num) 0).hasDerivAt
  have heq : radialBallEigenfun m hm hR =
      fun r ↦ r * radialBallEigenfunFactor m hm hR r :=
    funext (radialBallEigenfun_eq_mul_factor m hm hR)
  rw [heq, hd.deriv]
  simp

/-- Uniqueness of `radialBallEig`: any parameter $\lambda \in \mathbb{R}$ admitting a positive
regular solution $u$ on $(0, R]$ with $u(0) = 0$ and $u'(R) = 0$ equals `radialBallEig m hm hR`. -/
theorem radialBallEig_unique (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ} {lam : ℝ}
    (hu : IsWeightedRadialSol m 1 gaussianWeight lam R u)
    (hu_pos : ∀ r ∈ Ioc 0 R, 0 < u r) (hu0 : u 0 = 0) (huR : deriv u R = 0) :
    lam = radialBallEig m hm hR :=
  weightedRadialRobinFirstEig_unique m 1 hm hR (contDiffOn_gaussianWeight R) 0 hu hu_pos
    (fun h1 _ ↦ by omega) (fun _ ↦ hu0) (by simpa using huR)

private lemma integral_pos_of_nonneg_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_nn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (x : ℝ) (hx : x ∈ Icc a b) (hx_pos : 0 < f x) :
    0 < ∫ r in a..b, f r := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hf_cont x hx).eventually (Ioi_mem_nhds (half_lt_self hx_pos))))
  let c : ℝ := max a (x - ε / 2)
  let d : ℝ := min b (x + ε / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    exact max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, f x / 2 ≤ f s := fun s hs ↦ by
    have hdist : dist s x < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (x - ε / 2)],
        by linarith [hs.2, min_le_right b (x + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable f volume a c :=
    (hf_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable f volume c d :=
    (hf_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable f volume d b :=
    (hf_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, f s := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.2 hcd) (half_pos hx_pos)).trans_le hle
  have hnn1 : 0 ≤ ∫ s in a..c, f s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hf_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, f s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hf_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, f s) + (∫ s in c..d, f s) + ∫ s in d..b, f s = ∫ s in a..b, f s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-- Positivity of the weighted $L^2$ norm $\int_0^R g(r)^2 r^{m-1} e^{-r^2/2}\,dr > 0$. -/
theorem integral_radialBallEigenfun_sq_pos (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    0 < ∫ r in (0 : ℝ)..R,
      radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have hg := isWeightedRadialSol_radialBallEigenfun m hm hR
  have hcont : ContinuousOn
      (fun r ↦ radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2))
      (Icc 0 R) :=
    ((hg.continuousOn.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (contDiffOn_gaussianWeight R).continuousOn)
  have hnn : ∀ r ∈ Icc 0 R,
      0 ≤ radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) :=
    fun r hr ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
  have hposR : 0 < radialBallEigenfun m hm hR R ^ 2 * R ^ (m - 1) * Real.exp (-R ^ 2 / 2) :=
    mul_pos (mul_pos (sq_pos_of_pos (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩))
      (pow_pos hR _)) (Real.exp_pos _)
  exact integral_pos_of_nonneg_continuousOn hR hcont hnn R ⟨hR.le, le_rfl⟩ hposR

/-- Energy identity for `radialBallEigenfun m hm hR`:
$\int_0^R (g'(r)^2 + \frac{m-1}{r^2} g(r)^2) r^{m-1} e^{-r^2/2}\,dr
= \mu_1^{\mathrm{ODE}}(B_R) \int_0^R g(r)^2 r^{m-1} e^{-r^2/2}\,dr$. -/
theorem integral_radialBallEigenfun_energy_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    (∫ r in (0 : ℝ)..R, (deriv (radialBallEigenfun m hm hR) r ^ 2 +
        (m - 1 : ℝ) / r ^ 2 * radialBallEigenfun m hm hR r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      radialBallEig m hm hR *
        ∫ r in (0 : ℝ)..R,
          radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have hen := (isWeightedRadialSol_radialBallEigenfun m hm hR).energy_eq hm hR
    (contDiffOn_gaussianWeight R) (α := 0)
    (contDiff_one_radialBallEigenfunFactor m hm hR).continuous.continuousOn
    (fun r _ ↦ by rw [pow_one]; exact radialBallEigenfun_eq_mul_factor m hm hR r)
    (fun _ h1 ↦ by omega) (by simp)
  simp only [zero_mul, add_zero] at hen
  have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) = (m - 1 : ℝ) := by
    push_cast
    ring
  have hcongr : (∫ r in (0 : ℝ)..R, (deriv (radialBallEigenfun m hm hR) r ^ 2 +
        (m - 1 : ℝ) / r ^ 2 * radialBallEigenfun m hm hR r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      ∫ r in (0 : ℝ)..R, (deriv (radialBallEigenfun m hm hR) r ^ 2 +
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2 *
          radialBallEigenfun m hm hR r ^ 2) *
        r ^ (m - 1) * Real.exp (gaussianWeight r) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [gaussianWeight_apply, hcoeff]
  exact hcongr.trans hen

/-- Radial Rayleigh quotient representation of $\mu_1^{\mathrm{ODE}}(B_R)$. -/
theorem radialBallEig_eq_rayleigh (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEig m hm hR =
      (∫ r in (0 : ℝ)..R, (deriv (radialBallEigenfun m hm hR) r ^ 2 +
          (m - 1 : ℝ) / r ^ 2 * radialBallEigenfun m hm hR r ^ 2) *
          r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) /
        (∫ r in (0 : ℝ)..R,
          radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) := by
  rw [eq_div_iff (integral_radialBallEigenfun_sq_pos m hm hR).ne']
  exact (integral_radialBallEigenfun_energy_eq m hm hR).symm

/-- Radial Picone variational lower bound: for any $\varphi \in C^1([0, R])$ with $\varphi(0) = 0$,
$\mu_1^{\mathrm{ODE}}(B_R) \int_0^R \varphi(r)^2 r^{m-1} e^{-r^2/2}\,dr \le
\int_0^R (\varphi'(r)^2 + \frac{m-1}{r^2} \varphi(r)^2) r^{m-1} e^{-r^2/2}\,dr$. -/
theorem radialBallEig_mul_le_rayleigh (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 R)) (hφ0 : φ 0 = 0) :
    radialBallEig m hm hR *
        (∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) ≤
      ∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
        (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have h := weightedRadialRobin_rayleigh_le_of_first m 1 hm hR
    (contDiffOn_gaussianWeight R) 0 hφ (fun _ ↦ hφ0)
  simp only [zero_mul, add_zero] at h
  have hcongr1 : (∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (gaussianWeight r) := by
    refine intervalIntegral.integral_congr fun r _ ↦ by rw [gaussianWeight_apply]
  have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) = (m - 1 : ℝ) := by
    push_cast
    ring
  have hcongr2 : (∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
        (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      ∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) / r ^ 2 * φ r ^ 2) *
        r ^ (m - 1) * Real.exp (gaussianWeight r) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [gaussianWeight_apply, hcoeff]
  rw [hcongr1, hcongr2]
  exact h

/-- Variational infimum characterization of $\mu_1^{\mathrm{ODE}}(B_R)$ over nontrivial
$C^1([0, R])$ radial profiles satisfying $\varphi(0) = 0$ and $\varphi'(R) = 0$. -/
theorem radialBallEig_eq_sInf_rayleigh (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEig m hm hR =
      sInf {q : ℝ | ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 R) ∧
        φ 0 = 0 ∧ derivWithin φ (Icc 0 R) R = 0 ∧ (∃ r ∈ Icc 0 R, φ r ≠ 0) ∧
        q = (∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
              (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) /
            ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)} := by
  let g := radialBallEigenfun m hm hR
  have hg_sol := isWeightedRadialSol_radialBallEigenfun m hm hR
  have hmem : radialBallEig m hm hR ∈
      {q : ℝ | ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 R) ∧
        φ 0 = 0 ∧ derivWithin φ (Icc 0 R) R = 0 ∧ (∃ r ∈ Icc 0 R, φ r ≠ 0) ∧
        q = (∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
              (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) /
            ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)} := by
    refine ⟨g, (contDiff_one_radialBallEigenfun m hm hR).contDiffOn,
      radialBallEigenfun_zero m hm hR, ?_,
      ⟨R, ⟨hR.le, le_rfl⟩, (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).ne'⟩, ?_⟩
    · rw [hg_sol.derivWithin_eq_deriv hR ⟨hR.le, le_rfl⟩]
      exact deriv_radialBallEigenfun_right m hm hR
    · rw [radialBallEig_eq_rayleigh m hm hR]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [hg_sol.derivWithin_eq_deriv hR hr]
  have hlb : ∀ q ∈ {q : ℝ | ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 R) ∧
      φ 0 = 0 ∧ derivWithin φ (Icc 0 R) R = 0 ∧ (∃ r ∈ Icc 0 R, φ r ≠ 0) ∧
      q = (∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
            (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) /
          ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)},
      radialBallEig m hm hR ≤ q := by
    rintro _ ⟨φ, hφ, hφ0, -, ⟨r₀, hr₀, hφ_ne⟩, rfl⟩
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀.1 fun h0 ↦ hφ_ne (h0 ▸ hφ0)
    have hden_pos : 0 < ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
      have hcont : ContinuousOn
          (fun r ↦ φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) (Icc 0 R) :=
        ((hφ.continuousOn.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
          (Real.continuous_exp.comp_continuousOn (contDiffOn_gaussianWeight R).continuousOn)
      have hnn : ∀ r ∈ Icc 0 R, 0 ≤ φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) :=
        fun r hr ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
      have hpos : 0 < φ r₀ ^ 2 * r₀ ^ (m - 1) * Real.exp (-r₀ ^ 2 / 2) :=
        mul_pos (mul_pos (sq_pos_of_ne_zero hφ_ne) (pow_pos hr₀_pos _)) (Real.exp_pos _)
      exact integral_pos_of_nonneg_continuousOn hR hcont hnn r₀ hr₀ hpos
    exact (le_div_iff₀ hden_pos).2 (radialBallEig_mul_le_rayleigh m hm hR hφ hφ0)
  exact le_antisymm (le_csInf ⟨radialBallEig m hm hR, hmem⟩ hlb)
    (csInf_le ⟨radialBallEig m hm hR, hlb⟩ hmem)

end RadialEigenpair

/-! ### 2. Lower Bound $\mu_1^{\mathrm{ODE}}(B_R) > 1$ (Lemma 2.2) -/

section LowerBoundOne

/-- Strict lower bound $\mu_1^{\mathrm{ODE}}(B_R) > 1$ for every dimension $m \ge 1$ and radius
$R > 0$. -/
theorem one_lt_radialBallEig (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    1 < radialBallEig m hm hR := by
  set g := radialBallEigenfun m hm hR
  set y := radialBallEigenfunFactor m hm hR
  set μ := radialBallEig m hm hR
  have hy_c1 := contDiff_one_radialBallEigenfunFactor m hm hR
  have hg_c1 := contDiff_one_radialBallEigenfun m hm hR
  let F : ℝ → ℝ := fun r ↦ r ^ m * y r ^ 2 * Real.exp (-r ^ 2 / 2)
  have hF_deriv : ∀ r : ℝ, HasDerivAt F
      (((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * r ^ m * y r * deriv y r -
        r ^ (m + 1) * y r ^ 2) * Real.exp (-r ^ 2 / 2)) r := by
    intro r
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ m) ((m : ℝ) * r ^ (m - 1)) r :=
      hasDerivAt_pow m r
    have hy2 : HasDerivAt (fun s : ℝ ↦ y s ^ 2) (2 * y r * deriv y r) r := by
      have h1 := (hy_c1.differentiable (by norm_num) r).hasDerivAt.pow 2
      refine h1.congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        ((-r) * Real.exp (-r ^ 2 / 2)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-r) r := by
        simpa using (hasDerivAt_pow 2 r).neg.div_const 2 |>.congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    refine ((hpow.mul hy2).mul hexp).congr_deriv ?_
    have hm_pow : r ^ m * r = r ^ (m + 1) := by rw [pow_succ]
    calc
      ((m : ℝ) * r ^ (m - 1) * y r ^ 2 + r ^ m * (2 * y r * deriv y r)) *
          Real.exp (-r ^ 2 / 2) +
          r ^ m * y r ^ 2 * (-r * Real.exp (-r ^ 2 / 2))
        = ((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * r ^ m * y r * deriv y r -
            (r ^ m * r) * y r ^ 2) * Real.exp (-r ^ 2 / 2) := by ring
      _ = _ := by rw [hm_pow]
  have hF_cont : ContinuousOn F (Icc 0 R) :=
    (((continuous_pow m).continuousOn.mul (hy_c1.continuous.pow 2).continuousOn).mul
      (Real.continuous_exp.comp (by fun_prop : Continuous fun r : ℝ ↦ -r ^ 2 / 2)).continuousOn)
  have hdF_cont : ContinuousOn (fun r ↦
      ((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * r ^ m * y r * deriv y r -
        r ^ (m + 1) * y r ^ 2) * Real.exp (-r ^ 2 / 2)) (Icc 0 R) := by
    have hdy : Continuous (deriv y) := (contDiff_one_iff_deriv.1 hy_c1).2
    have h1 : Continuous (fun r ↦ (m : ℝ) * r ^ (m - 1) * y r ^ 2) :=
      (continuous_const.mul (continuous_pow (m - 1))).mul (hy_c1.continuous.pow 2)
    have h2 : Continuous (fun r ↦ 2 * r ^ m * y r * deriv y r) :=
      ((continuous_const.mul (continuous_pow m)).mul hy_c1.continuous).mul hdy
    have h3 : Continuous (fun r ↦ r ^ (m + 1) * y r ^ 2) :=
      (continuous_pow (m + 1)).mul (hy_c1.continuous.pow 2)
    have h4 : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) :=
      Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
    exact ((h1.add h2).sub h3).mul h4 |>.continuousOn
  have hftc : F R - F 0 = ∫ r in (0 : ℝ)..R,
      ((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * r ^ m * y r * deriv y r -
        r ^ (m + 1) * y r ^ 2) * Real.exp (-r ^ 2 / 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont
      (fun r _ ↦ hF_deriv r) (hdF_cont.intervalIntegrable_of_Icc hR.le)).symm
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_pow (by omega), zero_mul, zero_mul]
  have hFR : 0 < F R :=
    mul_pos (mul_pos (pow_pos hR m)
      (sq_pos_of_pos (radialBallEigenfunFactor_pos m hm hR R ⟨hR.le, le_rfl⟩)))
      (Real.exp_pos _)
  have hi_en0 := intervalIntegrable_weightedRadialRayleigh m 1 hR
    (contDiffOn_gaussianWeight R) hg_c1.contDiffOn (fun _ ↦ radialBallEigenfun_zero m hm hR)
  have hi_en' : IntervalIntegrable (fun r ↦
      (deriv g r ^ 2 + (m - 1 : ℝ) / r ^ 2 * g r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 R := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hi_en0).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioc)
    have hdw : derivWithin g (Icc 0 R) r = deriv g r :=
      (hg_c1.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hR r (Ioc_subset_Icc_self hr))
    have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) = (m - 1 : ℝ) := by
      push_cast
      ring
    dsimp only [g]
    rw [hdw, gaussianWeight_apply, hcoeff]
  have hi_sq : IntervalIntegrable
      (fun r ↦ g r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 R :=
    (((hg_c1.continuous.pow 2).mul (continuous_pow (m - 1))).mul
      (Real.continuous_exp.comp (by fun_prop : Continuous fun r : ℝ ↦ -r ^ 2 / 2))
      ).intervalIntegrable 0 R
  have hi_rem : IntervalIntegrable
      (fun r ↦ r ^ (m + 1) * deriv y r ^ 2 * Real.exp (-r ^ 2 / 2)) volume 0 R := by
    have hdy : Continuous (deriv y) := (contDiff_one_iff_deriv.1 hy_c1).2
    exact (((continuous_pow (m + 1)).mul (hdy.pow 2)).mul
      (Real.continuous_exp.comp (by fun_prop : Continuous fun r : ℝ ↦ -r ^ 2 / 2))
      ).intervalIntegrable 0 R
  have hpoint : ∀ r ∈ Ioc 0 R,
      (deriv g r ^ 2 + (m - 1 : ℝ) / r ^ 2 * g r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) -
        g r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) =
      (((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * r ^ m * y r * deriv y r -
          r ^ (m + 1) * y r ^ 2) * Real.exp (-r ^ 2 / 2)) +
        r ^ (m + 1) * deriv y r ^ 2 * Real.exp (-r ^ 2 / 2) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hg_r : g r = r * y r := radialBallEigenfun_eq_mul_factor m hm hR r
    have hdg_r : deriv g r = y r + r * deriv y r := by
      have hd : HasDerivAt (fun s ↦ s * y s) (1 * y r + r * deriv y r) r :=
        (hasDerivAt_id' r).mul (hy_c1.differentiable (by norm_num) r).hasDerivAt
      have heq : g = fun s ↦ s * y s := funext (radialBallEigenfun_eq_mul_factor m hm hR)
      rw [heq, hd.deriv, one_mul]
    rw [hg_r, hdg_r]
    have hm1 : r ^ (m - 1) * r = r ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hm2 : r ^ (m - 1) * r ^ 2 = r ^ (m + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      ((y r + r * deriv y r) ^ 2 + (m - 1 : ℝ) / r ^ 2 * (r * y r) ^ 2) *
          r ^ (m - 1) * Real.exp (-r ^ 2 / 2) -
          (r * y r) ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
        = (y r ^ 2 + 2 * (r * y r) * deriv y r + r ^ 2 * deriv y r ^ 2 +
            (m - 1 : ℝ) * y r ^ 2 - r ^ 2 * y r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
            field_simp [hr0]
            ring
      _ = ((m : ℝ) * r ^ (m - 1) * y r ^ 2 + 2 * (r ^ (m - 1) * r) * y r * deriv y r -
            (r ^ (m - 1) * r ^ 2) * y r ^ 2) * Real.exp (-r ^ 2 / 2) +
            (r ^ (m - 1) * r ^ 2) * deriv y r ^ 2 * Real.exp (-r ^ 2 / 2) := by ring
      _ = _ := by rw [hm1, hm2]
  have hint_eq : (∫ r in (0 : ℝ)..R,
        (deriv g r ^ 2 + (m - 1 : ℝ) / r ^ 2 * g r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) -
      (∫ r in (0 : ℝ)..R, g r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      (F R - F 0) +
        ∫ r in (0 : ℝ)..R, r ^ (m + 1) * deriv y r ^ 2 * Real.exp (-r ^ 2 / 2) := by
    rw [← intervalIntegral.integral_sub hi_en' hi_sq, hftc,
      ← intervalIntegral.integral_add (hdF_cont.intervalIntegrable_of_Icc hR.le) hi_rem]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hR.le] at hr
    exact hpoint r hr
  have hrem_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r ^ (m + 1) * deriv y r ^ 2 * Real.exp (-r ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)) (Real.exp_pos _).le
  have hen := integral_radialBallEigenfun_energy_eq m hm hR
  set I := ∫ r in (0 : ℝ)..R, g r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  have hI_pos : 0 < I := integral_radialBallEigenfun_sq_pos m hm hR
  have hdiff_pos : 0 < I * (μ - 1) := by
    have h1 : I * (μ - 1) = μ * I - I := by ring
    dsimp only [g, μ, I] at hen hint_eq ⊢
    linarith
  have hsub_pos : 0 < μ - 1 := pos_of_mul_pos_right hdiff_pos hI_pos.le
  linarith

end LowerBoundOne

/-! ### 3. Strict Anti-Monotonicity in $R$ (Lemma 2.1) -/

section StrictAntiRadius

/-- Strict anti-monotonicity of $\mu_1^{\mathrm{ODE}}(B_R)$ in the radius $R > 0$ for all
$m \ge 1$. -/
theorem radialBallEig_strictAntiOn (m : ℕ) (hm : 1 ≤ m) :
    StrictAntiOn (fun R : {R : ℝ // 0 < R} ↦ radialBallEig m hm R.2) Set.univ := by
  rintro ⟨a, ha⟩ - ⟨b, hb⟩ - (hab : a < b)
  dsimp only
  let ga := radialBallEigenfun m hm ha
  set μa := radialBallEig m hm ha
  set μb := radialBallEig m hm hb
  have hga_c1 := contDiff_one_radialBallEigenfun m hm ha
  let gb : ℝ → ℝ := fun r ↦ if r ≤ a then ga r else ga a
  let gb' : ℝ → ℝ := fun r ↦ if r ≤ a then deriv ga r else 0
  have hgb_deriv : ∀ r : ℝ, HasDerivAt gb (gb' r) r := by
    intro r
    rcases lt_trichotomy r a with hlt | heq | hgt
    · have h1 : HasDerivAt ga (deriv ga r) r :=
        (hga_c1.differentiable (by norm_num) r).hasDerivAt
      refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨Iio a, fun s (hs : s < a) ↦ ite_eq_left hs.le, isOpen_Iio, hlt⟩)).congr_deriv ?_
      simp [gb', hlt.le]
    · subst heq
      have hga_da : HasDerivAt ga 0 r := by
        have h1 := (hga_c1.differentiable (by norm_num) r).hasDerivAt
        rwa [deriv_radialBallEigenfun_right m hm ha] at h1
      have hleft : HasDerivWithinAt gb 0 (Iic r) r :=
        hga_da.hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
      have hright : HasDerivWithinAt gb 0 (Ici r) r :=
        (hasDerivWithinAt_const r (Ici r) (ga r)).congr
          (fun s (hs : r ≤ s) ↦ by
            rcases eq_or_lt_of_le hs with rfl | hlt
            · simp [gb]
            · simp [gb, not_le.2 hlt])
          (ite_eq_left le_rfl)
      have huniv := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at huniv
      have hgb_r : gb' r = 0 := by
        dsimp only [gb']
        rw [ite_eq_left le_rfl]
        exact deriv_radialBallEigenfun_right m hm ha
      rw [hgb_r]
      exact huniv
    · have h1 := hasDerivAt_const r (ga a)
      refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨Ioi a, fun s (hs : a < s) ↦ ite_eq_right (not_le.2 hs),
          isOpen_Ioi, hgt⟩)).congr_deriv ?_
      simp [gb', not_le.2 hgt]
  have hgb_c1 : ContDiff ℝ 1 gb := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (hgb_deriv r).differentiableAt, ?_⟩
    have heq : deriv gb = gb' := funext fun r ↦ (hgb_deriv r).deriv
    rw [heq]
    have hcont_dga : Continuous (deriv ga) := (contDiff_one_iff_deriv.1 hga_c1).2
    have hleft : ContinuousOn gb' (Iic a) :=
      hcont_dga.continuousOn.congr fun x (hx : x ≤ a) ↦ ite_eq_left hx
    have hright : ContinuousOn gb' (Ici a) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici a)).congr
        fun x (hx : a ≤ x) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp only [gb', le_rfl, ↓reduceIte]
            exact deriv_radialBallEigenfun_right m hm ha
          · simp [gb', not_le.2 hlt]
    have huniv : ContinuousOn gb' (Iic a ∪ Ici a) :=
      hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
    rw [Iic_union_Ici] at huniv
    exact continuousOn_univ.1 huniv
  have hgb0 : gb 0 = 0 := by simp [gb, ha.le, ga]
  have hray := radialBallEig_mul_le_rayleigh m hm hb hgb_c1.contDiffOn hgb0
  have hdw_eq : ∀ r ∈ Icc 0 b, derivWithin gb (Icc 0 b) r = gb' r := fun r hr ↦
    (hgb_deriv r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb r hr)
  have hcongr_rhs : (∫ r in (0 : ℝ)..b, (derivWithin gb (Icc 0 b) r ^ 2 +
        (m - 1 : ℝ) / r ^ 2 * gb r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      ∫ r in (0 : ℝ)..b, (gb' r ^ 2 + (m - 1 : ℝ) / r ^ 2 * gb r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hb.le] at hr
    rw [hdw_eq r hr]
  rw [hcongr_rhs] at hray
  have hi_num := intervalIntegrable_weightedRadialRayleigh m 1 hb
    (contDiffOn_gaussianWeight b) hgb_c1.contDiffOn (fun _ ↦ hgb0)
  have hi_num' : IntervalIntegrable (fun r ↦
      (gb' r ^ 2 + (m - 1 : ℝ) / r ^ 2 * gb r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 b := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1 hi_num).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioc)
    have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) = (m - 1 : ℝ) := by
      push_cast
      ring
    dsimp only
    rw [hdw_eq r (Ioc_subset_Icc_self hr), gaussianWeight_apply, hcoeff]
  have hi_den : IntervalIntegrable
      (fun r ↦ gb r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 b :=
    (((hgb_c1.continuous.pow 2).mul (continuous_pow (m - 1))).mul
      (Real.continuous_exp.comp (by fun_prop : Continuous fun r : ℝ ↦ -r ^ 2 / 2))
      ).intervalIntegrable 0 b
  have hsub_0a : [[(0 : ℝ), a]] ⊆ [[(0 : ℝ), b]] := by
    rw [uIcc_of_le ha.le, uIcc_of_le hb.le]
    exact Icc_subset_Icc_right hab.le
  have hsub_ab : [[a, b]] ⊆ [[(0 : ℝ), b]] := by
    rw [uIcc_of_le hab.le, uIcc_of_le hb.le]
    exact Icc_subset_Icc_left ha.le
  have hsplit_num : (∫ r in (0 : ℝ)..b, (gb' r ^ 2 + (m - 1 : ℝ) / r ^ 2 * gb r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      (∫ r in (0 : ℝ)..a, (deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) +
      ∫ r in a..b, (m - 1 : ℝ) / r ^ 2 * ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.mono_set hi_num' hsub_0a)
      (IntervalIntegrable.mono_set hi_num' hsub_ab)]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le ha.le] at hr
      simp [gb, gb', hr.2]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le hab.le] at hr
      simp [gb, gb', not_le.2 hr.1]
  have hsplit_den : (∫ r in (0 : ℝ)..b, gb r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) =
      (∫ r in (0 : ℝ)..a, ga r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) +
      ∫ r in a..b, ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.mono_set hi_den hsub_0a)
      (IntervalIntegrable.mono_set hi_den hsub_ab)]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le ha.le] at hr
      simp [gb, hr.2]
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le hab.le] at hr
      simp [gb, not_le.2 hr.1]
  rw [hsplit_num, hsplit_den] at hray
  set Ia := ∫ r in (0 : ℝ)..a, ga r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  set E_num := ∫ r in a..b, (m - 1 : ℝ) / r ^ 2 * ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  set E_den := ∫ r in a..b, ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  have hIa_pos : 0 < Ia := integral_radialBallEigenfun_sq_pos m hm ha
  have hE_den_pos : 0 < E_den := by
    have hcont : ContinuousOn (fun r ↦ ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2))
        (Icc a b) :=
      (continuousOn_const.mul (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).continuousOn
    have hnn : ∀ r ∈ Icc a b, 0 ≤ ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) :=
      fun r hr ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (ha.le.trans hr.1) _))
        (Real.exp_pos _).le
    have hpos_a : 0 < ga a ^ 2 * a ^ (m - 1) * Real.exp (-a ^ 2 / 2) :=
      mul_pos (mul_pos (sq_pos_of_pos (radialBallEigenfun_pos m hm ha a ⟨ha, le_rfl⟩))
        (pow_pos ha _)) (Real.exp_pos _)
    exact integral_pos_of_nonneg_continuousOn hab hcont hnn a ⟨le_rfl, hab.le⟩ hpos_a
  have hE_strict : E_num < μa * E_den := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hE0 : E_num = 0 := by simp [E_num]
      rw [hE0]
      exact mul_pos ((zero_lt_one).trans (one_lt_radialBallEig 1 le_rfl ha)) hE_den_pos
    · have hpot_bound : (m - 1 : ℝ) / a ^ 2 ≤ μa := by
        have hen_a := integral_radialBallEigenfun_energy_eq m hm ha
        have hle_a : ∫ r in (0 : ℝ)..a, (m - 1 : ℝ) / a ^ 2 * ga r ^ 2 *
              r ^ (m - 1) * Real.exp (-r ^ 2 / 2) ≤
            ∫ r in (0 : ℝ)..a, (deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2) *
              r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
          have hi1 : IntervalIntegrable (fun r ↦ (m - 1 : ℝ) / a ^ 2 * ga r ^ 2 *
              r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 a :=
            (((continuousOn_const.mul (hga_c1.continuous.continuousOn.pow 2)).mul
              (continuous_pow (m - 1)).continuousOn).mul
              (Real.continuous_exp.comp
                ((continuous_pow 2).neg.div_const 2)).continuousOn).intervalIntegrable_of_Icc ha.le
          have hi2 : IntervalIntegrable (fun r ↦
              (deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2) *
                r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) volume 0 a := by
            have h := intervalIntegrable_weightedRadialRayleigh m 1 ha
              (contDiffOn_gaussianWeight a) hga_c1.contDiffOn
              (fun _ ↦ radialBallEigenfun_zero m hm ha)
            refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
              (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 h).congr_fun
                (fun r hr ↦ ?_) measurableSet_Ioc)
            have hdw : derivWithin ga (Icc 0 a) r = deriv ga r :=
              (hga_c1.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt.derivWithin
                (uniqueDiffOn_Icc ha r (Ioc_subset_Icc_self hr))
            have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (m : ℝ) - 2) = (m - 1 : ℝ) := by
              push_cast
              ring
            dsimp only [ga]
            rw [hdw, gaussianWeight_apply, hcoeff]
          refine intervalIntegral.integral_mono_on ha.le hi1 hi2 fun r hr ↦ ?_
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · simp [ga]
          · have hm_nn : (0 : ℝ) ≤ m - 1 := by
              have : (1 : ℝ) ≤ m := by exact_mod_cast hm
              linarith
            have hdiv : (m - 1 : ℝ) / a ^ 2 ≤ (m - 1 : ℝ) / r ^ 2 :=
              div_le_div_of_nonneg_left hm_nn (sq_pos_of_pos hr0)
                (sq_le_sq' (by linarith [hr.1, hr.2]) hr.2)
            have hwt : 0 ≤ r ^ (m - 1) * Real.exp (-r ^ 2 / 2) :=
              mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le
            have hmul : (m - 1 : ℝ) / a ^ 2 * ga r ^ 2 ≤
                deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2 := by
              nlinarith [sq_nonneg (deriv ga r), sq_nonneg (ga r)]
            calc
              (m - 1 : ℝ) / a ^ 2 * ga r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
                = ((m - 1 : ℝ) / a ^ 2 * ga r ^ 2) * (r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) := by
                    ring
              _ ≤ (deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2) *
                    (r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_right hmul hwt
              _ = _ := by ring
        have hconst : (∫ r in (0 : ℝ)..a, (m - 1 : ℝ) / a ^ 2 * ga r ^ 2 *
              r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) = (m - 1 : ℝ) / a ^ 2 * Ia := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r _ ↦ by ring
        rw [hconst, hen_a] at hle_a
        exact le_of_mul_le_mul_right hle_a hIa_pos
      have hE_lt_a : E_num < (m - 1 : ℝ) / a ^ 2 * E_den := by
        have hdiff_pos : 0 < ((m - 1 : ℝ) / a ^ 2 * E_den - E_num) := by
          have hi1 : IntervalIntegrable (fun r ↦
              (m - 1 : ℝ) / a ^ 2 * (ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)))
              volume a b :=
            (continuousOn_const.mul ((continuousOn_const.mul
              (continuous_pow (m - 1)).continuousOn).mul
              (Real.continuous_exp.comp
                ((continuous_pow 2).neg.div_const 2)).continuousOn)).intervalIntegrable_of_Icc
                hab.le
          have hi2 : IntervalIntegrable (fun r ↦
              (m - 1 : ℝ) / r ^ 2 * ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2))
              volume a b :=
            ((((continuousOn_const.div (continuous_pow 2).continuousOn
              fun r (hr : r ∈ Icc a b) ↦ pow_ne_zero 2 (ha.trans_le hr.1).ne').mul
              continuousOn_const).mul
              (continuous_pow (m - 1)).continuousOn).mul
              (Real.continuous_exp.comp
                ((continuous_pow 2).neg.div_const 2)).continuousOn).intervalIntegrable_of_Icc hab.le
          have hsub_eq : (m - 1 : ℝ) / a ^ 2 * E_den - E_num =
              ∫ r in a..b, ((m - 1 : ℝ) / a ^ 2 - (m - 1 : ℝ) / r ^ 2) *
                ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
            dsimp only [E_den, E_num]
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
            refine intervalIntegral.integral_congr fun r _ ↦ by ring
          rw [hsub_eq]
          have hcont : ContinuousOn (fun r ↦ ((m - 1 : ℝ) / a ^ 2 - (m - 1 : ℝ) / r ^ 2) *
              ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) (Icc a b) :=
            ((((continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
              fun r (hr : r ∈ Icc a b) ↦ pow_ne_zero 2 (ha.trans_le hr.1).ne')).mul
              continuousOn_const).mul
              (continuous_pow (m - 1)).continuousOn).mul
              (Real.continuous_exp.comp
                ((continuous_pow 2).neg.div_const 2)).continuousOn)
          have hm1_pos : (0 : ℝ) < m - 1 := by
            have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            linarith
          have hnn : ∀ r ∈ Icc a b, 0 ≤ ((m - 1 : ℝ) / a ^ 2 - (m - 1 : ℝ) / r ^ 2) *
              ga a ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := fun r hr ↦ by
            have hdiv : (m - 1 : ℝ) / r ^ 2 ≤ (m - 1 : ℝ) / a ^ 2 :=
              div_le_div_of_nonneg_left hm1_pos.le (sq_pos_of_pos ha)
                (sq_le_sq' (by linarith [ha, hr.1]) hr.1)
            exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hdiv) (sq_nonneg _))
              (pow_nonneg (ha.le.trans hr.1) _)) (Real.exp_pos _).le
          have hpos_b : 0 < ((m - 1 : ℝ) / a ^ 2 - (m - 1 : ℝ) / b ^ 2) *
              ga a ^ 2 * b ^ (m - 1) * Real.exp (-b ^ 2 / 2) := by
            have hdiv : (m - 1 : ℝ) / b ^ 2 < (m - 1 : ℝ) / a ^ 2 :=
              div_lt_div_of_pos_left hm1_pos (sq_pos_of_pos ha)
                (sq_lt_sq' (by linarith [ha, hab]) hab)
            exact mul_pos (mul_pos (mul_pos (sub_pos.2 hdiv)
              (sq_pos_of_pos (radialBallEigenfun_pos m hm ha a ⟨ha, le_rfl⟩)))
              (pow_pos (ha.trans hab) _)) (Real.exp_pos _)
          exact integral_pos_of_nonneg_continuousOn hab hcont hnn b ⟨hab.le, le_rfl⟩ hpos_b
        linarith
      exact hE_lt_a.trans_le (mul_le_mul_of_nonneg_right hpot_bound hE_den_pos.le)
  have hen_a := integral_radialBallEigenfun_energy_eq m hm ha
  have htotal : μb * (Ia + E_den) < μa * (Ia + E_den) := by
    have h1 : (∫ r in (0 : ℝ)..a, (deriv ga r ^ 2 + (m - 1 : ℝ) / r ^ 2 * ga r ^ 2) *
        r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) = μa * Ia := hen_a
    linarith
  exact lt_of_mul_lt_mul_right htotal (by linarith)

end StrictAntiRadius

/-! ### 4. Monotonicity of $g(r)$ and $g(r)/r$ (Lemma 2.3) and Global Extensions -/

section MonotonicityAndExtensions

/-- Strict positivity $g'(r) > 0$ on $[0, R)$ for the positive radial eigenfunction $g$ of
`radialBallEig m hm hR`. -/
theorem deriv_radialBallEigenfun_pos (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : r ∈ Ico 0 R) :
    0 < deriv (radialBallEigenfun m hm hR) r := by
  by_contra! hle
  have hcont : ContinuousOn (deriv (radialBallEigenfun m hm hR)) (Icc 0 r) :=
    (contDiff_one_iff_deriv.1 (contDiff_one_radialBallEigenfun m hm hR)).2.continuousOn
  have hd0 : deriv (radialBallEigenfun m hm hR) 0 = 1 :=
    deriv_radialBallEigenfun_zero m hm hR
  obtain ⟨r₀, hr₀, hdr₀⟩ := intermediate_value_Icc' hr.1 hcont ⟨hle, by linarith⟩
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀.1 with rfl | h0
    · linarith
    · exact h0
  have hr₀_lt : r₀ < R := hr₀.2.trans_lt hr.2
  have hsol_r₀ : IsWeightedRadialSol m 1 gaussianWeight (radialBallEig m hm hR) r₀
      (radialBallEigenfun m hm hR) := by
    have hsol := isWeightedRadialSol_radialBallEigenfun m hm hR
    refine ⟨hsol.contDiffOn_two.mono (Ioc_subset_Ioc_right hr₀_lt.le),
      hsol.continuousOn.mono (Icc_subset_Icc_right hr₀_lt.le),
      hsol.continuousOn_deriv.mono (Icc_subset_Icc_right hr₀_lt.le),
      fun s hs ↦ hsol.ode_eq ⟨hs.1, hs.2.trans hr₀_lt⟩⟩
  have heq : radialBallEig m hm hR = radialBallEig m hm hr₀_pos :=
    radialBallEig_unique m hm hr₀_pos hsol_r₀
      (fun s hs ↦ radialBallEigenfun_pos m hm hR s ⟨hs.1, hs.2.trans hr₀_lt.le⟩)
      (radialBallEigenfun_zero m hm hR) hdr₀
  have hlt := radialBallEig_strictAntiOn m hm (a := ⟨r₀, hr₀_pos⟩) (b := ⟨R, hR⟩)
    trivial trivial hr₀_lt
  change radialBallEig m hm hR < radialBallEig m hm hr₀_pos at hlt
  linarith

/-- Strict monotonicity of $g(r)$ on $[0, R]$. -/
theorem strictMonoOn_radialBallEigenfun (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (radialBallEigenfun m hm hR) (Icc 0 R) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R)
    (contDiff_one_radialBallEigenfun m hm hR).continuous.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  exact deriv_radialBallEigenfun_pos m hm hR ⟨hr.1.le, hr.2⟩

/-- Strict negativity $y'(r) < 0$ on $(0, R]$ for the regular Frobenius factor $y(r) = g(r)/r$,
so $r \mapsto g(r)/r$ is strictly decreasing on $[0, R]$. -/
theorem deriv_radialBallEigenfunFactor_neg (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    deriv (radialBallEigenfunFactor m hm hR) r < 0 := by
  set y := radialBallEigenfunFactor m hm hR
  set μ := radialBallEig m hm hR
  have hy_c1 := contDiff_one_radialBallEigenfunFactor m hm hR
  let Φ : ℝ → ℝ := fun s ↦ s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * deriv y s
  have hΦ_deriv : ∀ s ∈ Ioo 0 R,
      HasDerivAt Φ ((1 - μ) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s) s := by
    intro s hs
    have hd2 := hasDerivAt_deriv_weightedRadialShootFactor m 1 hm hR
      (contDiffOn_gaussianWeight R) μ hs
    rw [deriv_gaussianWeight] at hd2
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
      simpa using hasDerivAt_pow (m + 1) s
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
        ((-s) * Real.exp (-s ^ 2 / 2)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-s) s := by
        simpa using (hasDerivAt_pow 2 s).neg.div_const 2 |>.congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hd := (hpow.mul hexp).mul hd2
    have hdy_eq : deriv (weightedRadialShootFactor m 1 hm hR (contDiffOn_gaussianWeight R) μ) =
        deriv y := rfl
    have hy_eq : weightedRadialShootFactor m 1 hm hR (contDiffOn_gaussianWeight R) μ s = y s :=
      rfl
    rw [hdy_eq, hy_eq] at hd
    refine hd.congr_deriv ?_
    have hs0 : s ≠ 0 := hs.1.ne'
    have hm1 : s ^ (m + 1) = s * s ^ m := by rw [pow_succ']
    dsimp only [Pi.mul_apply]
    field_simp [hs0]
    push_cast
    rw [hm1]
    ring
  have hΦ_cont : ContinuousOn Φ (Icc 0 r) := by
    have hdy : Continuous (deriv y) := (contDiff_one_iff_deriv.1 hy_c1).2
    exact (((continuous_pow (m + 1)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).mul hdy).continuousOn
  have hint_cont : ContinuousOn
      (fun s ↦ (1 - μ) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s) (Icc 0 r) :=
    (((continuousOn_const.mul (continuous_pow (m + 1)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn
        ((contDiffOn_gaussianWeight r).continuousOn))).mul
      (hy_c1.continuous.continuousOn))
  have hftc : Φ r - Φ 0 = ∫ s in (0 : ℝ)..r,
      (1 - μ) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hΦ_cont
      (fun s hs ↦ hΦ_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩)
      (hint_cont.intervalIntegrable_of_Icc hr.1.le)).symm
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [zero_pow (by omega), zero_mul, zero_mul]
  have hμ_gt : 1 < μ := one_lt_radialBallEig m hm hR
  have hint_neg : ∫ s in (0 : ℝ)..r, (1 - μ) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s < 0 := by
    have hpos : 0 < ∫ s in (0 : ℝ)..r,
        (μ - 1) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s := by
      have hcont : ContinuousOn
          (fun s ↦ (μ - 1) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s) (Icc 0 r) :=
        (((continuousOn_const.mul (continuous_pow (m + 1)).continuousOn).mul
          (Real.continuous_exp.comp_continuousOn
            ((contDiffOn_gaussianWeight r).continuousOn))).mul
          (hy_c1.continuous.continuousOn))
      have hnn : ∀ s ∈ Icc 0 r,
          0 ≤ (μ - 1) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s := fun s hs ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hs.1 _))
          (Real.exp_pos _).le)
          (radialBallEigenfunFactor_pos m hm hR s ⟨hs.1, hs.2.trans hr.2⟩).le
      have hpos_r : 0 < (μ - 1) * r ^ (m + 1) * Real.exp (-r ^ 2 / 2) * y r :=
        mul_pos (mul_pos (mul_pos (by linarith) (pow_pos hr.1 _)) (Real.exp_pos _))
          (radialBallEigenfunFactor_pos m hm hR r ⟨hr.1.le, hr.2⟩)
      exact integral_pos_of_nonneg_continuousOn hr.1 hcont hnn r ⟨hr.1.le, le_rfl⟩ hpos_r
    have heq : (∫ s in (0 : ℝ)..r, (1 - μ) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s) =
        -(∫ s in (0 : ℝ)..r, (μ - 1) * s ^ (m + 1) * Real.exp (-s ^ 2 / 2) * y s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    linarith
  have hΦr_neg : Φ r < 0 := by linarith
  have hwt_pos : 0 < r ^ (m + 1) * Real.exp (-r ^ 2 / 2) :=
    mul_pos (pow_pos hr.1 _) (Real.exp_pos _)
  by_contra! hnn
  have : 0 ≤ Φ r := mul_nonneg hwt_pos.le hnn
  linarith

/-- Strict secant-slope bound $g'(r) - g(r)/r < 0$ for all $r \in (0, R]$. -/
theorem deriv_radialBallEigenfun_sub_div_neg (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    deriv (radialBallEigenfun m hm hR) r - radialBallEigenfun m hm hR r / r < 0 := by
  have hy_c1 := contDiff_one_radialBallEigenfunFactor m hm hR
  have hg_eq : radialBallEigenfun m hm hR =
      fun s ↦ s * radialBallEigenfunFactor m hm hR s :=
    funext (radialBallEigenfun_eq_mul_factor m hm hR)
  have hdg : deriv (radialBallEigenfun m hm hR) r =
      radialBallEigenfunFactor m hm hR r +
        r * deriv (radialBallEigenfunFactor m hm hR) r := by
    have hd : HasDerivAt (fun s ↦ s * radialBallEigenfunFactor m hm hR s)
        (1 * radialBallEigenfunFactor m hm hR r +
          r * deriv (radialBallEigenfunFactor m hm hR) r) r :=
      (hasDerivAt_id' r).mul (hy_c1.differentiable (by norm_num) r).hasDerivAt
    rw [hg_eq, hd.deriv, one_mul]
  rw [hdg, radialBallEigenfun_eq_mul_factor, mul_div_cancel_left₀ _ hr.1.ne',
    add_sub_cancel_left]
  exact mul_neg_of_pos_of_neg hr.1 (deriv_radialBallEigenfunFactor_neg m hm hR hr)

/-- Strict anti-monotonicity of the regular quotient $y(r) = g(r)/r$ on $[0, R]$. -/
theorem strictAntiOn_radialBallEigenfunFactor (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (radialBallEigenfunFactor m hm hR) (Icc 0 R) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 R)
    (contDiff_one_radialBallEigenfunFactor m hm hR).continuous.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  exact deriv_radialBallEigenfunFactor_neg m hm hR (Ioo_subset_Ioc_self hr)

/-- Global radial extension $G(r)$ equal to $g(r)$ for $r \le R$ and constant $g(R)$ for $r \ge R$.
-/
@[expose] def radialExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) : ℝ :=
  if r ≤ R then radialBallEigenfun m hm hR r else radialBallEigenfun m hm hR R

theorem radialExtension_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialExtension m hm hR r =
      if r ≤ R then radialBallEigenfun m hm hR r else radialBallEigenfun m hm hR R := rfl

@[simp]
theorem radialExtension_of_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : r ≤ R) :
    radialExtension m hm hR r = radialBallEigenfun m hm hR r :=
  ite_eq_left hr

@[simp]
theorem radialExtension_of_gt (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : R < r) :
    radialExtension m hm hR r = radialBallEigenfun m hm hR R :=
  ite_eq_right (not_le.2 hr)

theorem radialExtension_nonneg (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialExtension m hm hR r := by
  rcases le_or_gt r R with hrR | hrR
  · rw [radialExtension_of_le m hm hR hrR]
    rcases eq_or_lt_of_le hr with rfl | hr0
    · simp
    · exact (radialBallEigenfun_pos m hm hR r ⟨hr0, hrR⟩).le
  · rw [radialExtension_of_gt m hm hR hrR]
    exact (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le

theorem monotoneOn_radialExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    MonotoneOn (radialExtension m hm hR) (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x R with hxR | hxR <;> rcases le_or_gt y R with hyR | hyR
  · rw [radialExtension_of_le m hm hR hxR, radialExtension_of_le m hm hR hyR]
    exact (strictMonoOn_radialBallEigenfun m hm hR).monotoneOn ⟨hx, hxR⟩ ⟨hy, hyR⟩ hxy
  · rw [radialExtension_of_le m hm hR hxR, radialExtension_of_gt m hm hR hyR]
    exact (strictMonoOn_radialBallEigenfun m hm hR).monotoneOn ⟨hx, hxR⟩ ⟨hR.le, le_rfl⟩ hxR
  · linarith
  · rw [radialExtension_of_gt m hm hR hxR, radialExtension_of_gt m hm hR hyR]

/-- Global $C^1$ radial derivative $G'(r)$ equal to $g'(r)$ for $r \le R$ and $0$ for $r \ge R$. -/
@[expose] def radialExtensionDeriv (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) : ℝ :=
  if r ≤ R then deriv (radialBallEigenfun m hm hR) r else 0

theorem radialExtensionDeriv_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialExtensionDeriv m hm hR r =
      if r ≤ R then deriv (radialBallEigenfun m hm hR) r else 0 := rfl

@[simp]
theorem radialExtensionDeriv_of_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : r ≤ R) :
    radialExtensionDeriv m hm hR r = deriv (radialBallEigenfun m hm hR) r :=
  ite_eq_left hr

@[simp]
theorem radialExtensionDeriv_of_gt (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : R < r) :
    radialExtensionDeriv m hm hR r = 0 :=
  ite_eq_right (not_le.2 hr)

theorem hasDerivAt_radialExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    HasDerivAt (radialExtension m hm hR) (radialExtensionDeriv m hm hR r) r := by
  have hg_c1 := contDiff_one_radialBallEigenfun m hm hR
  rcases lt_trichotomy r R with hlt | rfl | hgt
  · have h1 := (hg_c1.differentiable (by norm_num) r).hasDerivAt
    refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
      ⟨Iio R, fun s (hs : s < R) ↦ ite_eq_left hs.le, isOpen_Iio, hlt⟩)).congr_deriv ?_
    simp [radialExtensionDeriv, hlt.le]
  · have hdR : HasDerivAt (radialBallEigenfun m hm hR) 0 r := by
      simpa using (hg_c1.differentiable (by norm_num) r).hasDerivAt
    have hleft : HasDerivWithinAt (radialExtension m hm hR) 0 (Iic r) r :=
      hdR.hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hright : HasDerivWithinAt (radialExtension m hm hR) 0 (Ici r) r :=
      (hasDerivWithinAt_const r (Ici r) (radialBallEigenfun m hm hR r)).congr
        (fun s (hs : r ≤ s) ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [radialExtension]
          · simp [radialExtension, not_le.2 hlt])
        (ite_eq_left le_rfl)
    have huniv := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at huniv
    have hdRr : radialExtensionDeriv m hm hR r = 0 := by
      rw [radialExtensionDeriv_of_le m hm hR le_rfl, deriv_radialBallEigenfun_right]
    rw [hdRr]
    exact huniv
  · have h1 := hasDerivAt_const r (radialBallEigenfun m hm hR R)
    refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
      ⟨Ioi R, fun s (hs : R < s) ↦ ite_eq_right (not_le.2 hs), isOpen_Ioi, hgt⟩)).congr_deriv ?_
    simp [radialExtensionDeriv, not_le.2 hgt]

theorem contDiff_one_radialExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (radialExtension m hm hR) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_radialExtension m hm hR r).differentiableAt, ?_⟩
  have heq : deriv (radialExtension m hm hR) = radialExtensionDeriv m hm hR :=
    funext fun r ↦ (hasDerivAt_radialExtension m hm hR r).deriv
  rw [heq]
  have hcont : Continuous (deriv (radialBallEigenfun m hm hR)) :=
    (contDiff_one_iff_deriv.1 (contDiff_one_radialBallEigenfun m hm hR)).2
  have hleft : ContinuousOn (radialExtensionDeriv m hm hR) (Iic R) :=
    hcont.continuousOn.congr fun x (hx : x ≤ R) ↦ radialExtensionDeriv_of_le m hm hR hx
  have hright : ContinuousOn (radialExtensionDeriv m hm hR) (Ici R) :=
    continuousOn_const.congr fun x (hx : R ≤ x) ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · rw [radialExtensionDeriv_of_le m hm hR le_rfl, deriv_radialBallEigenfun_right]
      · exact radialExtensionDeriv_of_gt m hm hR hlt
  have huniv : ContinuousOn (radialExtensionDeriv m hm hR) (Iic R ∪ Ici R) :=
    hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at huniv
  exact continuousOn_univ.1 huniv

/-- Global $C^1$ quotient extension $Y_{\mathrm{ext}}(r)$ equal to $y(r) = g(r)/r$ for $r \le R$
and $g(R)/r$ for $r > R$ (matching $G(r)/r$ for all $r > 0$ while remaining regular at $r = 0$). -/
@[expose] def radialDivExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) : ℝ :=
  if r ≤ R then radialBallEigenfunFactor m hm hR r else radialBallEigenfun m hm hR R / r

theorem radialDivExtension_def (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    radialDivExtension m hm hR r =
      if r ≤ R then radialBallEigenfunFactor m hm hR r
      else radialBallEigenfun m hm hR R / r := rfl

@[simp]
theorem radialDivExtension_of_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : r ≤ R) :
    radialDivExtension m hm hR r = radialBallEigenfunFactor m hm hR r :=
  ite_eq_left hr

@[simp]
theorem radialDivExtension_of_gt (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : R < r) :
    radialDivExtension m hm hR r = radialBallEigenfun m hm hR R / r :=
  ite_eq_right (not_le.2 hr)

theorem mul_radialDivExtension_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : 0 < r) :
    r * radialDivExtension m hm hR r = radialExtension m hm hR r := by
  rcases le_or_gt r R with hrR | hrR
  · rw [radialDivExtension_of_le m hm hR hrR, radialExtension_of_le m hm hR hrR,
      ← radialBallEigenfun_eq_mul_factor]
  · rw [radialDivExtension_of_gt m hm hR hrR, radialExtension_of_gt m hm hR hrR,
      mul_div_cancel₀ _ hr.ne']

theorem radialDivExtension_eq_div (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : 0 < r) :
    radialDivExtension m hm hR r = radialExtension m hm hR r / r := by
  rw [← mul_radialDivExtension_eq m hm hR hr, mul_div_cancel_left₀ _ hr.ne']

theorem radialDivExtension_pos (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : 0 ≤ r) :
    0 < radialDivExtension m hm hR r := by
  rcases le_or_gt r R with hrR | hrR
  · rw [radialDivExtension_of_le m hm hR hrR]
    exact radialBallEigenfunFactor_pos m hm hR r ⟨hr, hrR⟩
  · rw [radialDivExtension_of_gt m hm hR hrR]
    exact div_pos (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩) (hR.trans hrR)

theorem antitoneOn_radialDivExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    AntitoneOn (radialDivExtension m hm hR) (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x R with hxR | hxR <;> rcases le_or_gt y R with hyR | hyR
  · rw [radialDivExtension_of_le m hm hR hxR, radialDivExtension_of_le m hm hR hyR]
    exact (strictAntiOn_radialBallEigenfunFactor m hm hR).antitoneOn ⟨hx, hxR⟩ ⟨hy, hyR⟩ hxy
  · rw [radialDivExtension_of_le m hm hR hxR, radialDivExtension_of_gt m hm hR hyR]
    have h1 : radialBallEigenfunFactor m hm hR R ≤ radialBallEigenfunFactor m hm hR x :=
      (strictAntiOn_radialBallEigenfunFactor m hm hR).antitoneOn ⟨hx, hxR⟩
        ⟨hR.le, le_rfl⟩ hxR
    have h2 : radialBallEigenfun m hm hR R / y ≤ radialBallEigenfunFactor m hm hR R := by
      rw [radialBallEigenfun_eq_mul_factor]
      have hpos_y : radialBallEigenfunFactor m hm hR R > 0 :=
        radialBallEigenfunFactor_pos m hm hR R ⟨hR.le, le_rfl⟩
      calc
        R * radialBallEigenfunFactor m hm hR R / y
          ≤ y * radialBallEigenfunFactor m hm hR R / y := by gcongr
        _ = radialBallEigenfunFactor m hm hR R := mul_div_cancel_left₀ _ (hR.trans hyR).ne'
    exact h2.trans h1
  · linarith
  · rw [radialDivExtension_of_gt m hm hR hxR, radialDivExtension_of_gt m hm hR hyR]
    exact div_le_div_of_nonneg_left (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le
      (hR.trans hxR) hxy

theorem radialDivExtension_le_one (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : 0 ≤ r) :
    radialDivExtension m hm hR r ≤ 1 := by
  have h0 := antitoneOn_radialDivExtension m hm hR (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  rwa [radialDivExtension_of_le m hm hR hR.le, radialBallEigenfunFactor_zero] at h0

theorem strictAntiOn_radialDivExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (radialDivExtension m hm hR) (Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x R with hxR | hxR <;> rcases le_or_gt y R with hyR | hyR
  · rw [radialDivExtension_of_le m hm hR hxR, radialDivExtension_of_le m hm hR hyR]
    exact strictAntiOn_radialBallEigenfunFactor m hm hR ⟨hx, hxR⟩ ⟨hy, hyR⟩ hxy
  · rw [radialDivExtension_of_le m hm hR hxR, radialDivExtension_of_gt m hm hR hyR]
    have h1 : radialBallEigenfunFactor m hm hR R ≤ radialBallEigenfunFactor m hm hR x :=
      (strictAntiOn_radialBallEigenfunFactor m hm hR).antitoneOn ⟨hx, hxR⟩ ⟨hR.le, le_rfl⟩ hxR
    have h2 : radialBallEigenfun m hm hR R / y < radialBallEigenfunFactor m hm hR R := by
      rw [radialBallEigenfun_eq_mul_factor]
      have hpos_y := radialBallEigenfunFactor_pos m hm hR R ⟨hR.le, le_rfl⟩
      have hy_pos : 0 < y := hR.trans hyR
      calc
        R * radialBallEigenfunFactor m hm hR R / y
          < y * radialBallEigenfunFactor m hm hR R / y := by gcongr
        _ = radialBallEigenfunFactor m hm hR R := mul_div_cancel_left₀ _ hy_pos.ne'
    exact h2.trans_le h1
  · linarith
  · rw [radialDivExtension_of_gt m hm hR hxR, radialDivExtension_of_gt m hm hR hyR]
    exact div_lt_div_of_pos_left (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩)
      (hR.trans hxR) hxy

/-- Global $C^1(\mathbb{R})$ regularity of `radialDivExtension m hm hR`. -/
theorem contDiff_one_radialDivExtension (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (radialDivExtension m hm hR) := by
  have hy_c1 := contDiff_one_radialBallEigenfunFactor m hm hR
  have hyR : radialBallEigenfunFactor m hm hR R = radialBallEigenfun m hm hR R / R := by
    rw [radialBallEigenfun_eq_mul_factor m hm hR R, mul_div_cancel_left₀ _ hR.ne']
  have hdyR : deriv (radialBallEigenfunFactor m hm hR) R =
      -(radialBallEigenfun m hm hR R / R ^ 2) := by
    have hd : HasDerivAt (fun s ↦ s * radialBallEigenfunFactor m hm hR s)
        (1 * radialBallEigenfunFactor m hm hR R +
          R * deriv (radialBallEigenfunFactor m hm hR) R) R :=
      (hasDerivAt_id' R).mul (hy_c1.differentiable (by norm_num) R).hasDerivAt
    have heq : radialBallEigenfun m hm hR =
        fun s ↦ s * radialBallEigenfunFactor m hm hR s :=
      funext (radialBallEigenfun_eq_mul_factor m hm hR)
    have hdg0 : deriv (radialBallEigenfun m hm hR) R = 0 := deriv_radialBallEigenfun_right m hm hR
    rw [heq, hd.deriv, one_mul] at hdg0
    have h1 : deriv (radialBallEigenfunFactor m hm hR) R =
        -radialBallEigenfunFactor m hm hR R / R := by
      rw [eq_div_iff hR.ne']
      linarith
    rw [h1, hyR]
    ring
  let dY : ℝ → ℝ := fun r ↦
    if r ≤ R then deriv (radialBallEigenfunFactor m hm hR) r
    else -(radialBallEigenfun m hm hR R / r ^ 2)
  have hdY : ∀ r : ℝ, HasDerivAt (radialDivExtension m hm hR) (dY r) r := by
    intro r
    rcases lt_trichotomy r R with hlt | rfl | hgt
    · have h1 := (hy_c1.differentiable (by norm_num) r).hasDerivAt
      refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨Iio R, fun s (hs : s < R) ↦ ite_eq_left hs.le, isOpen_Iio, hlt⟩)).congr_deriv ?_
      simp [dY, hlt.le]
    · have hleft : HasDerivWithinAt (radialDivExtension m hm hR)
          (-(radialBallEigenfun m hm hR r / r ^ 2)) (Iic r) r := by
        have h1 := (hy_c1.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt (s := Iic r)
        rw [hdyR] at h1
        exact h1.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
      have hright : HasDerivWithinAt (radialDivExtension m hm hR)
          (-(radialBallEigenfun m hm hR r / r ^ 2)) (Ici r) r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ radialBallEigenfun m hm hR r / s)
            (-(radialBallEigenfun m hm hR r / r ^ 2)) r := by
          have h0 := (hasDerivAt_const r (radialBallEigenfun m hm hR r)).div
            (hasDerivAt_id' r) hR.ne'
          refine h0.congr_deriv ?_
          ring
        refine h1.hasDerivWithinAt.congr (fun s (hs : r ≤ s) ↦ ?_)
          (by rw [radialDivExtension_of_le m hm hR le_rfl, hyR])
        rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [radialDivExtension_of_le m hm hR le_rfl, hyR]
        · exact ite_eq_right (not_le.2 hlt)
      have huniv := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at huniv
      have hdYr : dY r = -(radialBallEigenfun m hm hR r / r ^ 2) := by
        simp [dY, hdyR]
      rw [hdYr]
      exact huniv
    · have hr_pos : 0 < r := hR.trans hgt
      have h1 : HasDerivAt (fun s : ℝ ↦ radialBallEigenfun m hm hR R / s)
          (-(radialBallEigenfun m hm hR R / r ^ 2)) r := by
        have h0 := (hasDerivAt_const r (radialBallEigenfun m hm hR R)).div
          (hasDerivAt_id' r) hr_pos.ne'
        refine h0.congr_deriv ?_
        ring
      refine (h1.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨Ioi R, fun s (hs : R < s) ↦ ite_eq_right (not_le.2 hs), isOpen_Ioi, hgt⟩)).congr_deriv ?_
      simp [dY, not_le.2 hgt]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hdY r).differentiableAt, ?_⟩
  have heq : deriv (radialDivExtension m hm hR) = dY := funext fun r ↦ (hdY r).deriv
  rw [heq]
  have hcont_dy : Continuous (deriv (radialBallEigenfunFactor m hm hR)) :=
    (contDiff_one_iff_deriv.1 hy_c1).2
  have hleft : ContinuousOn dY (Iic R) :=
    hcont_dy.continuousOn.congr fun x (hx : x ≤ R) ↦ ite_eq_left hx
  have hright : ContinuousOn dY (Ici R) := by
    have hcr : ContinuousOn (fun r : ℝ ↦ -(radialBallEigenfun m hm hR R / r ^ 2)) (Ici R) :=
      (continuousOn_const.div (continuous_pow 2).continuousOn
        fun r (hr : R ≤ r) ↦ pow_ne_zero 2 (hR.trans_le hr).ne').neg
    refine hcr.congr fun x (hx : R ≤ x) ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [dY, hdyR]
    · simp [dY, not_le.2 hlt]
  have huniv : ContinuousOn dY (Iic R ∪ Ici R) :=
    hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at huniv
  exact continuousOn_univ.1 huniv

end MonotonicityAndExtensions

end Papers.arxiv_2503_15813

end
