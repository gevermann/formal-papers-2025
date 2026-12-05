module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Sam Power, Yongxin Chen, "A New
   Proof of Sub-Gaussian Norm Concentration Inequality", arXiv:2503.14347,
   https://arxiv.org/abs/2503.14347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14347.SphericalBessel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified Bessel Ratio Bound and Exponential Lower Bound for $\Phi_n(\lambda x)$

This module establishes the Turán inequality $I_{\nu+1}(z)^2 > I_\nu(z) I_{\nu+2}(z)$ and the
Amos-type modified Bessel ratio lower bound
$\frac{I_{\nu+1}(z)}{I_\nu(z)} \ge \sqrt{1 + \left(\frac{\nu+1}{z}\right)^2} - \frac{\nu+1}{z}$
for $\nu \ge 0$ and $z > 0$, integrates the logarithmic derivative
$\frac{d}{dz}\log\phi_n(z) = \frac{I_{n/2}(z)}{I_{n/2 - 1}(z)}$, and proves Lemma 2.1:
$\Phi_n(\lambda x) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon \|\lambda x\|)$ for all
$x \in \mathbb{R}^n$ ($n \ge 1$), $\lambda \in \mathbb{R}$, and $\varepsilon \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2503_14347.besselI_sq_sub_mul_pos`: strict Turán inequality
  $I_\nu(z) I_{\nu+2}(z) < I_{\nu+1}(z)^2$.
- `Papers.arxiv_2503_14347.besselI_ratio_ge`: Amos-type lower bound on
  $I_{\nu+1}(z) / I_\nu(z)$.
- `Papers.arxiv_2503_14347.hasDerivAt_log_sphericalEnergyRadial`: logarithmic derivative
  $\frac{d}{dz}\log\phi_n(z) = \frac{I_{n/2}(z)}{I_{n/2 - 1}(z)}$.
- `Papers.arxiv_2503_14347.sphericalEnergyRadial_ge`: radial exponential lower bound
  $\phi_n(z) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon z)$.
- `Papers.arxiv_2503_14347.sphericalEnergy_ge`: Lemma 2.1,
  $\Phi_n(\lambda x) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon \|\lambda x\|)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14347`, Section 2):
- `\label{eq: dlog_amgf}`: `hasDerivAt_log_sphericalEnergyRadial`.
- `\label{eq: bessel ratio lb}`: `besselI_ratio_ge`.
- `\label{lemma: AMGF_2}`: `sphericalEnergy_ge`.

## Formalization Notes

None.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2503_14347

public section

/-! ### 1. Turán and Amos Inequalities for Modified Bessel Functions -/

section BesselRatio

private lemma hasDerivAt_besselI_sub (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselI ν) (Real.besselI (ν - 1) x - ν / x * Real.besselI ν x) x := by
  have hd := Real.hasDerivAt_besselI ν hx
  have hrec := Real.besselI_sub_besselI ν hx
  have h2 : 2 * ν / x * Real.besselI ν x = 2 * (ν / x * Real.besselI ν x) := by ring
  convert hd using 1
  linarith

/-- Strict Turán inequality for modified Bessel functions:
$I_{\nu+1}(z)^2 > I_\nu(z) I_{\nu+2}(z)$ for all $\nu \ge 0$ and $z > 0$, proved via
$\frac{d}{dz}(I_{\nu+1}(z)^2 - I_\nu(z) I_{\nu+2}(z)) = \frac{2}{z} I_\nu(z) I_{\nu+2}(z) > 0$. -/
theorem besselI_sq_sub_mul_pos {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    Real.besselI ν z * Real.besselI (ν + 2) z < Real.besselI (ν + 1) z ^ 2 := by
  let H : ℝ → ℝ := fun x ↦ Real.besselI (ν + 1) x ^ 2 - Real.besselI ν x * Real.besselI (ν + 2) x
  have hH0 : H 0 = 0 := by
    simp [H, Real.besselI_zero, (show ν + 1 ≠ 0 by linarith), (show ν + 2 ≠ 0 by linarith)]
  have hcont : ContinuousOn H (Set.Ici 0) := by
    have h1 : ContinuousOn (Real.besselI (ν + 1)) (Set.Ici 0) := fun x _ ↦
      (Real.continuousAt_besselI (Or.inr (by linarith))).continuousWithinAt.comp
        (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ _ ↦ Set.mem_univ _)
    have h2 : ContinuousOn (Real.besselI (ν + 2)) (Set.Ici 0) := fun x _ ↦
      (Real.continuousAt_besselI (Or.inr (by linarith))).continuousWithinAt.comp
        (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ _ ↦ Set.mem_univ _)
    have h0 : ContinuousOn (Real.besselI ν) (Set.Ici 0) := by
      rcases eq_or_lt_of_le hν with rfl | hν_pos
      · simpa using (Real.continuous_besselI_natCast 0).continuousOn
      · exact fun x _ ↦
          (Real.continuousAt_besselI (Or.inr hν_pos)).continuousWithinAt.comp
            (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ _ ↦ Set.mem_univ _)
    exact (h1.pow 2).sub (h0.mul h2)
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt H (2 / x * Real.besselI ν x * Real.besselI (ν + 2) x) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := hx.ne'
    have hd1a := Real.hasDerivAt_besselI (ν + 1) hx0
    have hd1b := hasDerivAt_besselI_sub (ν + 1) hx0
    have hd1 : HasDerivAt (Real.besselI (ν + 1))
        ((Real.besselI ν x + Real.besselI (ν + 2) x) / 2) x := by
      have heq : Real.besselI (ν + 2) x + (ν + 1) / x * Real.besselI (ν + 1) x =
          (Real.besselI ν x + Real.besselI (ν + 2) x) / 2 := by
        have hd_eq := hd1a.unique hd1b
        have hsub1 : ν + 1 - 1 = ν := by ring
        have hadd1 : ν + 1 + 1 = ν + 2 := by ring
        rw [hsub1, hadd1] at hd_eq
        linarith
      have hadd1 : ν + 1 + 1 = ν + 2 := by ring
      rw [hadd1] at hd1a
      rwa [heq] at hd1a
    have hd0 := Real.hasDerivAt_besselI ν hx0
    have hd2 := hasDerivAt_besselI_sub (ν + 2) hx0
    have hsub2 : ν + 2 - 1 = ν + 1 := by ring
    rw [hsub2] at hd2
    have hsq := hd1.pow 2
    have hmul := hd0.mul hd2
    convert hsq.sub hmul using 1
    field_simp
    ring
  have hmono : StrictMonoOn H (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    have hpos_x : 0 < x := by simpa [interior_Ici] using hx
    have hb0 : 0 < Real.besselI ν x := Real.besselI_pos (by linarith) hpos_x
    have hb2 : 0 < Real.besselI (ν + 2) x := Real.besselI_pos (by linarith) hpos_x
    exact (hderiv x hx).deriv ▸ (by positivity)
  have hlt := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hz.le) hz
  rw [hH0] at hlt
  dsimp only [H] at hlt
  linarith

/-- Amos-type lower bound on the modified Bessel function ratio:
$\frac{I_{\nu+1}(z)}{I_\nu(z)} \ge \sqrt{1 + \left(\frac{\nu+1}{z}\right)^2} - \frac{\nu+1}{z}$
for all $\nu \ge 0$ and $z > 0$. -/
theorem besselI_ratio_ge {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    Real.sqrt (1 + ((ν + 1) / z) ^ 2) - (ν + 1) / z ≤
      Real.besselI (ν + 1) z / Real.besselI ν z := by
  have hb0 : 0 < Real.besselI ν z := Real.besselI_pos (by linarith) hz
  have hb1 : 0 < Real.besselI (ν + 1) z := Real.besselI_pos (by linarith) hz
  have hrec : Real.besselI ν z - Real.besselI (ν + 2) z =
      2 * (ν + 1) / z * Real.besselI (ν + 1) z := by
    have h := Real.besselI_sub_besselI (ν + 1) hz.ne'
    have hsub1 : ν + 1 - 1 = ν := by ring
    have hadd1 : ν + 1 + 1 = ν + 2 := by ring
    rwa [hsub1, hadd1] at h
  have hturan := besselI_sq_sub_mul_pos hν hz
  have hquad : Real.besselI ν z ^ 2 ≤
      Real.besselI (ν + 1) z ^ 2 +
        2 * (ν + 1) / z * Real.besselI ν z * Real.besselI (ν + 1) z := by
    have h2 : Real.besselI (ν + 2) z =
        Real.besselI ν z - 2 * (ν + 1) / z * Real.besselI (ν + 1) z := by linarith
    rw [h2] at hturan
    nlinarith
  let r : ℝ := Real.besselI (ν + 1) z / Real.besselI ν z
  let a : ℝ := (ν + 1) / z
  have hr_pos : 0 < r := div_pos hb1 hb0
  have ha_pos : 0 < a := div_pos (by linarith) hz
  have hr_quad : 1 ≤ r ^ 2 + 2 * a * r := by
    have hdiv : Real.besselI ν z ^ 2 / Real.besselI ν z ^ 2 ≤
        (Real.besselI (ν + 1) z ^ 2 + 2 * (ν + 1) / z * Real.besselI ν z * Real.besselI (ν + 1) z) /
          Real.besselI ν z ^ 2 :=
      div_le_div_of_nonneg_right hquad (sq_nonneg _)
    have h1 : Real.besselI ν z ^ 2 / Real.besselI ν z ^ 2 = 1 :=
      div_self (sq_pos_of_pos hb0).ne'
    have h2 : (Real.besselI (ν + 1) z ^ 2 + 2 * (ν + 1) / z * Real.besselI ν z *
        Real.besselI (ν + 1) z) / Real.besselI ν z ^ 2 = r ^ 2 + 2 * a * r := by
      dsimp only [r, a]
      field_simp [hb0.ne']
    linarith
  have hsq : 1 + a ^ 2 ≤ (r + a) ^ 2 := by linarith
  have hsqrt : Real.sqrt (1 + a ^ 2) ≤ r + a := by
    calc Real.sqrt (1 + a ^ 2)
      _ ≤ Real.sqrt ((r + a) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r + a := Real.sqrt_sq (by linarith)
  linarith

end BesselRatio

/-! ### 2. Elementary $n = 1$ Inequality, Convex Tangent Integration, and Lemma 2.1 -/

section LowerBoundHelpers

/-- Elementary $n = 1$ inequality:
$\cosh(z) \ge \sqrt{1 - \varepsilon^2} \exp(\varepsilon z)$ for all $z \in \mathbb{R}$ and
$\varepsilon \in (0, 1)$. -/
theorem cosh_ge_sqrt_one_sub_sq_mul_exp {z ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.sqrt (1 - ε ^ 2) * Real.exp (ε * z) ≤ Real.cosh z := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  let z₀ : ℝ := (1 / 2 : ℝ) * Real.log ((1 + ε) / (1 - ε))
  let D : ℝ → ℝ := fun y ↦ Real.log (Real.cosh y) - (Real.log (Real.cosh z₀) + ε * (y - z₀))
  have hD_deriv : ∀ y : ℝ, HasDerivAt D (Real.sinh y / Real.cosh y - ε) y := fun y ↦ by
    have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
    have hcosh_d : HasDerivAt Real.cosh (Real.sinh y) y := by
      have heq : Real.cosh = fun t : ℝ ↦ (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
      rw [heq]
      convert ((Real.hasDerivAt_exp y).add (hasDerivAt_neg y).exp).div_const 2 using 1
      rw [Real.sinh_eq]
      ring
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cosh t)) (Real.sinh y / Real.cosh y) y :=
      hcosh_d.log hcosh_pos.ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cosh z₀) + ε * (t - z₀)) ε y := by
      convert (((hasDerivAt_id' y).sub_const z₀).const_mul ε).const_add
        (Real.log (Real.cosh z₀)) using 1
      ring
    exact h1.sub h2
  have hexp_z₀ : Real.exp z₀ = Real.sqrt ((1 + ε) / (1 - ε)) := by
    dsimp [z₀]
    rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos h1p h1m), Real.sqrt_eq_rpow]
  have hexp_neg_z₀ : Real.exp (-z₀) = Real.sqrt ((1 - ε) / (1 + ε)) := by
    rw [Real.exp_neg, hexp_z₀, ← Real.sqrt_inv, inv_div]
  have hcosh_z₀ : Real.cosh z₀ = (Real.sqrt (1 - ε ^ 2))⁻¹ := by
    rw [Real.cosh_eq, hexp_z₀, hexp_neg_z₀]
    have hsqrt_pos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1m2
    have hprod1 : Real.sqrt ((1 + ε) / (1 - ε)) * Real.sqrt (1 - ε ^ 2) = 1 + ε := by
      rw [← Real.sqrt_mul (div_nonneg h1p.le h1m.le)]
      have heq : (1 + ε) / (1 - ε) * (1 - ε ^ 2) = (1 + ε) ^ 2 := by
        field_simp [h1m.ne']; ring
      rw [heq, Real.sqrt_sq h1p.le]
    have hprod2 : Real.sqrt ((1 - ε) / (1 + ε)) * Real.sqrt (1 - ε ^ 2) = 1 - ε := by
      rw [← Real.sqrt_mul (div_nonneg h1m.le h1p.le)]
      have heq : (1 - ε) / (1 + ε) * (1 - ε ^ 2) = (1 - ε) ^ 2 := by
        field_simp [h1p.ne']; ring
      rw [heq, Real.sqrt_sq h1m.le]
    have hmul : ((Real.sqrt ((1 + ε) / (1 - ε)) + Real.sqrt ((1 - ε) / (1 + ε))) / 2) *
        Real.sqrt (1 - ε ^ 2) = 1 := by
      linarith
    exact eq_inv_of_mul_eq_one_left hmul
  have hDz₀ : D z₀ = 0 := by
    dsimp only [D]
    ring
  have hsinh_mono : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      Real.sinh y₁ / Real.cosh y₁ ≤ Real.sinh y₂ / Real.cosh y₂ := by
    intro y₁ y₂ hy
    have hc1 : 0 < Real.cosh y₁ := Real.cosh_pos y₁
    have hc2 : 0 < Real.cosh y₂ := Real.cosh_pos y₂
    rw [div_le_div_iff₀ hc1 hc2]
    have hid : Real.sinh y₂ * Real.cosh y₁ - Real.sinh y₁ * Real.cosh y₂ = Real.sinh (y₂ - y₁) := by
      rw [Real.sinh_sub]; ring
    have hs_nonneg : 0 ≤ Real.sinh (y₂ - y₁) := by
      rw [Real.sinh_eq]
      have hexp_le : Real.exp (-(y₂ - y₁)) ≤ Real.exp (y₂ - y₁) := Real.exp_le_exp.mpr (by linarith)
      linarith
    linarith
  have hsinh_z₀ : Real.sinh z₀ / Real.cosh z₀ = ε := by
    rw [Real.sinh_eq, Real.cosh_eq, hexp_z₀, hexp_neg_z₀]
    have hsqrt_pos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1m2
    have hprod1 : Real.sqrt ((1 + ε) / (1 - ε)) * Real.sqrt (1 - ε ^ 2) = 1 + ε := by
      rw [← Real.sqrt_mul (div_nonneg h1p.le h1m.le)]
      have heq : (1 + ε) / (1 - ε) * (1 - ε ^ 2) = (1 + ε) ^ 2 := by
        field_simp [h1m.ne']; ring
      rw [heq, Real.sqrt_sq h1p.le]
    have hprod2 : Real.sqrt ((1 - ε) / (1 + ε)) * Real.sqrt (1 - ε ^ 2) = 1 - ε := by
      rw [← Real.sqrt_mul (div_nonneg h1m.le h1p.le)]
      have heq : (1 - ε) / (1 + ε) * (1 - ε ^ 2) = (1 - ε) ^ 2 := by
        field_simp [h1p.ne']; ring
      rw [heq, Real.sqrt_sq h1m.le]
    have hnum : ((Real.sqrt ((1 + ε) / (1 - ε)) - Real.sqrt ((1 - ε) / (1 + ε))) / 2) *
        Real.sqrt (1 - ε ^ 2) = ε := by linarith
    have hden : ((Real.sqrt ((1 + ε) / (1 - ε)) + Real.sqrt ((1 - ε) / (1 + ε))) / 2) *
        Real.sqrt (1 - ε ^ 2) = 1 := by linarith
    calc ((Real.sqrt ((1 + ε) / (1 - ε)) - Real.sqrt ((1 - ε) / (1 + ε))) / 2) /
          ((Real.sqrt ((1 + ε) / (1 - ε)) + Real.sqrt ((1 - ε) / (1 + ε))) / 2)
      _ = (((Real.sqrt ((1 + ε) / (1 - ε)) - Real.sqrt ((1 - ε) / (1 + ε))) / 2) *
            Real.sqrt (1 - ε ^ 2)) /
          (((Real.sqrt ((1 + ε) / (1 - ε)) + Real.sqrt ((1 - ε) / (1 + ε))) / 2) *
            Real.sqrt (1 - ε ^ 2)) := by
        rw [mul_div_mul_right _ _ hsqrt_pos.ne']
      _ = ε / 1 := by rw [hnum, hden]
      _ = ε := div_one ε
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun y ↦ (hD_deriv y).continuousAt
  have hD_nonneg : 0 ≤ D z := by
    rcases le_total z z₀ with hle | hge
    · have hant : AntitoneOn D (Set.Iic z₀) :=
        antitoneOn_of_deriv_nonpos (convex_Iic z₀) hD_cont.continuousOn
          (fun y _ ↦ (hD_deriv y).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [(hD_deriv y).deriv]
            have hy_le : y ≤ z₀ := interior_subset hy
            linarith [hsinh_mono y z₀ hy_le, hsinh_z₀]
      rw [← hDz₀]
      exact hant hle Set.self_mem_Iic hle
    · have hmon : MonotoneOn D (Set.Ici z₀) :=
        monotoneOn_of_deriv_nonneg (convex_Ici z₀) hD_cont.continuousOn
          (fun y _ ↦ (hD_deriv y).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [(hD_deriv y).deriv]
            have hy_ge : z₀ ≤ y := interior_subset hy
            linarith [hsinh_mono z₀ y hy_ge, hsinh_z₀]
      rw [← hDz₀]
      exact hmon Set.self_mem_Ici hge hge
  have hgap : Real.log (Real.sqrt (1 - ε ^ 2)) ≤ Real.log (Real.cosh z₀) - ε * z₀ := by
    let g : ℝ → ℝ := fun t ↦ -(1 + t / 2) * Real.log (1 + t) - (1 - t / 2) * Real.log (1 - t)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt g (t / (1 - t ^ 2) - (1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
      intro t ht
      have ht1p : 0 < 1 + t := by linarith [ht.1]
      have ht1m : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 + s / 2)) (-1 / 2) t := by
        convert ((hasDerivAt_id' t).div_const 2).const_add 1 |>.fun_neg using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
        convert ((hasDerivAt_id' t).const_add 1).log ht1p.ne' using 1
        ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t := by
        convert ((hasDerivAt_id' t).div_const 2).const_sub 1 using 1
        ring
      have hd4 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
        convert ((hasDerivAt_id' t).const_sub 1).log ht1m.ne' using 1
        ring
      convert (hd1.mul hd2).sub (hd3.mul hd4) using 1
      rw [Real.log_div ht1p.ne' ht1m.ne']
      have h1t2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [h1t2]
      field_simp [ht1p.ne', ht1m.ne']
      ring
    have h_atanh_le : ∀ t ∈ Set.Icc (0 : ℝ) ε,
        (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) ≤ t / (1 - t ^ 2) := by
      let h : ℝ → ℝ := fun s ↦ s / (1 - s ^ 2) - (1 / 2) * Real.log ((1 + s) / (1 - s))
      have hh0 : h 0 = 0 := by simp [h]
      have hh_cont : ContinuousOn h (Set.Icc 0 ε) := by
        refine ContinuousOn.sub ?_ ?_
        · refine continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun s hs ↦ ?_
          have : s < 1 := lt_of_le_of_lt hs.2 hε1
          have : 0 ≤ s := hs.1
          nlinarith
        · refine continuousOn_const.mul (ContinuousOn.log ?_ fun s hs ↦ ?_)
          · refine (continuousOn_const.add continuousOn_id).div
              (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
            have : s < 1 := lt_of_le_of_lt hs.2 hε1
            linarith
          · have hs1 : s < 1 := lt_of_le_of_lt hs.2 hε1
            have hs0 : 0 ≤ s := hs.1
            exact (div_pos (by linarith) (by linarith)).ne'
      have hh_mono : MonotoneOn h (Set.Icc 0 ε) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hh_cont
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · have hs_mem := interior_subset hs
          have hs1p : 0 < 1 + s := by linarith [hs_mem.1]
          have hs1m : 0 < 1 - s := by linarith [hs_mem.2, hε1]
          have hs1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith
          have hd_a : HasDerivAt (fun u : ℝ ↦ u / (1 - u ^ 2))
              ((1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
            convert (hasDerivAt_id' s).div
              ((hasDerivAt_pow 2 s).const_sub 1) hs1s2 using 1
            ring
          have hd_b : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)))
              (1 / (1 - s ^ 2)) s := by
            have hq : HasDerivAt (fun u : ℝ ↦ (1 + u) / (1 - u))
                (2 / (1 - s) ^ 2) s := by
              convert (((hasDerivAt_id' s).const_add 1).div
                ((hasDerivAt_id' s).const_sub 1) hs1m.ne') using 1
              ring
            convert (hq.log (div_pos hs1p hs1m).ne').const_mul (1 / 2 : ℝ) using 1
            have h1s2 : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
            rw [h1s2]
            field_simp [hs1p.ne', hs1m.ne']
          exact (hd_a.sub hd_b).differentiableAt.differentiableWithinAt
        · have hs_mem := interior_subset hs
          have hs1p : 0 < 1 + s := by linarith [hs_mem.1]
          have hs1m : 0 < 1 - s := by linarith [hs_mem.2, hε1]
          have hs1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith
          have hd_a : HasDerivAt (fun u : ℝ ↦ u / (1 - u ^ 2))
              ((1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
            convert (hasDerivAt_id' s).div
              ((hasDerivAt_pow 2 s).const_sub 1) hs1s2 using 1
            ring
          have hd_b : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)))
              (1 / (1 - s ^ 2)) s := by
            have hq : HasDerivAt (fun u : ℝ ↦ (1 + u) / (1 - u))
                (2 / (1 - s) ^ 2) s := by
              convert (((hasDerivAt_id' s).const_add 1).div
                ((hasDerivAt_id' s).const_sub 1) hs1m.ne') using 1
              ring
            convert (hq.log (div_pos hs1p hs1m).ne').const_mul (1 / 2 : ℝ) using 1
            have h1s2 : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
            rw [h1s2]
            field_simp [hs1p.ne', hs1m.ne']
          rw [show h = (fun u : ℝ ↦ u / (1 - u ^ 2)) -
              fun u ↦ (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) from rfl, (hd_a.sub hd_b).deriv]
          have hpos : 0 ≤ 2 * s ^ 2 / (1 - s ^ 2) ^ 2 := by positivity
          have heq : (1 + s ^ 2) / (1 - s ^ 2) ^ 2 - 1 / (1 - s ^ 2) =
              2 * s ^ 2 / (1 - s ^ 2) ^ 2 := by
            field_simp [hs1s2]
            ring
          linarith
      intro t ht
      have hle := hh_mono ⟨le_rfl, hε0.le⟩ ht ht.1
      rw [hh0] at hle
      dsimp only [h] at hle
      linarith
    have hg_cont : ContinuousOn g (Set.Icc 0 ε) := by
      refine ContinuousOn.sub ?_ ?_
      · refine (continuousOn_const.add (continuousOn_id.div_const 2)).neg.mul
          (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_)
        linarith [ht.1]
      · refine (continuousOn_const.sub (continuousOn_id.div_const 2)).mul
          (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_)
        have : t < 1 := lt_of_le_of_lt ht.2 hε1
        linarith
    have hg_mono : MonotoneOn g (Set.Icc 0 ε) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hg_cont
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have ht_mem := interior_subset ht
        exact (hg_deriv t ⟨by linarith [ht_mem.1],
          lt_of_le_of_lt ht_mem.2 hε1⟩).differentiableAt.differentiableWithinAt
      · have ht_mem := interior_subset ht
        rw [(hg_deriv t ⟨by linarith [ht_mem.1], lt_of_le_of_lt ht_mem.2 hε1⟩).deriv]
        have hle := h_atanh_le t ht_mem
        linarith
    have hgε : 0 ≤ g ε := by
      have hle := hg_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
      rwa [hg0] at hle
    rw [hcosh_z₀, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow h1m2]
    have hlog_quot : Real.log ((1 + ε) / (1 - ε)) = Real.log (1 + ε) - Real.log (1 - ε) :=
      Real.log_div h1p.ne' h1m.ne'
    have hlog_prod : Real.log (1 - ε ^ 2) = Real.log (1 + ε) + Real.log (1 - ε) := by
      rw [show 1 - ε ^ 2 = (1 + ε) * (1 - ε) by ring, Real.log_mul h1p.ne' h1m.ne']
    dsimp only [g, z₀] at hgε ⊢
    rw [hlog_quot, hlog_prod]
    linarith
  dsimp only [D] at hD_nonneg
  have hexp := Real.exp_le_exp.mpr (show ε * z + Real.log (Real.sqrt (1 - ε ^ 2)) ≤
    Real.log (Real.cosh z) by linarith)
  rw [Real.exp_log (Real.cosh_pos z), Real.exp_add,
    Real.exp_log (Real.sqrt_pos.mpr h1m2), mul_comm] at hexp
  exact hexp

/-- Convex tangent lower bound on the antiderivative
$G_a(z) = \sqrt{z^2 + a^2} - a - a \log\left(\frac{a + \sqrt{z^2 + a^2}}{2a}\right)$
of $g_a(y) = \sqrt{1 + (a/y)^2} - a/y$ ($a > 0$): for every $z \ge 0$ and $\varepsilon \in (0, 1)$,
$G_a(z) \ge \varepsilon z + a \log(1 - \varepsilon^2)$. -/
theorem tangent_lower_bound_bessel_primitive {a z ε : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * z + a * Real.log (1 - ε ^ 2) ≤
      Real.sqrt (z ^ 2 + a ^ 2) - a -
        a * Real.log ((a + Real.sqrt (z ^ 2 + a ^ 2)) / (2 * a)) := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  let z₀ : ℝ := 2 * a * ε / (1 - ε ^ 2)
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; positivity
  let F : ℝ → ℝ := fun y ↦
    Real.sqrt (y ^ 2 + a ^ 2) - a - a * Real.log ((a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a))
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (y / (a + Real.sqrt (y ^ 2 + a ^ 2))) y := by
    intro y
    have hs_pos : 0 < y ^ 2 + a ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (y ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hs_pos
    have haden_pos : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
    have hden_pos : 0 < (a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a) := by positivity
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (a ^ 2)
    have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + a ^ 2))
        ((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) y := by
      simp_rw [Real.sqrt_eq_rpow]
      convert hd_sq.rpow_const (Or.inl hs_pos.ne') using 1
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [hsqrt_pos.ne']
    have hd_arg : HasDerivAt (fun t : ℝ ↦ (a + Real.sqrt (t ^ 2 + a ^ 2)) / (2 * a))
        (((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) / (2 * a)) y :=
      (hd_sqrt.const_add a).div_const (2 * a)
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((a + Real.sqrt (t ^ 2 + a ^ 2)) / (2 * a)))
        ((((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) / (2 * a)) /
          ((a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a))) y :=
      hd_arg.log hden_pos.ne'
    have hsq_s : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt hs_pos.le
    convert (hd_sqrt.sub_const a).sub (hd_log.const_mul a) using 1
    field_simp [hsqrt_pos.ne', haden_pos.ne', ha.ne']
    nlinarith
  let D : ℝ → ℝ := fun y ↦ F y - (ε * y + a * Real.log (1 - ε ^ 2))
  have hD_deriv : ∀ y : ℝ, HasDerivAt D (y / (a + Real.sqrt (y ^ 2 + a ^ 2)) - ε) y := by
    intro y
    have h2 : HasDerivAt (fun t : ℝ ↦ ε * t + a * Real.log (1 - ε ^ 2)) ε y := by
      simpa using ((hasDerivAt_id' y).const_mul ε).add_const (a * Real.log (1 - ε ^ 2))
    exact (hF_deriv y).sub h2
  have hsqrt_z₀ : Real.sqrt (z₀ ^ 2 + a ^ 2) = a * (1 + ε ^ 2) / (1 - ε ^ 2) := by
    have hid : z₀ ^ 2 + a ^ 2 = (a * (1 + ε ^ 2) / (1 - ε ^ 2)) ^ 2 := by
      dsimp [z₀]
      field_simp [h1m2.ne']
      ring
    rw [hid, Real.sqrt_sq (by positivity)]
  have hDz₀ : D z₀ = 0 := by
    dsimp only [D, F]
    rw [hsqrt_z₀]
    have harg : (a + a * (1 + ε ^ 2) / (1 - ε ^ 2)) / (2 * a) = (1 - ε ^ 2)⁻¹ := by
      field_simp [ha.ne', h1m2.ne']
      ring
    rw [harg, Real.log_inv]
    dsimp [z₀]
    field_simp [ha.ne', h1m2.ne']
    ring
  have hslope_le : ∀ y ∈ Set.Icc (0 : ℝ) z₀, y / (a + Real.sqrt (y ^ 2 + a ^ 2)) ≤ ε := by
    intro y hy
    have hden : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
    rw [div_le_iff₀ hden]
    have hsq_s : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_diff : (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2 - (y - ε * a) ^ 2 =
        (1 - ε ^ 2) * (z₀ * y - y ^ 2) := by
      calc (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2 - (y - ε * a) ^ 2
        _ = ε ^ 2 * (Real.sqrt (y ^ 2 + a ^ 2) ^ 2) - (y - ε * a) ^ 2 := by ring
        _ = ε ^ 2 * (y ^ 2 + a ^ 2) - (y - ε * a) ^ 2 := by rw [hsq_s]
        _ = (1 - ε ^ 2) * (z₀ * y - y ^ 2) := by
          dsimp [z₀]
          field_simp [h1m2.ne']
          ring
    have hzy : 0 ≤ z₀ * y - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq_ge : (y - ε * a) ^ 2 ≤ (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2 := by
      have : 0 ≤ (1 - ε ^ 2) * (z₀ * y - y ^ 2) := mul_nonneg h1m2.le hzy
      linarith
    have habs : |y - ε * a| ≤ ε * Real.sqrt (y ^ 2 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (y - ε * a),
        ← Real.sqrt_sq (mul_nonneg hε0.le (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_ge
    linarith [le_abs_self (y - ε * a)]
  have hslope_ge : ∀ y ∈ Set.Ici z₀, ε ≤ y / (a + Real.sqrt (y ^ 2 + a ^ 2)) := by
    intro y hy
    have hy_mem : z₀ ≤ y := hy
    have hy_pos : 0 < y := lt_of_lt_of_le hz₀_pos hy_mem
    have hden : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
    rw [le_div_iff₀ hden]
    have hzy : z₀ * y ≤ y ^ 2 := by nlinarith
    have hsq_s : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_diff : (y - ε * a) ^ 2 - (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2 =
        (1 - ε ^ 2) * (y ^ 2 - z₀ * y) := by
      calc (y - ε * a) ^ 2 - (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2
        _ = (y - ε * a) ^ 2 - ε ^ 2 * (Real.sqrt (y ^ 2 + a ^ 2) ^ 2) := by ring
        _ = (y - ε * a) ^ 2 - ε ^ 2 * (y ^ 2 + a ^ 2) := by rw [hsq_s]
        _ = (1 - ε ^ 2) * (y ^ 2 - z₀ * y) := by
          dsimp [z₀]
          field_simp [h1m2.ne']
          ring
    have hsq_ge : (ε * Real.sqrt (y ^ 2 + a ^ 2)) ^ 2 ≤ (y - ε * a) ^ 2 := by
      have : 0 ≤ (1 - ε ^ 2) * (y ^ 2 - z₀ * y) := mul_nonneg h1m2.le (by linarith)
      linarith
    have hy_ea : 0 ≤ y - ε * a := by
      have hlt_z₀ : ε * a < z₀ := by
        dsimp [z₀]
        rw [lt_div_iff₀ h1m2]
        have hpos_diff : 0 < a * ε * (1 + ε ^ 2) := by positivity
        linarith
      linarith
    have habs : ε * Real.sqrt (y ^ 2 + a ^ 2) ≤ y - ε * a := by
      rw [← Real.sqrt_sq (mul_nonneg hε0.le (Real.sqrt_nonneg _)), ← Real.sqrt_sq hy_ea]
      exact Real.sqrt_le_sqrt hsq_ge
    linarith
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun y ↦ (hD_deriv y).continuousAt
  have hD_nonneg : 0 ≤ D z := by
    rcases le_total z z₀ with hle | hge
    · have hant : AntitoneOn D (Set.Icc 0 z₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 z₀) hD_cont.continuousOn
          (fun y _ ↦ (hD_deriv y).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [(hD_deriv y).deriv]
            have hy_icc : y ∈ Set.Icc 0 z₀ := ⟨(interior_subset hy).1, (interior_subset hy).2⟩
            exact sub_nonpos.mpr (hslope_le y hy_icc)
      rw [← hDz₀]
      exact hant ⟨hz, hle⟩ ⟨hz₀_pos.le, le_rfl⟩ hle
    · have hmon : MonotoneOn D (Set.Ici z₀) :=
        monotoneOn_of_deriv_nonneg (convex_Ici z₀) hD_cont.continuousOn
          (fun y _ ↦ (hD_deriv y).differentiableAt.differentiableWithinAt)
          fun y hy ↦ by
            rw [(hD_deriv y).deriv]
            exact sub_nonneg.mpr (hslope_ge y (interior_subset hy))
      rw [← hDz₀]
      exact hmon Set.self_mem_Ici hge hge
  dsimp only [D, F] at hD_nonneg
  linarith

/-- Logarithmic derivative of $\phi_n(z)$ for $n \ge 2$ and $z > 0$:
$\frac{d}{dz}\log\phi_n(z) = \frac{I_{n/2}(z)}{I_{n/2 - 1}(z)}$. -/
theorem hasDerivAt_log_sphericalEnergyRadial {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.log (sphericalEnergyRadial n t))
      (Real.besselI ((n : ℝ) / 2) z / Real.besselI (((n : ℝ) - 2) / 2) z) z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let ν : ℝ := ((n : ℝ) - 2) / 2
  have hν_nonneg : 0 ≤ ν := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [ν]; linarith
  have hν1 : ν + 1 = (n : ℝ) / 2 := by dsimp [ν]; ring
  let c : ℝ := Real.Gamma ((n : ℝ) / 2)
  have hc_pos : 0 < c := Real.Gamma_pos_of_pos (by positivity)
  have hd_bessel := (Real.hasDerivAt_rpow_neg_mul_besselI ν hz.ne').const_mul c
  have hev : (fun t : ℝ ↦ c * ((t / 2) ^ (-ν) * Real.besselI ν t)) =ᶠ[𝓝 z]
      sphericalEnergyRadial n := by
    filter_upwards [Ioi_mem_nhds hz] with t (ht : 0 < t)
    rw [sphericalEnergyRadial_eq_besselI hn ht]
    have h2t : 2 / t = (t / 2)⁻¹ := by field_simp [ht.ne']
    rw [h2t, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    dsimp only [c, ν]
    ring
  have hd_phi : HasDerivAt (sphericalEnergyRadial n)
      (c * ((z / 2) ^ (-ν) * Real.besselI (ν + 1) z)) z :=
    hd_bessel.congr_of_eventuallyEq hev.symm
  have hphi_pos : 0 < sphericalEnergyRadial n z := sphericalEnergyRadial_pos n z
  have hd_log := hd_phi.log hphi_pos.ne'
  convert hd_log using 1
  rw [sphericalEnergyRadial_eq_besselI hn hz]
  have h2z : 2 / z = (z / 2)⁻¹ := by field_simp [hz.ne']
  rw [h2z, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hb0_ne : Real.besselI ν z ≠ 0 := (Real.besselI_pos (by linarith) hz).ne'
  have hpow_ne : (z / 2) ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [hν1]
  dsimp only [c, ν]
  field_simp [hc_pos.ne', hpow_ne, hb0_ne]

/-- Lower bound on $\log \phi_n(z)$ for $n \ge 2$ and $z \ge 0$:
$\log \phi_n(z) \ge \sqrt{z^2 + (n/2)^2} - \frac{n}{2} -
\frac{n}{2}\log\left(\frac{n/2 + \sqrt{z^2 + (n/2)^2}}{n}\right)$. -/
theorem log_sphericalEnergyRadial_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (z ^ 2 + ((n : ℝ) / 2) ^ 2) - (n : ℝ) / 2 -
        ((n : ℝ) / 2) * Real.log (((n : ℝ) / 2 + Real.sqrt (z ^ 2 + ((n : ℝ) / 2) ^ 2)) /
          (2 * ((n : ℝ) / 2))) ≤
      Real.log (sphericalEnergyRadial n z) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let a : ℝ := (n : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let F : ℝ → ℝ := fun y ↦
    Real.sqrt (y ^ 2 + a ^ 2) - a - a * Real.log ((a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a))
  let H : ℝ → ℝ := fun y ↦ Real.log (sphericalEnergyRadial n y) - F y
  have hH0 : H 0 = 0 := by
    have hs0 : Real.sqrt ((0 : ℝ) ^ 2 + a ^ 2) = a := by
      simp [Real.sqrt_sq ha.le]
    dsimp [H, F]
    rw [sphericalEnergyRadial_zero, Real.log_one, hs0]
    have hdiv : (a + a) / (2 * a) = 1 := by field_simp [ha.ne']; ring
    rw [hdiv, Real.log_one]
    ring
  have hcont : ContinuousOn H (Set.Ici 0) := by
    have hlog_cont : Continuous (fun y : ℝ ↦ Real.log (sphericalEnergyRadial n y)) :=
      (continuous_sphericalEnergyRadial n).log fun y ↦ (sphericalEnergyRadial_pos n y).ne'
    have hF_cont : Continuous F := by
      dsimp [F]
      refine ((by fun_prop : Continuous fun y : ℝ ↦ Real.sqrt (y ^ 2 + a ^ 2) - a).sub
        (continuous_const.mul (Continuous.log ?_ fun y ↦ ?_)))
      · fun_prop
      · have : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
        exact (div_pos this (by positivity)).ne'
    exact (hlog_cont.sub hF_cont).continuousOn
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (y / (a + Real.sqrt (y ^ 2 + a ^ 2))) y := by
    intro y
    have hs_pos : 0 < y ^ 2 + a ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (y ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hs_pos
    have haden_pos : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
    have hden_pos : 0 < (a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a) := by positivity
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (a ^ 2)
    have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + a ^ 2))
        ((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) y := by
      simp_rw [Real.sqrt_eq_rpow]
      convert hd_sq.rpow_const (Or.inl hs_pos.ne') using 1
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [hsqrt_pos.ne']
    have hd_arg : HasDerivAt (fun t : ℝ ↦ (a + Real.sqrt (t ^ 2 + a ^ 2)) / (2 * a))
        (((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) / (2 * a)) y :=
      (hd_sqrt.const_add a).div_const (2 * a)
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((a + Real.sqrt (t ^ 2 + a ^ 2)) / (2 * a)))
        ((((2 * y) / (2 * Real.sqrt (y ^ 2 + a ^ 2))) / (2 * a)) /
          ((a + Real.sqrt (y ^ 2 + a ^ 2)) / (2 * a))) y :=
      hd_arg.log hden_pos.ne'
    have hsq_s : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt hs_pos.le
    convert (hd_sqrt.sub_const a).sub (hd_log.const_mul a) using 1
    field_simp [hsqrt_pos.ne', haden_pos.ne', ha.ne']
    nlinarith
  have hmono : MonotoneOn H (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · have hy_pos : 0 < y := by simpa [interior_Ici] using hy
      exact ((hasDerivAt_log_sphericalEnergyRadial hn hy_pos).sub
        (hF_deriv y)).differentiableAt.differentiableWithinAt
    · have hy_pos : 0 < y := by simpa [interior_Ici] using hy
      have hH_deriv := (hasDerivAt_log_sphericalEnergyRadial hn hy_pos).sub (hF_deriv y)
      rw [show H = (fun t ↦ Real.log (sphericalEnergyRadial n t)) - F from rfl, hH_deriv.deriv]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hν_nonneg : 0 ≤ ((n : ℝ) - 2) / 2 := by linarith
      have hratio := besselI_ratio_ge hν_nonneg hy_pos
      have hν1 : ((n : ℝ) - 2) / 2 + 1 = a := by dsimp [a]; ring
      rw [hν1] at hratio
      have hs_pos : 0 < y ^ 2 + a ^ 2 := by positivity
      have h_alg : Real.sqrt (1 + (a / y) ^ 2) - a / y =
          y / (a + Real.sqrt (y ^ 2 + a ^ 2)) := by
        have h1ay : 1 + (a / y) ^ 2 = (Real.sqrt (y ^ 2 + a ^ 2) / y) ^ 2 := by
          calc 1 + (a / y) ^ 2
            _ = (y ^ 2 + a ^ 2) / y ^ 2 := by field_simp [hy_pos.ne']
            _ = Real.sqrt (y ^ 2 + a ^ 2) ^ 2 / y ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
            _ = (Real.sqrt (y ^ 2 + a ^ 2) / y) ^ 2 := (div_pow _ _ 2).symm
        rw [h1ay, Real.sqrt_sq (by positivity)]
        have hsq_s : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt hs_pos.le
        have haden : 0 < a + Real.sqrt (y ^ 2 + a ^ 2) := by positivity
        field_simp [hy_pos.ne', haden.ne']
        nlinarith
      linarith
  have hle := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hz) hz
  rw [hH0] at hle
  dsimp only [H, F, a] at hle
  linarith

/-- Radial exponential lower bound: for every $n \ge 1$ (`[NeZero n]`), $z \ge 0$, and
$\varepsilon \in (0, 1)$, $\phi_n(z) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon z)$. -/
theorem sphericalEnergyRadial_ge (n : ℕ) [NeZero n] {z ε : ℝ} (hz : 0 ≤ z)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε * z) ≤ sphericalEnergyRadial n z := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rcases eq_or_lt_of_le hn_pos with rfl | hn2
  · rw [sphericalEnergyRadial_one]
    have hpow : (1 - ε ^ 2) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (1 - ε ^ 2) := by
      simp [Real.sqrt_eq_rpow]
    rw [hpow]
    exact cosh_ge_sqrt_one_sub_sq_mul_exp hε0 hε1
  · have hlog_bound : ε * z + ((n : ℝ) / 2) * Real.log (1 - ε ^ 2) ≤
        Real.log (sphericalEnergyRadial n z) :=
      (tangent_lower_bound_bessel_primitive (by positivity) hz hε0 hε1).trans
        (log_sphericalEnergyRadial_ge hn2 hz)
    have hexp := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_log (sphericalEnergyRadial_pos n z), Real.exp_add,
      mul_comm ((n : ℝ) / 2) _, ← Real.rpow_def_of_pos h1m2, mul_comm] at hexp
    exact hexp

/-- **Lemma 2.1**: For any $x \in \mathbb{R}^n$ ($n \ge 1$),
$\lambda \in \mathbb{R}$, and $\varepsilon \in (0, 1)$,
$\Phi_n(\lambda x) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon \|\lambda x\|)$. -/
theorem sphericalEnergy_ge (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε * ‖lam • x‖) ≤
      sphericalEnergy n (lam • x) := by
  rw [sphericalEnergy_eq_radial_norm]
  exact sphericalEnergyRadial_ge n (norm_nonneg _) hε0 hε1

end LowerBoundHelpers

end

end Papers.arxiv_2503_14347
