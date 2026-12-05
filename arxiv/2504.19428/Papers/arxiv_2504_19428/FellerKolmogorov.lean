/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.FellerTransition

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Backward and Forward Kolmogorov PDEs for the Feller Transition Density

Proves that the Feller branching diffusion regular transition density `fellerRegularDensity`
satisfies both the backward Kolmogorov PDE in the initial state $x_0$ and the forward Kolmogorov
(Fokker-Planck) PDE in the terminal state $x$ for all $x_0, x, t > 0$, corresponding to the
infinitesimal generator `fellerDiffGenerator` in Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerRegularDensity_kolmogorov_backward`: backward Kolmogorov PDE
  $\partial_t f(x_0, x; t) = (\mathcal{L}_{x_0} f(\cdot, x; t))(x_0)$ for $x_0, x, t > 0$.
* `Papers.«arxiv-2504.19428».fellerRegularDensity_kolmogorov_forward`: forward Kolmogorov
  (Fokker-Planck) PDE $\partial_t f(x_0, x; t) = \partial_x^2(\frac{1}{2} x f(x_0, x; t)) -
  \partial_x(\alpha x f(x_0, x; t))$ for $x_0, x, t > 0$.

## Source correspondence

* Section 2.1 (`\label{FellerGenerator}`, `\label{Poisson_Gamma}`):
  `fellerRegularDensity_kolmogorov_backward`, `fellerRegularDensity_kolmogorov_forward`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2504_19428

/-! ### Modified Bessel Kernel Derivatives -/

private lemma hasDerivAt_besselI_one {w : ℝ} (hw : 0 < w) :
    HasDerivAt (Real.besselI 1) (Real.besselI 0 w - Real.besselI 1 w / w) w := by
  have h1 := Real.hasDerivAt_besselI 1 hw.ne'
  have hrec := Real.besselI_sub_besselI 1 hw.ne'
  rw [sub_self] at hrec
  have hval : Real.besselI (1 + 1) w + 1 / w * Real.besselI 1 w =
      Real.besselI 0 w - Real.besselI 1 w / w := by
    linarith [show 2 * (1 : ℝ) / w * Real.besselI 1 w = 2 * (Real.besselI 1 w / w) by ring,
      show 1 / w * Real.besselI 1 w = Real.besselI 1 w / w by ring]
  rwa [hval] at h1

private lemma hasDerivAt_besselI_zero {w : ℝ} (hw : 0 < w) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 w) w := by
  simpa using Real.hasDerivAt_besselI 0 hw.ne'

private lemma hasDerivAt_comp_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hfx : f x ≠ 0) : HasDerivAt (fun u ↦ Real.sqrt (f u)) (f' / (2 * Real.sqrt (f x))) x := by
  have h := (Real.hasDerivAt_sqrt hfx).comp x hf
  have hval : 1 / (2 * Real.sqrt (f x)) * f' = f' / (2 * Real.sqrt (f x)) := by ring
  rwa [hval] at h

private lemma hasDerivAt_fellerKernel_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt
      (fun u ↦ Real.exp (-u - b) * Real.sqrt (u / b) * Real.besselI 1 (2 * Real.sqrt (u * b)))
      (Real.exp (-a - b) * (Real.besselI 0 (2 * Real.sqrt (a * b)) -
        Real.sqrt (a / b) * Real.besselI 1 (2 * Real.sqrt (a * b))))
      a := by
  let w : ℝ → ℝ := fun u ↦ 2 * Real.sqrt (u * b)
  have hw_pos : 0 < w a := by dsimp [w]; positivity
  have hderiv_w : HasDerivAt w (Real.sqrt (b / a)) a := by
    have h1 : HasDerivAt (fun u ↦ u * b) b a := by simpa using (hasDerivAt_id a).mul_const b
    have h2 := hasDerivAt_comp_sqrt h1 (mul_pos ha hb).ne'
    have h3 : HasDerivAt w (2 * (b / (2 * Real.sqrt (a * b)))) a := h2.const_mul 2
    have hval : 2 * (b / (2 * Real.sqrt (a * b))) = Real.sqrt (b / a) := by
      have hsq : Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
        rw [← Real.sqrt_mul (by positivity)]
        have : b / a * (a * b) = b ^ 2 := by field_simp [ha.ne']
        rw [this, Real.sqrt_sq hb.le]
      have hs : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
      rw [eq_comm, ← mul_left_inj' hs, hsq]
      field_simp [hs]
    rwa [hval] at h3
  have hderiv_s : HasDerivAt (fun u ↦ Real.sqrt (u / b)) (1 / (2 * Real.sqrt (a * b))) a := by
    have h1 : HasDerivAt (fun u ↦ u / b) (1 / b) a := by simpa using (hasDerivAt_id a).div_const b
    have h2 := hasDerivAt_comp_sqrt h1 (div_pos ha hb).ne'
    have hval : 1 / b / (2 * Real.sqrt (a / b)) = 1 / (2 * Real.sqrt (a * b)) := by
      have hsq : Real.sqrt (a / b) * Real.sqrt (b ^ 2) = Real.sqrt (a * b) := by
        rw [← Real.sqrt_mul (div_pos ha hb).le]
        congr 1
        field_simp [hb.ne']
      rw [Real.sqrt_sq hb.le] at hsq
      have hs1 : Real.sqrt (a / b) ≠ 0 := (Real.sqrt_pos.mpr (div_pos ha hb)).ne'
      rw [← hsq]
      field_simp [hs1, hb.ne']
    rwa [hval] at h2
  have hderiv_exp : HasDerivAt (fun u ↦ Real.exp (-u - b)) (-Real.exp (-a - b)) a := by
    have h1 : HasDerivAt (fun u ↦ -u - b) (-1) a := by
      simpa using (hasDerivAt_id a).neg.sub_const b
    simpa using h1.exp
  have hderiv_I1 : HasDerivAt (fun u ↦ Real.besselI 1 (w u))
      ((Real.besselI 0 (w a) - Real.besselI 1 (w a) / w a) * Real.sqrt (b / a)) a :=
    (hasDerivAt_besselI_one hw_pos).comp a hderiv_w
  have hprod : HasDerivAt
      (fun u ↦ Real.exp (-u - b) * Real.sqrt (u / b) * Real.besselI 1 (w u))
      ((-Real.exp (-a - b) * Real.sqrt (a / b) +
          Real.exp (-a - b) * (1 / (2 * Real.sqrt (a * b)))) * Real.besselI 1 (w a) +
        Real.exp (-a - b) * Real.sqrt (a / b) *
          ((Real.besselI 0 (w a) - Real.besselI 1 (w a) / w a) * Real.sqrt (b / a))) a :=
    (hderiv_exp.mul hderiv_s).mul hderiv_I1
  convert hprod using 1
  have h1 : Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : a / b * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
    rw [this, Real.sqrt_one]
  have h2 : Real.exp (-a - b) * (Real.besselI 1 (w a) / (2 * Real.sqrt (a * b))) =
      Real.exp (-a - b) * Real.sqrt (a / b) *
        (Real.besselI 1 (w a) / w a * Real.sqrt (b / a)) := by
    calc
      Real.exp (-a - b) * (Real.besselI 1 (w a) / (2 * Real.sqrt (a * b)))
        = Real.exp (-a - b) * ((Real.sqrt (a / b) * Real.sqrt (b / a)) *
            (Real.besselI 1 (w a) / w a)) := by rw [h1, one_mul]
      _ = _ := by ring
  dsimp only [w] at h2 ⊢
  calc
    Real.exp (-a - b) * (Real.besselI 0 (2 * Real.sqrt (a * b)) -
        Real.sqrt (a / b) * Real.besselI 1 (2 * Real.sqrt (a * b)))
      = -Real.exp (-a - b) * Real.sqrt (a / b) * Real.besselI 1 (2 * Real.sqrt (a * b)) +
        Real.exp (-a - b) * (1 / (2 * Real.sqrt (a * b))) * Real.besselI 1 (2 * Real.sqrt (a * b)) +
        Real.exp (-a - b) * (Real.sqrt (a / b) * Real.sqrt (b / a)) *
          Real.besselI 0 (2 * Real.sqrt (a * b)) -
        Real.exp (-a - b) * (Real.besselI 1 (2 * Real.sqrt (a * b)) /
          (2 * Real.sqrt (a * b))) := by rw [h1]; ring
    _ = _ := by rw [h2]; ring

private lemma hasDerivAt_fellerKernel_a2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt
      (fun u ↦ Real.exp (-u - b) * (Real.besselI 0 (2 * Real.sqrt (u * b)) -
        Real.sqrt (u / b) * Real.besselI 1 (2 * Real.sqrt (u * b))))
      (Real.exp (-a - b) * (-2 * Real.besselI 0 (2 * Real.sqrt (a * b)) +
        (Real.sqrt (b / a) + Real.sqrt (a / b)) * Real.besselI 1 (2 * Real.sqrt (a * b))))
      a := by
  let w : ℝ → ℝ := fun u ↦ 2 * Real.sqrt (u * b)
  have hw_pos : 0 < w a := by dsimp [w]; positivity
  have hderiv_w : HasDerivAt w (Real.sqrt (b / a)) a := by
    have h1 : HasDerivAt (fun u ↦ u * b) b a := by simpa using (hasDerivAt_id a).mul_const b
    have h2 := (hasDerivAt_comp_sqrt h1 (mul_pos ha hb).ne').const_mul 2
    have hval : 2 * (b / (2 * Real.sqrt (a * b))) = Real.sqrt (b / a) := by
      have hsq : Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
        rw [← Real.sqrt_mul (by positivity)]
        have : b / a * (a * b) = b ^ 2 := by field_simp [ha.ne']
        rw [this, Real.sqrt_sq hb.le]
      have hs : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
      rw [eq_comm, ← mul_left_inj' hs, hsq]
      field_simp [hs]
    rwa [hval] at h2
  have hderiv_exp : HasDerivAt (fun u ↦ Real.exp (-u - b)) (-Real.exp (-a - b)) a := by
    have h1 : HasDerivAt (fun u ↦ -u - b) (-1) a := by
      simpa using (hasDerivAt_id a).neg.sub_const b
    simpa using h1.exp
  have hderiv_I0 : HasDerivAt (fun u ↦ Real.besselI 0 (w u))
      (Real.besselI 1 (w a) * Real.sqrt (b / a)) a :=
    (hasDerivAt_besselI_zero hw_pos).comp a hderiv_w
  have hsub : HasDerivAt
      (fun u ↦ Real.exp (-u - b) * Real.besselI 0 (w u) -
        Real.exp (-u - b) * Real.sqrt (u / b) * Real.besselI 1 (2 * Real.sqrt (u * b)))
      (-Real.exp (-a - b) * Real.besselI 0 (w a) +
        Real.exp (-a - b) * (Real.besselI 1 (w a) * Real.sqrt (b / a)) -
        Real.exp (-a - b) * (Real.besselI 0 (2 * Real.sqrt (a * b)) -
          Real.sqrt (a / b) * Real.besselI 1 (2 * Real.sqrt (a * b)))) a :=
    (hderiv_exp.mul hderiv_I0).sub (hasDerivAt_fellerKernel_a ha hb)
  have hfun : (fun u ↦ Real.exp (-u - b) * Real.besselI 0 (w u) -
      Real.exp (-u - b) * Real.sqrt (u / b) * Real.besselI 1 (2 * Real.sqrt (u * b))) =
      fun u ↦ Real.exp (-u - b) * (Real.besselI 0 (2 * Real.sqrt (u * b)) -
        Real.sqrt (u / b) * Real.besselI 1 (2 * Real.sqrt (u * b))) := by
    ext u; dsimp [w]; ring
  rw [hfun] at hsub
  convert hsub using 1
  dsimp [w]
  ring

/-! ### Backward and Forward Kolmogorov PDEs -/

/-- Backward Kolmogorov PDE for `fellerRegularDensity`: for all $x_0, x, t > 0$,
$$\frac{\partial}{\partial t} f(x_0, x; t) =
\frac{1}{2} x_0 \frac{\partial^2}{\partial x_0^2} f(x_0, x; t) +
\alpha x_0 \frac{\partial}{\partial x_0} f(x_0, x; t) =
(\mathcal{L}_{x_0} f(\cdot, x; t))(x_0).$$ -/
theorem fellerRegularDensity_kolmogorov_backward (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    deriv (fun s ↦ fellerRegularDensity α x₀ x s) t =
      fellerDiffGenerator α (fun y ↦ fellerRegularDensity α y x t) x₀ := by
  have hμ := fellerMu_pos α ht
  have hβ := fellerBeta_pos α ht
  let μ₀ : ℝ := fellerMu α t
  let β₀ : ℝ := fellerBeta α t
  let a : ℝ := x₀ * μ₀
  let b : ℝ := x / β₀
  have ha : 0 < a := mul_pos hx₀ hμ
  have hb : 0 < b := div_pos hx hβ
  let K : ℝ → ℝ → ℝ := fun u v ↦
    Real.exp (-u - v) * Real.sqrt (u / v) * Real.besselI 1 (2 * Real.sqrt (u * v))
  have hK_eq : ∀ {y s : ℝ}, 0 < y → 0 < s →
      fellerRegularDensity α y x s =
        (fellerBeta α s)⁻¹ * K (y * fellerMu α s) (x / fellerBeta α s) := by
    intro y s hy hs
    have hβs := fellerBeta_pos α hs
    have hμs := fellerMu_pos α hs
    rw [fellerRegularDensity_eq_besselI α hy hx hs]
    dsimp only [K]
    have hneg : -(y * fellerMu α s) - x / fellerBeta α s =
        -y * fellerMu α s - x / fellerBeta α s := by ring
    have hsq1 : (fellerBeta α s)⁻¹ * Real.sqrt (y * fellerMu α s / (x / fellerBeta α s)) =
        Real.sqrt (y * fellerMu α s / (x * fellerBeta α s)) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hβs.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp [hβs.ne', hx.ne']
    have hsq2 : y * fellerMu α s * (x / fellerBeta α s) =
        x * y * fellerMu α s / fellerBeta α s := by ring
    rw [hneg, hsq2]
    calc
      Real.exp (-y * fellerMu α s - x / fellerBeta α s) *
          Real.sqrt (y * fellerMu α s / (x * fellerBeta α s)) *
          Real.besselI 1 (2 * Real.sqrt (x * y * fellerMu α s / fellerBeta α s))
        = Real.exp (-y * fellerMu α s - x / fellerBeta α s) *
            ((fellerBeta α s)⁻¹ * Real.sqrt (y * fellerMu α s / (x / fellerBeta α s))) *
            Real.besselI 1 (2 * Real.sqrt (x * y * fellerMu α s / fellerBeta α s)) := by
          rw [hsq1]
      _ = _ := by ring
  have hderiv_y : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun y' ↦ fellerRegularDensity α y' x t)
        (β₀⁻¹ * μ₀ * (Real.exp (-(y * μ₀) - b) *
          (Real.besselI 0 (2 * Real.sqrt (y * μ₀ * b)) -
            Real.sqrt (y * μ₀ / b) * Real.besselI 1 (2 * Real.sqrt (y * μ₀ * b))))) y := by
    intro y hy
    have h1 : HasDerivAt (fun y' ↦ y' * μ₀) μ₀ y := by
      simpa using (hasDerivAt_id y).mul_const μ₀
    have h2 := ((hasDerivAt_fellerKernel_a (mul_pos hy hμ) hb).comp y h1).const_mul β₀⁻¹
    have heq : (fun y' ↦ β₀⁻¹ * K (y' * μ₀) b) =ᶠ[𝓝 y]
        fun y' ↦ fellerRegularDensity α y' x t := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with y' hy'
      exact (hK_eq hy' ht).symm
    have h3 := h2.congr_of_eventuallyEq heq.symm
    convert h3 using 1
    ring
  have hd1 : deriv (fun y ↦ fellerRegularDensity α y x t) x₀ =
      β₀⁻¹ * μ₀ * (Real.exp (-a - b) * (Real.besselI 0 (2 * Real.sqrt (a * b)) -
        Real.sqrt (a / b) * Real.besselI 1 (2 * Real.sqrt (a * b)))) :=
    (hderiv_y hx₀).deriv
  have hd2 : deriv (deriv (fun y ↦ fellerRegularDensity α y x t)) x₀ =
      β₀⁻¹ * μ₀ ^ 2 * (Real.exp (-a - b) * (-2 * Real.besselI 0 (2 * Real.sqrt (a * b)) +
        (Real.sqrt (b / a) + Real.sqrt (a / b)) * Real.besselI 1 (2 * Real.sqrt (a * b)))) := by
    have h1 : HasDerivAt (fun y' ↦ y' * μ₀) μ₀ x₀ := by
      simpa using (hasDerivAt_id x₀).mul_const μ₀
    have h2 := ((hasDerivAt_fellerKernel_a2 ha hb).comp x₀ h1).const_mul (β₀⁻¹ * μ₀)
    have heq : (fun y ↦ β₀⁻¹ * μ₀ * (Real.exp (-(y * μ₀) - b) *
        (Real.besselI 0 (2 * Real.sqrt (y * μ₀ * b)) -
          Real.sqrt (y * μ₀ / b) * Real.besselI 1 (2 * Real.sqrt (y * μ₀ * b))))) =ᶠ[𝓝 x₀]
        deriv (fun y' ↦ fellerRegularDensity α y' x t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx₀] with y hy
      exact (hderiv_y hy).deriv.symm
    have h3 := h2.congr_of_eventuallyEq heq.symm
    rw [h3.deriv]
    dsimp only [a]
    ring
  have hdt_invβ : HasDerivAt (fun s ↦ (fellerBeta α s)⁻¹) (-(μ₀ / (2 * β₀))) t :=
    hasDerivAt_inv_fellerBeta α ht
  have hdt_μ : HasDerivAt (fellerMu α) (-(μ₀ / (2 * β₀))) t := hasDerivAt_fellerMu α ht
  have hdt_a : HasDerivAt (fun s ↦ x₀ * fellerMu α s) (-(a / (2 * β₀))) t := by
    convert hdt_μ.const_mul x₀ using 1
    dsimp only [a]; ring
  have hdt_b : HasDerivAt (fun s ↦ x / fellerBeta α s) (-(b * μ₀ / 2)) t := by
    have h := hdt_invβ.const_mul x
    have hfun : (fun s ↦ x * (fellerBeta α s)⁻¹) = fun s ↦ x / fellerBeta α s := by
      ext s; rw [div_eq_mul_inv]
    rw [hfun] at h
    convert h using 1
    dsimp only [b]; ring
  have hdt_exp : HasDerivAt (fun s ↦ Real.exp (-(x₀ * fellerMu α s) - x / fellerBeta α s))
      (Real.exp (-a - b) * (a / (2 * β₀) + b * μ₀ / 2)) t := by
    have hexp_in : HasDerivAt (fun s ↦ -(x₀ * fellerMu α s) - x / fellerBeta α s)
        (- -(a / (2 * β₀)) - -(b * μ₀ / 2)) t := hdt_a.neg.sub hdt_b
    convert hexp_in.exp using 1
    dsimp only [a, b, μ₀, β₀]; ring
  have hdt_uv : HasDerivAt (fun s ↦ (x₀ * fellerMu α s) * (x / fellerBeta α s))
      (-(a * b / (2 * β₀)) - a * b * μ₀ / 2) t := by
    convert hdt_a.mul hdt_b using 1
    dsimp only [a, b, μ₀, β₀]; ring
  have hdt_u_div_v : HasDerivAt (fun s ↦ (x₀ * fellerMu α s) / (x / fellerBeta α s))
      (a / b * (μ₀ / 2 - (2 * β₀)⁻¹)) t := by
    convert hdt_a.div hdt_b hb.ne' using 1
    dsimp only [a, b, μ₀, β₀]
    field_simp [hb.ne', hβ.ne']
    ring
  have hdt_sqrt_div : HasDerivAt
      (fun s ↦ Real.sqrt ((x₀ * fellerMu α s) / (x / fellerBeta α s)))
      (Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹)) t := by
    convert hasDerivAt_comp_sqrt hdt_u_div_v (div_pos ha hb).ne' using 1
    have hsq : a / b / Real.sqrt (a / b) = Real.sqrt (a / b) := by
      have hs : Real.sqrt (a / b) ≠ 0 := (Real.sqrt_pos.mpr (div_pos ha hb)).ne'
      rw [div_eq_iff hs, Real.mul_self_sqrt (div_pos ha hb).le]
    change Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹) =
      a / b * (μ₀ / 2 - (2 * β₀)⁻¹) / (2 * Real.sqrt (a / b))
    calc
      Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹)
        = (a / b / Real.sqrt (a / b)) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹) := by rw [hsq]
      _ = _ := by ring
  have hdt_w : HasDerivAt
      (fun s ↦ 2 * Real.sqrt ((x₀ * fellerMu α s) * (x / fellerBeta α s)))
      (-(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2))) t := by
    convert (hasDerivAt_comp_sqrt hdt_uv (mul_pos ha hb).ne').const_mul 2 using 1
    have hsq : a * b / Real.sqrt (a * b) = Real.sqrt (a * b) := by
      have hs : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
      rw [div_eq_iff hs, Real.mul_self_sqrt (mul_pos ha hb).le]
    change -(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2)) =
      2 * ((-(a * b / (2 * β₀)) - a * b * μ₀ / 2) / (2 * Real.sqrt (a * b)))
    calc
      -(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2))
        = -(a * b / Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2)) := by rw [hsq]
      _ = _ := by field_simp [hβ.ne']; ring
  have hw_pos : 0 < 2 * Real.sqrt (a * b) := by positivity
  have hdt_I1 : HasDerivAt
      (fun s ↦ Real.besselI 1 (2 * Real.sqrt ((x₀ * fellerMu α s) * (x / fellerBeta α s))))
      ((Real.besselI 0 (2 * Real.sqrt (a * b)) -
          Real.besselI 1 (2 * Real.sqrt (a * b)) / (2 * Real.sqrt (a * b))) *
        -(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2))) t :=
    (hasDerivAt_besselI_one hw_pos).comp t hdt_w
  have hdt_K : HasDerivAt (fun s ↦ K (x₀ * fellerMu α s) (x / fellerBeta α s))
      ((Real.exp (-a - b) * (a / (2 * β₀) + b * μ₀ / 2) * Real.sqrt (a / b) +
          Real.exp (-a - b) * (Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹))) *
          Real.besselI 1 (2 * Real.sqrt (a * b)) +
        Real.exp (-a - b) * Real.sqrt (a / b) *
          ((Real.besselI 0 (2 * Real.sqrt (a * b)) -
            Real.besselI 1 (2 * Real.sqrt (a * b)) / (2 * Real.sqrt (a * b))) *
            -(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2)))) t := by
    convert (hdt_exp.mul hdt_sqrt_div).mul hdt_I1 using 1
  have hdt_f_aux : HasDerivAt
      (fun s ↦ (fellerBeta α s)⁻¹ * K (x₀ * fellerMu α s) (x / fellerBeta α s))
      (-(μ₀ / (2 * β₀)) * K a b +
        β₀⁻¹ * ((Real.exp (-a - b) * (a / (2 * β₀) + b * μ₀ / 2) * Real.sqrt (a / b) +
            Real.exp (-a - b) * (Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹))) *
            Real.besselI 1 (2 * Real.sqrt (a * b)) +
          Real.exp (-a - b) * Real.sqrt (a / b) *
            ((Real.besselI 0 (2 * Real.sqrt (a * b)) -
              Real.besselI 1 (2 * Real.sqrt (a * b)) / (2 * Real.sqrt (a * b))) *
              -(Real.sqrt (a * b) * ((2 * β₀)⁻¹ + μ₀ / 2))))) t := by
    convert hdt_invβ.mul hdt_K using 1
  have heq_t : (fun s ↦ (fellerBeta α s)⁻¹ * K (x₀ * fellerMu α s) (x / fellerBeta α s)) =ᶠ[𝓝 t]
      fun s ↦ fellerRegularDensity α x₀ x s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hK_eq hx₀ hs).symm
  have hdt_f := hdt_f_aux.congr_of_eventuallyEq heq_t.symm
  rw [hdt_f.deriv, fellerDiffGenerator_def, hd1, hd2]
  have hα_rel : 2 * α = μ₀ - β₀⁻¹ := (fellerMu_sub_inv_fellerBeta α ht).symm
  have hα_eq : α = (μ₀ - β₀⁻¹) / 2 := by linarith
  have hμ_ne : μ₀ ≠ 0 := hμ.ne'
  have hβ_ne : β₀ ≠ 0 := hβ.ne'
  have hx₀_eq : x₀ = a / μ₀ := by
    rw [eq_div_iff hμ_ne]
  have hs_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have hsq_b : Real.sqrt (b / a) = Real.sqrt (a * b) / a := by
    rw [eq_div_iff ha.ne']
    have h1 : Real.sqrt (b / a) * Real.sqrt (a ^ 2) = Real.sqrt (a * b) := by
      rw [← Real.sqrt_mul (div_pos hb ha).le]
      congr 1
      field_simp [ha.ne']
    rwa [Real.sqrt_sq ha.le] at h1
  have hsq_a : Real.sqrt (a / b) = a / Real.sqrt (a * b) := by
    rw [eq_div_iff hs_ne, ← Real.sqrt_mul (div_pos ha hb).le]
    have : a / b * (a * b) = a ^ 2 := by field_simp [hb.ne']
    rw [this, Real.sqrt_sq ha.le]
  have hsq_sq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  let E : ℝ := Real.exp (-a - b)
  let I0 : ℝ := Real.besselI 0 (2 * Real.sqrt (a * b))
  let I1 : ℝ := Real.besselI 1 (2 * Real.sqrt (a * b))
  let S : ℝ := Real.sqrt (a * b)
  change -(μ₀ / (2 * β₀)) * (E * Real.sqrt (a / b) * I1) +
      β₀⁻¹ * ((E * (a / (2 * β₀) + b * μ₀ / 2) * Real.sqrt (a / b) +
          E * (Real.sqrt (a / b) / 2 * (μ₀ / 2 - (2 * β₀)⁻¹))) * I1 +
        E * Real.sqrt (a / b) * ((I0 - I1 / (2 * S)) * -(S * ((2 * β₀)⁻¹ + μ₀ / 2)))) =
    (1 / 2) * x₀ *
        (β₀⁻¹ * μ₀ ^ 2 * (E * (-2 * I0 + (Real.sqrt (b / a) + Real.sqrt (a / b)) * I1))) +
      α * x₀ * (β₀⁻¹ * μ₀ * (E * (I0 - Real.sqrt (a / b) * I1)))
  rw [hα_eq, hx₀_eq, hsq_b, hsq_a]
  change -(μ₀ / (2 * β₀)) * (E * (a / S) * I1) +
      β₀⁻¹ * ((E * (a / (2 * β₀) + b * μ₀ / 2) * (a / S) +
          E * (a / S / 2 * (μ₀ / 2 - (2 * β₀)⁻¹))) * I1 +
        E * (a / S) * ((I0 - I1 / (2 * S)) * -(S * ((2 * β₀)⁻¹ + μ₀ / 2)))) =
    (1 / 2) * (a / μ₀) * (β₀⁻¹ * μ₀ ^ 2 * (E * (-2 * I0 + (S / a + a / S) * I1))) +
      (μ₀ - β₀⁻¹) / 2 * (a / μ₀) * (β₀⁻¹ * μ₀ * (E * (I0 - a / S * I1)))
  have hS_ne : S ≠ 0 := hs_ne
  have hS_sq : S ^ 2 = a * b := hsq_sq
  have hb_sub : b = S ^ 2 / a := by
    rw [hS_sq]
    field_simp [ha.ne']
  rw [hb_sub]
  field_simp [hμ_ne, hβ_ne, hS_ne, ha.ne']
  ring

/-- Forward Kolmogorov (Fokker-Planck) PDE for `fellerRegularDensity`: for all $x_0, x, t > 0$,
$$\frac{\partial}{\partial t} f(x_0, x; t) =
\frac{\partial^2}{\partial x^2}\!\left(\frac{1}{2} x f(x_0, x; t)\right) -
\frac{\partial}{\partial x}\!\left(\alpha x f(x_0, x; t)\right).$$ -/
theorem fellerRegularDensity_kolmogorov_forward (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    deriv (fun s ↦ fellerRegularDensity α x₀ x s) t =
      deriv (deriv (fun y ↦ (1 / 2) * y * fellerRegularDensity α x₀ y t)) x -
        deriv (fun y ↦ α * y * fellerRegularDensity α x₀ y t) x := by
  have hadj : ∀ {y s : ℝ}, 0 < y → 0 < s →
      y * fellerRegularDensity α x₀ y s = x₀ * fellerRegularDensity (-α) y x₀ s := by
    intro y s hy hs
    have hμs := fellerMu_pos α hs
    have hβs := fellerBeta_pos α hs
    have hβneg : fellerBeta (-α) s = (fellerMu α s)⁻¹ := fellerBeta_neg_eq_inv_fellerMu α hs
    have hμneg : fellerMu (-α) s = (fellerBeta α s)⁻¹ := by
      have h := fellerBeta_neg_eq_inv_fellerMu (-α) hs
      rw [neg_neg] at h
      rw [h, inv_inv]
    rw [fellerRegularDensity_eq_besselI α hx₀ hy hs,
      fellerRegularDensity_eq_besselI (-α) hy hx₀ hs, hβneg, hμneg]
    have hexp : -y * (fellerBeta α s)⁻¹ - x₀ / (fellerMu α s)⁻¹ =
        -x₀ * fellerMu α s - y / fellerBeta α s := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    have harg : x₀ * y * (fellerBeta α s)⁻¹ / (fellerMu α s)⁻¹ =
        y * x₀ * fellerMu α s / fellerBeta α s := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    have hsq : x₀ * Real.sqrt (y * (fellerBeta α s)⁻¹ / (x₀ * (fellerMu α s)⁻¹)) =
        y * Real.sqrt (x₀ * fellerMu α s / (y * fellerBeta α s)) := by
      have h1 : Real.sqrt (x₀ ^ 2) * Real.sqrt (y * (fellerBeta α s)⁻¹ / (x₀ * (fellerMu α s)⁻¹)) =
          Real.sqrt (y ^ 2) * Real.sqrt (x₀ * fellerMu α s / (y * fellerBeta α s)) := by
        rw [← Real.sqrt_mul (sq_nonneg x₀), ← Real.sqrt_mul (sq_nonneg y)]
        congr 1
        field_simp [hx₀.ne', hy.ne', hμs.ne', hβs.ne']
      rwa [Real.sqrt_sq hx₀.le, Real.sqrt_sq hy.le] at h1
    rw [hexp, harg]
    calc
      y * (Real.exp (-x₀ * fellerMu α s - y / fellerBeta α s) *
          Real.sqrt (x₀ * fellerMu α s / (y * fellerBeta α s)) *
          Real.besselI 1 (2 * Real.sqrt (y * x₀ * fellerMu α s / fellerBeta α s)))
        = Real.exp (-x₀ * fellerMu α s - y / fellerBeta α s) *
            (y * Real.sqrt (x₀ * fellerMu α s / (y * fellerBeta α s))) *
            Real.besselI 1 (2 * Real.sqrt (y * x₀ * fellerMu α s / fellerBeta α s)) := by ring
      _ = Real.exp (-x₀ * fellerMu α s - y / fellerBeta α s) *
            (x₀ * Real.sqrt (y * (fellerBeta α s)⁻¹ / (x₀ * (fellerMu α s)⁻¹))) *
            Real.besselI 1 (2 * Real.sqrt (y * x₀ * fellerMu α s / fellerBeta α s)) := by
          rw [hsq]
      _ = _ := by ring
  have heq_t : (fun s ↦ fellerRegularDensity α x₀ x s) =ᶠ[𝓝 t]
      fun s ↦ (x₀ / x) * fellerRegularDensity (-α) x x₀ s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have h := hadj hx hs
    rw [div_mul_eq_mul_div, eq_div_iff hx.ne', mul_comm]
    exact h
  have hdt : deriv (fun s ↦ fellerRegularDensity α x₀ x s) t =
      (x₀ / x) * deriv (fun s ↦ fellerRegularDensity (-α) x x₀ s) t := by
    rw [heq_t.deriv_eq, deriv_const_mul_field]
  have heq_y1 : (fun y ↦ α * y * fellerRegularDensity α x₀ y t) =ᶠ[𝓝 x]
      fun y ↦ (α * x₀) * fellerRegularDensity (-α) y x₀ t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [mul_assoc, hadj hy ht]
    ring
  have hdy1 : deriv (fun y ↦ α * y * fellerRegularDensity α x₀ y t) x =
      (α * x₀) * deriv (fun y ↦ fellerRegularDensity (-α) y x₀ t) x := by
    rw [heq_y1.deriv_eq, deriv_const_mul_field]
  have heq_dy2 : deriv (fun y ↦ (1 / 2) * y * fellerRegularDensity α x₀ y t) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 2) * x₀) * deriv (fun z ↦ fellerRegularDensity (-α) z x₀ t) y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hloc : (fun z ↦ (1 / 2) * z * fellerRegularDensity α x₀ z t) =ᶠ[𝓝 y]
        fun z ↦ ((1 / 2) * x₀) * fellerRegularDensity (-α) z x₀ t := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      rw [mul_assoc, hadj hz ht]
      ring
    rw [hloc.deriv_eq, deriv_const_mul_field]
  have hdy2 : deriv (deriv (fun y ↦ (1 / 2) * y * fellerRegularDensity α x₀ y t)) x =
      ((1 / 2) * x₀) * deriv (deriv (fun y ↦ fellerRegularDensity (-α) y x₀ t)) x := by
    rw [heq_dy2.deriv_eq, deriv_const_mul_field]
  rw [hdt, hdy1, hdy2, fellerRegularDensity_kolmogorov_backward (-α) hx hx₀ ht,
    fellerDiffGenerator_def]
  field_simp [hx.ne']
  ring

end Papers.arxiv_2504_19428
