module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12112.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.StarConvex

/-!
# Contour Integral Proof of the Hansen–Tong Representation for $\mathrm{Re}(z) \le 1/2$

This module formalizes the five-piece closed contour integral argument establishing
$\tilde{G}_\sigma(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$ for $\mathrm{Re}(y) \le 0$
and hence $1 / \Gamma(z) = G_\sigma(z) / \pi$ for $\mathrm{Re}(z) \le 1/2$.

For $\sigma, T > 0$ and $R = \sqrt{\sigma^2 + T^2}$, $\Theta = \arccos(\sigma / R)$, the contour
consists of the vertical segment $AB$ along $\mathrm{Re}(w) = \sigma$ from $\sigma - iT$ to
$\sigma + iT$, the circular arc $BC$ of radius $R$ from $\Theta$ to $\pi/2$, the imaginary-axis
segments $CD$ from $iR$ to $0$ and $DE$ from $0$ to $-iR$, and the circular arc $EA$ from
$-\pi/2$ to $-\Theta$. Since the closed contour passes through $w = 0$ along the imaginary axis,
where $w \mapsto w^{-y}$ is not complex differentiable at $w = 0$ for general
$\mathrm{Re}(y) \le 0$, `contour_sum_eq_zero` shifts the imaginary-axis piece right to
$\mathrm{Re}(w) = \varepsilon \in (0, \sigma)$ inside the convex open right half-plane
$\{\mathrm{Re}(w) > 0\}$, applies Cauchy's integral theorem, and passes to the limit
$\varepsilon \to 0^+$ by dominated convergence. We then bound the arcs $BC$ and $EA$ as
$T \to \infty$, evaluate $CD$ and $DE$ in terms of the incomplete Gamma integral by substituting
$v = r^2$, and deduce the identity for $1 / \Gamma(z)$ via Euler's reflection formula.

## Main declarations

* `Papers.arxiv_2506_12112.pieceAB`, `pieceBC`, `pieceCD`, `pieceDE`, `pieceEA`: the five
  contour piece integrals and their `_def` unfolding lemmas.
* `Papers.arxiv_2506_12112.contour_sum_eq_zero`: vanishing of the five-piece contour sum for
  $\sigma, T > 0$ and $\mathrm{Re}(y) \le 0$.
* `Papers.arxiv_2506_12112.norm_pieceBC_le`, `norm_pieceEA_le`, `tendsto_pieceBC_zero`,
  `tendsto_pieceEA_zero`: upper bounds and vanishing as $T \to \infty$ for the circular arcs.
* `Papers.arxiv_2506_12112.pieceCD_eq`, `pieceDE_eq`, `tendsto_pieceCD`, `tendsto_pieceDE`:
  evaluation via $v = r^2$ and Gamma limits as $T \to \infty$ for the imaginary-axis pieces.
* `Papers.arxiv_2506_12112.Gtilde_eq_cos_mul_Gamma_of_re_nonpos`: identity
  $\tilde{G}_\sigma(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$ for
  $\mathrm{Re}(y) \le 0$.
* `Papers.arxiv_2506_12112.inv_Gamma_eq_G_div_pi_of_re_le_half`: identity
  $1 / \Gamma(z) = G_\sigma(z) / \pi$ for $\mathrm{Re}(z) \le 1/2$.

## Source correspondence

* `RecipGamma.tex`:
  - `\label{fig:contour2}`: the five-piece contour definitions `pieceAB`–`pieceEA` and
    `contour_sum_eq_zero`.
  - Proof of `\label{Theorem:NewRecipGammaIntegralExp}` for $\mathrm{Re}(z) \le 1/2$:
    `norm_pieceBC_le`, `norm_pieceEA_le`, `tendsto_pieceBC_zero`, `tendsto_pieceEA_zero`,
    `pieceCD_eq`, `pieceDE_eq`, `tendsto_pieceCD`, `tendsto_pieceDE`,
    `Gtilde_eq_cos_mul_Gamma_of_re_nonpos`, and `inv_Gamma_eq_G_div_pi_of_re_le_half`.

## Formalization Notes

* In the arc estimate for $I_{BC}$, `RecipGamma.tex` (`arXiv:2506.12112`) writes
  $|e^{-i\theta y}| \le 1$, which holds when $y \in \mathbb{R}$ but in general equals
  $e^{\theta\,\mathrm{Im}(y)} \le e^{|\mathrm{Im}(y)| \pi / 2}$; `norm_pieceBC_le` and
  `norm_pieceEA_le` include this sharp factor.
* In the substitution $v = r^2$ for $I_{CD}$ and $I_{DE}$ in `RecipGamma.tex` (`arXiv:2506.12112`),
  the display for $I_{CD}$ retains the upper limit $R$ instead of $R^2 = \sigma^2 + T^2$, and the
  intermediate display for $I_{DE}$ writes $\int_0^R r^{-y} e^{-r^2}\,\tfrac{1}{2}\,\mathrm{d}r$
  with an extra $1/2$ factor in the $r$-integral and upper limit $R$ instead of substituting
  $v = r^2$ on $[0, R^2]$; `pieceCD_eq` and `pieceDE_eq` record the exact substituted integral over
  $[0, \sigma^2 + T^2]$.
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

/-! ### Contour piece definitions -/

/-- Contour integral along the vertical segment $AB$ from $\sigma - iT$ to $\sigma + iT$. -/
noncomputable def pieceAB (σ T : ℝ) (y : ℂ) : ℂ :=
  ∫ t in -T..T,
    Complex.I * (((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2))

/-- Unfolding identity for `pieceAB`. -/
theorem pieceAB_def (σ T : ℝ) (y : ℂ) :
    pieceAB σ T y =
      ∫ t in -T..T,
        Complex.I *
          (((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  rfl

/-- Contour integral along the circular arc $BC$ of radius $\sqrt{\sigma^2 + T^2}$ from
$\Theta = \arccos(\sigma / \sqrt{\sigma^2 + T^2})$ to $\pi / 2$. -/
noncomputable def pieceBC (σ T : ℝ) (y : ℂ) : ℂ :=
  ∫ θ in Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))..(Real.pi / 2),
    Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
      (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ (-y) *
        Complex.exp (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ 2))

/-- Unfolding identity for `pieceBC`. -/
theorem pieceBC_def (σ T : ℝ) (y : ℂ) :
    pieceBC σ T y =
      ∫ θ in Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))..(Real.pi / 2),
        Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
          (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ (-y) *
            Complex.exp (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ 2)) := by
  rfl

/-- Contour integral along the positive imaginary-axis segment $CD$ from $i\sqrt{\sigma^2 + T^2}$
to $0$. -/
noncomputable def pieceCD (σ T : ℝ) (y : ℂ) : ℂ :=
  ∫ r in Real.sqrt (σ ^ 2 + T ^ 2)..0,
    Complex.I * (((r : ℂ) * Complex.I) ^ (-y) * Complex.exp (((r : ℂ) * Complex.I) ^ 2))

/-- Unfolding identity for `pieceCD`. -/
theorem pieceCD_def (σ T : ℝ) (y : ℂ) :
    pieceCD σ T y =
      ∫ r in Real.sqrt (σ ^ 2 + T ^ 2)..0,
        Complex.I * (((r : ℂ) * Complex.I) ^ (-y) * Complex.exp (((r : ℂ) * Complex.I) ^ 2)) := by
  rfl

/-- Contour integral along the negative imaginary-axis segment $DE$ from $0$ to
$-i\sqrt{\sigma^2 + T^2}$. -/
noncomputable def pieceDE (σ T : ℝ) (y : ℂ) : ℂ :=
  ∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2),
    (-Complex.I) * (((-(r : ℂ)) * Complex.I) ^ (-y) * Complex.exp (((-(r : ℂ)) * Complex.I) ^ 2))

/-- Unfolding identity for `pieceDE`. -/
theorem pieceDE_def (σ T : ℝ) (y : ℂ) :
    pieceDE σ T y =
      ∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2),
        (-Complex.I) *
          (((-(r : ℂ)) * Complex.I) ^ (-y) * Complex.exp (((-(r : ℂ)) * Complex.I) ^ 2)) := by
  rfl

/-- Contour integral along the circular arc $EA$ of radius $\sqrt{\sigma^2 + T^2}$ from
$-\pi / 2$ to $-\Theta = -\arccos(\sigma / \sqrt{\sigma^2 + T^2})$. -/
noncomputable def pieceEA (σ T : ℝ) (y : ℂ) : ℂ :=
  ∫ θ in -(Real.pi / 2)..(-Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))),
    Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
      (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ (-y) *
        Complex.exp (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ 2))

/-- Unfolding identity for `pieceEA`. -/
theorem pieceEA_def (σ T : ℝ) (y : ℂ) :
    pieceEA σ T y =
      ∫ θ in -(Real.pi / 2)..(-Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))),
        Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
          (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ (-y) *
            Complex.exp (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ 2)) := by
  rfl

/-! ### Cauchy's theorem on the $\varepsilon$-shifted contour and $\varepsilon \to 0^+$ limit -/

private noncomputable def integrand (y w : ℂ) : ℂ :=
  w ^ (-y) * Complex.exp (w ^ 2)

private lemma differentiableOn_integrand (y : ℂ) :
    DifferentiableOn ℂ (integrand y) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw_slit : w ∈ Complex.slitPlane := Or.inl hw
  exact ((differentiableAt_id.cpow_const hw_slit).mul
    (differentiableAt_id.pow 2).cexp).differentiableWithinAt

private lemma continuousOn_arcIntegrand {R : ℝ} (hR : 0 < R) (y : ℂ) :
    ContinuousOn
      (fun θ : ℝ ↦
        Complex.I * circleMap 0 R θ * integrand y (circleMap 0 R θ))
      (Icc (-(π / 2)) (π / 2)) := by
  have hcircle : Continuous fun θ : ℝ ↦ circleMap 0 R θ := continuous_circleMap 0 R
  refine (continuous_const.mul hcircle).continuousOn.mul ?_
  refine ContinuousOn.mul ?_ ((hcircle.pow 2).cexp.continuousOn)
  intro θ hθ
  have hslit : circleMap 0 R θ ∈ Complex.slitPlane := by
    rcases hθ.1.eq_or_lt with hlo | hlo
    · right
      rw [← hlo, circleMap_zero_im, Real.sin_neg, Real.sin_pi_div_two]
      linarith
    rcases hθ.2.eq_or_lt with rfl | hhi
    · right
      rw [circleMap_zero_im, Real.sin_pi_div_two]
      linarith
    · left
      rw [circleMap_zero_re]
      exact mul_pos hR (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩)
  exact ((continuousAt_cpow_const hslit).comp hcircle.continuousAt).continuousWithinAt

private lemma circleMap_arc_re_pos {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < (circleMap 0 R θ).re := by
  rw [circleMap_zero_re]
  exact mul_pos hR (Real.cos_pos_of_mem_Ioo hθ)

private lemma sin_arccos_div_sqrt {x R : ℝ} (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    Real.sin (Real.arccos (x / R)) = Real.sqrt (R ^ 2 - x ^ 2) / R := by
  rw [Real.sin_arccos]
  have h1 : 1 - (x / R) ^ 2 = (R ^ 2 - x ^ 2) / R ^ 2 := by field_simp [hR.ne']
  rw [h1, Real.sqrt_div (sub_nonneg.mpr (pow_le_pow_left₀ hx0 hxR 2)), Real.sqrt_sq hR.le]

private lemma circleMap_arccos_eq {x R : ℝ} (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    circleMap 0 R (Real.arccos (x / R)) =
      (x : ℂ) + (Real.sqrt (R ^ 2 - x ^ 2) : ℂ) * Complex.I := by
  have hx_le_one : x / R ≤ 1 := (div_le_one hR).mpr hxR
  have hx_ge_neg : -1 ≤ x / R := by linarith [div_nonneg hx0 hR.le]
  apply Complex.ext
  · rw [circleMap_zero_re, Real.cos_arccos hx_ge_neg hx_le_one]
    simp [mul_div_cancel₀ _ hR.ne']
  · rw [circleMap_zero_im, sin_arccos_div_sqrt hR hx0 hxR]
    simp [mul_div_cancel₀ _ hR.ne']

private lemma circleMap_neg_arccos_eq {x R : ℝ} (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    circleMap 0 R (-Real.arccos (x / R)) =
      (x : ℂ) - (Real.sqrt (R ^ 2 - x ^ 2) : ℂ) * Complex.I := by
  have hx_le_one : x / R ≤ 1 := (div_le_one hR).mpr hxR
  have hx_ge_neg : -1 ≤ x / R := by linarith [div_nonneg hx0 hR.le]
  apply Complex.ext
  · rw [circleMap_zero_re, Real.cos_neg, Real.cos_arccos hx_ge_neg hx_le_one]
    simp [mul_div_cancel₀ _ hR.ne']
  · rw [circleMap_zero_im, Real.sin_neg, sin_arccos_div_sqrt hR hx0 hxR]
    simp [mul_div_cancel₀ _ hR.ne']

private lemma intervalIntegrable_deriv_smul_integrand {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcd : ContDiff ℝ 1 c) (hcΩ : ∀ t ∈ Icc a b, 0 < (c t).re) (y : ℂ) :
    IntervalIntegrable (fun t ↦ deriv c t • integrand y (c t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine (hcd.continuous_deriv le_rfl).continuousOn.smul fun t ht ↦ ?_
  have hmem : c t ∈ {w : ℂ | 0 < w.re} := hcΩ t ht
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff := ((differentiableOn_integrand y) (c t) hmem).continuousWithinAt
  exact (hdiff.continuousAt (hopen.mem_nhds hmem)).comp
    hcd.continuous.continuousAt |>.continuousWithinAt

private lemma intervalIntegrable_ite_le {γ δ : ℝ → ℂ} {a b c : ℝ} {y : ℂ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : IntervalIntegrable (fun t ↦ deriv γ t • integrand y (γ t)) volume a b)
    (hδ : IntervalIntegrable (fun t ↦ deriv δ t • integrand y (δ t)) volume b c) :
    IntervalIntegrable
      (fun t ↦ deriv (fun s ↦ if s ≤ b then γ s else δ s) t •
        integrand y (if t ≤ b then γ t else δ t)) volume a c := by
  let η : ℝ → ℂ := fun s ↦ if s ≤ b then γ s else δ s
  have hη1 : EqOn η γ (uIoo a b) := fun t ht ↦ by
    rw [uIoo_of_le hab] at ht
    simp [η, ht.2.le]
  have hη2 : EqOn η δ (uIoo b c) := fun t ht ↦ by
    rw [uIoo_of_le hbc] at ht
    simp [η, not_le_of_gt ht.1]
  have hd1 : EqOn (deriv η) (deriv γ) (uIoo a b) :=
    hη1.deriv (by rw [uIoo_of_le hab]; exact isOpen_Ioo)
  have hd2 : EqOn (deriv η) (deriv δ) (uIoo b c) :=
    hη2.deriv (by rw [uIoo_of_le hbc]; exact isOpen_Ioo)
  exact (hγ.congr_uIoo fun t ht ↦
      Eq.symm (by change deriv η t • integrand y (η t) = _; rw [hd1 ht, hη1 ht])).trans
    (hδ.congr_uIoo fun t ht ↦
      Eq.symm (by change deriv η t • integrand y (η t) = _; rw [hd2 ht, hη2 ht]))

private lemma integral_arc_affine (R a b c d₁ d₂ : ℝ) (f : ℂ → ℂ) :
    ∫ t in d₁..d₂,
        deriv (fun s : ℝ ↦ circleMap 0 R (a + b * (s - c))) t •
          f (circleMap 0 R (a + b * (t - c))) =
      ∫ θ in (a + b * (d₁ - c))..(a + b * (d₂ - c)),
        Complex.I * circleMap 0 R θ * f (circleMap 0 R θ) := by
  have hderiv : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ circleMap 0 R (a + b * (s - c))) t =
        (b : ℂ) * (Complex.I * circleMap 0 R (a + b * (t - c))) := by
    intro t
    have haff : HasDerivAt (fun s : ℝ ↦ a + b * (s - c)) b t := by
      simpa using (((hasDerivAt_id t).sub_const c).const_mul b).const_add a
    have hc : HasDerivAt (fun s : ℝ ↦ circleMap 0 R (a + b * (s - c)))
        (b • (circleMap 0 R (a + b * (t - c)) * Complex.I)) t := by
      have hc0 := HasDerivAt.scomp (𝕜' := ℝ) (F := ℂ) t
        (hasDerivAt_circleMap 0 R (a + b * (t - c))) haff
      exact hc0
    rw [hc.deriv, Complex.real_smul]
    ring
  have heq :
      (fun t : ℝ ↦
          deriv (fun s : ℝ ↦ circleMap 0 R (a + b * (s - c))) t •
            f (circleMap 0 R (a + b * (t - c)))) =
        fun t : ℝ ↦
          b • (Complex.I * circleMap 0 R ((a - b * c) + b * t) *
            f (circleMap 0 R ((a - b * c) + b * t))) := by
    ext t
    rw [hderiv t, smul_eq_mul, Complex.real_smul]
    have harg : a + b * (t - c) = (a - b * c) + b * t := by ring
    rw [harg]
    ring
  rw [heq, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul
      (fun θ ↦ Complex.I * circleMap 0 R θ * f (circleMap 0 R θ)) b (a - b * c)]
  congr 1 <;> ring

private lemma integral_vert_affine (x a b c d₁ d₂ : ℝ) (f : ℂ → ℂ) :
    ∫ t in d₁..d₂,
        deriv (fun s : ℝ ↦ (x : ℂ) + ((a + b * (s - c) : ℝ) : ℂ) * Complex.I) t •
          f ((x : ℂ) + ((a + b * (t - c) : ℝ) : ℂ) * Complex.I) =
      ∫ s in (a + b * (d₁ - c))..(a + b * (d₂ - c)),
        Complex.I * f ((x : ℂ) + (s : ℂ) * Complex.I) := by
  have hderiv : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ (x : ℂ) + ((a + b * (s - c) : ℝ) : ℂ) * Complex.I) t =
        (b : ℂ) * Complex.I := by
    intro t
    have haff : HasDerivAt (fun s : ℝ ↦ a + b * (s - c)) b t := by
      simpa using (((hasDerivAt_id t).sub_const c).const_mul b).const_add a
    have hc : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + ((a + b * (s - c) : ℝ) : ℂ) * Complex.I)
        ((b : ℂ) * Complex.I) t := by
      simpa using ((haff.ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
    exact hc.deriv
  have heq :
      (fun t : ℝ ↦
          deriv (fun s : ℝ ↦ (x : ℂ) + ((a + b * (s - c) : ℝ) : ℂ) * Complex.I) t •
            f ((x : ℂ) + ((a + b * (t - c) : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          b • (Complex.I * f ((x : ℂ) + (((a - b * c) + b * t : ℝ) : ℂ) * Complex.I)) := by
    ext t
    rw [hderiv t, smul_eq_mul, Complex.real_smul]
    have harg : a + b * (t - c) = (a - b * c) + b * t := by ring
    rw [harg]
    ring
  rw [heq, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul
      (fun s : ℝ ↦ Complex.I * f ((x : ℂ) + (s : ℂ) * Complex.I)) b (a - b * c)]
  congr 1 <;> ring

private lemma contour_eps_sum_eq_zero {σ T ε : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (hε0 : 0 < ε) (hεσ : ε < σ) (y : ℂ) :
    pieceAB σ T y +
      (∫ θ in Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))..
          Real.arccos (ε / Real.sqrt (σ ^ 2 + T ^ 2)),
        Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
          integrand y (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ)) +
      (-∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
        Complex.I * integrand y ((ε : ℂ) + (r : ℂ) * Complex.I)) +
      (∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
        (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I)) +
      (∫ θ in (-Real.arccos (ε / Real.sqrt (σ ^ 2 + T ^ 2)))..
          (-Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))),
        Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
          integrand y (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ)) = 0 := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  let Θ_ε : ℝ := Real.arccos (ε / R)
  let S_ε : ℝ := Real.sqrt (R ^ 2 - ε ^ 2)
  have hR_sq : R ^ 2 = σ ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hσR_lt : σ / R < 1 := by rw [div_lt_one hR_pos]; nlinarith [sq_nonneg σ, sq_nonneg T]
  have hεR_lt : ε / R < σ / R := div_lt_div_of_pos_right hεσ hR_pos
  have hΘ_pos : 0 < Θ := Real.arccos_pos.mpr hσR_lt
  have hΘ_lt : Θ < Θ_ε :=
    Real.arccos_lt_arccos (by linarith [div_nonneg hε0.le hR_pos.le]) hεR_lt hσR_lt.le
  have hΘε_lt : Θ_ε < π / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hε0 hR_pos)
  have hε_le_R : ε ≤ R := ((div_lt_one hR_pos).mp (hεR_lt.trans hσR_lt)).le
  have hσ_le_R : σ ≤ R := ((div_lt_one hR_pos).mp hσR_lt).le
  have hSσ : Real.sqrt (R ^ 2 - σ ^ 2) = T := by
    rw [hR_sq]; simp [add_sub_cancel_left, Real.sqrt_sq hT.le]
  let γ1 : ℝ → ℂ := fun t ↦ (σ : ℂ) + ((-T + 2 * T * (t - 0) : ℝ) : ℂ) * Complex.I
  let γ2 : ℝ → ℂ := fun t ↦ circleMap 0 R (Θ + (Θ_ε - Θ) * (t - 1))
  let γ3 : ℝ → ℂ := fun t ↦ (ε : ℂ) + ((S_ε + (-2 * S_ε) * (t - 2) : ℝ) : ℂ) * Complex.I
  let γ4 : ℝ → ℂ := fun t ↦ circleMap 0 R (-Θ_ε + (Θ_ε - Θ) * (t - 3))
  let γ12 : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ1 t else γ2 t
  let γ34 : ℝ → ℂ := fun t ↦ if t ≤ 3 then γ3 t else γ4 t
  let γ : ℝ → ℂ := fun t ↦ if t ≤ 2 then γ12 t else γ34 t
  have hB : γ1 1 = γ2 1 := by
    dsimp only [γ1, γ2]
    rw [sub_self, mul_zero, add_zero, sub_zero, mul_one, show (-T + 2 * T : ℝ) = T by ring,
      ← hSσ, ← circleMap_arccos_eq hR_pos hσ.le hσ_le_R]
  have hC : γ2 2 = γ3 2 := by
    dsimp only [γ2, γ3]
    rw [show Θ + (Θ_ε - Θ) * ((2 : ℝ) - 1) = Θ_ε by ring,
      show S_ε + (-2 * S_ε) * ((2 : ℝ) - 2) = S_ε by ring]
    exact circleMap_arccos_eq hR_pos hε0.le hε_le_R
  have hE : γ3 3 = γ4 3 := by
    dsimp only [γ3, γ4]
    rw [show S_ε + (-2 * S_ε) * ((3 : ℝ) - 2) = -S_ε by ring,
      show -Θ_ε + (Θ_ε - Θ) * ((3 : ℝ) - 3) = -Θ_ε by ring,
      circleMap_neg_arccos_eq hR_pos hε0.le hε_le_R]
    simp [S_ε, sub_eq_add_neg, neg_mul]
  have hA : γ1 0 = γ4 4 := by
    dsimp only [γ1, γ4]
    rw [sub_self, mul_zero, add_zero, show -Θ_ε + (Θ_ε - Θ) * ((4 : ℝ) - 3) = -Θ by ring,
      circleMap_neg_arccos_eq hR_pos hσ.le hσ_le_R, hSσ]
    simp [sub_eq_add_neg, neg_mul]
  have h1_cd : ContDiff ℝ 1 γ1 := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
      contDiff_const)
  have h2_cd : ContDiff ℝ 1 γ2 := (contDiff_circleMap 0 R).comp
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have h3_cd : ContDiff ℝ 1 γ3 := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
      contDiff_const)
  have h4_cd : ContDiff ℝ 1 γ4 := (contDiff_circleMap 0 R).comp
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hC12 : γ12 2 = γ34 2 := by
    dsimp only [γ12, γ34]
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ≤ 1),
      ite_eq_left (by norm_num : (2 : ℝ) ≤ 3), hC]
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 4 :=
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn h1_cd.contDiffOn).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn h2_cd.contDiffOn) (by norm_num) (by norm_num) hB).if_le
      ((TauCeti.IsPiecewiseC1On.of_contDiffOn h3_cd.contDiffOn).if_le
        (TauCeti.IsPiecewiseC1On.of_contDiffOn h4_cd.contDiffOn) (by norm_num) (by norm_num) hE)
      (by norm_num) (by norm_num) hC12
  have h2_re : ∀ t ∈ Icc (1 : ℝ) 2, 0 < (γ2 t).re := fun t ht ↦ by
    have h1 : 0 ≤ (Θ_ε - Θ) * (t - 1) :=
      mul_nonneg (sub_nonneg.mpr hΘ_lt.le) (by linarith [ht.1])
    have h2 : (Θ_ε - Θ) * (t - 1) ≤ Θ_ε - Θ :=
      mul_le_of_le_one_right (sub_nonneg.mpr hΘ_lt.le) (by linarith [ht.2])
    exact circleMap_arc_re_pos hR_pos
      ⟨by linarith [Real.pi_pos, hΘ_pos, h1], by linarith [hΘε_lt, h2]⟩
  have h4_re : ∀ t ∈ Icc (3 : ℝ) 4, 0 < (γ4 t).re := fun t ht ↦ by
    have h1 : 0 ≤ (Θ_ε - Θ) * (t - 3) :=
      mul_nonneg (sub_nonneg.mpr hΘ_lt.le) (by linarith [ht.1])
    have h2 : (Θ_ε - Θ) * (t - 3) ≤ Θ_ε - Θ :=
      mul_le_of_le_one_right (sub_nonneg.mpr hΘ_lt.le) (by linarith [ht.2])
    exact circleMap_arc_re_pos hR_pos
      ⟨by linarith [hΘε_lt, h1], by linarith [Real.pi_pos, hΘ_pos, h2]⟩
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_star : StarConvex ℝ (σ : ℂ) Ω :=
    (convex_halfSpace_re_gt 0).starConvex (by simpa [Ω] using hσ)
  have hγΩ : ∀ t ∈ uIcc (0 : ℝ) 4, γ t ∈ Ω := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
    dsimp only [Ω, Set.mem_ofPred_eq, γ, γ12, γ34]
    split_ifs with ht2 ht1 ht3
    · simpa [γ1] using hσ
    · exact h2_re t ⟨(not_le.mp ht1).le, ht2⟩
    · simpa [γ3] using hε0
    · exact h4_re t ⟨(not_le.mp ht3).le, ht.2⟩
  have hclosed : γ 0 = γ 4 := by
    dsimp only [γ, γ12, γ34]
    rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 2), ite_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 2), ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 3), hA]
  have hcauchy : ∫ t in (0 : ℝ)..4, deriv γ t • integrand y (γ t) = 0 :=
    TauCeti.Contour.cauchyTheorem_starConvex hΩ_star hΩ_open (differentiableOn_integrand y)
      hγ_pw hγΩ hclosed
  have h1_i : IntervalIntegrable (fun t ↦ deriv γ1 t • integrand y (γ1 t)) volume 0 1 :=
    intervalIntegrable_deriv_smul_integrand (by norm_num) h1_cd
      (fun t _ ↦ by simpa [γ1] using hσ) y
  have h2_i : IntervalIntegrable (fun t ↦ deriv γ2 t • integrand y (γ2 t)) volume 1 2 :=
    intervalIntegrable_deriv_smul_integrand (by norm_num) h2_cd h2_re y
  have h3_i : IntervalIntegrable (fun t ↦ deriv γ3 t • integrand y (γ3 t)) volume 2 3 :=
    intervalIntegrable_deriv_smul_integrand (by norm_num) h3_cd
      (fun t _ ↦ by simpa [γ3] using hε0) y
  have h4_i : IntervalIntegrable (fun t ↦ deriv γ4 t • integrand y (γ4 t)) volume 3 4 :=
    intervalIntegrable_deriv_smul_integrand (by norm_num) h4_cd h4_re y
  have h12_i : IntervalIntegrable (fun t ↦ deriv γ12 t • integrand y (γ12 t)) volume 0 2 :=
    intervalIntegrable_ite_le (by norm_num) (by norm_num) h1_i h2_i
  have h34_i : IntervalIntegrable (fun t ↦ deriv γ34 t • integrand y (γ34 t)) volume 2 4 :=
    intervalIntegrable_ite_le (by norm_num) (by norm_num) h3_i h4_i
  have hsplit :
      ∫ t in (0 : ℝ)..4, deriv γ t • integrand y (γ t) =
        (∫ t in (0 : ℝ)..1, deriv γ1 t • integrand y (γ1 t)) +
        (∫ t in (1 : ℝ)..2, deriv γ2 t • integrand y (γ2 t)) +
        (∫ t in (2 : ℝ)..3, deriv γ3 t • integrand y (γ3 t)) +
        (∫ t in (3 : ℝ)..4, deriv γ4 t • integrand y (γ4 t)) := by
    have hγ12 : EqOn γ γ12 (uIoo 0 2) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ, ht.2.le]
    have hγ34 : EqOn γ γ34 (uIoo 2 4) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ, not_le_of_gt ht.1]
    have h12_1 : EqOn γ12 γ1 (uIoo 0 1) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ12, ht.2.le]
    have h12_2 : EqOn γ12 γ2 (uIoo 1 2) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ12, not_le_of_gt ht.1]
    have h34_3 : EqOn γ34 γ3 (uIoo 2 3) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ34, ht.2.le]
    have h34_4 : EqOn γ34 γ4 (uIoo 3 4) := fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [γ34, not_le_of_gt ht.1]
    rw [TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn hγ12 hγ34 h12_i h34_i,
      TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn h12_1 h12_2 h1_i h2_i,
      TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn h34_3 h34_4 h3_i h4_i]
    ring
  have hp1 : ∫ t in (0 : ℝ)..1, deriv γ1 t • integrand y (γ1 t) = pieceAB σ T y := by
    rw [pieceAB_def]
    exact (integral_vert_affine σ (-T) (2 * T) 0 0 1 (integrand y)).trans
      (by dsimp only [integrand]; congr 1 <;> ring)
  have hp2 :
      ∫ t in (1 : ℝ)..2, deriv γ2 t • integrand y (γ2 t) =
        ∫ θ in Θ..Θ_ε, Complex.I * circleMap 0 R θ * integrand y (circleMap 0 R θ) := by
    simpa [γ2] using
      (integral_arc_affine R Θ (Θ_ε - Θ) 1 1 2 (integrand y)).trans (by congr 1 <;> ring)
  have hp3 :
      ∫ t in (2 : ℝ)..3, deriv γ3 t • integrand y (γ3 t) =
        (-∫ r in 0..S_ε, Complex.I * integrand y ((ε : ℂ) + (r : ℂ) * Complex.I)) +
          ∫ r in 0..S_ε, (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I) := by
    have hv :
        ∫ t in (2 : ℝ)..3, deriv γ3 t • integrand y (γ3 t) =
          ∫ s in S_ε..(-S_ε), Complex.I * integrand y ((ε : ℂ) + (s : ℂ) * Complex.I) :=
      (integral_vert_affine ε S_ε (-2 * S_ε) 2 2 3 (integrand y)).trans
        (by congr 1 <;> ring)
    have hcont :
        Continuous (fun s : ℝ ↦ Complex.I * integrand y ((ε : ℂ) + (s : ℂ) * Complex.I)) := by
      refine continuous_const.mul ?_
      have hw : Continuous (fun s : ℝ ↦ (ε : ℂ) + (s : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hw.cpow continuous_const fun _ ↦ Or.inl (by simpa using hε0)).mul (hw.pow 2).cexp
    have hsplit_s := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) S_ε 0)
      (hcont.intervalIntegrable (μ := volume) 0 (-S_ε))
    rw [hv, ← hsplit_s, intervalIntegral.integral_symm 0 S_ε]
    have hneg_s :
        ∫ s in (0 : ℝ)..(-S_ε), Complex.I * integrand y ((ε : ℂ) + (s : ℂ) * Complex.I) =
          ∫ r in (0 : ℝ)..S_ε, (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := S_ε)
        (fun s : ℝ ↦ Complex.I * integrand y ((ε : ℂ) + (s : ℂ) * Complex.I))
      simp only [neg_zero] at hcomp
      rw [intervalIntegral.integral_symm 0 (-S_ε)] at hcomp
      rw [← neg_neg (∫ s in (0 : ℝ)..(-S_ε),
        Complex.I * integrand y ((ε : ℂ) + (s : ℂ) * Complex.I)), ← hcomp,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [neg_mul]
    rw [hneg_s]
  have hp4 :
      ∫ t in (3 : ℝ)..4, deriv γ4 t • integrand y (γ4 t) =
        ∫ θ in (-Θ_ε)..(-Θ), Complex.I * circleMap 0 R θ * integrand y (circleMap 0 R θ) := by
    simpa [γ4] using
      (integral_arc_affine R (-Θ_ε) (Θ_ε - Θ) 3 3 4 (integrand y)).trans (by congr 1 <;> ring)
  rw [hsplit, hp1, hp2, hp3, hp4] at hcauchy
  simpa only [R, Θ, Θ_ε, S_ε, hR_sq, add_assoc] using hcauchy

private lemma norm_integrand_eps_le {σ R ε r sgn : ℝ} (hε0 : 0 < ε) (hεσ : ε < σ)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hsgn : |sgn| = 1) {y : ℂ} (hy : y.re ≤ 0) :
    ‖Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I)‖ ≤
      Real.sqrt (σ ^ 2 + R ^ 2) ^ (-y.re) * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2) := by
  let w : ℂ := (ε : ℂ) + sgn * (r : ℂ) * Complex.I
  have hw_re : w.re = ε := by simp [w]
  have hw_im : w.im = sgn * r := by simp [w]
  have hw_re_pos : 0 < w.re := by simpa [hw_re] using hε0
  have hw_ne : w ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hw_re_pos)
  have hnorm_w : ‖w‖ ≤ Real.sqrt (σ ^ 2 + R ^ 2) := by
    have hnsq : ‖w‖ ^ 2 = ε ^ 2 + r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
      have hsq : (sgn * r) ^ 2 = r ^ 2 := by
        calc
          (sgn * r) ^ 2 = |sgn| ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
          _ = r ^ 2 := by rw [hsgn, one_pow, one_mul]
      linarith
    have hsq_le : ‖w‖ ^ 2 ≤ Real.sqrt (σ ^ 2 + R ^ 2) ^ 2 := by
      rw [hnsq, Real.sq_sqrt (by positivity)]
      exact add_le_add (pow_le_pow_left₀ hε0.le hεσ.le 2) (pow_le_pow_left₀ hr0 hrR 2)
    exact (abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _)).2
  have hpow : ‖w ^ (-y)‖ ≤ Real.sqrt (σ ^ 2 + R ^ 2) ^ (-y.re) * Real.exp (|y.im| * (π / 2)) := by
    rw [Complex.norm_cpow_of_ne_zero hw_ne, div_eq_mul_inv, ← Real.exp_neg]
    have harg : |w.arg| ≤ π / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)).le
    have h1 : ‖w‖ ^ (-y).re ≤ Real.sqrt (σ ^ 2 + R ^ 2) ^ (-y.re) := by
      simp only [Complex.neg_re]
      exact Real.rpow_le_rpow (norm_nonneg w) hnorm_w (neg_nonneg.mpr hy)
    have h2 : Real.exp (-(w.arg * (-y).im)) ≤ Real.exp (|y.im| * (π / 2)) := by
      refine Real.exp_le_exp.mpr ?_
      simp only [Complex.neg_im, mul_neg, neg_neg]
      calc
        w.arg * y.im ≤ |w.arg * y.im| := le_abs_self _
        _ = |w.arg| * |y.im| := abs_mul _ _
        _ ≤ (π / 2) * |y.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
        _ = |y.im| * (π / 2) := mul_comm _ _
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (σ ^ 2) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (w ^ 2).re = ε ^ 2 - (sgn * r) ^ 2 := by
      rw [sq, Complex.mul_re, hw_re, hw_im]
      ring
    rw [hre]
    nlinarith [sq_nonneg (sgn * r), sq_nonneg σ, sq_nonneg ε]
  dsimp only [integrand]
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
  exact mul_le_mul hpow hexp (norm_nonneg _) (by positivity)

private lemma tendsto_vert_integral_limit {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (sgn : ℝ) (hsgn : |sgn| = 1) {y : ℂ} (hy : y.re ≤ 0) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
          Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2),
        Complex.I * integrand y (sgn * (r : ℂ) * Complex.I))) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let S : ℝ → ℝ := fun ε ↦ Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2)
  have hS_lim : Tendsto S (𝓝[>] 0) (𝓝 R) := by
    have hcont : ContinuousAt S 0 := (Continuous.continuousAt (by fun_prop)).sqrt
    have h0 : S 0 = R := by simp [S, R]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let F : ℝ → ℝ → ℂ := fun ε ↦
    indicator (Ioc 0 (S ε)) fun r : ℝ ↦
      Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I)
  let C : ℝ :=
    Real.sqrt (σ ^ 2 + R ^ 2) ^ (-y.re) * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 σ := Ioo_mem_nhdsGT hσ
  have hF_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ r in 0..S ε, Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I)) =
        ∫ r in 0..R, F ε r := by
    filter_upwards [hev] with ε hε
    have hS_pos : 0 < S ε := Real.sqrt_pos.mpr (by nlinarith [hε.1, hε.2])
    have hS_le : S ε ≤ R := Real.sqrt_le_sqrt (by nlinarith [hε.1])
    rw [intervalIntegral.integral_of_le hS_pos.le, intervalIntegral.integral_of_le hR_pos.le,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hS_le)]
  refine Tendsto.congr' (hF_eq.mono fun _ h ↦ h.symm) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hev] with ε hε
    have hcont : Continuous (fun r : ℝ ↦
        Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I)) := by
      refine continuous_const.mul ?_
      have hw : Continuous (fun r : ℝ ↦ (ε : ℂ) + sgn * (r : ℂ) * Complex.I) :=
        continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact (hw.cpow continuous_const fun _ ↦ Or.inl (by simpa using hε.1)).mul (hw.pow 2).cexp
    exact (hcont.aestronglyMeasurable.indicator measurableSet_Ioc).restrict
  · filter_upwards [hev] with ε hε
    refine Eventually.of_forall fun r hr ↦ ?_
    rw [Set.uIoc_of_le hR_pos.le] at hr
    dsimp only [F]
    by_cases hmem : r ∈ Ioc 0 (S ε)
    · rw [indicator_of_mem hmem]
      exact norm_integrand_eps_le hε.1 hε.2 hr.1.le hr.2 hsgn hy
    · rw [indicator_of_notMem hmem, norm_zero]
      exact hC_nonneg
  · have hne : ∀ᵐ r ∂volume, r ≠ R := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hr_ne hr
    rw [Set.uIoc_of_le hR_pos.le] at hr
    have hr_lt : r < R := lt_of_le_of_ne hr.2 hr_ne
    have hev_mem : ∀ᶠ ε in 𝓝[>] 0, r ∈ Ioc 0 (S ε) := by
      filter_upwards [hS_lim (Ioi_mem_nhds hr_lt)] with ε hS_gt
      exact ⟨hr.1, hS_gt.le⟩
    have hval :
        Tendsto
          (fun ε : ℝ ↦ Complex.I * integrand y ((ε : ℂ) + sgn * (r : ℂ) * Complex.I))
          (𝓝[>] 0)
          (𝓝 (Complex.I * integrand y (sgn * (r : ℂ) * Complex.I))) := by
      have hw : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + sgn * (r : ℂ) * Complex.I) (𝓝[>] 0)
          (𝓝 (sgn * (r : ℂ) * Complex.I)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left
          nhdsWithin_le_nhds).add_const (sgn * (r : ℂ) * Complex.I)
      have hslit : (sgn : ℂ) * (r : ℂ) * Complex.I ∈ Complex.slitPlane := by
        right
        have hnz : sgn * r ≠ 0 := mul_ne_zero (by intro h; simp [h] at hsgn) hr.1.ne'
        simpa using hnz
      have hcpow : ContinuousAt (fun w : ℂ ↦ w ^ (-y)) (sgn * (r : ℂ) * Complex.I) :=
        continuousAt_cpow_const hslit
      have hexp : ContinuousAt (fun w : ℂ ↦ Complex.exp (w ^ 2)) (sgn * (r : ℂ) * Complex.I) :=
        (continuousAt_id.pow 2).cexp
      exact ((hcpow.mul hexp).tendsto.comp hw).const_mul Complex.I
    exact hval.congr' (hev_mem.mono fun ε hmem ↦ (indicator_of_mem hmem _).symm)

/-- For $\sigma > 0$, $T > 0$, and $\mathrm{Re}(y) \le 0$, the sum of the five contour piece
integrals around $ABCDEA$ vanishes. -/
theorem contour_sum_eq_zero {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {y : ℂ} (hy : y.re ≤ 0) :
    pieceAB σ T y + pieceBC σ T y + pieceCD σ T y + pieceDE σ T y + pieceEA σ T y = 0 := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hσR_lt : σ / R < 1 := by
    rw [div_lt_one hR_pos]
    nlinarith [sq_nonneg σ, sq_nonneg T, Real.sq_sqrt (by positivity : 0 ≤ σ ^ 2 + T ^ 2)]
  have hΘ_lt : Θ < π / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)
  let φ : ℝ → ℂ := fun θ ↦ Complex.I * circleMap 0 R θ * integrand y (circleMap 0 R θ)
  have hφ_int : IntervalIntegrable φ volume (-(π / 2)) (π / 2) :=
    (continuousOn_arcIntegrand hR_pos y).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hΘ_mem : Θ ∈ [[-(π / 2), π / 2]] := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by linarith [Real.arccos_nonneg (σ / R), Real.pi_pos], hΘ_lt.le⟩
  have hnegΘ_mem : -Θ ∈ [[-(π / 2), π / 2]] := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by linarith, by linarith [Real.arccos_nonneg (σ / R), Real.pi_pos]⟩
  have hΘε_lim : Tendsto (fun ε : ℝ ↦ Real.arccos (ε / R)) (𝓝[>] 0) (𝓝 (π / 2)) := by
    have h0 : Real.arccos (0 / R) = π / 2 := by simp
    rw [← h0]
    exact (Real.continuous_arccos.continuousAt.comp
      (continuousAt_id.div_const R)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 σ := Ioo_mem_nhdsGT hσ
  have hΘε_within : Tendsto (fun ε : ℝ ↦ Real.arccos (ε / R)) (𝓝[>] 0)
      (𝓝[Icc (-(π / 2)) (π / 2)] (π / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hΘε_lim ?_
    filter_upwards [hev] with ε hε
    exact ⟨by linarith [Real.arccos_nonneg (ε / R), Real.pi_pos],
      Real.arccos_le_pi_div_two.mpr (div_nonneg hε.1.le hR_pos.le)⟩
  have hBC_lim : Tendsto (fun ε : ℝ ↦ ∫ θ in Θ..Real.arccos (ε / R), φ θ)
      (𝓝[>] 0) (𝓝 (pieceBC σ T y)) := by
    have hc : ContinuousOn (fun x : ℝ ↦ ∫ θ in Θ..x, φ θ) (Icc (-(π / 2)) (π / 2)) := by
      simpa only [uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)] using
        intervalIntegral.continuousOn_primitive_interval' hφ_int hΘ_mem
    have hpi_mem : π / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hcomp := (hc (π / 2) hpi_mem).tendsto.comp hΘε_within
    dsimp only [Function.comp_def] at hcomp
    have hlim_eq : (∫ θ in Θ..(π / 2), φ θ) = pieceBC σ T y := by
      rw [pieceBC_def]
      rfl
    rwa [hlim_eq] at hcomp
  have hEA_lim : Tendsto (fun ε : ℝ ↦ ∫ θ in (-Real.arccos (ε / R))..(-Θ), φ θ)
      (𝓝[>] 0) (𝓝 (pieceEA σ T y)) := by
    have hc : ContinuousOn (fun x : ℝ ↦ ∫ θ in x..(-Θ), φ θ) (Icc (-(π / 2)) (π / 2)) := by
      have hc0 :
          ContinuousOn (fun x : ℝ ↦ -(∫ θ in (-Θ)..x, φ θ)) (Icc (-(π / 2)) (π / 2)) := by
        rw [← uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)]
        exact (intervalIntegral.continuousOn_primitive_interval' hφ_int hnegΘ_mem).neg
      refine hc0.congr fun x _ ↦ ?_
      exact intervalIntegral.integral_symm (-Θ) x
    have hneg_within : Tendsto (fun ε : ℝ ↦ -Real.arccos (ε / R)) (𝓝[>] 0)
        (𝓝[Icc (-(π / 2)) (π / 2)] (-(π / 2))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hΘε_lim.neg ?_
      filter_upwards [hev] with ε hε
      exact ⟨neg_le_neg (Real.arccos_le_pi_div_two.mpr (div_nonneg hε.1.le hR_pos.le)),
        by linarith [Real.arccos_nonneg (ε / R), Real.pi_pos]⟩
    have hnpi_mem : -(π / 2) ∈ Icc (-(π / 2)) (π / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hcomp := (hc (-(π / 2)) hnpi_mem).tendsto.comp hneg_within
    dsimp only [Function.comp_def] at hcomp
    have hlim_eq : (∫ θ in (-(π / 2))..(-Θ), φ θ) = pieceEA σ T y := by
      rw [pieceEA_def]
      rfl
    rwa [hlim_eq] at hcomp
  have hCD_lim :
      Tendsto
        (fun ε : ℝ ↦
          -∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
            Complex.I * integrand y ((ε : ℂ) + (r : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (pieceCD σ T y)) := by
    have h1 := (tendsto_vert_integral_limit hσ hT 1 (by norm_num) hy).neg
    simp only [Complex.ofReal_one, one_mul] at h1
    have hlim_eq :
        (-∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2), Complex.I * integrand y ((r : ℂ) * Complex.I)) =
          pieceCD σ T y := by
      rw [pieceCD_def, intervalIntegral.integral_symm 0 (Real.sqrt (σ ^ 2 + T ^ 2))]
      rfl
    rwa [hlim_eq] at h1
  have hDE_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
            (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I))
        (𝓝[>] 0) (𝓝 (pieceDE σ T y)) := by
    have h1 := (tendsto_vert_integral_limit hσ hT (-1) (by norm_num) hy).neg
    have hfn_eq :
        (fun ε : ℝ ↦
          -∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
            Complex.I * integrand y ((ε : ℂ) + ((-1 : ℝ) : ℂ) * (r : ℂ) * Complex.I)) =
          fun ε : ℝ ↦
            ∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
              (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I) := by
      ext ε
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [neg_mul]
    have hlim_eq :
        (-∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2),
          Complex.I * integrand y (((-1 : ℝ) : ℂ) * (r : ℂ) * Complex.I)) = pieceDE σ T y := by
      rw [pieceDE_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [integrand, neg_mul]
    rwa [hfn_eq, hlim_eq] at h1
  have hsum_lim :
      Tendsto
        (fun ε : ℝ ↦
          pieceAB σ T y +
            (∫ θ in Θ..Real.arccos (ε / R), φ θ) +
            (-∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
              Complex.I * integrand y ((ε : ℂ) + (r : ℂ) * Complex.I)) +
            (∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
              (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I)) +
            (∫ θ in (-Real.arccos (ε / R))..(-Θ), φ θ))
        (𝓝[>] 0)
        (𝓝 (pieceAB σ T y + pieceBC σ T y + pieceCD σ T y + pieceDE σ T y + pieceEA σ T y)) :=
    (((tendsto_const_nhds.add hBC_lim).add hCD_lim).add hDE_lim).add hEA_lim
  have hsum_zero :
      Tendsto
        (fun ε : ℝ ↦
          pieceAB σ T y +
            (∫ θ in Θ..Real.arccos (ε / R), φ θ) +
            (-∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
              Complex.I * integrand y ((ε : ℂ) + (r : ℂ) * Complex.I)) +
            (∫ r in 0..Real.sqrt (σ ^ 2 + T ^ 2 - ε ^ 2),
              (-Complex.I) * integrand y ((ε : ℂ) + (-(r : ℂ)) * Complex.I)) +
            (∫ θ in (-Real.arccos (ε / R))..(-Θ), φ θ))
        (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with ε hε
    exact (contour_eps_sum_eq_zero hσ hT hε.1 hε.2 y).symm
  exact tendsto_nhds_unique hsum_lim hsum_zero

/-! ### Arc estimates and vanishing as $T \to \infty$ -/

private lemma norm_arc_integrand_le {σ T θ : ℝ} (hσ : 0 < σ) (hT : 0 < T) (y : ℂ)
    (hθ_lo : Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2)) ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi / 2) :
    ‖Complex.I * circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ *
        (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ (-y) *
          Complex.exp (circleMap 0 (Real.sqrt (σ ^ 2 + T ^ 2)) θ ^ 2))‖ ≤
      (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) * Real.exp (|y.im| * (Real.pi / 2)) *
        Real.exp (σ ^ 2 - T ^ 2) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  have hR_sq : R ^ 2 = σ ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hσ_le_R : σ ≤ R := by
    have h := Real.sqrt_le_sqrt (by linarith [sq_nonneg T] : σ ^ 2 ≤ σ ^ 2 + T ^ 2)
    rwa [Real.sqrt_sq hσ.le] at h
  have hcm_ne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR_pos.ne'
  have hcm_norm : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR_pos]
  have hθ_Ioc : θ ∈ Ioc (-π) π := by
    have habs := abs_le.mp hθ_hi
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcm_arg : (circleMap 0 R θ).arg = θ := by
    rw [circleMap_zero, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hR_pos hθ_Ioc
  have h1 : ‖Complex.I * circleMap 0 R θ‖ = R := by
    rw [norm_mul, Complex.norm_I, one_mul, hcm_norm]
  have h2 : ‖circleMap 0 R θ ^ (-y)‖ ≤ R ^ (-y.re) * Real.exp (|y.im| * (π / 2)) := by
    rw [Complex.norm_cpow_of_ne_zero hcm_ne, hcm_norm, hcm_arg, div_eq_mul_inv, ← Real.exp_neg]
    simp only [Complex.neg_re, Complex.neg_im, mul_neg, neg_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hR_pos.le _)
    calc
      θ * y.im ≤ |θ * y.im| := le_abs_self _
      _ = |θ| * |y.im| := abs_mul _ _
      _ ≤ (π / 2) * |y.im| := mul_le_mul_of_nonneg_right hθ_hi (abs_nonneg _)
      _ = |y.im| * (π / 2) := mul_comm _ _
  have h3 : ‖Complex.exp (circleMap 0 R θ ^ 2)‖ ≤ Real.exp (σ ^ 2 - T ^ 2) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre_sq : (circleMap 0 R θ ^ 2).re = R ^ 2 * Real.cos (2 * θ) := by
      rw [sq, Complex.mul_re, circleMap_zero_re, circleMap_zero_im, Real.cos_two_mul']
      ring
    have hcos_abs : Real.cos (2 * θ) = Real.cos (2 * |θ|) := by
      rw [← Real.cos_abs (2 * θ), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcos_le : Real.cos (2 * |θ|) ≤ Real.cos (2 * Θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg (σ / R)])
        (by linarith) (by linarith)
    have hcos_Θ : Real.cos (2 * Θ) = 2 * (σ / R) ^ 2 - 1 := by
      rw [Real.cos_two_mul, Real.cos_arccos (by linarith [div_nonneg hσ.le hR_pos.le])
        ((div_le_one hR_pos).mpr hσ_le_R)]
    have hval : R ^ 2 * (2 * (σ / R) ^ 2 - 1) = σ ^ 2 - T ^ 2 := by
      field_simp [hR_pos.ne']
      linarith [hR_sq]
    rw [hre_sq, hcos_abs]
    calc
      R ^ 2 * Real.cos (2 * |θ|) ≤ R ^ 2 * Real.cos (2 * Θ) :=
        mul_le_mul_of_nonneg_left hcos_le (sq_nonneg R)
      _ = σ ^ 2 - T ^ 2 := by rw [hcos_Θ, hval]
  have hrpow : R * R ^ (-y.re) = R ^ (1 - y.re) := by
    nth_rewrite 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos, sub_eq_add_neg]
  calc
    ‖Complex.I * circleMap 0 R θ * (circleMap 0 R θ ^ (-y) * Complex.exp (circleMap 0 R θ ^ 2))‖
        = ‖Complex.I * circleMap 0 R θ‖ *
            (‖circleMap 0 R θ ^ (-y)‖ * ‖Complex.exp (circleMap 0 R θ ^ 2)‖) := by
          simp only [norm_mul]
    _ ≤ R * (R ^ (-y.re) * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2 - T ^ 2)) := by
          refine mul_le_mul h1.le ?_ (by positivity) hR_pos.le
          exact mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = R ^ (1 - y.re) * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2 - T ^ 2) := by
          rw [← hrpow]
          ring

/-- Upper bound on the circular arc integral `pieceBC` for $\sigma > 0$ and $T > 0$. -/
theorem norm_pieceBC_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (y : ℂ) :
    ‖pieceBC σ T y‖ ≤
      (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) * Real.exp (|y.im| * (Real.pi / 2)) *
        Real.exp (σ ^ 2 - T ^ 2) *
        (Real.pi / 2 - Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hΘ_lt : Θ < π / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)
  have hΘ_nonneg : 0 ≤ Θ := Real.arccos_nonneg _
  rw [pieceBC_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) *
      Real.exp (|y.im| * (Real.pi / 2)) * Real.exp (σ ^ 2 - T ^ 2))
    fun θ hθ ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hΘ_lt.le] at hθ
    have hθ_nonneg : 0 ≤ θ := hΘ_nonneg.trans hθ.1.le
    refine norm_arc_integrand_le hσ hT y ?_ ?_
    · rw [abs_of_nonneg hθ_nonneg]; exact hθ.1.le
    · rw [abs_of_nonneg hθ_nonneg]; exact hθ.2
  · congr 1
    exact abs_of_nonneg (sub_nonneg.mpr hΘ_lt.le)

/-- Upper bound on the circular arc integral `pieceEA` for $\sigma > 0$ and $T > 0$. -/
theorem norm_pieceEA_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (y : ℂ) :
    ‖pieceEA σ T y‖ ≤
      (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) * Real.exp (|y.im| * (Real.pi / 2)) *
        Real.exp (σ ^ 2 - T ^ 2) *
        (Real.pi / 2 - Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hΘ_lt : Θ < π / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)
  have hΘ_nonneg : 0 ≤ Θ := Real.arccos_nonneg _
  rw [pieceEA_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) *
      Real.exp (|y.im| * (Real.pi / 2)) * Real.exp (σ ^ 2 - T ^ 2))
    fun θ hθ ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le (neg_le_neg hΘ_lt.le)] at hθ
    have hθ_nonpos : θ ≤ 0 := hθ.2.trans (neg_nonpos.mpr hΘ_nonneg)
    refine norm_arc_integrand_le hσ hT y ?_ ?_
    · rw [abs_of_nonpos hθ_nonpos]; exact le_neg.mp hθ.2
    · rw [abs_of_nonpos hθ_nonpos]; exact neg_le.mp hθ.1.le
  · congr 1
    rw [show -Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2)) - -(Real.pi / 2) =
      Real.pi / 2 - Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2)) by ring]
    exact abs_of_nonneg (sub_nonneg.mpr hΘ_lt.le)

private lemma tendsto_arc_bound_zero {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Tendsto
      (fun T : ℝ ↦
        (Real.sqrt (σ ^ 2 + T ^ 2)) ^ (1 - y.re) * Real.exp (|y.im| * (Real.pi / 2)) *
          Real.exp (σ ^ 2 - T ^ 2) *
          (Real.pi / 2 - Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))))
      atTop (𝓝 0) := by
  let K : ℝ := max (1 - y.re) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ :=
    (Real.sqrt 2) ^ K * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2) * (π / 2)
  have hlim : Tendsto (fun T : ℝ ↦ C * (T ^ K * Real.exp (-1 * T))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K 1 zero_lt_one).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hR_pos : 0 < Real.sqrt (σ ^ 2 + T ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hΘ_lt : Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2)) < π / 2 :=
      Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hΘ_lt.le)
  · filter_upwards [eventually_ge_atTop (max σ 1)] with T hT
    have hT_σ : σ ≤ T := (le_max_left σ 1).trans hT
    have hT_1 : 1 ≤ T := (le_max_right σ 1).trans hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_1
    let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
    have hR_ge_1 : 1 ≤ R := by
      have h : (1 : ℝ) ^ 2 ≤ σ ^ 2 + T ^ 2 := by nlinarith
      simpa [R] using Real.sqrt_le_sqrt h
    have hR_le : R ≤ Real.sqrt 2 * T := by
      have hsqrt := Real.sqrt_le_sqrt (by nlinarith [hT_σ] : σ ^ 2 + T ^ 2 ≤ 2 * T ^ 2)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT_pos.le] at hsqrt
    have hrpow_le : R ^ (1 - y.re) ≤ (Real.sqrt 2) ^ K * T ^ K := by
      have h1 : R ^ (1 - y.re) ≤ R ^ K := Real.rpow_le_rpow_of_exponent_le hR_ge_1 (le_max_left _ _)
      have h2 : R ^ K ≤ (Real.sqrt 2 * T) ^ K := Real.rpow_le_rpow (by positivity) hR_le hK_pos.le
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hT_pos.le] at h2
      exact h1.trans h2
    have hexp_le : Real.exp (σ ^ 2 - T ^ 2) ≤ Real.exp (σ ^ 2) * Real.exp (-1 * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hT_1])
    have hangle_le : π / 2 - Real.arccos (σ / R) ≤ π / 2 :=
      sub_le_self _ (Real.arccos_nonneg _)
    have hangle_nonneg : 0 ≤ π / 2 - Real.arccos (σ / R) := by
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_1
      exact sub_nonneg.mpr (Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)).le
    calc
      R ^ (1 - y.re) * Real.exp (|y.im| * (π / 2)) * Real.exp (σ ^ 2 - T ^ 2) *
          (π / 2 - Real.arccos (σ / R))
          ≤ ((Real.sqrt 2) ^ K * T ^ K) * Real.exp (|y.im| * (π / 2)) *
              (Real.exp (σ ^ 2) * Real.exp (-1 * T)) * (π / 2) := by
            refine mul_le_mul ?_ hangle_le hangle_nonneg (by positivity)
            refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
      _ = C * (T ^ K * Real.exp (-1 * T)) := by dsimp [C]; ring

/-- The circular arc integral `pieceBC` vanishes as $T \to \infty$ for every $\sigma > 0$ and
$y \in \mathbb{C}$. -/
theorem tendsto_pieceBC_zero {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Tendsto (fun T : ℝ ↦ pieceBC σ T y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_arc_bound_zero hσ y) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact norm_pieceBC_le hσ hT y

/-- The circular arc integral `pieceEA` vanishes as $T \to \infty$ for every $\sigma > 0$ and
$y \in \mathbb{C}$. -/
theorem tendsto_pieceEA_zero {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    Tendsto (fun T : ℝ ↦ pieceEA σ T y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_arc_bound_zero hσ y) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact norm_pieceEA_le hσ hT y

/-! ### Imaginary-axis evaluations and Gamma limits -/

private lemma cpow_ofReal_mul_I {r : ℝ} (hr : 0 < r) (y : ℂ) :
    ((r : ℂ) * Complex.I) ^ (-y) =
      (r : ℂ) ^ (-y) * Complex.exp (-(Real.pi / 2 * Complex.I * y)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hne : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero hr_ne Complex.I_ne_zero
  have hlog :
      Complex.log ((r : ℂ) * Complex.I) = Complex.log (r : ℂ) + (π / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.add_re, Complex.log_re, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      simp
    · rw [Complex.log_im, mul_comm, Complex.arg_mul_real hr, Complex.arg_I,
        Complex.add_im, Complex.log_im, Complex.arg_ofReal_of_nonneg hr.le]
      simp
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hr_ne, hlog, add_mul,
    Complex.exp_add]
  congr 2
  ring

private lemma cpow_neg_ofReal_mul_I {r : ℝ} (hr : 0 < r) (y : ℂ) :
    ((-(r : ℂ)) * Complex.I) ^ (-y) =
      (r : ℂ) ^ (-y) * Complex.exp (Real.pi / 2 * Complex.I * y) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrew : (-(r : ℂ)) * Complex.I = (r : ℂ) * (-Complex.I) := by ring
  have hne : (-(r : ℂ)) * Complex.I ≠ 0 := by
    rw [hrew]
    exact mul_ne_zero hr_ne (neg_ne_zero.mpr Complex.I_ne_zero)
  have hlog :
      Complex.log ((-(r : ℂ)) * Complex.I) =
        Complex.log (r : ℂ) + (-(π / 2 : ℂ)) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hrew, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.add_re, Complex.log_re, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      simp
    · rw [Complex.log_im, hrew, mul_comm, Complex.arg_mul_real hr, Complex.arg_neg_I,
        Complex.add_im, Complex.log_im, Complex.arg_ofReal_of_nonneg hr.le]
      simp
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hr_ne, hlog, add_mul,
    Complex.exp_add]
  congr 2
  ring

private lemma integral_rpow_neg_exp_neg_sq {R : ℝ} (hR : 0 < R) {y : ℂ} (hy : y.re ≤ 0) :
    ∫ r in (0 : ℝ)..R, (r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2)) =
      (1 / 2 : ℂ) *
        ∫ v in (0 : ℝ)..(R ^ 2), (v : ℂ) ^ ((1 - y) / 2 - 1) * Complex.exp (-(v : ℂ)) := by
  let a : ℂ := (1 - y) / 2
  have ha_re : 0 < a.re := by
    simp only [a, Complex.div_re, Complex.sub_re, Complex.one_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.sub_im, Complex.one_im, Complex.normSq_ofNat]
    linarith
  let g : ℝ → ℂ := fun v ↦ (v : ℂ) ^ (a - 1) * Complex.exp (-(v : ℂ))
  let f : ℝ → ℝ := fun r ↦ r ^ 2
  let f' : ℝ → ℝ := fun r ↦ 2 * r
  have hf : ContinuousOn f [[0, R]] := (continuous_pow 2).continuousOn
  have hff' : ∀ r ∈ Ioo (min 0 R) (max 0 R), HasDerivWithinAt f (f' r) (Ioi r) r := fun r _ ↦ by
    simpa [f, f'] using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hg_cont : ContinuousOn g (f '' Ioo (min 0 R) (max 0 R)) := by
    intro v hv
    rcases hv with ⟨r, hr, rfl⟩
    rw [min_eq_left hR.le, max_eq_right hR.le] at hr
    have hslit : ((r ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (sq_pos_of_pos hr.1)
    have hc1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (a - 1)) (r ^ 2) :=
      (continuousAt_cpow_const hslit).comp Complex.continuous_ofReal.continuousAt
    have hc2 : ContinuousAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (r ^ 2) :=
      Complex.continuous_ofReal.neg.cexp.continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  have hg_gamma : IntegrableOn g (Ioi 0) := by
    refine (Complex.GammaIntegral_convergent ha_re).congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [g, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have hg1 : IntegrableOn g (f '' [[0, R]]) := by
    refine (hg_gamma.congr_set_ae Ioi_ae_eq_Ici.symm).mono_set ?_
    rintro _ ⟨r, _, rfl⟩
    exact sq_nonneg r
  have hrew_Ioo : ∀ r ∈ Ioo 0 R,
      f' r • g (f r) = (2 : ℂ) * ((r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2))) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hpow_eq : ((r ^ 2 : ℝ) : ℂ) ^ (a - 1) = (r : ℂ) ^ (-y - 1) := by
      have h1 : (r : ℂ) ^ ((2 : ℝ) * (a - 1)) = ((r ^ (2 : ℝ) : ℝ) : ℂ) ^ (a - 1) :=
        Complex.cpow_mul_ofReal_nonneg hr_pos.le 2 (a - 1)
      have h2 : ((2 : ℝ) : ℂ) * (a - 1) = -y - 1 := by
        dsimp only [a]
        push_cast
        ring
      rw [Real.rpow_two] at h1
      rw [← h1, h2]
    have hmul_pow : (r : ℂ) * (r : ℂ) ^ (-y - 1) = (r : ℂ) ^ (-y) := by
      nth_rewrite 1 [← Complex.cpow_one (r : ℂ)]
      rw [← Complex.cpow_add _ _ hr_ne]
      congr 1
      ring
    dsimp only [f, f', g]
    rw [Complex.real_smul, hpow_eq]
    push_cast
    calc
      (2 : ℂ) * (r : ℂ) * ((r : ℂ) ^ (-y - 1) * Complex.exp (-((r : ℂ) ^ 2)))
          = (2 : ℂ) * (((r : ℂ) * (r : ℂ) ^ (-y - 1)) * Complex.exp (-((r : ℂ) ^ 2))) := by ring
      _ = (2 : ℂ) * ((r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2))) := by rw [hmul_pow]
  have hg2 : IntegrableOn (fun r ↦ f' r • (g ∘ f) r) [[0, R]] := by
    rw [uIcc_of_le hR.le]
    refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Icc.symm
    have hdom : IntegrableOn (fun _ : ℝ ↦ 2 * R ^ (-y.re)) (Ioo 0 R) :=
      integrableOn_const (by simp)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hcont_rhs : ContinuousOn
          (fun r : ℝ ↦ (2 : ℂ) * ((r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2)))) (Ioo 0 R) := by
        intro r hr
        have hslit : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr.1
        have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (-y)) r :=
          (continuousAt_cpow_const hslit).comp Complex.continuous_ofReal.continuousAt
        have h2 : ContinuousAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2))) r :=
          ((Complex.continuous_ofReal.pow 2).neg.cexp).continuousAt
        exact (continuousAt_const.mul (h1.mul h2)).continuousWithinAt
      exact hcont_rhs.congr fun r hr ↦ hrew_Ioo r hr
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun r hr ↦ ?_
      rw [Function.comp_apply, hrew_Ioo r hr, norm_mul, Complex.norm_ofNat, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.neg_re, Complex.norm_exp]
      have hre_sq : (-((r : ℂ) ^ 2)).re = -(r ^ 2) := by
        rw [Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre_sq]
      have h1 : r ^ (-y.re) ≤ R ^ (-y.re) :=
        Real.rpow_le_rpow hr.1.le hr.2.le (neg_nonneg.mpr hy)
      have h2 : Real.exp (-(r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc
        2 * (r ^ (-y.re) * Real.exp (-(r ^ 2))) ≤ 2 * (R ^ (-y.re) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.exp_pos _).le
            (Real.rpow_nonneg hR.le _)) (by norm_num)
        _ = 2 * R ^ (-y.re) := by ring
  have hsub :=
    intervalIntegral.integral_deriv_smul_comp''' (a := 0) (b := R) hf hff' hg_cont hg1 hg2
  have hlhs :
      ∫ r in (0 : ℝ)..R, f' r • (g ∘ f) r =
        (2 : ℂ) * ∫ r in (0 : ℝ)..R, (r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
    rw [Set.uIoo_of_le hR.le] at hr
    exact hrew_Ioo r hr
  rw [hlhs] at hsub
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsub
  rw [← hsub]
  ring

/-- Evaluation of `pieceCD` via $v = r^2$ in terms of the finite Gamma integral on
$[0, \sigma^2 + T^2]$. -/
theorem pieceCD_eq {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {y : ℂ} (hy : y.re ≤ 0) :
    pieceCD σ T y =
      -Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * y)) *
        ((1 / 2 : ℂ) *
          ∫ v : ℝ in (0 : ℝ)..(σ ^ 2 + T ^ 2),
            (v : ℂ) ^ ((1 - y) / 2 - 1) * Complex.exp (-(v : ℂ))) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = σ ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  rw [pieceCD_def, intervalIntegral.integral_symm 0 R, ← intervalIntegral.integral_neg]
  have hcongr :
      ∫ r in (0 : ℝ)..R,
          -(Complex.I * (((r : ℂ) * Complex.I) ^ (-y) * Complex.exp (((r : ℂ) * Complex.I) ^ 2))) =
        ∫ r in (0 : ℝ)..R,
          (-Complex.I * Complex.exp (-(π / 2 * Complex.I * y))) *
            ((r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2))) := by
    refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
    rw [Set.uIoo_of_le hR_pos.le] at hr
    rw [cpow_ofReal_mul_I hr.1 y]
    have hsq : ((r : ℂ) * Complex.I) ^ 2 = -((r : ℂ) ^ 2) := by
      calc
        ((r : ℂ) * Complex.I) ^ 2 = (r : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (r : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = -((r : ℂ) ^ 2) := by ring
    rw [hsq]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_neg_exp_neg_sq hR_pos hy, hR_sq]

/-- Evaluation of `pieceDE` via $v = r^2$ in terms of the finite Gamma integral on
$[0, \sigma^2 + T^2]$. -/
theorem pieceDE_eq {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {y : ℂ} (hy : y.re ≤ 0) :
    pieceDE σ T y =
      -Complex.I * Complex.exp (Real.pi / 2 * Complex.I * y) *
        ((1 / 2 : ℂ) *
          ∫ v : ℝ in (0 : ℝ)..(σ ^ 2 + T ^ 2),
            (v : ℂ) ^ ((1 - y) / 2 - 1) * Complex.exp (-(v : ℂ))) := by
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = σ ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  rw [pieceDE_def]
  have hcongr :
      ∫ r in (0 : ℝ)..R,
          (-Complex.I) * (((-(r : ℂ)) * Complex.I) ^ (-y) *
            Complex.exp (((-(r : ℂ)) * Complex.I) ^ 2)) =
        ∫ r in (0 : ℝ)..R,
          (-Complex.I * Complex.exp (π / 2 * Complex.I * y)) *
            ((r : ℂ) ^ (-y) * Complex.exp (-((r : ℂ) ^ 2))) := by
    refine intervalIntegral.integral_congr_uIoo fun r hr ↦ ?_
    rw [Set.uIoo_of_le hR_pos.le] at hr
    rw [cpow_neg_ofReal_mul_I hr.1 y]
    have hsq : ((-(r : ℂ)) * Complex.I) ^ 2 = -((r : ℂ) ^ 2) := by
      calc
        ((-(r : ℂ)) * Complex.I) ^ 2 = (r : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (r : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = -((r : ℂ) ^ 2) := by ring
    rw [hsq]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_neg_exp_neg_sq hR_pos hy, hR_sq]

private lemma tendsto_partialGamma_sq {σ : ℝ} {y : ℂ} (hy : y.re ≤ 0) :
    Tendsto
      (fun T : ℝ ↦
        ∫ v : ℝ in (0 : ℝ)..(σ ^ 2 + T ^ 2),
          (v : ℂ) ^ ((1 - y) / 2 - 1) * Complex.exp (-(v : ℂ)))
      atTop (𝓝 (Complex.Gamma ((1 - y) / 2))) := by
  have ha_re : 0 < ((1 - y) / 2).re := by
    simp only [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.sub_im, Complex.one_im, Complex.normSq_ofNat]
    linarith
  have hGamma : Tendsto (Complex.partialGamma ((1 - y) / 2)) atTop
      (𝓝 (Complex.Gamma ((1 - y) / 2))) := by
    rw [Complex.Gamma_eq_integral ha_re]
    exact Complex.tendsto_partialGamma ha_re
  have hsq : Tendsto (fun T : ℝ ↦ σ ^ 2 + T ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine (hGamma.comp hsq).congr fun T ↦ ?_
  dsimp only [Function.comp_def, Complex.partialGamma]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp only [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Limit of `pieceCD` as $T \to \infty$ for $\sigma > 0$ and $\mathrm{Re}(y) \le 0$. -/
theorem tendsto_pieceCD {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : y.re ≤ 0) :
    Tendsto (fun T : ℝ ↦ pieceCD σ T y) atTop
      (𝓝 (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * y)) *
        ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2)))) := by
  have hlim := ((tendsto_partialGamma_sq (σ := σ) hy).const_mul (1 / 2 : ℂ)).const_mul
    (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * y)))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (pieceCD_eq hσ hT hy).symm

/-- Limit of `pieceDE` as $T \to \infty$ for $\sigma > 0$ and $\mathrm{Re}(y) \le 0$. -/
theorem tendsto_pieceDE {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : y.re ≤ 0) :
    Tendsto (fun T : ℝ ↦ pieceDE σ T y) atTop
      (𝓝 (-Complex.I * Complex.exp (Real.pi / 2 * Complex.I * y) *
        ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2)))) := by
  have hlim := ((tendsto_partialGamma_sq (σ := σ) hy).const_mul (1 / 2 : ℂ)).const_mul
    (-Complex.I * Complex.exp (Real.pi / 2 * Complex.I * y))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (pieceDE_eq hσ hT hy).symm

/-! ### Main representation identities for $\mathrm{Re}(z) \le 1/2$ -/

/-- For $\sigma > 0$ and $\mathrm{Re}(y) \le 0$,
$\tilde{G}_\sigma(y) = \cos(\frac{\pi}{2} y)\,\Gamma(\frac{1 - y}{2})$. -/
theorem Gtilde_eq_cos_mul_Gamma_of_re_nonpos {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : y.re ≤ 0) :
    Gtilde σ y = Complex.cos (Real.pi / 2 * y) * Complex.Gamma ((1 - y) / 2) := by
  have hAB_lim : Tendsto (fun T : ℝ ↦ pieceAB σ T y) atTop (𝓝 (Complex.I * Gtilde σ y)) := by
    have hint := intervalIntegral_tendsto_integral (integrable_Gtilde_integrand hσ y)
      tendsto_neg_atTop_atBot tendsto_id
    rw [← Gtilde_def] at hint
    have hmul := hint.const_mul Complex.I
    refine hmul.congr fun T ↦ ?_
    rw [pieceAB_def, intervalIntegral.integral_const_mul]
    rfl
  have hsum_lim :
      Tendsto (fun T : ℝ ↦ -(pieceBC σ T y + pieceCD σ T y + pieceDE σ T y + pieceEA σ T y))
        atTop
        (𝓝 (-(0 +
          (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * y)) *
            ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2))) +
          (-Complex.I * Complex.exp (Real.pi / 2 * Complex.I * y) *
            ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2))) + 0))) :=
    ((((tendsto_pieceBC_zero hσ y).add (tendsto_pieceCD hσ hy)).add
      (tendsto_pieceDE hσ hy)).add (tendsto_pieceEA_zero hσ y)).neg
  have hAB_lim2 :
      Tendsto (fun T : ℝ ↦ pieceAB σ T y) atTop
        (𝓝 (Complex.I * (Complex.cos (Real.pi / 2 * y) * Complex.Gamma ((1 - y) / 2)))) := by
    have heq_lim :
        -(0 +
          (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * y)) *
            ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2))) +
          (-Complex.I * Complex.exp (Real.pi / 2 * Complex.I * y) *
            ((1 / 2 : ℂ) * Complex.Gamma ((1 - y) / 2))) + 0) =
          Complex.I * (Complex.cos (Real.pi / 2 * y) * Complex.Gamma ((1 - y) / 2)) := by
      rw [Complex.cos]
      have harg1 : Real.pi / 2 * y * Complex.I = Real.pi / 2 * Complex.I * y := by ring
      have harg2 : -(Real.pi / 2 * y) * Complex.I = -(Real.pi / 2 * Complex.I * y) := by ring
      rw [harg1, harg2]
      ring
    rw [heq_lim] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hzero := contour_sum_eq_zero hσ hT hy
    linear_combination -hzero
  have hI : Complex.I * Gtilde σ y =
      Complex.I * (Complex.cos (Real.pi / 2 * y) * Complex.Gamma ((1 - y) / 2)) :=
    tendsto_nhds_unique hAB_lim hAB_lim2
  exact mul_left_cancel₀ Complex.I_ne_zero hI

/-- For $\sigma > 0$ and $\mathrm{Re}(z) \le 1/2$, the reciprocal Gamma function satisfies
$1 / \Gamma(z) = G_\sigma(z) / \pi$. -/
theorem inv_Gamma_eq_G_div_pi_of_re_le_half {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : z.re ≤ (1 / 2 : ℝ)) :
    (Complex.Gamma z)⁻¹ = G σ z / (Real.pi : ℂ) := by
  let y : ℂ := 2 * z - 1
  have hy : y.re ≤ 0 := by
    simp only [y, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re]
    linarith
  have hG : G σ z = Complex.sin (Real.pi * z) * Complex.Gamma (1 - z) := by
    rw [G_eq_Gtilde, Gtilde_eq_cos_mul_Gamma_of_re_nonpos hσ hy]
    have h1 : (1 - (2 * z - 1)) / 2 = 1 - z := by ring
    have h2 : (Real.pi : ℂ) / 2 * (2 * z - 1) = (Real.pi : ℂ) * z - (Real.pi : ℂ) / 2 := by ring
    rw [h1, h2, Complex.cos_sub_pi_div_two]
  rw [hG]
  by_cases hsin : Complex.sin (Real.pi * z) = 0
  · rw [hsin, zero_mul, zero_div]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz_int : z = (k : ℂ) := by
      have hk' : (k : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) * z := hk.symm
      rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk'
      exact (mul_left_cancel₀ hπ hk').symm
    have hk_le : k ≤ 0 := by
      have hk_real : (k : ℝ) ≤ 1 / 2 := by simpa [hz_int] using hz
      exact Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    let m : ℕ := (-k).toNat
    have hm : z = -(m : ℂ) := by
      have hm_int : (m : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk_le)
      have hm_c : (m : ℂ) = -(k : ℂ) := by exact_mod_cast hm_int
      rw [hz_int, hm_c, neg_neg]
    rw [hm, Complex.Gamma_neg_nat_eq_zero, inv_zero]
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hGne : Complex.Gamma z ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hrefl
      exact div_ne_zero hπ hsin hrefl.symm
    field_simp [hGne, hπ]
    have hmul :
        Complex.Gamma z * (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 - z)) =
          (Real.pi : ℂ) := by
      calc
        Complex.Gamma z * (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 - z))
            = (Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin ((Real.pi : ℂ) * z) := by
              ring
        _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
              Complex.sin ((Real.pi : ℂ) * z) := by rw [hrefl]
        _ = (Real.pi : ℂ) := div_mul_cancel₀ _ hsin
    rw [mul_assoc, hmul]

end Papers.arxiv_2506_12112
