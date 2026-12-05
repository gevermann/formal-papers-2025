module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis,
"Fuglede's conjecture on orthogonal bases of exponentials", arXiv:2509.05782 (v1),
https://arxiv.org/abs/2509.05782v1. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2509_05782/README.md.
-/

public import Papers.arxiv_2509_05782.Triangle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Axis Projection, Derivative Measure, and Boundary Integral for `T₀` (`arXiv:2509.05782`, §4.3a)

Formalizes the first part of the zero-free strip argument in Section 4 of Mihail N. Kolountzakis,
*Fuglede's conjecture on orthogonal bases of exponentials* (`arXiv:2509.05782v1`, lines 246–266):

Forming the $x$-axis projection $g(x) = \int_\mathbb{R} \mathbf{1}_{T_0}(x, y)\,dy =
(1 - x)\mathbf{1}_{[0, 1]}(x)$ and its distributional derivative measure
$\mu = \delta_0 - \mathbf{1}_{[0, 1]}\,dx$, establishing the horizontal-axis lower bound
$\lvert \widehat{\mathbf{1}_{T_0}}(\xi, 0) \rvert \ge c / \lvert \xi \rvert$ for
$\lvert \xi \rvert \ge K$ (`\eqref{ft-bound}`), proving the exact divergence-theorem boundary
integral identity on $\partial T_0$, and disproving the omitted $2\pi$ factor in the boundary
integral prefactor at $\zeta = e_0 = (1, 0)$.

See `Papers/arxiv_2509_05782/TriangleStrips.lean` for §4.3b (gradient decay `\eqref{grad-ft-bound}`,
zero-free horizontal strips `\label{fig:no-zeros}`, and non-spectrality of $T_0$).

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `triangleXProjection`, `triangleXProjection_eq`,
  `fourier_indicator_stdRightTriangle_fst_eq_fourier_proj`
* `triangleProjDerivMeasure`, `fourier_triangleProjDerivMeasure_eq`,
  `exists_lower_bound_fourier_stdRightTriangle_axis`
* `stdRightTriangleBoundaryIntegral`,
  `fourier_indicator_stdRightTriangle_eq_boundary_integral`,
  `not_literal_boundary_integral_at_e₀`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`, Section 4, lines 246–266):
* Projection $g(x)$, derivative measure $\mu$, and `\eqref{ft-bound}` (lines 246–259):
  `triangleXProjection`, `triangleXProjection_eq`,
  `fourier_indicator_stdRightTriangle_fst_eq_fourier_proj`,
  `triangleProjDerivMeasure`, `fourier_triangleProjDerivMeasure_eq`,
  `exists_lower_bound_fourier_stdRightTriangle_axis`.
* Divergence-theorem boundary integral on $\partial T_0$ (lines 260–266):
  `stdRightTriangleBoundaryIntegral`,
  `fourier_indicator_stdRightTriangle_eq_boundary_integral`,
  `not_literal_boundary_integral_at_e₀`.

## Formalization Notes

In `mk.tex` lines 260–266, under the stated Fourier normalization
$\widehat{f}(\xi) = \int f(x) e^{-2\pi i \xi \cdot x}\,dx$ (line 227), the divergence-theorem
boundary integral prefactor omits $2\pi$ in the denominator (writing $-\frac{1}{i|\zeta|}$
instead of $-\frac{1}{2\pi i|\zeta|}$, and `$x \neq 0$` for `$\zeta \neq 0$`). Disproved at
$\zeta = e_0 = (1, 0)$ by `not_literal_boundary_integral_at_e₀` and repaired for all
$\zeta \neq 0$ by `fourier_indicator_stdRightTriangle_eq_boundary_integral`. See
`Papers/arxiv_2509_05782/README.md` (`## Formalization Notes`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Axis Projection, Derivative Measure, and Boundary Integral -/

section TriangleBoundary

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma vec2_zero (x y : ℝ) : (vec2 x y) 0 = x := rfl

private lemma vec2_one (x y : ℝ) : (vec2 x y) 1 = y := rfl

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_le_two_of_mem_stdRightTriangle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdRightTriangle) : ‖x‖ ≤ 2 := by
  rw [mem_stdRightTriangle_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

private lemma neg_two_pi_I_mul_ne_zero {c : ℝ} (hc : c ≠ 0) :
    -2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hc)

private lemma integral_exp_neg_two_pi_I_mul (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) =
      (Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (a : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (b : ℂ))) /
        (2 * Real.pi * Complex.I * (c : ℂ)) := by
  let k : ℂ := -2 * Real.pi * Complex.I * (c : ℂ)
  have hk : k ≠ 0 := neg_two_pi_I_mul_ne_zero hc
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (k * (s : ℂ)) / k)
        (Complex.exp (k * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ k * (s : ℂ)) k t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
    simpa [mul_div_cancel_right₀ _ hk] using h1.cexp.div_const k
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (k * (t : ℂ))) volume a b :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [k]
  field_simp [hk]
  ring

private lemma integral_one_sub_mul_exp_neg_two_pi_I (c : ℝ) (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..1,
      ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (x : ℂ)) =
      (1 - 2 * Real.pi * Complex.I * (c : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (c : ℂ) ^ 2) := by
  let k : ℂ := -2 * Real.pi * Complex.I * (c : ℂ)
  have hk : k ≠ 0 := neg_two_pi_I_mul_ne_zero hc
  let F : ℝ → ℂ := fun x ↦
    Complex.exp (k * (x : ℂ)) * (((1 - (x : ℂ)) / k) + 1 / k ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (((1 - x : ℝ) : ℂ) * Complex.exp (k * (x : ℂ))) x := fun x _ ↦ by
    have hkx : HasDerivAt (fun s : ℝ ↦ k * (s : ℂ)) k x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul k
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (k * (s : ℂ)))
        (Complex.exp (k * (x : ℂ)) * k) x := hkx.cexp
    have hlin : HasDerivAt (fun s : ℝ ↦ ((1 - (s : ℂ)) / k) + 1 / k ^ 2) (-1 / k) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ)) (-1) x :=
        ((hasDerivAt_const x (1 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv
          (by simp)
      simpa using (h1.div_const k).add_const (1 / k ^ 2)
    refine (hexp.mul hlin).congr_deriv ?_
    push_cast
    field_simp [hk]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * Complex.exp (k * (x : ℂ))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, k]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_self, zero_div,
    zero_add, Complex.exp_zero, one_mul]
  field_simp [hpi, hcc, Complex.I_ne_zero]
  simp only [Complex.I_sq]
  ring

/-- $x$-axis projection $g(x) = \int_\mathbb{R} \mathbf{1}_{T_0}(x, y)\,dy$. -/
def triangleXProjection (x : ℝ) : ℝ :=
  ∫ y : ℝ, stdRightTriangle.indicator (fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 ![x, y])

/-- Closed-form formula $g(x) = (1 - x)\mathbf{1}_{[0, 1]}(x)$ for the $x$-axis projection. -/
theorem triangleXProjection_eq (x : ℝ) :
    triangleXProjection x = (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ 1 - t) x := by
  dsimp only [triangleXProjection]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    have heq : (fun y : ℝ ↦ stdRightTriangle.indicator (fun _ ↦ (1 : ℝ))
          (vec2 x y)) =
        (Set.Icc (0 : ℝ) (1 - x)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
      · have hm : vec2 x y ∈ stdRightTriangle := by
          rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
          exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
        simp [hm, hy]
      · have hm : vec2 x y ∉ stdRightTriangle := by
          rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
          rintro ⟨_, hy1, hsum⟩
          exact hy ⟨hy1, by linarith⟩
        simp [hm, hy]
    change ∫ y : ℝ, stdRightTriangle.indicator (fun _ ↦ (1 : ℝ)) (vec2 x y) = 1 - x
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hx.2]), smul_eq_mul, mul_one, sub_zero]
  · rw [Set.indicator_of_notMem hx]
    have heq : (fun y : ℝ ↦ stdRightTriangle.indicator (fun _ ↦ (1 : ℝ))
          (vec2 x y)) = fun _ ↦ (0 : ℝ) := by
      ext y
      have hm : vec2 x y ∉ stdRightTriangle := by
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
        rintro ⟨hx0, _, hsum⟩
        exact hx ⟨hx0, by linarith⟩
      simp [hm]
    change ∫ y : ℝ, stdRightTriangle.indicator (fun _ ↦ (1 : ℝ)) (vec2 x y) = 0
    simp [heq]

/-- Fubini restriction identity $\widehat{\mathbf{1}_{T_0}}(\xi, 0) = \widehat{g}(\xi)$. -/
theorem fourier_indicator_stdRightTriangle_fst_eq_fourier_proj (ξ : ℝ) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, 0]) =
      𝓕 (fun x : ℝ ↦ (triangleXProjection x : ℂ)) ξ := by
  have heq : (fun x : ℝ ↦ (triangleXProjection x : ℂ)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) := by
    ext x
    rw [triangleXProjection_eq]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq]
  change _ = ∫ x : ℝ, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
    (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) x
  have h1 : (∫ x : ℝ, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
        (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) x) =
      ∫ x in (0 : ℝ)..1,
        ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, mul_comm]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [h1]
  by_cases hξ : ξ = 0
  · subst hξ
    have hz : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by
      ext i; fin_cases i <;> simp
    rw [hz, fourier_indicator_stdRightTriangle_zero]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hint : ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) =
        ((∫ x in (0 : ℝ)..1, (1 - x : ℝ) : ℝ) : ℂ) := by
      simpa using (intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1) (f := fun x ↦ 1 - x))
    rw [hint]
    have hval : ∫ x in (0 : ℝ)..1, (1 - x : ℝ) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hval]
    norm_num
  · rw [fourier_indicator_stdRightTriangle_axis_fst hξ,
      integral_one_sub_mul_exp_neg_two_pi_I ξ hξ]

/-- Distributional derivative measure $\mu = \delta_0 - \mathbf{1}_{[0, 1]}\,dx$ of the
projection $g$. -/
def triangleProjDerivMeasure : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ)).toSignedMeasure -
    (volume.restrict (Set.Icc (0 : ℝ) 1)).toSignedMeasure

/-- Fourier transform of $\mu = \delta_0 - \mathbf{1}_{[0, 1]}\,dx$:
$\widehat{\mu}(\xi) = 1 - \widehat{\mathbf{1}_{[0, 1]}}(\xi)$. -/
theorem fourier_triangleProjDerivMeasure_eq (ξ : ℝ) :
    (∫ᵛ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))
      ∂<•triangleProjDerivMeasure) =
      1 - 𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ := by
  dsimp only [triangleProjDerivMeasure]
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hf_norm : ∀ x : ℝ, ‖f x‖ = 1 := fun x ↦ by
    dsimp only [f]
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hint1 : (Measure.dirac (0 : ℝ)).toSignedMeasure.Integrable f := by
    change Integrable f (Measure.dirac (0 : ℝ)).toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact integrable_dirac (by simp)
  have hint2 : (volume.restrict (Set.Icc (0 : ℝ) 1)).toSignedMeasure.Integrable f := by
    change Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1)).toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) hf_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [hf_norm])
  rw [VectorMeasure.integral_sub_vectorMeasure hint1 hint2,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_dirac]
  dsimp only [f]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 1
  change ∫ x in Set.Icc (0 : ℝ) 1,
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
    ∫ x : ℝ, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, mul_one]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

/-- **Horizontal-axis lower bound**: along the $\xi$-axis, $\lvert \widehat{\mu}(\xi) \rvert > 1/2$
and $\lVert \widehat{\mathbf{1}_{T_0}}(\xi, 0) \rVert \ge c / \lvert \xi \rvert$ for
$\lvert \xi \rvert \ge K$. -/
theorem exists_lower_bound_fourier_stdRightTriangle_axis :
    ∃ K > 0, ∃ c > 0, ∀ ξ : ℝ, K ≤ |ξ| →
      (1 / 2 : ℝ) <
        ‖∫ᵛ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))
          ∂<•triangleProjDerivMeasure‖ ∧
      c / |ξ| ≤
        ‖𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, 0])‖ := by
  refine ⟨1, one_pos, 1 / (4 * Real.pi), by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hξ; linarith
  have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have h2piξ : 2 * Real.pi ≤ 2 * Real.pi * |ξ| := by
    nlinarith [Real.pi_pos]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hmu :
      ‖∫ᵛ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))
        ∂<•triangleProjDerivMeasure‖ =
        ‖2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ / (2 * Real.pi * |ξ|) := by
    rw [fourier_triangleProjDerivMeasure_eq]
    have hfour : 𝓕 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ =
        ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
      change ∫ x : ℝ, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x = _
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
          Real.fourierChar_apply, smul_eq_mul, mul_one]
        congr 1
        simp only [RCLike.inner_apply, conj_trivial]
        push_cast
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    rw [hfour, integral_exp_neg_two_pi_I_mul ξ 0 1 hξ_ne]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, mul_one]
    have hden : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hξ_ne)
    have hsub_eq : 1 - (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) /
        (2 * Real.pi * Complex.I * (ξ : ℂ)) =
        (2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) /
          (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
      field_simp [hden, Complex.ofReal_ne_zero.mpr hξ_ne]
      ring
    rw [hsub_eq, norm_div]
    congr 1
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnum_low :
      2 * Real.pi * |ξ| - 2 ≤
        ‖2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ := by
    have h1 : ‖2 * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h2 : ‖(1 : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ ≤ 2 := by
      calc ‖(1 : ℂ) - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, hexp_norm]; norm_num
    have hsplit : 2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) =
        2 * Real.pi * Complex.I * (ξ : ℂ) -
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) := by ring
    rw [hsplit]
    linarith [norm_sub_norm_le (2 * Real.pi * Complex.I * (ξ : ℂ))
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)))]
  have hnum_ge_pi : Real.pi * |ξ| ≤
      ‖2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ := by nlinarith
  have hnum_neg_eq :
      ‖1 - 2 * Real.pi * Complex.I * (ξ : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ =
      ‖2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ := by
    rw [← norm_neg]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [hmu]
    have hpos : 0 < 2 * Real.pi * |ξ| := by positivity
    rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [fourier_indicator_stdRightTriangle_axis_fst hξ_ne, norm_div, hnum_neg_eq]
    have hden_norm : ‖4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2‖ = 4 * Real.pi ^ 2 * |ξ| ^ 2 := by
      simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, sq_abs]
    rw [hden_norm]
    calc (1 / (4 * Real.pi)) / |ξ|
        = (Real.pi * |ξ|) / (4 * Real.pi ^ 2 * |ξ| ^ 2) := by
          field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ_ne]
      _ ≤ ‖2 * Real.pi * Complex.I * (ξ : ℂ) - 1 +
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))‖ /
            (4 * Real.pi ^ 2 * |ξ| ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge_pi (by positivity)

/-- Arc-length boundary integral
$\int_{\partial T_0} e^{-2\pi i \zeta \cdot t} \frac{\zeta}{\lVert \zeta \rVert} \cdot
\nu(t)\,d\sigma(t)$ over the three sides of `stdRightTriangle`: bottom $[0, 1] \times \{0\}$
with outward unit normal $(0, -1)$, left $\{0\} \times [0, 1]$ with outward unit normal
$(-1, 0)$, and hypotenuse $s \mapsto (1 - s / \sqrt{2}, s / \sqrt{2})$ on $[0, \sqrt{2}]$ with
outward unit normal $(1 / \sqrt{2}, 1 / \sqrt{2})$. -/
def stdRightTriangleBoundaryIntegral (ζ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let u : EuclideanSpace ℝ (Fin 2) := ‖ζ‖⁻¹ • ζ
  let νBot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let νLeft : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let νHyp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  (∫ s in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![s, 0]⟫_ℝ : ℂ)) *
        (⟪u, νBot⟫_ℝ : ℂ)) +
    (∫ s in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![0, s]⟫_ℝ : ℂ)) *
        (⟪u, νLeft⟫_ℝ : ℂ)) +
    (∫ s in (0 : ℝ)..(Real.sqrt 2),
      Complex.exp (-2 * Real.pi * Complex.I *
        (⟪ζ, WithLp.toLp 2 ![1 - s / Real.sqrt 2, s / Real.sqrt 2]⟫_ℝ : ℂ)) *
        (⟪u, νHyp⟫_ℝ : ℂ))

private lemma integral_hyp_exp {a b : ℝ} (hab : a ≠ b) :
    (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ)) *
      ∫ s in (0 : ℝ)..(Real.sqrt 2),
        Complex.exp (-2 * Real.pi * Complex.I * (((b - a) / Real.sqrt 2 : ℝ) : ℂ) * (s : ℂ))) /
        (Real.sqrt 2 : ℂ) =
      (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ))) /
        (2 * Real.pi * Complex.I * ((b : ℂ) - (a : ℂ))) := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2
  have hc : (b - a) / Real.sqrt 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) hs2
  rw [integral_exp_neg_two_pi_I_mul ((b - a) / Real.sqrt 2) 0 (Real.sqrt 2) hc]
  have hmul : (((b - a) / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = (b : ℂ) - (a : ℂ) := by
    push_cast; field_simp [hs2c]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (((b - a) / Real.sqrt 2 : ℝ) : ℂ) *
        (Real.sqrt 2 : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ)) := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (((b - a) / Real.sqrt 2 : ℝ) : ℂ) *
        (Real.sqrt 2 : ℂ) = -2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) - (a : ℂ)) := by
      rw [mul_assoc, hmul]
    rw [harg, ← Complex.exp_add]; congr 1; ring
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.symm)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [mul_div_assoc', mul_sub, mul_one, hexp]
  push_cast
  field_simp [hpi, Complex.I_ne_zero, hs2c, hba]

/-- **Exact divergence-theorem boundary integral representation for `stdRightTriangle`**:
for every $\zeta \neq 0$,
$\widehat{\mathbf{1}_{T_0}}(\zeta) = -\frac{1}{2\pi i \lVert \zeta \rVert}
\int_{\partial T_0} e^{-2\pi i \zeta \cdot t} \frac{\zeta}{\lVert \zeta \rVert} \cdot
\nu(t)\,d\sigma(t)$. -/
theorem fourier_indicator_stdRightTriangle_eq_boundary_integral
    {ζ : EuclideanSpace ℝ (Fin 2)} (hζ : ζ ≠ 0) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ =
      -(1 / (2 * Real.pi * Complex.I * (‖ζ‖ : ℂ))) *
        stdRightTriangleBoundaryIntegral ζ := by
  have hζ_vec : ζ = WithLp.toLp 2 ![ζ 0, ζ 1] := by ext i; fin_cases i <;> rfl
  have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hnorm_c : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hnorm_sq_c : (‖ζ‖ : ℂ) ^ 2 = (ζ 0 : ℂ) ^ 2 + (ζ 1 : ℂ) ^ 2 := by
    have hsq : ‖ζ‖ ^ 2 = (ζ 0) ^ 2 + (ζ 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    exact_mod_cast hsq
  have hbot : (∫ s in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![s, 0]⟫_ℝ : ℂ)) *
        (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![0, -1]⟫_ℝ : ℂ)) =
      (-(ζ 1 : ℂ) * ∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (s : ℂ))) / (‖ζ‖ : ℂ) := by
    rw [intervalIntegral.integral_mul_const]
    have hu1 : ((⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![0, -1]⟫_ℝ : ℝ) : ℂ) =
        -(ζ 1 : ℂ) / (‖ζ‖ : ℂ) := by
      rw [real_inner_smul_left]; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have he1 : (fun s : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![s, 0]⟫_ℝ : ℂ))) =
        fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (s : ℂ)) := by
      ext s; congr 1; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hu1, he1]; ring
  have hleft : (∫ s in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![0, s]⟫_ℝ : ℂ)) *
        (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![-1, 0]⟫_ℝ : ℂ)) =
      (-(ζ 0 : ℂ) * ∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (s : ℂ))) / (‖ζ‖ : ℂ) := by
    rw [intervalIntegral.integral_mul_const]
    have hu2 : ((⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![-1, 0]⟫_ℝ : ℝ) : ℂ) =
        -(ζ 0 : ℂ) / (‖ζ‖ : ℂ) := by
      rw [real_inner_smul_left]; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have he2 : (fun s : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![0, s]⟫_ℝ : ℂ))) =
        fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (s : ℂ)) := by
      ext s; congr 1; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hu2, he2]; ring
  have hhyp : (∫ s in (0 : ℝ)..(Real.sqrt 2),
      Complex.exp (-2 * Real.pi * Complex.I *
        (⟪ζ, WithLp.toLp 2 ![1 - s / Real.sqrt 2, s / Real.sqrt 2]⟫_ℝ : ℂ)) *
        (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]⟫_ℝ : ℂ)) =
      (((ζ 0 : ℂ) + (ζ 1 : ℂ)) * ((Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ)) *
        ∫ s in (0 : ℝ)..(Real.sqrt 2),
          Complex.exp (-2 * Real.pi * Complex.I *
            (((ζ 1 - ζ 0) / Real.sqrt 2 : ℝ) : ℂ) * (s : ℂ))) /
        (Real.sqrt 2 : ℂ))) / (‖ζ‖ : ℂ) := by
    rw [intervalIntegral.integral_mul_const]
    have hu3 : ((⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]⟫_ℝ : ℝ) : ℂ) =
        ((ζ 0 : ℂ) + (ζ 1 : ℂ)) / ((Real.sqrt 2 : ℂ) * (‖ζ‖ : ℂ)) := by
      rw [real_inner_smul_left]; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have he3 : (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I *
        (⟪ζ, WithLp.toLp 2 ![1 - s / Real.sqrt 2, s / Real.sqrt 2]⟫_ℝ : ℂ))) =
        fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((ζ 1 - ζ 0) / Real.sqrt 2 : ℝ) : ℂ) * (s : ℂ)) := by
      ext s
      rw [← Complex.exp_add]
      congr 1
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    rw [hu3, he3, intervalIntegral.integral_const_mul]; ring
  have hbot_zero : ζ 0 = 0 →
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![s, 0]⟫_ℝ : ℂ)) *
          (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![0, -1]⟫_ℝ : ℂ)) =
        -(ζ 1 : ℂ) / (‖ζ‖ : ℂ) := fun h0 ↦ by
    rw [hbot, h0]; simp
  have hbot_ne : ζ 0 ≠ 0 →
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![s, 0]⟫_ℝ : ℂ)) *
          (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![0, -1]⟫_ℝ : ℂ)) =
        (-(ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ))) /
          (2 * Real.pi * Complex.I * (ζ 0 : ℂ)))) / (‖ζ‖ : ℂ) := fun h0 ↦ by
    rw [hbot]
    congr 2
    convert integral_exp_neg_two_pi_I_mul (ζ 0) 0 1 h0 using 2; simp
  have hleft_zero : ζ 1 = 0 →
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![0, s]⟫_ℝ : ℂ)) *
          (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![-1, 0]⟫_ℝ : ℂ)) =
        -(ζ 0 : ℂ) / (‖ζ‖ : ℂ) := fun h1 ↦ by
    rw [hleft, h1]; simp
  have hleft_ne : ζ 1 ≠ 0 →
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, WithLp.toLp 2 ![0, s]⟫_ℝ : ℂ)) *
          (⟪‖ζ‖⁻¹ • ζ, WithLp.toLp 2 ![-1, 0]⟫_ℝ : ℂ)) =
        (-(ζ 0 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
          (2 * Real.pi * Complex.I * (ζ 1 : ℂ)))) / (‖ζ‖ : ℂ) := fun h1 ↦ by
    rw [hleft]
    congr 2
    convert integral_exp_neg_two_pi_I_mul (ζ 1) 0 1 h1 using 2; simp
  have hpref : ∀ A : ℂ, -(1 / (2 * Real.pi * Complex.I * (‖ζ‖ : ℂ))) * (A / (‖ζ‖ : ℂ)) =
      -A / (2 * Real.pi * Complex.I * ((ζ 0 : ℂ) ^ 2 + (ζ 1 : ℂ) ^ 2)) := fun A ↦ by
    rw [← hnorm_sq_c]
    field_simp [hpi_c, Complex.I_ne_zero, hnorm_c]
  by_cases h0 : ζ 0 = 0 <;> by_cases h1 : ζ 1 = 0
  · exact absurd (by rw [hζ_vec]; ext i; fin_cases i <;> simp [h0, h1]) hζ
  · have h1c : (ζ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    have hhyp1 := integral_hyp_exp (show ζ 0 ≠ ζ 1 by rw [h0]; exact Ne.symm h1)
    dsimp only [stdRightTriangleBoundaryIntegral]
    rw [hbot_zero h0, hleft_ne h1, hhyp, hhyp1, h0]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero,
      add_zero, zero_add, sub_zero]
    rw [show -(ζ 1 : ℂ) / (‖ζ‖ : ℂ) +
        (ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
          (2 * Real.pi * Complex.I * (ζ 1 : ℂ))) / (‖ζ‖ : ℂ) =
        (-(ζ 1 : ℂ) + (ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
          (2 * Real.pi * Complex.I * (ζ 1 : ℂ)))) / (‖ζ‖ : ℂ) by ring, hpref]
    conv_lhs => rw [hζ_vec, h0, fourier_indicator_stdRightTriangle_axis_snd h1]
    rw [h0]; norm_num
    field_simp [hpi_c, Complex.I_ne_zero, h1c]
    simp only [Complex.I_sq]; ring
  · have h0c : (ζ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hhyp0 := integral_hyp_exp (show ζ 0 ≠ ζ 1 by rw [h1]; exact h0)
    dsimp only [stdRightTriangleBoundaryIntegral]
    rw [hbot_ne h0, hleft_zero h1, hhyp, hhyp0, h1]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero,
      add_zero, zero_add]
    rw [show -(ζ 0 : ℂ) / (‖ζ‖ : ℂ) +
        (ζ 0 : ℂ) * ((Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ)) - 1) /
          (2 * Real.pi * Complex.I * ((0 : ℂ) - (ζ 0 : ℂ)))) / (‖ζ‖ : ℂ) =
        (-(ζ 0 : ℂ) + (ζ 0 : ℂ) * ((Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ)) - 1) /
          (2 * Real.pi * Complex.I * ((0 : ℂ) - (ζ 0 : ℂ))))) / (‖ζ‖ : ℂ) by ring, hpref]
    conv_lhs => rw [hζ_vec, h1, fourier_indicator_stdRightTriangle_axis_fst h0]
    rw [h1]; norm_num
    field_simp [hpi_c, Complex.I_ne_zero, h0c]
    simp only [Complex.I_sq]; ring
  · have h0c : (ζ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have h1c : (ζ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    by_cases heq : ζ 0 = ζ 1
    · dsimp only [stdRightTriangleBoundaryIntegral]
      rw [hbot_ne h0, hleft_ne h1, hhyp, heq]
      simp only [sub_self, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one,
        mul_div_cancel_right₀ _ hs2c]
      rw [show -(ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
            (2 * Real.pi * Complex.I * (ζ 1 : ℂ))) / (‖ζ‖ : ℂ) +
          -(ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
            (2 * Real.pi * Complex.I * (ζ 1 : ℂ))) / (‖ζ‖ : ℂ) +
          ((ζ 1 : ℂ) + (ζ 1 : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ)) /
            (‖ζ‖ : ℂ) =
          (-2 * (ζ 1 : ℂ) * ((1 - Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) /
            (2 * Real.pi * Complex.I * (ζ 1 : ℂ))) +
            2 * (ζ 1 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ))) / (‖ζ‖ : ℂ) by
        ring, hpref, heq]
      conv_lhs => rw [hζ_vec, heq, fourier_indicator_stdRightTriangle_diag h1]
      field_simp [hpi_c, Complex.I_ne_zero, h1c]
      simp only [Complex.I_sq]; ring
    · have hsubc : (ζ 0 : ℂ) - (ζ 1 : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne heq)
      have hsubc' : (ζ 1 : ℂ) - (ζ 0 : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (Complex.ofReal_injective.ne heq))
      have hsumc : (ζ 0 : ℂ) ^ 2 + (ζ 1 : ℂ) ^ 2 ≠ 0 := by
        rw [← hnorm_sq_c]; exact pow_ne_zero 2 hnorm_c
      have hhypg := integral_hyp_exp heq
      dsimp only [stdRightTriangleBoundaryIntegral]
      rw [hbot_ne h0, hleft_ne h1, hhyp, hhypg]
      rw [show ∀ a b c n : ℂ, a / n + b / n + c / n = (a + b + c) / n by intro a b c n; ring,
        hpref]
      conv_lhs => rw [hζ_vec, fourier_indicator_stdRightTriangle_generic h0 h1 heq]
      field_simp [hpi_c, Complex.I_ne_zero, h0c, h1c, hsubc, hsubc', hsumc]
      simp only [Complex.I_sq]; ring

/-- **Counterexample to the omitted $2\pi$ factor in the Section 4 boundary integral**:
at $\zeta = e_0 = (1, 0)$ ($\zeta \neq 0$), $\widehat{\mathbf{1}_{T_0}}(e_0) = -i / (2\pi)$,
whereas the formula with prefactor $-\frac{1}{i\lVert \zeta \rVert}$ evaluates to $-i$. -/
theorem not_literal_boundary_integral_at_e₀ :
    let ζ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ζ ≠ 0 ∧
      𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ = -Complex.I / (2 * Real.pi) ∧
      -(1 / (Complex.I * (‖ζ‖ : ℂ))) * stdRightTriangleBoundaryIntegral ζ = -Complex.I ∧
      𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ ≠
        -(1 / (Complex.I * (‖ζ‖ : ℂ))) * stdRightTriangleBoundaryIntegral ζ := by
  intro ζ
  have hζ_vec : ζ = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [ζ, EuclideanSpace.single]
  have hnorm : ‖ζ‖ = 1 := by simp [ζ, PiLp.norm_single]
  have hne : ζ ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this; norm_num at this
  have hfourier : 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ =
      -Complex.I / (2 * Real.pi) := by
    rw [hζ_vec, fourier_indicator_stdRightTriangle_axis_fst one_ne_zero]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I) = 1 := by
      rw [show (-2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.ofReal_one, mul_one, mul_one, hexp]
    field_simp [hpi, Complex.I_ne_zero]; ring
  have hrep := fourier_indicator_stdRightTriangle_eq_boundary_integral hne
  rw [hfourier, hnorm, Complex.ofReal_one, mul_one] at hrep
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb : stdRightTriangleBoundaryIntegral ζ = -1 := by
    have hmul := congrArg (· * -(2 * (Real.pi : ℂ) * Complex.I)) hrep
    field_simp [hpi, Complex.I_ne_zero] at hmul
    simp only [Complex.I_sq] at hmul
    linear_combination -hmul
  have hlit : -(1 / (Complex.I * (‖ζ‖ : ℂ))) * stdRightTriangleBoundaryIntegral ζ = -Complex.I := by
    rw [hnorm, Complex.ofReal_one, mul_one, hb]
    field_simp [Complex.I_ne_zero]
    simp only [Complex.I_sq]; ring
  have hneq : (-Complex.I / (2 * (Real.pi : ℂ))) ≠ -Complex.I := by
    intro heq
    have him := congrArg Complex.im heq
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, Complex.neg_im, Complex.I_im] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have heq' : (-1 : ℝ) = -1 * (2 * Real.pi) := (div_eq_iff h2pi).mp him
    linarith [Real.pi_gt_three]
  exact ⟨hne, hfourier, hlit, by rw [hfourier, hlit]; exact hneq⟩

end TriangleBoundary

end Papers.arxiv_2509_05782

end
