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

public import Papers.arxiv_2509_05782.TriangleBoundary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Zero-Free Horizontal Strips and Non-Spectrality of `T₀` (`arXiv:2509.05782`, §4.3b)

Formalizes the second half of the zero-free strip non-spectrality proof in Section 4 of Mihail N.
Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials* (`arXiv:2509.05782v1`,
lines 267–281):

Establishing the gradient decay bound
$\lVert \nabla \widehat{\mathbf{1}_{T_0}}(\zeta) \rVert \le C / \lVert \zeta \rVert$ for
$\lVert \zeta \rVert \ge 1$ (`\eqref{grad-ft-bound}`), combining it with the horizontal-axis lower
bound from `Papers/arxiv_2509_05782/TriangleBoundary.lean` to obtain a zero-free horizontal strip
$\{\lvert \xi \rvert \ge K,\ \lvert \eta \rvert < \varepsilon\}$,
and deducing a second independent proof of non-spectrality of $T_0$.

See `Papers/arxiv_2509_05782/TriangleBoundary.lean` for §4.3a (`mk.tex` lines 246–266: projection
$g(x)$, derivative measure $\mu = \delta_0 - \mathbf{1}_{[0, 1]}\,dx$, axis lower bound
`\eqref{ft-bound}`, exact divergence-theorem boundary integral on $\partial T_0$, and
`not_literal_boundary_integral_at_e₀`), and `Papers/arxiv_2509_05782/TriangleAffine.lean` for
non-tiling of $T_0$ and affine invariance to arbitrary non-degenerate planar triangles.

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `exists_norm_fderiv_fourier_stdRightTriangle_le`
* `exists_zero_free_strip_fourier_stdRightTriangle`
* `not_isSpectralSet_stdRightTriangle_via_strips`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`, Section 4, lines 267–281):
* Gradient decay `\eqref{grad-ft-bound}`, zero-free horizontal strips `\label{fig:no-zeros}`, and
  non-spectrality of $T_0$ (lines 267–281): `exists_norm_fderiv_fourier_stdRightTriangle_le`,
  `exists_zero_free_strip_fourier_stdRightTriangle`,
  `not_isSpectralSet_stdRightTriangle_via_strips`.

## Formalization Notes

None in this module (see `Papers/arxiv_2509_05782/TriangleBoundary.lean` and
`Papers/arxiv_2509_05782/README.md` (`## Formalization Notes`) for the Section 4 boundary-integral
prefactor discrepancy in `mk.tex` lines 260–266).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Gradient Decay and Zero-Free Horizontal Strips -/

section TriangleStrips

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma vec2_zero (x y : ℝ) : (vec2 x y) 0 = x := rfl

private lemma vec2_one (x y : ℝ) : (vec2 x y) 1 = y := rfl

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

private lemma integrableOn_grad_integrand_stdRightTriangle
    (ζ v : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (-2 * Real.pi * Complex.I * (⟪x, v⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)))
      stdRightTriangle volume := by
  refine Measure.integrableOn_of_bounded (M := 4 * Real.pi * ‖v‖)
    (by rw [volume_stdRightTriangle]; norm_num) ?_
    (ae_restrict_of_forall_mem measurableSet_stdRightTriangle fun x hx ↦ ?_)
  · fun_prop
  · rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    have hxb : ‖x‖ ≤ 2 := norm_le_two_of_mem_stdRightTriangle hx
    calc ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪x, v⟫_ℝ : ℂ)‖
        = 2 * Real.pi * |⟪x, v⟫_ℝ| := by
          simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ 2 * Real.pi * (‖x‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm x v
      _ ≤ 2 * Real.pi * (2 * ‖v‖) := by gcongr
      _ = 4 * Real.pi * ‖v‖ := by ring

private def fourierStdRightTriangleDeriv
    (ζ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in stdRightTriangle,
          (-2 * Real.pi * Complex.I * (⟪x, v⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))
      map_add' := fun v₁ v₂ ↦ by
        have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
              (-2 * Real.pi * Complex.I * (⟪x, v₁ + v₂⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))) =
            fun x ↦
              (-2 * Real.pi * Complex.I * (⟪x, v₁⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) +
              (-2 * Real.pi * Complex.I * (⟪x, v₂⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) := by
          ext x; rw [inner_add_right]; push_cast; ring
        rw [hcongr, integral_add (integrableOn_grad_integrand_stdRightTriangle ζ v₁)
          (integrableOn_grad_integrand_stdRightTriangle ζ v₂)]
      map_smul' := fun r v ↦ by
        have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
              (-2 * Real.pi * Complex.I * (⟪x, r • v⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))) =
            fun x ↦ (r : ℂ) *
              ((-2 * Real.pi * Complex.I * (⟪x, v⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))) := by
          ext x; rw [real_inner_smul_right]; push_cast; ring
        rw [hcongr, integral_const_mul, RingHom.id_apply, Complex.real_smul] }
    (2 * Real.pi)
    (fun v ↦ by
      have hfin : volume stdRightTriangle < ⊤ := by
        rw [volume_stdRightTriangle]; norm_num
      have hbd : ∀ x ∈ stdRightTriangle,
          ‖(-2 * Real.pi * Complex.I * (⟪x, v⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))‖ ≤
            4 * Real.pi * ‖v‖ := fun x hx ↦ by
        rw [norm_mul, Complex.norm_exp]
        have hre : (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
        have hxb : ‖x‖ ≤ 2 := norm_le_two_of_mem_stdRightTriangle hx
        calc ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪x, v⟫_ℝ : ℂ)‖
            = 2 * Real.pi * |⟪x, v⟫_ℝ| := by
              simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          _ ≤ 2 * Real.pi * (‖x‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm x v
          _ ≤ 2 * Real.pi * (2 * ‖v‖) := by gcongr
          _ = 4 * Real.pi * ‖v‖ := by ring
      calc ‖∫ x in stdRightTriangle,
              (-2 * Real.pi * Complex.I * (⟪x, v⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ))‖
          ≤ (4 * Real.pi * ‖v‖) * (volume stdRightTriangle).toReal :=
            norm_setIntegral_le_of_norm_le_const hfin hbd
        _ = 2 * Real.pi * ‖v‖ := by
            rw [volume_stdRightTriangle]
            norm_num
            ring)

private lemma fourier_indicator_stdRightTriangle_eq_setIntegral
    (ζ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ =
      ∫ x in stdRightTriangle, Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) := by
  change ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.fourierChar (-⟪x, ζ⟫_ℝ) • stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)) x = _
  rw [← integral_indicator measurableSet_stdRightTriangle]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ stdRightTriangle
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, mul_one]
    congr 1
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

private lemma hasFDerivAt_fourier_indicator_stdRightTriangle
    (ζ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))))
      (fourierStdRightTriangleDeriv ζ) ζ := by
  rw [hasFDerivAt_iff_tendsto]
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (8 * Real.pi ^ 2) * ‖x - ζ‖)
      (𝓝 ζ) (𝓝 0) := by
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - ζ) (𝓝 ζ) (𝓝 0) := by
      simpa using (tendsto_id.sub tendsto_const_nhds :
        Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - ζ) (𝓝 ζ) (𝓝 (ζ - ζ)))
    simpa using (tendsto_norm_zero.comp h0).const_mul (8 * Real.pi ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  have hball : Metric.ball ζ (1 / (4 * Real.pi)) ∈ 𝓝 ζ :=
    Metric.ball_mem_nhds ζ (by positivity)
  filter_upwards [hball] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  set v : EuclideanSpace ℝ (Fin 2) := x - ζ
  have hx_eq : x = ζ + v := (add_sub_cancel ζ x).symm
  rw [hx_eq]
  have hint_exp : ∀ w : EuclideanSpace ℝ (Fin 2),
      IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, w⟫_ℝ : ℂ)))
        stdRightTriangle volume := fun w ↦ by
    refine Measure.integrableOn_of_bounded (M := 1)
      (by rw [volume_stdRightTriangle]; norm_num) ?_ (Eventually.of_forall fun y ↦ ?_)
    · fun_prop
    · rw [Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (⟪y, w⟫_ℝ : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
  rw [fourier_indicator_stdRightTriangle_eq_setIntegral (ζ + v),
    fourier_indicator_stdRightTriangle_eq_setIntegral ζ]
  change ‖v‖⁻¹ *
    ‖(∫ y in stdRightTriangle, Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ + v⟫_ℝ : ℂ))) -
      (∫ y in stdRightTriangle, Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ))) -
      (∫ y in stdRightTriangle,
        (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)))‖ ≤
    8 * Real.pi ^ 2 * ‖v‖
  have hsub12 : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ + v⟫_ℝ : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)))
      stdRightTriangle volume :=
    (hint_exp (ζ + v)).sub (hint_exp ζ)
  rw [← integral_sub (hint_exp (ζ + v)) (hint_exp ζ),
    ← integral_sub hsub12 (integrableOn_grad_integrand_stdRightTriangle ζ v)]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ + v⟫_ℝ : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) -
          (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ))) =
      fun y ↦
        Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) - 1 -
            (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ))) := by
    ext y
    have hexp_add : Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ + v⟫_ℝ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [inner_add_right]
      push_cast
      ring
    rw [hexp_add]
    ring
  rw [hcongr]
  have hfin : volume stdRightTriangle < ⊤ := by
    rw [volume_stdRightTriangle]; norm_num
  have hbd : ∀ y ∈ stdRightTriangle,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) - 1 -
          (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)))‖ ≤
        16 * Real.pi ^ 2 * ‖v‖ ^ 2 := fun y hy ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
    have hyb : ‖y‖ ≤ 2 := norm_le_two_of_mem_stdRightTriangle hy
    set w : ℂ := -2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)
    have hwnorm : ‖w‖ ≤ 4 * Real.pi * ‖v‖ := by
      dsimp only [w]
      calc ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪y, v⟫_ℝ : ℂ)‖
          = 2 * Real.pi * |⟪y, v⟫_ℝ| := by
            simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        _ ≤ 2 * Real.pi * (‖y‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm y v
        _ ≤ 2 * Real.pi * (2 * ‖v‖) := by gcongr
        _ = 4 * Real.pi * ‖v‖ := by ring
    have hw1 : ‖w‖ ≤ 1 := by
      have h4 : 4 * Real.pi * ‖v‖ ≤ 1 := by
        have hpos : 0 < 4 * Real.pi := by positivity
        nlinarith [(lt_div_iff₀ hpos).mp hx]
      exact hwnorm.trans h4
    calc ‖Complex.exp w - 1 - w‖
        ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hw1
      _ ≤ (4 * Real.pi * ‖v‖) ^ 2 := by gcongr
      _ = 16 * Real.pi ^ 2 * ‖v‖ ^ 2 := by ring
  have hint_le :
      ‖∫ y in stdRightTriangle,
          Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) - 1 -
              (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)))‖ ≤
        8 * Real.pi ^ 2 * ‖v‖ ^ 2 := by
    calc ‖∫ y in stdRightTriangle,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) - 1 -
                (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)))‖
        ≤ (16 * Real.pi ^ 2 * ‖v‖ ^ 2) * (volume stdRightTriangle).toReal :=
          norm_setIntegral_le_of_norm_le_const hfin hbd
      _ = 8 * Real.pi ^ 2 * ‖v‖ ^ 2 := by
          rw [volume_stdRightTriangle]
          norm_num
          ring
  by_cases hv0 : v = 0
  · rw [hv0]; simp
  · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    calc ‖v‖⁻¹ *
          ‖∫ y in stdRightTriangle,
              Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
                (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)) - 1 -
                  (-2 * Real.pi * Complex.I * (⟪y, v⟫_ℝ : ℂ)))‖
        ≤ ‖v‖⁻¹ * (8 * Real.pi ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = 8 * Real.pi ^ 2 * ‖v‖ := by field_simp [hvp.ne']

private lemma norm_integral_linear_mul_exp_neg_two_pi_I_le
    {c : ℝ} (hc : 1 / 2 ≤ |c|) (α β : ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    ‖∫ s in (0 : ℝ)..L,
      ((α + β * s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (s : ℂ))‖ ≤
      (2 * |α| + 3 * |β|) / (2 * Real.pi * |c|) := by
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
  let k : ℂ := -2 * Real.pi * Complex.I * (c : ℂ)
  have hk : k ≠ 0 := neg_two_pi_I_mul_ne_zero hc_ne
  have hknorm : ‖k‖ = 2 * Real.pi * |c| := by
    dsimp only [k]
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hk_ge_one : 1 ≤ 2 * Real.pi * |c| := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  let F : ℝ → ℂ := fun s ↦
    Complex.exp (k * (s : ℂ)) * ((((α : ℂ) + (β : ℂ) * (s : ℂ)) / k) - (β : ℂ) / k ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (((α + β * s : ℝ) : ℂ) * Complex.exp (k * (s : ℂ))) s := fun s _ ↦ by
    have hks : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul k
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)))
        (Complex.exp (k * (s : ℂ)) * k) s := hks.cexp
    have hlin : HasDerivAt
        (fun t : ℝ ↦ (((α : ℂ) + (β : ℂ) * (t : ℂ)) / k) - (β : ℂ) / k ^ 2)
        ((β : ℂ) / k) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (α : ℂ) + (β : ℂ) * (t : ℂ)) (β : ℂ) s :=
        ((hasDerivAt_const s (α : ℂ)).add
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (β : ℂ))).congr_deriv (by simp)
      simpa using (h1.div_const k).sub_const ((β : ℂ) / k ^ 2)
    refine (hexp.mul hlin).congr_deriv ?_
    push_cast
    field_simp [hk]
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ((α + β * s : ℝ) : ℂ) * Complex.exp (k * (s : ℂ))) volume 0 L := by
    refine Continuous.intervalIntegrable ?_ 0 L
    exact (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul continuous_id))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp_norm : ∀ s : ℝ, ‖Complex.exp (k * (s : ℂ))‖ = 1 := fun s ↦ by
    rw [Complex.norm_exp]
    have hre : (k * (s : ℂ)).re = 0 := by dsimp only [k]; simp
    rw [hre, Real.exp_zero]
  have hβk2 : ‖(β : ℂ) / k ^ 2‖ ≤ |β| / (2 * Real.pi * |c|) := by
    rw [norm_div, norm_pow, hknorm, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < 2 * Real.pi * |c| := by linarith
    exact div_le_div_of_nonneg_left (abs_nonneg β) hpos (by nlinarith)
  have hFL : ‖F L‖ ≤ (|α| + 2 * |β|) / (2 * Real.pi * |c|) := by
    dsimp only [F]
    rw [norm_mul, hexp_norm L, one_mul]
    have h1 : ‖(((α : ℂ) + (β : ℂ) * (L : ℂ)) / k)‖ ≤ (|α| + |β|) / (2 * Real.pi * |c|) := by
      rw [norm_div, hknorm]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      calc ‖(α : ℂ) + (β : ℂ) * (L : ℂ)‖
          ≤ ‖(α : ℂ)‖ + ‖(β : ℂ) * (L : ℂ)‖ := norm_add_le _ _
        _ = |α| + |β| * |L| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |α| + |β| * 1 := by
            gcongr; rw [abs_of_nonneg hL0]; exact hL1
        _ = |α| + |β| := by ring
    calc ‖(((α : ℂ) + (β : ℂ) * (L : ℂ)) / k) - (β : ℂ) / k ^ 2‖
        ≤ ‖(((α : ℂ) + (β : ℂ) * (L : ℂ)) / k)‖ + ‖(β : ℂ) / k ^ 2‖ := norm_sub_le _ _
      _ ≤ (|α| + |β|) / (2 * Real.pi * |c|) + |β| / (2 * Real.pi * |c|) := add_le_add h1 hβk2
      _ = (|α| + 2 * |β|) / (2 * Real.pi * |c|) := by ring
  have hF0 : ‖F 0‖ ≤ (|α| + |β|) / (2 * Real.pi * |c|) := by
    dsimp only [F]
    rw [norm_mul, hexp_norm 0, one_mul]
    have h1 : ‖(((α : ℂ) + (β : ℂ) * ((0 : ℝ) : ℂ)) / k)‖ = |α| / (2 * Real.pi * |c|) := by
      simp [hknorm, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(((α : ℂ) + (β : ℂ) * ((0 : ℝ) : ℂ)) / k) - (β : ℂ) / k ^ 2‖
        ≤ ‖(((α : ℂ) + (β : ℂ) * ((0 : ℝ) : ℂ)) / k)‖ + ‖(β : ℂ) / k ^ 2‖ := norm_sub_le _ _
      _ ≤ |α| / (2 * Real.pi * |c|) + |β| / (2 * Real.pi * |c|) := add_le_add h1.le hβk2
      _ = (|α| + |β|) / (2 * Real.pi * |c|) := by ring
  calc ‖F L - F 0‖
      ≤ ‖F L‖ + ‖F 0‖ := norm_sub_le _ _
    _ ≤ (|α| + 2 * |β|) / (2 * Real.pi * |c|) + (|α| + |β|) / (2 * Real.pi * |c|) :=
        add_le_add hFL hF0
    _ = (2 * |α| + 3 * |β|) / (2 * Real.pi * |c|) := by ring

private lemma fourierStdRightTriangleDeriv_eq_iterated_xy
    (ζ v : EuclideanSpace ℝ (Fin 2)) :
    fourierStdRightTriangleDeriv ζ v =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (x : ℂ)) *
          ((-2 * Real.pi * Complex.I) *
            ∫ y in (0 : ℝ)..(1 - x),
              ((v 0 * x + v 1 * y : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (y : ℂ))) := by
  change ∫ z in stdRightTriangle,
    (-2 * Real.pi * Complex.I * (⟪z, v⟫_ℝ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪z, ζ⟫_ℝ : ℂ)) = _
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦
    (-2 * Real.pi * Complex.I * (⟪z, v⟫_ℝ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪z, ζ⟫_ℝ : ℂ))
  have hg_int : Integrable (stdRightTriangle.indicator g) volume :=
    (integrableOn_grad_integrand_stdRightTriangle ζ v).integrable_indicator
      measurableSet_stdRightTriangle
  rw [← integral_indicator measurableSet_stdRightTriangle]
  let eLp : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable }
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow.symm).trans eLp
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have he : ∀ p : ℝ × ℝ, e p = vec2 p.1 p.2 := fun p ↦ by
    ext i; fin_cases i <;> rfl
  rw [← hmp.integral_comp' (stdRightTriangle.indicator g),
    integral_prod (fun p : ℝ × ℝ ↦ stdRightTriangle.indicator g (e p))
      ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int)]
  simp only [he]
  have houter : (∫ x : ℝ, ∫ y : ℝ, stdRightTriangle.indicator g (vec2 x y)) =
      ∫ x in (0 : ℝ)..1, ∫ y : ℝ, stdRightTriangle.indicator g (vec2 x y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      have hy0 : ∀ y : ℝ, vec2 x y ∉ stdRightTriangle := by
        intro y hm
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one] at hm
        exact hx ⟨hm.1, by linarith [hm.2.1, hm.2.2]⟩
      simp [hy0]
  rw [houter, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Icc,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun (E := ℂ) (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    fun x hx ↦ ?_
  rw [Set.mem_Icc] at hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hinner : (∫ y : ℝ, stdRightTriangle.indicator g (vec2 x y)) =
      ∫ y in (0 : ℝ)..(1 - x),
        Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (x : ℂ)) *
          ((-2 * Real.pi * Complex.I) *
            (((v 0 * x + v 1 * y : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (y : ℂ)))) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
    · rw [Set.mem_Icc] at hy
      have hmem : vec2 x y ∈ stdRightTriangle := by
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
        exact ⟨hx0, hy.1, by linarith [hy.2]⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Icc.mpr hy)]
      dsimp only [g]
      have hinner1 : ⟪vec2 x y, ζ⟫_ℝ = x * ζ 0 + y * ζ 1 := by
        simp [vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have hinner2 : ⟪vec2 x y, v⟫_ℝ = x * v 0 + y * v 1 := by
        simp [vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      rw [hinner1, hinner2]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((x * ζ 0 + y * ζ 1 : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (y : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    · have hnot : vec2 x y ∉ stdRightTriangle := by
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
        rintro ⟨_, hyge, hsum⟩
        exact hy ⟨hyge, by linarith⟩
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
  rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma fourierStdRightTriangleDeriv_eq_iterated_yx
    (ζ v : EuclideanSpace ℝ (Fin 2)) :
    fourierStdRightTriangleDeriv ζ v =
      ∫ y in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (y : ℂ)) *
          ((-2 * Real.pi * Complex.I) *
            ∫ x in (0 : ℝ)..(1 - y),
              ((v 1 * y + v 0 * x : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (x : ℂ))) := by
  let swap2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ vec2 (z 1) (z 0)
      invFun := fun z ↦ vec2 (z 1) (z 0)
      left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun z w ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r z ↦ by ext i; fin_cases i <;> rfl
      norm_map' := fun z ↦ by
        have hsq : ‖vec2 (z 1) (z 0)‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp [vec2, Real.norm_eq_abs, add_comm]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hmp : MeasurePreserving swap2 volume volume :=
    swap2.measurePreserving
  have hpre : swap2 ⁻¹' stdRightTriangle = stdRightTriangle := by
    ext z
    simp only [Set.mem_preimage, mem_stdRightTriangle_iff, swap2,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      vec2_zero, vec2_one]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
  have hinner_swap : ∀ z w : EuclideanSpace ℝ (Fin 2),
      ⟪swap2 z, w⟫_ℝ = ⟪z, swap2 w⟫_ℝ := fun z w ↦ by
    simp [swap2, vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]; ring
  have heq_deriv : fourierStdRightTriangleDeriv ζ v =
      fourierStdRightTriangleDeriv (swap2 ζ) (swap2 v) := by
    change ∫ z in stdRightTriangle,
      (-2 * Real.pi * Complex.I * (⟪z, v⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪z, ζ⟫_ℝ : ℂ)) =
      ∫ z in stdRightTriangle,
        (-2 * Real.pi * Complex.I * (⟪z, swap2 v⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪z, swap2 ζ⟫_ℝ : ℂ))
    rw [← hmp.setIntegral_preimage_emb swap2.toHomeomorph.measurableEmbedding, hpre]
    refine setIntegral_congr_fun (E := ℂ) measurableSet_stdRightTriangle fun z _ ↦ ?_
    rw [hinner_swap z v, hinner_swap z ζ]
  rw [heq_deriv, fourierStdRightTriangleDeriv_eq_iterated_xy]
  rfl

private lemma norm_fourierStdRightTriangleDeriv_le_of_fst
    {ζ : EuclideanSpace ℝ (Fin 2)} (hζ0 : 1 / 2 ≤ |ζ 0|) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖fourierStdRightTriangleDeriv ζ v‖ ≤ 5 * (|v 0| + |v 1|) / |ζ 0| := by
  rw [fourierStdRightTriangleDeriv_eq_iterated_yx]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * (|v 0| + |v 1|) / |ζ 0|)
    fun y hy ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hy
  rw [norm_mul, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (ζ 1 : ℂ) * (y : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul, norm_mul]
  have h2pi : ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  have hlin := norm_integral_linear_mul_exp_neg_two_pi_I_le hζ0 (v 1 * y) (v 0)
    (L := 1 - y) (by linarith [hy.2]) (by linarith [hy.1])
  have hy_abs : |v 1 * y| ≤ |v 1| := by
    rw [abs_mul, abs_of_pos hy.1]
    nlinarith [abs_nonneg (v 1), hy.2]
  have hnum : 2 * |v 1 * y| + 3 * |v 0| ≤ 5 * (|v 0| + |v 1|) := by
    linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  calc (2 * Real.pi) *
        ‖∫ x in (0 : ℝ)..(1 - y),
          ((v 1 * y + v 0 * x : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ζ 0 : ℂ) * (x : ℂ))‖
      ≤ (2 * Real.pi) * ((2 * |v 1 * y| + 3 * |v 0|) / (2 * Real.pi * |ζ 0|)) := by gcongr
    _ = (2 * |v 1 * y| + 3 * |v 0|) / |ζ 0| := by
        field_simp [Real.pi_ne_zero]
    _ ≤ 5 * (|v 0| + |v 1|) / |ζ 0| :=
        div_le_div_of_nonneg_right hnum (by linarith)

private lemma norm_fourierStdRightTriangleDeriv_le_of_snd
    {ζ : EuclideanSpace ℝ (Fin 2)} (hζ1 : 1 / 2 ≤ |ζ 1|) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖fourierStdRightTriangleDeriv ζ v‖ ≤ 5 * (|v 0| + |v 1|) / |ζ 1| := by
  rw [fourierStdRightTriangleDeriv_eq_iterated_xy]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * (|v 0| + |v 1|) / |ζ 1|)
    fun x hx ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [norm_mul, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (ζ 0 : ℂ) * (x : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul, norm_mul]
  have h2pi : ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  have hlin := norm_integral_linear_mul_exp_neg_two_pi_I_le hζ1 (v 0 * x) (v 1)
    (L := 1 - x) (by linarith [hx.2]) (by linarith [hx.1])
  have hx_abs : |v 0 * x| ≤ |v 0| := by
    rw [abs_mul, abs_of_pos hx.1]
    nlinarith [abs_nonneg (v 0), hx.2]
  have hnum : 2 * |v 0 * x| + 3 * |v 1| ≤ 5 * (|v 0| + |v 1|) := by
    linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  calc (2 * Real.pi) *
        ‖∫ y in (0 : ℝ)..(1 - x),
          ((v 0 * x + v 1 * y : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ζ 1 : ℂ) * (y : ℂ))‖
      ≤ (2 * Real.pi) * ((2 * |v 0 * x| + 3 * |v 1|) / (2 * Real.pi * |ζ 1|)) := by gcongr
    _ = (2 * |v 0 * x| + 3 * |v 1|) / |ζ 1| := by
        field_simp [Real.pi_ne_zero]
    _ ≤ 5 * (|v 0| + |v 1|) / |ζ 1| :=
        div_le_div_of_nonneg_right hnum (by linarith)

/-- **Gradient decay bound**:
$\lVert \nabla \widehat{\mathbf{1}_{T_0}}(\zeta) \rVert \le C / \lVert \zeta \rVert$ for
$\lVert \zeta \rVert \ge 1$. -/
theorem exists_norm_fderiv_fourier_stdRightTriangle_le :
    ∃ C > 0, ∀ ζ : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖ζ‖ →
      ‖fderiv ℝ (𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)))) ζ‖ ≤ C / ‖ζ‖ := by
  refine ⟨20, by norm_num, fun ζ hζ ↦ ?_⟩
  rw [(hasFDerivAt_fourier_indicator_stdRightTriangle ζ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_sum : |v 0| + |v 1| ≤ 2 * ‖v‖ := by
    have h0 : |v 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    linarith
  have hcoord : ‖ζ‖ / 2 ≤ |ζ 0| ∨ ‖ζ‖ / 2 ≤ |ζ 1| := by
    by_contra hnot
    push Not at hnot
    have hsq : ‖ζ‖ ^ 2 = |ζ 0| ^ 2 + |ζ 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have h0sq : |ζ 0| ^ 2 < (‖ζ‖ / 2) ^ 2 := by nlinarith [abs_nonneg (ζ 0), hnot.1]
    have h1sq : |ζ 1| ^ 2 < (‖ζ‖ / 2) ^ 2 := by nlinarith [abs_nonneg (ζ 1), hnot.2]
    nlinarith
  rcases hcoord with h0 | h1
  · have hhalf : 1 / 2 ≤ |ζ 0| := by linarith
    calc ‖fourierStdRightTriangleDeriv ζ v‖
        ≤ 5 * (|v 0| + |v 1|) / |ζ 0| := norm_fourierStdRightTriangleDeriv_le_of_fst hhalf v
      _ ≤ 5 * (2 * ‖v‖) / (‖ζ‖ / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by linarith) h0
      _ = 20 / ‖ζ‖ * ‖v‖ := by field_simp [(by linarith : ‖ζ‖ ≠ 0)]; ring
  · have hhalf : 1 / 2 ≤ |ζ 1| := by linarith
    calc ‖fourierStdRightTriangleDeriv ζ v‖
        ≤ 5 * (|v 0| + |v 1|) / |ζ 1| := norm_fourierStdRightTriangleDeriv_le_of_snd hhalf v
      _ ≤ 5 * (2 * ‖v‖) / (‖ζ‖ / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by linarith) h1
      _ = 20 / ‖ζ‖ * ‖v‖ := by field_simp [(by linarith : ‖ζ‖ ≠ 0)]; ring

/-- **Zero-free horizontal strips**: there exist $K > 0$ and $\varepsilon > 0$ such that
$\widehat{\mathbf{1}_{T_0}}(\xi, \eta) \neq 0$ whenever $\lvert \xi \rvert \ge K$ and
$\lvert \eta \rvert < \varepsilon$. -/
theorem exists_zero_free_strip_fourier_stdRightTriangle :
    ∃ K > 0, ∃ ε > 0, ∀ ξ η : ℝ, K ≤ |ξ| → |η| < ε →
      𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, η]) ≠ 0 := by
  obtain ⟨K, hK, c, hc, haxis⟩ := exists_lower_bound_fourier_stdRightTriangle_axis
  obtain ⟨C, hC, hgrad⟩ := exists_norm_fderiv_fourier_stdRightTriangle_le
  let K' : ℝ := max K 1
  let ε : ℝ := c / (2 * C)
  refine ⟨K', lt_of_lt_of_le hK (le_max_left K 1), ε, div_pos hc (mul_pos two_pos hC),
    fun ξ η hξK' hηε ↦ ?_⟩
  have hξK : K ≤ |ξ| := (le_max_left K 1).trans hξK'
  have hξ1 : 1 ≤ |ξ| := (le_max_right K 1).trans hξK'
  let ζ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ξ, 0]
  let ζ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ξ, η]
  have hdiff_norm : ‖ζ₁ - ζ₀‖ = |η| := by
    have hsq : ‖ζ₁ - ζ₀‖ ^ 2 = |η| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ζ₀, ζ₁, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hconv : ∀ z ∈ segment ℝ ζ₀ ζ₁, C / |ξ| ≥
      ‖fderiv ℝ (𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)))) z‖ := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hz0 : (ζ₀ + t • (ζ₁ - ζ₀)) 0 = ξ := by simp [ζ₀, ζ₁]
    have hznorm : |ξ| ≤ ‖ζ₀ + t • (ζ₁ - ζ₀)‖ := by
      rw [← hz0, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ 0
    have hz1 : 1 ≤ ‖ζ₀ + t • (ζ₁ - ζ₀)‖ := hξ1.trans hznorm
    exact (hgrad _ hz1).trans (div_le_div_of_nonneg_left hC.le (by linarith) hznorm)
  have hdiff_fn : Differentiable ℝ (𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)))) :=
    fun z ↦ (hasFDerivAt_fourier_indicator_stdRightTriangle z).differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_fn z) hconv (convex_segment ζ₀ ζ₁)
    (left_mem_segment ℝ ζ₀ ζ₁) (right_mem_segment ℝ ζ₀ ζ₁)
  rw [hdiff_norm] at hmvt
  have hlow : c / |ξ| ≤ ‖𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ₀‖ :=
    (haxis ξ hξK).2
  have hlt_half : (C / |ξ|) * |η| < (1 / 2) * (c / |ξ|) := by
    have h1 : (C / |ξ|) * |η| < (C / |ξ|) * ε :=
      mul_lt_mul_of_pos_left hηε (div_pos hC (by linarith))
    have h2 : (C / |ξ|) * ε = (1 / 2) * (c / |ξ|) := by
      dsimp only [ε]
      field_simp [hC.ne', (by linarith : |ξ| ≠ 0)]
    linarith
  intro hzero
  change 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ₁ = 0 at hzero
  rw [hzero, zero_sub, norm_neg] at hmvt
  have hc_pos : 0 < c / |ξ| := div_pos hc (by linarith)
  linarith

/-- **Non-spectrality of `stdRightTriangle` via zero-free horizontal strips**: any exponentially
orthogonal set $\Lambda$ on $T_0$ has uniformly bounded cardinality in every horizontal strip of
width $2\varepsilon$, hence zero counting density and cannot be a spectrum. -/
theorem not_isSpectralSet_stdRightTriangle_via_strips :
    ¬ IsSpectralSet stdRightTriangle := by
  rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  rintro ⟨Λ, hbasis⟩
  have hΛ : IsExponentialOrthogonal stdRightTriangle Λ := hbasis.isExponentialOrthogonal
  have hvol_pos : 0 < volume stdRightTriangle := by
    rw [volume_stdRightTriangle]; norm_num
  have hfin : volume stdRightTriangle ≠ ⊤ := by
    rw [volume_stdRightTriangle]; norm_num
  obtain ⟨ρ, hρ, hdisc⟩ := Metric.isUniformlyDiscrete_iff.mp (hΛ.isUniformlyDiscrete hvol_pos)
  obtain ⟨K, hK, ε, hε, hstrip⟩ := exists_zero_free_strip_fourier_stdRightTriangle
  have hsub_zeros : Λ - Λ ⊆
      {ζ | 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ = 0} ∪ {0} :=
    (isExponentialOrthogonal_iff_sub_mem_zeros measurableSet_stdRightTriangle hfin).mp hΛ
  have hhoriz : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, |l₁ 1 - l₂ 1| < ε → |l₁ 0 - l₂ 0| < K := by
    intro l₁ h₁ l₂ h₂ hy
    by_contra hx
    push Not at hx
    have hdiff : l₁ - l₂ ∈
        {ζ | 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ = 0} ∪ {0} :=
      hsub_zeros (Set.sub_mem_sub h₁ h₂)
    rcases hdiff with hz | h0
    · have hvec : l₁ - l₂ = WithLp.toLp 2 ![l₁ 0 - l₂ 0, l₁ 1 - l₂ 1] := by
        ext i; fin_cases i <;> simp
      rw [Set.mem_ofPred_eq, hvec] at hz
      exact hstrip (l₁ 0 - l₂ 0) (l₁ 1 - l₂ 1) hx hy hz
    · have heq := sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)
      rw [heq, sub_self, abs_zero] at hx
      linarith
  let δ : ℝ := min (ε / 2) (ρ / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
  let N_strip : ℕ := Nat.ceil (2 * K / (ρ / 2)) + 1
  have hstrip_cap : ∀ y₀ : ℝ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      S ⊆ Λ → (∀ p ∈ S, |p 1 - y₀| < δ) →
      S.Finite ∧ S.ncard ≤ N_strip := by
    intro y₀ S hSΛ hSy
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨Set.finite_empty, by simp⟩
    have hSx : ∀ p ∈ S, |p 0 - p₀ 0| < K := by
      intro p hp
      have hy1 : |p 1 - y₀| < ε / 2 := (lt_min_iff.mp (hSy p hp)).1
      have hy0 : |p₀ 1 - y₀| < ε / 2 := (lt_min_iff.mp (hSy p₀ hp₀)).1
      have hydiff : |p 1 - p₀ 1| < ε := by
        rw [abs_lt] at hy1 hy0 ⊢
        constructor <;> linarith
      exact hhoriz p (hSΛ hp) p₀ (hSΛ hp₀) hydiff
    let g : EuclideanSpace ℝ (Fin 2) → ℕ := fun p ↦ Int.toNat ⌊(p 0 - p₀ 0 + K) / (ρ / 2)⌋
    have hmaps : Set.MapsTo g S (Finset.range N_strip : Set ℕ) := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hSx p hp)
      have hpos : 0 ≤ (p 0 - p₀ 0 + K) / (ρ / 2) := div_nonneg (by linarith) (by positivity)
      have hlt : (p 0 - p₀ 0 + K) / (ρ / 2) < 2 * K / (ρ / 2) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have hfl : ⌊(p 0 - p₀ 0 + K) / (ρ / 2)⌋ < (Nat.ceil (2 * K / (ρ / 2)) : ℤ) :=
        Int.floor_lt.mpr (hlt.trans_le (Nat.le_ceil _))
      have hfl0 : 0 ≤ ⌊(p 0 - p₀ 0 + K) / (ρ / 2)⌋ := Int.floor_nonneg.mpr hpos
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [g, N_strip]
      omega
    have hinj : Set.InjOn g S := by
      intro p₁ hp₁ p₂ hp₂ hgeq
      by_contra hne
      have hdist : ρ ≤ dist p₁ p₂ := hdisc p₁ (hSΛ hp₁) p₂ (hSΛ hp₂) hne
      have hy_le : |p₁ 1 - p₂ 1| < ρ / 2 := by
        have h1 := abs_lt.mp ((lt_min_iff.mp (hSy p₁ hp₁)).2)
        have h2 := abs_lt.mp ((lt_min_iff.mp (hSy p₂ hp₂)).2)
        rw [abs_lt]; constructor <;> linarith
      have hx_small : |p₁ 0 - p₂ 0| < ρ / 2 := by
        have hfl1 : 0 ≤ ⌊(p₁ 0 - p₀ 0 + K) / (ρ / 2)⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith [(abs_lt.mp (hSx p₁ hp₁)).1])
            (by positivity))
        have hfl2 : 0 ≤ ⌊(p₂ 0 - p₀ 0 + K) / (ρ / 2)⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith [(abs_lt.mp (hSx p₂ hp₂)).1])
            (by positivity))
        have hfl_eq : ⌊(p₁ 0 - p₀ 0 + K) / (ρ / 2)⌋ = ⌊(p₂ 0 - p₀ 0 + K) / (ρ / 2)⌋ := by
          dsimp only [g] at hgeq; omega
        have h1a : (⌊(p₁ 0 - p₀ 0 + K) / (ρ / 2)⌋ : ℝ) ≤ (p₁ 0 - p₀ 0 + K) / (ρ / 2) :=
          Int.floor_le _
        have h1b : (p₁ 0 - p₀ 0 + K) / (ρ / 2) < (⌊(p₁ 0 - p₀ 0 + K) / (ρ / 2)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h2a : (⌊(p₂ 0 - p₀ 0 + K) / (ρ / 2)⌋ : ℝ) ≤ (p₂ 0 - p₀ 0 + K) / (ρ / 2) :=
          Int.floor_le _
        have h2b : (p₂ 0 - p₀ 0 + K) / (ρ / 2) < (⌊(p₂ 0 - p₀ 0 + K) / (ρ / 2)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        rw [hfl_eq] at h1a h1b
        have hdiv_lt : |(p₁ 0 - p₀ 0 + K) / (ρ / 2) - (p₂ 0 - p₀ 0 + K) / (ρ / 2)| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        have hsub_eq : (p₁ 0 - p₂ 0) / (ρ / 2) =
            (p₁ 0 - p₀ 0 + K) / (ρ / 2) - (p₂ 0 - p₀ 0 + K) / (ρ / 2) := by ring
        rw [← hsub_eq, abs_div, abs_of_pos (by positivity : 0 < ρ / 2), div_lt_one (by positivity)]
          at hdiv_lt
        exact hdiv_lt
      have hsq_dist : dist p₁ p₂ ^ 2 < ρ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        nlinarith [abs_nonneg (p₁ 0 - p₂ 0), abs_nonneg (p₁ 1 - p₂ 1)]
      nlinarith
    have hfinS : S.Finite :=
      ((Finset.finite_toSet (Finset.range N_strip)).subset hmaps.image_subset).of_finite_image hinj
    have hcardS : S.ncard ≤ N_strip :=
      (Set.ncard_le_ncard_of_injOn g hmaps hinj (Finset.finite_toSet _)).trans_eq
        (by rw [Set.ncard_coe_finset, Finset.card_range])
    exact ⟨hfinS, hcardS⟩
  have hvol : (volume stdRightTriangle).toReal = 1 / 2 := by
    rw [volume_stdRightTriangle]; norm_num
  obtain ⟨R, _, hdens⟩ := hasUniformDensity_of_isExponentialOrthogonalBasis hbasis (1 / 4)
    (by norm_num)
  let B : ℝ := 4 * ((N_strip : ℝ) + 1) * (2 / δ + 1) + 4
  let r : ℝ := max R B
  have hrR : R ≤ r := le_max_left R B
  have hrB : B ≤ r := le_max_right R B
  have hr_pos : 0 < r := by
    have hB : 0 < B := by dsimp only [B]; positivity
    exact hB.trans_le hrB
  obtain ⟨_, hcube⟩ := hdens r hrR 0
  rw [hvol, zero_vadd] at hcube
  let S_r : Set (EuclideanSpace ℝ (Fin 2)) := Λ ∩ closedCube 2 r
  let M : ℕ := Nat.ceil (2 * r / δ) + 1
  let band : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ {p ∈ S_r | Int.toNat ⌊(p 1 + r) / δ⌋ = k}
  have hband_cap : ∀ k : ℕ, (band k).Finite ∧ (band k).ncard ≤ N_strip := by
    intro k
    refine hstrip_cap (-r + ((k : ℝ) + 1 / 2) * δ) (band k)
      (fun p hp ↦ hp.1.1) (fun p hp ↦ ?_)
    have hp_cube := hp.1.2 1
    rw [Set.mem_Icc] at hp_cube
    have hfl_nonneg : 0 ≤ ⌊(p 1 + r) / δ⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith [hp_cube.1]) hδ.le)
    have hfl_eq : ⌊(p 1 + r) / δ⌋ = (k : ℤ) := by
      have hk := hp.2
      dsimp only [band] at hk
      omega
    have hlo : (k : ℝ) ≤ (p 1 + r) / δ := by
      exact_mod_cast (hfl_eq ▸ Int.floor_le ((p 1 + r) / δ))
    have hhi : (p 1 + r) / δ < (k : ℝ) + 1 := by
      exact_mod_cast (hfl_eq ▸ Int.lt_floor_add_one ((p 1 + r) / δ))
    have h1 : (k : ℝ) * δ ≤ p 1 + r := (le_div_iff₀ hδ).mp hlo
    have h2 : p 1 + r < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hhi
    rw [abs_lt]
    constructor <;> nlinarith
  have hcover_Sr : S_r ⊆ ⋃ k ∈ Finset.range M, band k := by
    intro p hp
    have hp_cube := hp.2 1
    rw [Set.mem_Icc] at hp_cube
    have hpos : 0 ≤ (p 1 + r) / δ := div_nonneg (by linarith [hp_cube.1]) hδ.le
    have hle : (p 1 + r) / δ ≤ 2 * r / δ :=
      div_le_div_of_nonneg_right (by linarith [hp_cube.1, hp_cube.2]) hδ.le
    have hfl_lt : ⌊(p 1 + r) / δ⌋ < (Nat.ceil (2 * r / δ) : ℤ) + 1 :=
      Int.floor_lt.mpr (by have := Nat.le_ceil (2 * r / δ); push_cast; linarith)
    have hfl_nonneg : 0 ≤ ⌊(p 1 + r) / δ⌋ := Int.floor_nonneg.mpr hpos
    refine Set.mem_iUnion₂.mpr ⟨Int.toNat ⌊(p 1 + r) / δ⌋, ?_, ⟨hp, rfl⟩⟩
    rw [Finset.mem_range]
    dsimp only [M]
    omega
  have hunion_bound : ∀ s : Finset ℕ,
      (⋃ k ∈ s, band k).Finite ∧ (⋃ k ∈ s, band k).ncard ≤ s.card * N_strip := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
      refine ⟨(hband_cap a).1.union ih.1, ?_⟩
      calc ((band a) ∪ ⋃ k ∈ s, band k).ncard
          ≤ (band a).ncard + (⋃ k ∈ s, band k).ncard :=
            Set.ncard_union_le (band a) _
        _ ≤ N_strip + s.card * N_strip := add_le_add (hband_cap a).2 ih.2
        _ = (s.card + 1) * N_strip := by ring
  obtain ⟨hunion_fin, hunion_ncard⟩ := hunion_bound (Finset.range M)
  have hSr_le : S_r.ncard ≤ M * N_strip := by
    calc S_r.ncard
        ≤ (⋃ k ∈ Finset.range M, band k).ncard :=
          Set.ncard_le_ncard hcover_Sr hunion_fin
      _ ≤ (Finset.range M).card * N_strip := hunion_ncard
      _ = M * N_strip := by simp
  have hlow_cube : (1 / 4 : ℝ) * r ^ 2 < (S_r.ncard : ℝ) := by
    have hlt := (abs_lt.mp hcube).1
    have hr2 : 0 < r ^ 2 := by positivity
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hr2] at hlt
    linarith
  have hM_le : (M : ℝ) ≤ 2 * r / δ + 2 := by
    dsimp only [M]
    push_cast
    have hceil := Nat.ceil_lt_add_one (a := 2 * r / δ) (by positivity)
    linarith
  have hSr_real : (S_r.ncard : ℝ) ≤ (2 * r / δ + 2) * (N_strip : ℝ) := by
    have hcast : (S_r.ncard : ℝ) ≤ (M : ℝ) * (N_strip : ℝ) := by exact_mod_cast hSr_le
    nlinarith
  have hdiv_eq : 2 * r / δ + 2 ≤ r * (2 / δ + 1) := by
    have h2 : (2 : ℝ) ≤ r := by
      have hB : 4 ≤ B := by
        dsimp only [B]
        nlinarith [show (0 : ℝ) < 2 / δ + 1 by positivity]
      linarith
    have hrew : 2 * r / δ = r * (2 / δ) := by ring
    linarith
  dsimp only [B] at hrB
  nlinarith [show (N_strip : ℝ) ≤ (N_strip : ℝ) + 1 by linarith,
    show (0 : ℝ) < 2 / δ + 1 by positivity]

end TriangleStrips

end Papers.arxiv_2509_05782

end
