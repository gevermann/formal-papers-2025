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

public import PaperLib.Analysis.Fourier.DistanceSet.Basic
public import Papers.arxiv_2509_05782.SpectralityAsTiling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Non-Spectrality of Triangles via Fourier Zero Set (`arXiv:2509.05782`, §4.1–§4.2)

Formalizes the first half of Section 4 of Mihail N. Kolountzakis, *Fuglede's conjecture on
orthogonal bases of exponentials* (`arXiv:2509.05782v1`, lines 223–245):

1. **Exact Fourier transform and zero set of the standard right triangle**:
   For $T_0 = \{(x, y) \in \mathbb{R}^2 : x \ge 0,\ y \ge 0,\ x + y \le 1\}$ (`stdRightTriangle`),
   explicit evaluation of $\widehat{\mathbf{1}_{T_0}}(\xi, \eta)$ across the origin, coordinate
   axes, diagonal $\xi = \eta$, and generic locus $\xi \neq 0, \eta \neq 0, \xi \neq \eta$ proves
   that the zero set is exactly
   $$Z = \{(m, n) \in \mathbb{Z}^2 : m \neq 0,\ n \neq 0,\ m \neq n\}$$, with non-vanishing on
   the three lines $\{\eta = 0\}$, $\{\xi = 0\}$, and
   $\{\xi = \eta\}$.
2. **First proof of non-spectrality via $Z$ and zero counting density**:
   Any exponentially orthogonal set $\Lambda$ on $T_0$ has $1$-separated first coordinates (at most
   one point on each vertical, horizontal, or diagonal line once shifted to $0 \in \Lambda$), giving
   $\#(\Lambda \cap B(x_0, R)) \le \lceil 2R \rceil + 1 = O(R)$, zero upper ball counting density,
   and non-spectrality. By contrast, $\Lambda_{\mathrm{anti}} = \{(-n, n) : n \in \mathbb{Z}\}$ is
   an infinite exponentially orthogonal set for $T_0$.

See `Papers/arxiv_2509_05782/TriangleStrips.lean` for the second proof via zero-free horizontal
strips, non-tiling of $T_0$, and affine invariance to arbitrary planar triangles (§4.3–§4.4).

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `fourier_indicator_stdRightTriangle_zero`,
  `fourier_indicator_stdRightTriangle_axis_fst`,
  `fourier_indicator_stdRightTriangle_axis_snd`,
  `fourier_indicator_stdRightTriangle_diag`,
  `fourier_indicator_stdRightTriangle_generic`
* `triangleFourierZeroSet`, `triangleFourierZeroSet_def`, `mem_triangleFourierZeroSet_iff`,
  `setOf_fourier_indicator_stdRightTriangle_eq_zero`
* `antiDiagZLattice`, `antiDiagZLattice_def`,
  `infinite_antiDiagZLattice`,
  `isExponentialOrthogonal_stdRightTriangle_antiDiagZLattice`,
  `ncard_inter_ball_le_of_isExponentialOrthogonal_stdRightTriangle`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_stdRightTriangle`,
  `not_isExponentialOrthogonalBasis_stdRightTriangle`,
  `not_isSpectralSet_stdRightTriangle`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`, Section 4, lines 223–245):
* Exact Fourier transform and zero set $Z$ (`\label{fig:zeros}`, lines 225–240):
  `fourier_indicator_stdRightTriangle_zero`, `fourier_indicator_stdRightTriangle_generic`,
  `triangleFourierZeroSet`, `setOf_fourier_indicator_stdRightTriangle_eq_zero`.
* Zero-density non-spectrality and infinite orthogonal set (lines 242–245):
  `ncard_inter_ball_le_of_isExponentialOrthogonal_stdRightTriangle`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_stdRightTriangle`,
  `not_isSpectralSet_stdRightTriangle`, `antiDiagZLattice`,
  `isExponentialOrthogonal_stdRightTriangle_antiDiagZLattice`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Exact Fourier Transform of the Standard Right Triangle -/

section TriangleFourier

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma vec2_zero (x y : ℝ) : (vec2 x y) 0 = x := rfl

private lemma vec2_one (x y : ℝ) : (vec2 x y) 1 = y := rfl

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma integral_euclideanFinTwo_eq_iterated (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hf : Integrable f volume) :
    ∫ z : EuclideanSpace ℝ (Fin 2), f z = ∫ x : ℝ, ∫ y : ℝ, f (vec2 x y) := by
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
  rw [← hmp.integral_comp' f,
    integral_prod (fun p : ℝ × ℝ ↦ f (e p))
      ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hf)]
  simp only [he]

private lemma fourier_indicator_stdRightTriangle_iterated (ξ η : ℝ) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (vec2 ξ η) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ∫ y in (0 : ℝ)..(1 - x),
            Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (y : ℂ)) := by
  change ∫ z : EuclideanSpace ℝ (Fin 2),
      Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) •
        stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)) z = _
  have hind_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) •
          stdRightTriangle.indicator (fun _ ↦ (1 : ℂ)) z) =
      stdRightTriangle.indicator (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ)) := by
    ext z
    by_cases hz : z ∈ stdRightTriangle
    · simp [hz, Circle.smul_def]
    · simp [hz]
  rw [hind_eq]
  have hfin : volume stdRightTriangle ≠ ⊤ := by
    rw [volume_stdRightTriangle]; norm_num
  have hint : Integrable (stdRightTriangle.indicator
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ))) volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_stdRightTriangle
    have hb : ∀ z ∈ stdRightTriangle,
        ‖(Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ)‖ ≤ (1 : ℝ) := fun z _ ↦ by
      rw [Circle.norm_coe]
    refine Measure.integrableOn_of_bounded hfin ?_
      (ae_restrict_of_forall_mem measurableSet_stdRightTriangle hb)
    exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg))).aestronglyMeasurable
  rw [integral_euclideanFinTwo_eq_iterated _ hint]
  have houter : (∫ x : ℝ, ∫ y : ℝ, stdRightTriangle.indicator
        (fun z ↦ (Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ)) (vec2 x y)) =
      ∫ x in (0 : ℝ)..1, ∫ y : ℝ, stdRightTriangle.indicator
        (fun z ↦ (Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ)) (vec2 x y) := by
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
  have hinner : (∫ y : ℝ, stdRightTriangle.indicator
        (fun z ↦ (Real.fourierChar (-⟪z, vec2 ξ η⟫_ℝ) : ℂ)) (vec2 x y)) =
      ∫ y in (0 : ℝ)..(1 - x),
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
    · rw [Set.mem_Icc] at hy
      have hmem : vec2 x y ∈ stdRightTriangle := by
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
        exact ⟨hx0, hy.1, by linarith [hy.2]⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Icc.mpr hy),
        Real.fourierChar_apply, inner_vec2, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hnot : vec2 x y ∉ stdRightTriangle := by
        rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
        rintro ⟨_, hyge, hsum⟩
        exact hy ⟨hyge, by linarith⟩
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]
  rw [hinner, intervalIntegral.integral_const_mul]

private lemma integral_exp_neg_two_pi_I_mul (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) =
      (Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (a : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (b : ℂ))) /
        (2 * Real.pi * Complex.I * (c : ℂ)) := by
  let k : ℂ := -2 * Real.pi * Complex.I * (c : ℂ)
  have hk : k ≠ 0 := by
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc)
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
  have hk : k ≠ 0 := by
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc)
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

/-- **Exact Fourier transform of `stdRightTriangle` at the origin**:
$\widehat{\mathbf{1}_{T_0}}(0, 0) = 1 / 2$. -/
theorem fourier_indicator_stdRightTriangle_zero :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) 0 = (1 / 2 : ℂ) := by
  rw [fourier_indicator_eq_fourierMeasure measurableSet_stdRightTriangle, fourierMeasure_zero,
    Measure.real_def, Measure.restrict_apply_univ, volume_stdRightTriangle]
  norm_num

/-- **Exact Fourier transform of `stdRightTriangle` on the horizontal axis**
($\xi \neq 0, \eta = 0$). -/
theorem fourier_indicator_stdRightTriangle_axis_fst {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, 0]) =
      (1 - 2 * Real.pi * Complex.I * (ξ : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
  change 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (vec2 ξ 0) = _
  rw [fourier_indicator_stdRightTriangle_iterated]
  have hcongr : (∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ∫ y in (0 : ℝ)..(1 - x),
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ))) =
      ∫ x in (0 : ℝ)..1,
        ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    simp [mul_comm]
  rw [hcongr, integral_one_sub_mul_exp_neg_two_pi_I ξ hξ]

/-- **Exact Fourier transform of `stdRightTriangle` on the vertical axis**
($\xi = 0, \eta \neq 0$). -/
theorem fourier_indicator_stdRightTriangle_axis_snd {η : ℝ} (hη : η ≠ 0) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![0, η]) =
      (1 - 2 * Real.pi * Complex.I * (η : ℂ) -
        Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2) := by
  let swapLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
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
  let swapCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    swapLIE.toContinuousLinearEquiv
  have himg : swapCLE '' stdRightTriangle = stdRightTriangle := by
    ext z
    simp only [Set.mem_image, mem_stdRightTriangle_iff]
    constructor
    · rintro ⟨w, ⟨hw0, hw1, hsum⟩, rfl⟩
      change vec2 (w 1) (w 0) ∈ stdRightTriangle
      rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
      exact ⟨hw1, hw0, by linarith⟩
    · rintro ⟨hz0, hz1, hsum⟩
      refine ⟨swapCLE.symm z, ?_, swapCLE.apply_symm_apply z⟩
      change vec2 (z 1) (z 0) ∈ stdRightTriangle
      rw [mem_stdRightTriangle_iff, vec2_zero, vec2_one]
      exact ⟨hz1, hz0, by linarith⟩
  have hadj : (ContinuousLinearMap.adjoint (swapCLE :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![η, 0]) = WithLp.toLp 2 ![0, η] := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [swapCLE, swapLIE, vec2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hdet : |LinearMap.det (swapCLE :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1 := by
    have hvol := Measure.addHaar_image_continuousLinearEquiv volume swapCLE stdRightTriangle
    rw [himg, volume_stdRightTriangle] at hvol
    have hreal := congrArg ENNReal.toReal hvol
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
    norm_num at hreal
    linarith
  have hf := fourier_indicator_image_continuousLinearEquiv swapCLE stdRightTriangle
    (WithLp.toLp 2 ![η, 0])
  rw [himg, hadj, hdet, one_smul] at hf
  rw [← hf, fourier_indicator_stdRightTriangle_axis_fst hη]

/-- **Exact Fourier transform of `stdRightTriangle` on the diagonal** ($\xi = \eta \neq 0$). -/
theorem fourier_indicator_stdRightTriangle_diag {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, ξ]) =
      (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (1 + 2 * Real.pi * Complex.I * (ξ : ℂ)) - 1) /
        (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
  change 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (vec2 ξ ξ) = _
  rw [fourier_indicator_stdRightTriangle_iterated]
  let k : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
  have hk : k ≠ 0 := by
    dsimp only [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hξ)
  have hcongr : (∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ∫ y in (0 : ℝ)..(1 - x),
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) =
      ∫ x in (0 : ℝ)..1,
        (Complex.exp (k * (x : ℂ)) - Complex.exp k) / (-k) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    rw [integral_exp_neg_two_pi_I_mul ξ 0 (1 - x) hξ]
    dsimp only [k]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((1 - x : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_div_assoc', mul_sub, mul_one, hexp]
    ring
  rw [hcongr]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (k * (x : ℂ))) volume 0 1 :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ Complex.exp k) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, Complex.real_smul, sub_zero, Complex.ofReal_one, one_mul]
  have h1' : ∫ x in (0 : ℝ)..1, Complex.exp (k * (x : ℂ)) =
      (1 - Complex.exp k) / (-k) := by
    simpa [k] using integral_exp_neg_two_pi_I_mul ξ 0 1 hξ
  rw [h1']
  dsimp only [k]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  field_simp [hpi, hξc, Complex.I_ne_zero]
  simp only [Complex.I_sq]
  ring

/-- **Exact Fourier transform of `stdRightTriangle` on the generic locus**
($\xi \neq 0, \eta \neq 0, \xi \neq \eta$). -/
theorem fourier_indicator_stdRightTriangle_generic {ξ η : ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (hξη : ξ ≠ η) :
    𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (WithLp.toLp 2 ![ξ, η]) =
      ((η : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) -
        (ξ : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ)))) /
        (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) * (η : ℂ) * ((ξ : ℂ) - (η : ℂ))) := by
  change 𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) (vec2 ξ η) = _
  rw [fourier_indicator_stdRightTriangle_iterated]
  let dη : ℂ := 2 * Real.pi * Complex.I * (η : ℂ)
  have hdη : dη ≠ 0 := by
    dsimp only [dη]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hη)
  have hcongr : (∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ∫ y in (0 : ℝ)..(1 - x),
            Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (y : ℂ))) =
      ∫ x in (0 : ℝ)..1,
        (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ - η : ℝ) : ℂ) * (x : ℂ))) / dη := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    rw [integral_exp_neg_two_pi_I_mul η 0 (1 - x) hη]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * ((1 - x : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ - η : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only [dη]
    rw [mul_div_assoc', mul_sub, mul_one, hexp]
  rw [hcongr, intervalIntegral.integral_div]
  have h1 : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) volume 0 1 :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ - η : ℝ) : ℂ) * (x : ℂ))) volume 0 1 :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).const_mul _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_exp_neg_two_pi_I_mul ξ 0 1 hξ,
    integral_exp_neg_two_pi_I_mul (ξ - η) 0 1 (sub_ne_zero.mpr hξη)]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, Complex.exp_zero]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hξηc : (ξ : ℂ) - (η : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hξη)
  dsimp only [dη]
  field_simp [hpi, hξc, hηc, hξηc, Complex.I_ne_zero]
  have hexp_simp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (η : ℂ))) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) - (η : ℂ)))) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_sub ((ξ : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)))),
    mul_one, mul_assoc (ξ : ℂ), hexp_simp]
  simp only [Complex.I_sq]
  ring

end TriangleFourier

/-! ### 2. Exact Zero Set $Z$ and Density Proof of Non-Spectrality -/

section TriangleZeroSet

/-- Fuglede's zero set $Z = \{(m, n) \in \mathbb{Z}^2 : m \neq 0,\ n \neq 0,\ m \neq n\}$ for the
Fourier transform of the standard right triangle. -/
def triangleFourierZeroSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ζ | ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ ζ 0 = (m : ℝ) ∧ ζ 1 = (n : ℝ)}

lemma triangleFourierZeroSet_def :
    triangleFourierZeroSet =
      {ζ : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ ζ 0 = (m : ℝ) ∧ ζ 1 = (n : ℝ)} := rfl

lemma mem_triangleFourierZeroSet_iff {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ triangleFourierZeroSet ↔
      ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ ζ 0 = (m : ℝ) ∧ ζ 1 = (n : ℝ) := Iff.rfl

private lemma axis_numer_ne_zero {t : ℝ} (ht : t ≠ 0) :
    1 - 2 * Real.pi * Complex.I * (t : ℂ) -
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hexp_im : (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))).im =
      -Real.sin (2 * Real.pi * t) := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hneg : Real.sin (-2 * Real.pi * t) = -Real.sin (2 * Real.pi * t) := by
      rw [show -2 * Real.pi * t = -(2 * Real.pi * t) by ring, Real.sin_neg]
    rw [harg, Complex.exp_ofReal_mul_I_im, hneg]
  simp only [Complex.sub_im, Complex.one_im, Complex.zero_im, hexp_im] at him
  have him' : 2 * Real.pi * t = Real.sin (2 * Real.pi * t) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).im = 2 * Real.pi * t := by
      have hmul : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp [hmul]
    linarith
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hlt : 2 * Real.pi * t < 0 := mul_neg_of_pos_of_neg Real.two_pi_pos hneg
    have hsin : 2 * Real.pi * t < Real.sin (2 * Real.pi * t) := by
      have := Real.sin_lt (neg_pos.mpr hlt)
      rw [Real.sin_neg] at this
      linarith
    linarith
  · exact ht rfl
  · have hgt : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos hpos
    have hsin : Real.sin (2 * Real.pi * t) < 2 * Real.pi * t := Real.sin_lt hgt
    linarith

private lemma diag_numer_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
      (1 + 2 * Real.pi * Complex.I * (t : ℂ)) - 1 ≠ 0 := by
  intro h
  have h1 : Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
      (1 + 2 * Real.pi * Complex.I * (t : ℂ)) = 1 := sub_eq_zero.mp h
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h1
  have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hlin_norm : ‖1 + 2 * Real.pi * Complex.I * (t : ℂ)‖ ^ 2 =
      1 + (2 * Real.pi * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 1 := by simp
    have him : (1 + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).im = 2 * Real.pi * t := by
      have hmul : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp [hmul]
    rw [hre, him]
    ring
  rw [norm_mul, mul_pow, hexp_norm, one_pow, one_mul, hlin_norm, norm_one, one_pow] at hnorm
  have hprod : 2 * Real.pi * t = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h2pi | ht0
  · exact Real.two_pi_pos.ne' h2pi
  · exact ht ht0

private lemma one_sub_exp_neg_two_pi_I_eq (t : ℝ) :
    1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) := by
  have h1 : Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -Complex.I * (Real.pi : ℂ) * (t : ℂ) + Complex.I * (Real.pi : ℂ) * (t : ℂ) = 0 := by
      ring
    rw [h0, Complex.exp_zero]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsin : (Real.sin (Real.pi * t) : ℂ) =
      (Complex.exp (Complex.I * (Real.pi : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have harg1 : ((Real.pi * t : ℝ) : ℂ) * Complex.I = Complex.I * (Real.pi : ℂ) * (t : ℂ) := by
      push_cast; ring
    have harg2 : -((Real.pi * t : ℝ) : ℂ) * Complex.I =
        -Complex.I * (Real.pi : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [harg1, harg2]
    field_simp [h2i]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hsin]
  calc 1 - Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
      = Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ))) := by
        rw [mul_sub, h2, h1]
    _ = 2 * Complex.I *
          ((Complex.exp (Complex.I * (Real.pi : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ))) / (2 * Complex.I)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ)) := by
        field_simp [h2i]

private lemma generic_numer_eq_zero_iff {ξ η : ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0) (hξη : ξ ≠ η) :
    (η : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) -
      (ξ : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ))) = 0 ↔
      (∃ m : ℤ, ξ = m) ∧ (∃ n : ℤ, η = n) := by
  constructor
  · intro h
    have heq : (η : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) =
        (ξ : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ))) := sub_eq_zero.mp h
    rw [one_sub_exp_neg_two_pi_I_eq ξ, one_sub_exp_neg_two_pi_I_eq η] at heq
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have heq2 : (η : ℂ) * (Real.sin (Real.pi * ξ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (ξ : ℂ)) =
        (ξ : ℂ) * (Real.sin (Real.pi * η) : ℂ) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (η : ℂ)) := by
      apply mul_left_cancel₀ h2i
      linear_combination heq
    have heq3 := congrArg (fun z : ℂ ↦ z * Complex.exp (Complex.I * (Real.pi : ℂ) * (η : ℂ))) heq2
    have hexp_lhs : Complex.exp (-Complex.I * (Real.pi : ℂ) * (ξ : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (η : ℂ)) =
        Complex.exp (((Real.pi * (η - ξ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp_rhs : Complex.exp (-Complex.I * (Real.pi : ℂ) * (η : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (η : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (Real.pi : ℂ) * (η : ℂ) + Complex.I * (Real.pi : ℂ) * (η : ℂ) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    rw [mul_assoc ((η : ℂ) * (Real.sin (Real.pi * ξ) : ℂ)), hexp_lhs,
      mul_assoc ((ξ : ℂ) * (Real.sin (Real.pi * η) : ℂ)), hexp_rhs, mul_one] at heq3
    have him := congrArg Complex.im heq3
    have hlhs_im : ((η : ℂ) * (Real.sin (Real.pi * ξ) : ℂ) *
        Complex.exp (((Real.pi * (η - ξ) : ℝ) : ℂ) * Complex.I)).im =
        η * Real.sin (Real.pi * ξ) * Real.sin (Real.pi * (η - ξ)) := by
      rw [← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]
      ring
    have hrhs_im : ((ξ : ℂ) * (Real.sin (Real.pi * η) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    rw [hlhs_im, hrhs_im] at him
    have hprod : Real.sin (Real.pi * ξ) = 0 ∨ Real.sin (Real.pi * (η - ξ)) = 0 := by
      rcases mul_eq_zero.mp him with h1 | h2
      · rcases mul_eq_zero.mp h1 with hη0 | hsinξ
        · exact absurd hη0 hη
        · exact Or.inl hsinξ
      · exact Or.inr h2
    rcases hprod with hsinξ | hsindiff
    · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsinξ
      have hξm : ξ = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hre := congrArg Complex.re heq3
      simp only [hsinξ, Complex.ofReal_zero, zero_mul, mul_zero, Complex.zero_re] at hre
      rw [← Complex.ofReal_mul, Complex.ofReal_re] at hre
      have hsinη : Real.sin (Real.pi * η) = 0 := (mul_eq_zero.mp hre.symm).resolve_left hξ
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsinη
      have hηn : η = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact ⟨⟨m, hξm⟩, ⟨n, hηn⟩⟩
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsindiff
      have hdiff : η - ξ = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hre := congrArg Complex.re heq3
      have hlhs_re : ((η : ℂ) * (Real.sin (Real.pi * ξ) : ℂ) *
          Complex.exp (((Real.pi * (η - ξ) : ℝ) : ℂ) * Complex.I)).re =
          η * Real.sin (Real.pi * ξ) * Real.cos (Real.pi * (η - ξ)) := by
        rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re]
        ring
      rw [hlhs_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      have hcos : Real.cos (Real.pi * (η - ξ)) = (-1 : ℝ) ^ k := by
        rw [hdiff, mul_comm, Real.cos_int_mul_pi]
      have hsinη : Real.sin (Real.pi * η) = (-1 : ℝ) ^ k * Real.sin (Real.pi * ξ) := by
        have hsplit : Real.pi * η = Real.pi * ξ + (k : ℝ) * Real.pi := by
          linear_combination Real.pi * hdiff
        rw [hsplit, Real.sin_add_int_mul_pi, mul_comm]
      rw [hcos, hsinη] at hre
      have hfac : (η - ξ) * ((-1 : ℝ) ^ k * Real.sin (Real.pi * ξ)) = 0 := by linarith
      have hsinξ : Real.sin (Real.pi * ξ) = 0 := by
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact absurd (sub_eq_zero.mp h0).symm hξη
        · exact (mul_eq_zero.mp h1).resolve_left (zpow_ne_zero k (by norm_num))
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsinξ
      have hξm : ξ = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact ⟨⟨m, hξm⟩, ⟨m + k, by push_cast; linarith⟩⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    have hm : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hn : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast
    rw [hm, hn]
    ring

/-- **Exact Fourier zero set of `stdRightTriangle`**:
$\{\zeta \in \mathbb{R}^2 : \widehat{\mathbf{1}_{T_0}}(\zeta) = 0\} = Z$. -/
theorem setOf_fourier_indicator_stdRightTriangle_eq_zero :
    {ζ : EuclideanSpace ℝ (Fin 2) |
      𝓕 (stdRightTriangle.indicator (fun _ ↦ (1 : ℂ))) ζ = 0} =
      triangleFourierZeroSet := by
  ext ζ
  have hζ : ζ = WithLp.toLp 2 ![ζ 0, ζ 1] := by
    ext i; fin_cases i <;> rfl
  rw [hζ, Set.mem_ofPred_eq, mem_triangleFourierZeroSet_iff]
  have hc0 : (WithLp.toLp 2 ![ζ 0, ζ 1] : EuclideanSpace ℝ (Fin 2)) 0 = ζ 0 := rfl
  have hc1 : (WithLp.toLp 2 ![ζ 0, ζ 1] : EuclideanSpace ℝ (Fin 2)) 1 = ζ 1 := rfl
  rw [hc0, hc1]
  by_cases h0 : ζ 0 = 0
  · by_cases h1 : ζ 1 = 0
    · have hz : WithLp.toLp 2 ![ζ 0, ζ 1] = 0 := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hz, fourier_indicator_stdRightTriangle_zero]
      constructor
      · intro h; norm_num at h
      · rintro ⟨m, _, hm, _, _, hm0, _⟩
        exact absurd (Int.cast_eq_zero.mp (hm0.symm.trans h0)) hm
    · rw [h0, fourier_indicator_stdRightTriangle_axis_snd h1]
      constructor
      · intro h
        exfalso
        apply axis_numer_ne_zero h1
        exact (div_eq_zero_iff.mp h).resolve_right (by
          exact mul_ne_zero (mul_ne_zero (by norm_num)
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h1)))
      · rintro ⟨m, _, hm, _, _, hm0, _⟩
        exact absurd (Int.cast_eq_zero.mp hm0.symm) hm
  · by_cases h1 : ζ 1 = 0
    · rw [h1, fourier_indicator_stdRightTriangle_axis_fst h0]
      constructor
      · intro h
        exfalso
        apply axis_numer_ne_zero h0
        exact (div_eq_zero_iff.mp h).resolve_right (by
          exact mul_ne_zero (mul_ne_zero (by norm_num)
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h0)))
      · rintro ⟨_, n, _, hn, _, _, hn0⟩
        exact absurd (Int.cast_eq_zero.mp hn0.symm) hn
    · by_cases heq : ζ 0 = ζ 1
      · rw [heq, fourier_indicator_stdRightTriangle_diag h1]
        constructor
        · intro h
          exfalso
          apply diag_numer_ne_zero h1
          exact (div_eq_zero_iff.mp h).resolve_right (by
            exact mul_ne_zero (mul_ne_zero (by norm_num)
              (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
              (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h1)))
        · rintro ⟨m, n, _, _, hmn, hm0, hn0⟩
          have hmn_real : (m : ℝ) = (n : ℝ) := hm0.symm.trans hn0
          exact absurd (Int.cast_inj.mp hmn_real) hmn
      · rw [fourier_indicator_stdRightTriangle_generic h0 h1 heq]
        have hden : 4 * (Real.pi : ℂ) ^ 2 * (ζ 0 : ℂ) * (ζ 1 : ℂ) *
            ((ζ 0 : ℂ) - (ζ 1 : ℂ)) ≠ 0 := by
          have hsubc : ((ζ 0 : ℂ) - (ζ 1 : ℂ)) ≠ 0 := by
            rw [← Complex.ofReal_sub]
            exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr heq)
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
            (Complex.ofReal_ne_zero.mpr h0))
            (Complex.ofReal_ne_zero.mpr h1)) hsubc
        rw [div_eq_zero_iff, or_iff_left hden, generic_numer_eq_zero_iff h0 h1 heq]
        constructor
        · rintro ⟨⟨m, hm0⟩, ⟨n, hn0⟩⟩
          refine ⟨m, n, ?_, ?_, ?_, hm0, hn0⟩
          · intro hm; exact h0 (hm0.trans (by simp [hm]))
          · intro hn; exact h1 (hn0.trans (by simp [hn]))
          · intro hmn; exact heq (hm0.trans (by rw [hmn]; exact hn0.symm))
        · rintro ⟨m, n, _, _, _, hm0, hn0⟩
          exact ⟨⟨m, hm0⟩, ⟨n, hn0⟩⟩

/-- **Anti-diagonal infinite orthogonal set for `stdRightTriangle`**:
$\Lambda_{\mathrm{anti}} = \{(-n, n) : n \in \mathbb{Z}\}$. -/
def antiDiagZLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun n : ℤ ↦ WithLp.toLp 2 ![(-n : ℝ), (n : ℝ)]

lemma antiDiagZLattice_def :
    antiDiagZLattice = Set.range fun n : ℤ ↦ WithLp.toLp 2 ![(-n : ℝ), (n : ℝ)] := rfl

/-- `antiDiagZLattice` is infinite. -/
theorem infinite_antiDiagZLattice : antiDiagZLattice.Infinite := by
  refine Set.infinite_range_of_injective fun m n h ↦ ?_
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simpa using h1

/-- $\Lambda_{\mathrm{anti}} = \{(-n, n) : n \in \mathbb{Z}\}$ is exponentially orthogonal on
`stdRightTriangle`. -/
theorem isExponentialOrthogonal_stdRightTriangle_antiDiagZLattice :
    IsExponentialOrthogonal stdRightTriangle antiDiagZLattice := by
  have hfin : volume stdRightTriangle ≠ ⊤ := by
    rw [volume_stdRightTriangle]; norm_num
  rw [isExponentialOrthogonal_iff_sub_mem_zeros measurableSet_stdRightTriangle hfin,
    setOf_fourier_indicator_stdRightTriangle_eq_zero]
  rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
  by_cases hmn : m = n
  · subst hmn
    exact Or.inr (sub_self _)
  · refine Or.inl ⟨n - m, m - n, sub_ne_zero.mpr (Ne.symm hmn), sub_ne_zero.mpr hmn,
      fun h ↦ hmn (by omega), ?_, ?_⟩
    · simp only [PiLp.sub_apply, Int.cast_sub]
      change (-m : ℝ) - (-n : ℝ) = (n : ℝ) - (m : ℝ)
      ring
    · simp only [PiLp.sub_apply, Int.cast_sub]
      rfl

/-- **Linear counting bound in disks for orthogonal sets on `stdRightTriangle`**:
every exponentially orthogonal set $\Lambda$ on $T_0$ has at most $\lceil 2R \rceil + 1$ points in
any disk $B(x_0, R)$ ($R > 0$). -/
theorem ncard_inter_ball_le_of_isExponentialOrthogonal_stdRightTriangle
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsExponentialOrthogonal stdRightTriangle Λ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (_hR : 0 < R) :
    (Λ ∩ Metric.ball x₀ R).ncard ≤ Nat.ceil (2 * R) + 1 := by
  have hfin : volume stdRightTriangle ≠ ⊤ := by
    rw [volume_stdRightTriangle]; norm_num
  have hsub : Λ - Λ ⊆ triangleFourierZeroSet ∪ {0} := by
    rw [← setOf_fourier_indicator_stdRightTriangle_eq_zero]
    exact (isExponentialOrthogonal_iff_sub_mem_zeros measurableSet_stdRightTriangle hfin).mp hΛ
  have hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → 1 ≤ |l₁ 0 - l₂ 0| := by
    intro l₁ h₁ l₂ h₂ hne
    have hdiff : l₁ - l₂ ∈ triangleFourierZeroSet ∪ {0} := hsub (Set.sub_mem_sub h₁ h₂)
    rcases hdiff with hz | h0
    · obtain ⟨m, _, hm, _, _, hm0, _⟩ := hz
      have h0eq : l₁ 0 - l₂ 0 = (m : ℝ) := hm0
      rw [h0eq, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm
    · exact absurd (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)) hne
  let L : ℝ := x₀ 0 - R
  let f : EuclideanSpace ℝ (Fin 2) → ℕ := fun l₀ ↦ Int.toNat ⌊l₀ 0 - L⌋
  have hmaps : Set.MapsTo f (Λ ∩ Metric.ball x₀ R)
      (Finset.range (Nat.ceil (2 * R) + 1) : Set ℕ) := by
    intro l₀ ⟨_, hball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have habs : |l₀ 0 - x₀ 0| < R := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (l₀ - x₀) 0).trans_lt hball
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hdiff_nonneg : 0 ≤ l₀ 0 - L := by dsimp only [L]; linarith
    have hdiff_lt : l₀ 0 - L < 2 * R := by dsimp only [L]; linarith
    have hfl_lt : ⌊l₀ 0 - L⌋ < (Nat.ceil (2 * R) : ℤ) := by
      rw [Int.floor_lt]
      exact hdiff_lt.trans_le (Nat.le_ceil _)
    rw [Finset.mem_coe, Finset.mem_range]
    have hfl_nonneg : 0 ≤ ⌊l₀ 0 - L⌋ := Int.floor_nonneg.mpr hdiff_nonneg
    dsimp only [f]
    omega
  have hinj : Set.InjOn f (Λ ∩ Metric.ball x₀ R) := by
    intro l₁ ⟨h₁, hball₁⟩ l₂ ⟨h₂, hball₂⟩ hfeq
    by_contra hne
    have h1le := hsep l₁ h₁ l₂ h₂ hne
    have hfl1_nonneg : 0 ≤ ⌊l₁ 0 - L⌋ := by
      refine Int.floor_nonneg.mpr ?_
      rw [Metric.mem_ball, dist_eq_norm] at hball₁
      have habs := (PiLp.norm_apply_le (l₁ - x₀) 0).trans_lt hball₁
      rw [PiLp.sub_apply, Real.norm_eq_abs] at habs
      dsimp only [L]; linarith [(abs_lt.mp habs).1]
    have hfl2_nonneg : 0 ≤ ⌊l₂ 0 - L⌋ := by
      refine Int.floor_nonneg.mpr ?_
      rw [Metric.mem_ball, dist_eq_norm] at hball₂
      have habs := (PiLp.norm_apply_le (l₂ - x₀) 0).trans_lt hball₂
      rw [PiLp.sub_apply, Real.norm_eq_abs] at habs
      dsimp only [L]; linarith [(abs_lt.mp habs).1]
    have hfl_eq : ⌊l₁ 0 - L⌋ = ⌊l₂ 0 - L⌋ := by
      dsimp only [f] at hfeq
      omega
    have h1a : (⌊l₁ 0 - L⌋ : ℝ) ≤ l₁ 0 - L := Int.floor_le _
    have h1b : l₁ 0 - L < (⌊l₁ 0 - L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : (⌊l₂ 0 - L⌋ : ℝ) ≤ l₂ 0 - L := Int.floor_le _
    have h2b : l₂ 0 - L < (⌊l₂ 0 - L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hfl_eq] at h1a h1b
    rcases le_abs.mp h1le with hpos | hneg <;> linarith
  calc (Λ ∩ Metric.ball x₀ R).ncard
      ≤ ((Finset.range (Nat.ceil (2 * R) + 1) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    _ = Nat.ceil (2 * R) + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- **Zero counting density for orthogonal sets on `stdRightTriangle`**: no exponentially
orthogonal frequency set $\Lambda$ on $T_0$ can have positive upper ball counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_stdRightTriangle
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsExponentialOrthogonal stdRightTriangle Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ := by
  rw [hasPositiveUpperBallCountingDensity_iff]
  rintro ⟨a, ha, h⟩
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hω : 0 < ω := volume_toReal_ball_pos 0 one_pos
  obtain ⟨R, hR_ge, hR_pos, x, _, hcard⟩ := h (max 1 (4 / (a * ω)))
  have hR1 : 1 ≤ R := (le_max_left 1 _).trans hR_ge
  have hR4 : 4 / (a * ω) ≤ R := (le_max_right 1 _).trans hR_ge
  have haωR : 4 ≤ a * ω * R := by
    calc 4 ≤ R * (a * ω) := (div_le_iff₀ (mul_pos ha hω)).mp hR4
      _ = a * ω * R := by ring
  have hvol : (volume (Metric.ball x R)).toReal = R ^ 2 * ω :=
    volume_toReal_ball_eq x hR_pos
  have hle_ncard := ncard_inter_ball_le_of_isExponentialOrthogonal_stdRightTriangle hΛ x hR_pos
  have hceil : (Nat.ceil (2 * R) : ℝ) < 2 * R + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hcast : ((Λ ∩ Metric.ball x R).ncard : ℝ) ≤ (Nat.ceil (2 * R) : ℝ) + 1 := by
    exact_mod_cast hle_ncard
  rw [hvol] at hcard
  have hquad : 4 * R ≤ a * (R ^ 2 * ω) := by
    calc 4 * R ≤ (a * ω * R) * R := mul_le_mul_of_nonneg_right haωR hR_pos.le
      _ = a * (R ^ 2 * ω) := by ring
  linarith

/-- `stdRightTriangle` admits no exponential orthogonal basis in $L^2(T_0)$. -/
theorem not_isExponentialOrthogonalBasis_stdRightTriangle
    (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsExponentialOrthogonalBasis stdRightTriangle Λ := by
  intro hbasis
  have hvol_pos : 0 < (volume stdRightTriangle).toReal := by
    rw [volume_stdRightTriangle]
    norm_num
  have hdens :=
    (hasUniformDensity_of_isExponentialOrthogonalBasis hbasis).hasPositiveUpperBallCountingDensity
      hvol_pos
  exact not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_stdRightTriangle
    hbasis.isExponentialOrthogonal hdens

/-- `stdRightTriangle` is not a spectral set. -/
theorem not_isSpectralSet_stdRightTriangle :
    ¬ IsSpectralSet stdRightTriangle := by
  rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  rintro ⟨Λ, hΛ⟩
  exact not_isExponentialOrthogonalBasis_stdRightTriangle Λ hΛ

end TriangleZeroSet

end Papers.arxiv_2509_05782

end
