module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.FullDataRecovery

import PaperLib.Analysis.RadonTransform.GaussianInversion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unconditional Hypersingular Half-Laplacian and Radon Backprojection Inversion

This module defines the planar hypersingular half-Laplacian
$(-\Delta)^{1/2} h(x) = \frac{1}{4\pi} \int_{\mathbb{R}^2}
\frac{2 h(x) - h(x + y) - h(x - y)}{\|y\|^3}\,dy$ and proves unconditional inversion of the
planar Radon normal operator and full-data V-line tensor reconstruction in $\mathbb{R}^2$ under
standard Lean axioms, with no $L^1$ integrability assumption on $(-\Delta)^{-1/2} g$:

1. **Hypersingular half-Laplacian**: `halfLaplacian`, `halfLaplacian_def`, `halfLaplacian_apply`,
   and `halfLaplacian_const_mul`.
2. **Exact cosine singular integrals**: `integral_one_sub_cos_div_sq` in 1D and
   `integrable_one_sub_cos_inner_div_norm_cube` / `integral_one_sub_cos_inner_div_norm_cube` in 2D.
3. **Unconditional inversion and Fourier compatibility**: `halfLaplacian_invSqrtLaplacian_eq`,
   `halfLaplacian_eq_sqrtLaplacian_of_integrable`, and `halfLaplacian_eq_sqrtLaplacian`.
4. **Unconditional backprojection Radon and V-line inversion**:
   `halfLaplacian_integral_scalarRadonTransform_eq`, `reconstructTensorFromVLineBackproj`,
   `full_data_recovery_explicit_backprojection`, and the nonnegative radial bump witness
   `exists_halfLaplacian_radon_two_pi_inv_factor_ne` refuting the $\frac{1}{2\pi}$ prefactor.

## Source correspondence

From `main.tex` (Section 2.2 Theorem `th:full data recovery` and
Section 3 equation (25)):
- Unconditional normal-operator Radon inversion with the repaired $\frac{1}{4\pi}$ prefactor:
  `halfLaplacian`, `halfLaplacian_invSqrtLaplacian_eq`,
  `halfLaplacian_integral_scalarRadonTransform_eq`, and
  `exists_halfLaplacian_radon_two_pi_inv_factor_ne`.
- Explicit backprojection V-line tensor reconstruction: `reconstructTensorFromVLineBackproj` and
  `full_data_recovery_explicit_backprojection`.
-/

public section

open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2502_05128

section HalfLaplacianInversion

/-- Hypersingular integral half-Laplacian $(-\Delta)^{1/2} h(x)$ on $\mathbb{R}^2$, defined by
$$(-\Delta)^{1/2} h(x) = \frac{1}{4\pi} \int_{\mathbb{R}^2}
  \frac{2 h(x) - h(x + y) - h(x - y)}{\|y\|^3}\,dy.$$ -/
noncomputable def halfLaplacian (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2),
    (2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3

lemma halfLaplacian_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    halfLaplacian h = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (4 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2),
        (2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3 := by
  rfl

@[simp, grind =]
theorem halfLaplacian_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian h x =
      (1 / (4 * Real.pi)) * ∫ y : EuclideanSpace ℝ (Fin 2),
        (2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3 := by
  rfl

theorem halfLaplacian_const_mul (c : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian (fun y ↦ c * h y) x = c * halfLaplacian h x := by
  rw [halfLaplacian_apply, halfLaplacian_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * (c * h x) - c * h (x + y) - c * h (x - y)) / ‖y‖ ^ 3) =
      fun y ↦ c * ((2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3) := by
    ext y; ring
  rw [hfun, MeasureTheory.integral_const_mul]; ring

private lemma lintegral_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t * r)))) =
      ENNReal.ofReal (r ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -((r * t + 1) * Real.exp (-(t * r))) / r ^ 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-(t * r))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ r * s + 1) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun s ↦ Real.exp (-(s * r))) (Real.exp (-(t * r)) * (-r)) t :=
      (((hasDerivAt_id t).mul_const r).neg).exp |> fun h ↦ by simpa using h
    convert ((h1.mul h2).neg).div_const (r ^ 2) using 1
    field_simp [hr.ne']; ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t * Real.exp (-(t * r)) := fun t ht ↦
    mul_nonneg ht.out.le (Real.exp_nonneg _)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin := Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id
    have h1 : Filter.Tendsto (fun t : ℝ ↦ (r * t) * Real.exp (-(r * t))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hsum : Filter.Tendsto
        (fun t : ℝ ↦ -((r * t) * Real.exp (-(r * t)) + Real.exp (-(r * t))) / r ^ 2)
        Filter.atTop (nhds (-(0 + 0) / r ^ 2)) := ((h1.add h0).neg).div_const (r ^ 2)
    rw [add_zero, neg_zero, zero_div] at hsum
    exact hsum.congr fun t ↦ by simp only [F, mul_comm t r]; ring
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  rw [show F 0 = -(r ^ 2)⁻¹ by simp [F, div_eq_mul_inv], sub_neg_eq_add, zero_add] at hval
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hnn), hval]

private lemma lintegral_one_sub_cos_mul_exp_neg_Ioi (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.cos (a * r)) * Real.exp (-(t * r)))) =
      ENNReal.ofReal (a ^ 2 / (t * (t ^ 2 + a ^ 2))) := by
  have hden : 0 < t ^ 2 + a ^ 2 := by positivity
  let G : ℝ → ℝ := fun r ↦
    (-(1 / t) + (t * Real.cos (a * r) - a * Real.sin (a * r)) / (t ^ 2 + a ^ 2)) *
      Real.exp (-(t * r))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt G ((1 - Real.cos (a * r)) * Real.exp (-(t * r))) r := fun r _ ↦ by
    have harg : HasDerivAt (fun s ↦ a * s) a r := by simpa using (hasDerivAt_id r).const_mul a
    have hcomb : HasDerivAt (fun s ↦ -(1 / t) +
        (t * Real.cos (a * s) - a * Real.sin (a * s)) / (t ^ 2 + a ^ 2))
        ((t * (-Real.sin (a * r) * a) - a * (Real.cos (a * r) * a)) / (t ^ 2 + a ^ 2)) r := by
      simpa using (((harg.cos.const_mul t).sub (harg.sin.const_mul a)).div_const
        (t ^ 2 + a ^ 2)).const_add (-(1 / t))
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(t * s))) (Real.exp (-(t * r)) * (-t)) r :=
      (((hasDerivAt_id r).const_mul t).neg).exp |> fun h ↦ by simpa using h
    convert hcomb.mul hexp using 1
    field_simp [ht.ne', hden.ne']; ring
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.cos (a * r)) * Real.exp (-(t * r)) :=
    fun r _ ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_nonneg _)
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    let C : ℝ := 1 / t + (t + |a|) / (t ^ 2 + a ^ 2)
    have hC0 : Filter.Tendsto (fun r : ℝ ↦ C * Real.exp (-(t * r))) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop ht Filter.tendsto_id)).const_mul C
    refine squeeze_zero_norm (fun r ↦ ?_) hC0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    have hnum : |t * Real.cos (a * r) - a * Real.sin (a * r)| ≤ t + |a| := by
      calc |t * Real.cos (a * r) - a * Real.sin (a * r)|
          ≤ |t * Real.cos (a * r)| + |a * Real.sin (a * r)| := abs_sub _ _
        _ = t * |Real.cos (a * r)| + |a| * |Real.sin (a * r)| := by
            rw [abs_mul, abs_mul, abs_of_pos ht]
        _ ≤ t * 1 + |a| * 1 := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = t + |a| := by ring
    calc |-(1 / t) + (t * Real.cos (a * r) - a * Real.sin (a * r)) / (t ^ 2 + a ^ 2)|
        ≤ |-(1 / t)| + |(t * Real.cos (a * r) - a * Real.sin (a * r)) / (t ^ 2 + a ^ 2)| :=
          abs_add_le _ _
      _ = 1 / t + |t * Real.cos (a * r) - a * Real.sin (a * r)| / (t ^ 2 + a ^ 2) := by
          rw [abs_neg, abs_of_pos (by positivity), abs_div, abs_of_pos hden]
      _ ≤ C := by dsimp only [C]; gcongr
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
  have hG0 : G 0 = -(a ^ 2 / (t * (t ^ 2 + a ^ 2))) := by
    simp only [G, mul_zero, neg_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero, mul_one,
      sub_zero]
    field_simp [ht.ne', hden.ne']; ring
  rw [hG0, sub_neg_eq_add, zero_add] at hval
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hnn), hval]

private lemma lintegral_sq_div_sq_add_sq_Ioi (a : ℝ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2 / (t ^ 2 + a ^ 2))) =
      ENNReal.ofReal ((Real.pi / 2) * |a|) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have habs : 0 < |a| := abs_pos.mpr ha
    let H : ℝ → ℝ := fun t ↦ |a| * Real.arctan (t / |a|)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt H (a ^ 2 / (t ^ 2 + a ^ 2)) t := fun t _ ↦ by
      have harc : HasDerivAt (fun s ↦ Real.arctan (s / |a|))
          ((1 + (t / |a|) ^ 2)⁻¹ * (1 / |a|)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const |a|).arctan
      convert harc.const_mul |a| using 1
      have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
      have hden : t ^ 2 + a ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (t / |a|) ^ 2 ≠ 0 := by positivity
      field_simp [habs.ne', hden, hden2]; nlinarith [hsq]
    have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ a ^ 2 / (t ^ 2 + a ^ 2) := fun _ _ ↦ by positivity
    have htend : Filter.Tendsto H Filter.atTop (nhds ((Real.pi / 2) * |a|)) := by
      have harc := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (Filter.Tendsto.atTop_div_const habs Filter.tendsto_id)
      simpa [H, mul_comm] using harc.const_mul |a|
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    rw [show H 0 = 0 by simp [H], sub_zero] at hval
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hnn), hval]

private lemma lintegral_one_sub_cos_div_sq (a : ℝ) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos (a * r)) / r ^ 2)) =
      ENNReal.ofReal ((Real.pi / 2) * |a|) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let Φ : ℝ → ℝ → ENNReal := fun r t ↦
    ENNReal.ofReal ((1 - Real.cos (a * r)) * (t * Real.exp (-(t * r))))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hlhs : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos (a * r)) / r ^ 2)) =
      ∫⁻ r, ∫⁻ t, Φ r t ∂μ ∂μ := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hcos_nn : 0 ≤ 1 - Real.cos (a * r) := sub_nonneg.mpr (Real.cos_le_one _)
    simp_rw [show ∀ t : ℝ, Φ r t = ENNReal.ofReal (1 - Real.cos (a * r)) *
      ENNReal.ofReal (t * Real.exp (-(t * r))) from fun t ↦ ENNReal.ofReal_mul hcos_nn]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop),
      lintegral_mul_exp_neg_mul_Ioi hr, ← ENNReal.ofReal_mul hcos_nn, div_eq_mul_inv]
  have hrhs : (∫⁻ t, ∫⁻ r, Φ r t ∂μ ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2 / (t ^ 2 + a ^ 2)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp_rw [show ∀ r : ℝ, Φ r t = ENNReal.ofReal t *
      ENNReal.ofReal ((1 - Real.cos (a * r)) * Real.exp (-(t * r))) from fun r ↦ by
        dsimp only [Φ]; rw [← ENNReal.ofReal_mul ht.out.le]; congr 1; ring]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop),
      lintegral_one_sub_cos_mul_exp_neg_Ioi a ht, ← ENNReal.ofReal_mul ht.out.le]
    congr 1; field_simp [ht.out.ne']
  rw [hlhs, MeasureTheory.lintegral_lintegral_swap hΦ_meas.aemeasurable, hrhs,
    lintegral_sq_div_sq_add_sq_Ioi]

/-- Exact 1D hypersingular cosine integral:
$\int_0^\infty \frac{1 - \cos(a r)}{r^2}\,dr = \frac{\pi}{2} |a|$ for every $a \in \mathbb{R}$. -/
theorem integral_one_sub_cos_div_sq (a : ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), (1 - Real.cos (a * r)) / r ^ 2) = (Real.pi / 2) * |a| := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - Real.cos (a * r)) / r ^ 2) (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    ((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      |>.measurable.div (continuous_id.pow 2).measurable).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
      fun r : ℝ ↦ (1 - Real.cos (a * r)) / r ^ 2 :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg r)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_one_sub_cos_div_sq,
    ENNReal.toReal_ofReal (by positivity)]

private lemma planarEuclideanEquiv_polarCoord_symm (r α : ℝ) :
    MeasureTheory.planarEuclideanEquiv (polarCoord.symm (r, α)) = r • rayUnitNormal α := by
  ext i; fin_cases i <;>
    simp [polarCoord, MeasureTheory.planarEuclideanEquiv_apply, rayUnitNormal_zero,
      rayUnitNormal_one]

private lemma lintegral_one_sub_cos_inner_div_norm_cube (ξ : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal ((1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3)) =
      ∫⁻ α in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.pi ^ 2 * |inner ℝ ξ (rayUnitNormal α)|) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3
  have hf_meas : Measurable f :=
    (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))).measurable.div
      (continuous_norm.pow 3).measurable
  have hp_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 *
        ENNReal.ofReal (f (MeasureTheory.planarEuclideanEquiv (polarCoord.symm p)))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp hf_meas).comp
        (MeasureTheory.planarEuclideanEquiv.continuous.measurable.comp
          (continuous_fst.mul (Real.continuous_cos.comp continuous_snd) |>.prodMk
            (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable))
  rw [← MeasureTheory.measurePreserving_planarEuclideanEquiv.lintegral_comp_emb
    MeasureTheory.planarEuclideanEquiv.toHomeomorph.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm, polarCoord_target, MeasureTheory.Measure.volume_eq_prod]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.setLIntegral_prod _ hp_meas.aemeasurable,
    MeasureTheory.lintegral_lintegral_swap hp_meas.aemeasurable]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
  have heq : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
      ENNReal.ofReal (f (MeasureTheory.planarEuclideanEquiv (polarCoord.symm (r, α))))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.cos ((2 * Real.pi * inner ℝ ξ (rayUnitNormal α)) * r)) /
          r ^ 2) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [planarEuclideanEquiv_polarCoord_symm, ← ENNReal.ofReal_mul hr.out.le]
    congr 1; dsimp only [f]
    rw [inner_smul_right, norm_smul, Real.norm_of_nonneg hr.out.le, norm_rayUnitNormal, mul_one,
      show 2 * Real.pi * (r * inner ℝ ξ (rayUnitNormal α)) =
        (2 * Real.pi * inner ℝ ξ (rayUnitNormal α)) * r by ring]
    field_simp [hr.out.ne']
  rw [heq, lintegral_one_sub_cos_div_sq]
  congr 1; rw [abs_mul, abs_of_pos Real.two_pi_pos]; ring

/-- Integrability of the planar hypersingular cosine kernel
$y \mapsto \frac{1 - \cos(2\pi \langle \xi, y \rangle)}{\|y\|^3}$ on $\mathbb{R}^2$. -/
theorem integrable_one_sub_cos_inner_div_norm_cube (ξ : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3) MeasureTheory.volume := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3
  have hf_meas : Measurable f :=
    (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))).measurable.div
      (continuous_norm.pow 3).measurable
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg y) 3)
  have hcongr : (∫⁻ y : EuclideanSpace ℝ (Fin 2), ‖f y‖ₑ) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (f y) :=
    MeasureTheory.lintegral_congr fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn y)]
  rw [hcongr, lintegral_one_sub_cos_inner_div_norm_cube]
  have hle : (∫⁻ α in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.pi ^ 2 * |inner ℝ ξ (rayUnitNormal α)|)) ≤
      ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (Real.pi ^ 2 * ‖ξ‖) := by
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun α _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hcs : |inner ℝ ξ (rayUnitNormal α)| ≤ ‖ξ‖ := by
      simpa [norm_rayUnitNormal] using abs_real_inner_le_norm ξ (rayUnitNormal α)
    gcongr
  refine lt_of_le_of_lt hle ?_
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integral_abs_cos_zero_two_pi :
    (∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α|) = 4 := by
  have hper : Function.Periodic (fun α : ℝ ↦ |Real.cos α|) (2 * Real.pi) := fun α ↦ by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  rw [zero_add] at hshift
  rw [← hshift, show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring]
  have hcont : Continuous (fun α : ℝ ↦ |Real.cos α|) := Real.continuous_cos.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have h1 : (∫ α in -(Real.pi / 2)..(Real.pi / 2), |Real.cos α|) = 2 := by
    have hc : (∫ α in -(Real.pi / 2)..(Real.pi / 2), |Real.cos α|) =
        ∫ α in -(Real.pi / 2)..(Real.pi / 2), Real.cos α :=
      intervalIntegral.integral_congr fun α hα ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hα)
    rw [hc, integral_cos, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]; ring
  have h2 : (∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α|) = 2 := by
    have hc : (∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α|) =
        ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos α :=
      intervalIntegral.integral_congr fun α hα ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
        have hpos := Real.cos_nonneg_of_mem_Icc (x := α - Real.pi)
          ⟨by linarith [hα.1], by linarith [hα.2]⟩
        rw [Real.cos_sub_pi] at hpos
        exact abs_of_nonpos (by linarith)
    rw [hc, intervalIntegral.integral_neg, integral_cos,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  rw [h1, h2]; norm_num

/-- Exact planar hypersingular cosine integral:
$\int_{\mathbb{R}^2} \frac{1 - \cos(2\pi \langle \xi, y \rangle)}{\|y\|^3}\,dy =
4 \pi^2 \|\xi\|$ for every $\xi \in \mathbb{R}^2$. -/
theorem integral_one_sub_cos_inner_div_norm_cube (ξ : EuclideanSpace ℝ (Fin 2)) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
      (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3) =
      4 * Real.pi ^ 2 * ‖ξ‖ := by
  have hf_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3) MeasureTheory.volume :=
    ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))).measurable.div
      (continuous_norm.pow 3).measurable).aestronglyMeasurable
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3 :=
    .of_forall fun y ↦
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (pow_nonneg (norm_nonneg y) 3)
  have hg_cont : Continuous (fun α : ℝ ↦ Real.pi ^ 2 * |inner ℝ ξ (rayUnitNormal α)|) := by
    have hcont_w : Continuous rayUnitNormal := by
      have heq : rayUnitNormal =
          fun α : ℝ ↦ MeasureTheory.planarEuclideanEquiv (Real.cos α, Real.sin α) := by
        ext α i; fin_cases i <;>
          simp [MeasureTheory.planarEuclideanEquiv_apply, rayUnitNormal_zero, rayUnitNormal_one]
      rw [heq]
      exact MeasureTheory.planarEuclideanEquiv.continuous.comp
        (Real.continuous_cos.prodMk Real.continuous_sin)
    exact continuous_const.mul (continuous_const.inner hcont_w).abs
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas,
    lintegral_one_sub_cos_inner_div_norm_cube,
    ← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun α ↦ by positivity) hg_cont.aestronglyMeasurable,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_const_mul]
  let z : ℂ := (ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I
  let ψ : ℝ := Complex.arg z
  have hz_norm : ‖z‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg ξ)).mp (by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two])
  have hdot : ∀ α : ℝ,
      |inner ℝ ξ (rayUnitNormal α)| = ‖ξ‖ * |Real.cos (α - ψ)| := fun α ↦ by
    have hin : inner ℝ ξ (rayUnitNormal α) = ‖ξ‖ * Real.cos (α - ψ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, rayUnitNormal_zero, rayUnitNormal_one]
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hz_ne : z ≠ 0 :=
          fun hz0 ↦ hξ (norm_eq_zero.mp (by rw [← hz_norm, hz0, norm_zero]))
        have hcos : ξ 0 = ‖ξ‖ * Real.cos ψ := by
          have hc : Real.cos ψ = ξ 0 / ‖ξ‖ := by simpa [z, ψ, hz_norm] using Complex.cos_arg hz_ne
          rw [hc]; field_simp [norm_ne_zero_iff.mpr hξ]
        have hsin : ξ 1 = ‖ξ‖ * Real.sin ψ := by
          have hs : Real.sin ψ = ξ 1 / ‖ξ‖ := by simpa [z, ψ, hz_norm] using Complex.sin_arg z
          rw [hs]; field_simp [norm_ne_zero_iff.mpr hξ]
        rw [hcos, hsin, Real.cos_sub]; ring
    rw [hin, abs_mul, abs_of_nonneg (norm_nonneg ξ)]
  simp_rw [hdot]
  rw [intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun α : ℝ ↦ |Real.cos α|) (2 * Real.pi) := fun α ↦ by
    simp [Real.cos_add_two_pi]
  have hshift : (∫ α in (-Real.pi)..Real.pi, |Real.cos (α - ψ)|) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α| := by
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ |Real.cos u|) ψ]
    have hadd := hper.intervalIntegral_add_eq (-Real.pi - ψ) 0
    rw [zero_add] at hadd
    rw [show Real.pi - ψ = (-Real.pi - ψ) + 2 * Real.pi by ring, hadd]
  rw [hshift, integral_abs_cos_zero_two_pi]; ring

private lemma fourierChar_second_diff (a b : ℝ) :
    (2 : ℂ) * (𝐞 a : ℂ) - (𝐞 (a + b) : ℂ) - (𝐞 (a - b) : ℂ) =
      ((2 * (1 - Real.cos (2 * Real.pi * b)) : ℝ) : ℂ) * (𝐞 a : ℂ) := by
  have hadd : (𝐞 (a + b) : ℂ) = (𝐞 a : ℂ) * (𝐞 b : ℂ) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  have hsub : (𝐞 (a - b) : ℂ) = (𝐞 a : ℂ) * (𝐞 (-b) : ℂ) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hcos : (𝐞 b : ℂ) + (𝐞 (-b) : ℂ) = 2 * (Real.cos (2 * Real.pi * b) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have h1 : Complex.exp ((2 : ℂ) * ↑Real.pi * ↑b * Complex.I) =
        (Real.cos (2 * Real.pi * b) : ℂ) + (Real.sin (2 * Real.pi * b) : ℂ) * Complex.I := by
      have harg : (2 : ℂ) * ↑Real.pi * ↑b * Complex.I =
          ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp ((2 : ℂ) * ↑Real.pi * -↑b * Complex.I) =
        (Real.cos (2 * Real.pi * b) : ℂ) - (Real.sin (2 * Real.pi * b) : ℂ) * Complex.I := by
      have harg : (2 : ℂ) * ↑Real.pi * -↑b * Complex.I =
          ((-(2 * Real.pi * b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [h1, h2]; ring
  rw [hadd, hsub]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination -(𝐞 a : ℂ) * hcos

private lemma halfLaplacian_eq_fourierInv_of_fourierInv
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hF : MeasureTheory.Integrable F MeasureTheory.volume)
    (hF_sym : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ξ‖ : ℂ) • F ξ) MeasureTheory.volume)
    (hh : ∀ z : EuclideanSpace ℝ (Fin 2), h z = (𝓕⁻ F z).re)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian h x =
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ξ‖ : ℂ) • F ξ) x).re := by
  let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun y ξ ↦
    (((2 * (1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3 : ℝ) : ℂ)) *
      (𝐞 (inner ℝ ξ x) • F ξ)
  have hchar : ∀ z : EuclideanSpace ℝ (Fin 2),
      Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (𝐞 (inner ℝ ξ z) : ℂ)) := fun z ↦
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hK_meas : MeasureTheory.AEStronglyMeasurable (Function.uncurry K)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have h1 : MeasureTheory.AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (((2 * (1 - Real.cos (2 * Real.pi * inner ℝ p.2 p.1)) / ‖p.1‖ ^ 3 : ℝ) : ℂ)))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))))).measurable.div
          ((continuous_norm.comp continuous_fst).pow 3).measurable)).aestronglyMeasurable
    have h2 : MeasureTheory.AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          𝐞 (inner ℝ p.2 x) • F p.2)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      have hF' := (hchar x).aestronglyMeasurable.mul hF.aestronglyMeasurable
      simpa [Circle.smul_def, smul_eq_mul] using hF'.comp_snd
    exact h1.mul h2
  have hK_fac : ∀ ξ : EuclideanSpace ℝ (Fin 2), (fun y : EuclideanSpace ℝ (Fin 2) ↦ K y ξ) =
      fun y ↦ ((2 * ((1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3) : ℝ) : ℂ) *
        (𝐞 (inner ℝ ξ x) • F ξ) := fun ξ ↦ by ext y; dsimp only [K]; congr 1; ring_nf
  have hK_y : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ K y ξ) MeasureTheory.volume :=
    fun ξ ↦ hK_fac ξ ▸ (Complex.ofRealCLM.integrable_comp
      ((integrable_one_sub_cos_inner_div_norm_cube ξ).const_mul 2)).mul_const _
  have hK_norm_int : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫ y : EuclideanSpace ℝ (Fin 2), ‖K y ξ‖)
      MeasureTheory.volume := by
    have hcalc : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫ y : EuclideanSpace ℝ (Fin 2), ‖K y ξ‖) =
        fun ξ ↦ (4 * Real.pi) * ‖(2 * Real.pi * ‖ξ‖ : ℂ) • F ξ‖ := by
      ext ξ
      have hpt : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖K y ξ‖) =
          fun y ↦ (2 * ‖F ξ‖) * ((1 - Real.cos (2 * Real.pi * inner ℝ ξ y)) / ‖y‖ ^ 3) := by
        ext y; dsimp only [K]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _)))
            (pow_nonneg (norm_nonneg y) 3)), Circle.norm_smul]; ring
      rw [hpt, MeasureTheory.integral_const_mul, integral_one_sub_cos_inner_div_norm_cube,
        norm_smul, show (2 * Real.pi * ‖ξ‖ : ℂ) = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [hcalc]
    exact hF_sym.norm.const_mul (4 * Real.pi)
  have hK_prod : MeasureTheory.Integrable (Function.uncurry K)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (MeasureTheory.integrable_prod_iff' hK_meas).mpr ⟨.of_forall hK_y, hK_norm_int⟩
  have hswap := MeasureTheory.integral_integral_swap hK_prod
  have hre_outer := Complex.reCLM.integral_comp_comm hK_prod.integral_prod_left
  simp only [Complex.reCLM_apply, Function.uncurry] at hre_outer
  have hslice_y : ∀ y : EuclideanSpace ℝ (Fin 2),
      (∫ ξ : EuclideanSpace ℝ (Fin 2), K y ξ).re =
        (2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3 := fun y ↦ by
    have he_int : ∀ z : EuclideanSpace ℝ (Fin 2),
        MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 𝐞 (inner ℝ ξ z) • F ξ)
          MeasureTheory.volume := fun z ↦
      hF.norm.mono' ((hchar z).aestronglyMeasurable.mul hF.aestronglyMeasurable)
        (.of_forall fun ξ ↦ by rw [Circle.norm_smul])
    have hK_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ K y ξ) =
        fun ξ ↦ (((‖y‖ ^ 3)⁻¹ : ℝ) : ℂ) *
          ((2 : ℂ) * (𝐞 (inner ℝ ξ x) • F ξ) -
            𝐞 (inner ℝ ξ (x + y)) • F ξ - 𝐞 (inner ℝ ξ (x - y)) • F ξ) := by
      ext ξ; dsimp only [K]; rw [inner_add_right, inner_sub_right]
      simp only [Circle.smul_def, smul_eq_mul]
      have hdiff := fourierChar_second_diff (inner ℝ ξ x) (inner ℝ ξ y)
      rw [show (2 : ℂ) * ((𝐞 (inner ℝ ξ x) : ℂ) * F ξ) -
            (𝐞 (inner ℝ ξ x + inner ℝ ξ y) : ℂ) * F ξ -
            (𝐞 (inner ℝ ξ x - inner ℝ ξ y) : ℂ) * F ξ =
          ((2 : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ) - (𝐞 (inner ℝ ξ x + inner ℝ ξ y) : ℂ) -
            (𝐞 (inner ℝ ξ x - inner ℝ ξ y) : ℂ)) * F ξ by ring, hdiff]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]; ring
    have hsub1 : (∫ ξ : EuclideanSpace ℝ (Fin 2),
          (2 : ℂ) * (𝐞 (inner ℝ ξ x) • F ξ) - 𝐞 (inner ℝ ξ (x + y)) • F ξ) =
        (∫ ξ : EuclideanSpace ℝ (Fin 2), (2 : ℂ) * (𝐞 (inner ℝ ξ x) • F ξ)) -
          ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝐞 (inner ℝ ξ (x + y)) • F ξ :=
      MeasureTheory.integral_sub ((he_int x).const_mul 2) (he_int (x + y))
    have hsub2 : (∫ ξ : EuclideanSpace ℝ (Fin 2),
          (2 : ℂ) * (𝐞 (inner ℝ ξ x) • F ξ) - 𝐞 (inner ℝ ξ (x + y)) • F ξ -
            𝐞 (inner ℝ ξ (x - y)) • F ξ) =
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
            (2 : ℂ) * (𝐞 (inner ℝ ξ x) • F ξ) - 𝐞 (inner ℝ ξ (x + y)) • F ξ) -
          ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝐞 (inner ℝ ξ (x - y)) • F ξ :=
      MeasureTheory.integral_sub (((he_int x).const_mul 2).sub (he_int (x + y))) (he_int (x - y))
    rw [hK_eq, MeasureTheory.integral_const_mul, hsub2, hsub1, MeasureTheory.integral_const_mul,
      Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    rw [hh x, hh (x + y), hh (x - y), Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq,
      div_eq_inv_mul]
  have hslice_xi : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      (∫ y : EuclideanSpace ℝ (Fin 2), K y ξ) =
        (4 * Real.pi : ℂ) * (𝐞 (inner ℝ ξ x) • ((2 * Real.pi * ‖ξ‖ : ℂ) • F ξ)) := fun ξ ↦ by
    rw [hK_fac ξ, MeasureTheory.integral_mul_const]
    have hofReal := Complex.ofRealCLM.integral_comp_comm
      ((integrable_one_sub_cos_inner_div_norm_cube ξ).const_mul 2)
    simp only [Complex.ofRealCLM_apply] at hofReal
    rw [hofReal, MeasureTheory.integral_const_mul, integral_one_sub_cos_inner_div_norm_cube]
    simp only [Circle.smul_def, smul_eq_mul]; push_cast; ring
  rw [halfLaplacian_apply]
  have hre_eq : (∫ y : EuclideanSpace ℝ (Fin 2), (2 * h x - h (x + y) - h (x - y)) / ‖y‖ ^ 3) =
      (∫ y : EuclideanSpace ℝ (Fin 2), ∫ ξ : EuclideanSpace ℝ (Fin 2), K y ξ).re := by
    rw [← hre_outer]
    exact MeasureTheory.integral_congr_ae (.of_forall fun y ↦ (hslice_y y).symm)
  rw [hre_eq, hswap]
  simp_rw [hslice_xi]
  rw [MeasureTheory.integral_const_mul, ← Real.fourierInv_eq,
    show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

private lemma fractionalLaplacianSymbol_neg_one_half (ξ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ = (2 * Real.pi * ‖ξ‖)⁻¹ := by
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring,
    Real.rpow_neg_one]

private lemma integrable_invSqrtSymbol_of_smooth_compact {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (g y : ℂ)) ξ) MeasureTheory.volume := by
  have hg₁ : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_diff.continuous.integrable_of_hasCompactSupport hg_supp
  have hf_four : MeasureTheory.Integrable (fun ξ ↦ ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖)
      MeasureTheory.volume :=
    ((Complex.ofRealCLM.contDiff.comp hg_diff).integrable_fourier_of_hasCompactSupport
      (hg_supp.comp_left rfl)).norm
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (g y : ℂ)) ξ) MeasureTheory.volume := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun y ↦ (g y : ℂ)) ξ) =
        fun ξ ↦ (((2 * Real.pi * ‖ξ‖)⁻¹ : ℝ) : ℂ) * 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
      ext ξ; rw [fractionalLaplacianSymbol_neg_one_half, smul_eq_mul]
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp
      (continuous_const.mul continuous_norm).measurable.inv).aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hg₁).continuous_fourier.aestronglyMeasurable
  rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Metric.ball 0 1),
    MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hball : MeasureTheory.IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ - 0‖⁻¹)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) MeasureTheory.volume := by
      rw [TauCeti.integrableOn_fun_norm_sub_addHaar (μ := MeasureTheory.volume)
        (f := fun r : ℝ ↦ r⁻¹), finrank_euclideanSpace, Fintype.card_fin]
      exact (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := (1 : ℝ))).congr_fun (fun r hr ↦ by rw [pow_one, smul_eq_mul,
          mul_inv_cancel₀ hr.1.ne'])
        measurableSet_Ioo
    refine (hball.const_mul ((2 * Real.pi)⁻¹ * ∫ y, ‖(g y : ℂ)‖)).mono' hmeas.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball fun ξ _ ↦ ?_)
    rw [fractionalLaplacianSymbol_neg_one_half, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), sub_zero]
    have hfb : ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖ ≤ ∫ y, ‖(g y : ℂ)‖ :=
      Real.norm_fourier_le_integral_norm _ ξ
    calc (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖
        = ((2 * Real.pi)⁻¹ * ‖𝓕 (fun y ↦ (g y : ℂ)) ξ‖) * ‖ξ‖⁻¹ := by rw [mul_inv]; ring
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ y, ‖(g y : ℂ)‖) * ‖ξ‖⁻¹ := by gcongr
  · refine (hf_four.const_mul (2 * Real.pi)⁻¹).integrableOn.mono' hmeas.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball.compl fun ξ hξ ↦ ?_)
    have hge1 : 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    rw [fractionalLaplacianSymbol_neg_one_half, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ Real.two_pi_pos (le_mul_of_one_le_right Real.two_pi_pos.le hge1)) (norm_nonneg _)

/-- **Unconditional hypersingular half-Laplacian inversion**: for every smooth compactly supported
function $g \in C_0^\infty(\mathbb{R}^2)$ (with no $L^1$ integrability assumption on
$(-\Delta)^{-1/2} g$), $(-\Delta)^{1/2} (-\Delta)^{-1/2} g(x) = g(x)$ everywhere on
$\mathbb{R}^2$. -/
theorem halfLaplacian_invSqrtLaplacian_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian (invSqrtLaplacian g) x = g x := by
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg_diff.continuous.integrable_of_hasCompactSupport hg_supp
  have hg_four : MeasureTheory.Integrable (𝓕 (fun y ↦ (g y : ℂ))) MeasureTheory.volume :=
    (Complex.ofRealCLM.contDiff.comp hg_diff).integrable_fourier_of_hasCompactSupport
      (hg_supp.comp_left rfl)
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (g y : ℂ)) ξ
  have hne : ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))),
      ξ ≠ 0 := MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 0)
  have hae : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ξ‖ : ℂ) • F ξ) =ᵐ[
      MeasureTheory.volume] 𝓕 (fun y ↦ (g y : ℂ)) := by
    filter_upwards [hne] with ξ hξ
    dsimp only [F]
    rw [fractionalLaplacianSymbol_neg_one_half, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hnz : (2 * Real.pi * ‖ξ‖ : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.mpr hξ)
    push_cast; rw [mul_inv_cancel₀ hnz, one_mul]
  rw [halfLaplacian_eq_fourierInv_of_fourierInv
    (integrable_invSqrtSymbol_of_smooth_compact hg_diff hg_supp) (hg_four.congr hae.symm)
    (invSqrtLaplacian_apply g) x, Real.fourierInv_eq,
    MeasureTheory.integral_congr_ae (by filter_upwards [hae] with ξ hξ; rw [hξ]),
    ← Real.fourierInv_eq]
  change (𝓕⁻ (𝓕 (Complex.ofReal ∘ g)) x).re = g x
  rw [(Complex.continuous_ofReal.comp hg_diff.continuous).fourierInv_fourier_eq
    (Complex.ofRealCLM.integrable_comp hg_int) hg_four]
  rfl

/-- Compatibility between `halfLaplacian` and `sqrtLaplacian` on `invSqrtLaplacian g` whenever
$g \in C_0^\infty(\mathbb{R}^2)$ has $(-\Delta)^{-1/2} g \in L^1(\mathbb{R}^2)$. -/
theorem halfLaplacian_eq_sqrtLaplacian_of_integrable {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hinv : MeasureTheory.Integrable (invSqrtLaplacian g))
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian (invSqrtLaplacian g) x = sqrtLaplacian (invSqrtLaplacian g) x := by
  rw [halfLaplacian_invSqrtLaplacian_eq hg_diff hg_supp x,
    sqrtLaplacian_invSqrtLaplacian_eq hg_diff hg_supp hinv x]

/-- General equivalence between the hypersingular integral `halfLaplacian` and the Fourier
multiplier `sqrtLaplacian` for continuous integrable functions $h$ with
$(2\pi \|\xi\|)\,\widehat{h}(\xi) \in L^1(\mathbb{R}^2)$. -/
theorem halfLaplacian_eq_sqrtLaplacian {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_cont : Continuous h) (hh_int : MeasureTheory.Integrable h MeasureTheory.volume)
    (hh_sym : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ξ‖ : ℂ) • 𝓕 (fun y ↦ (h y : ℂ)) ξ)
      MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfLaplacian h x = sqrtLaplacian h x := by
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ (h y : ℂ)
  have hH_int : MeasureTheory.Integrable H := Complex.ofRealCLM.integrable_comp hh_int
  have hF_cont : Continuous (𝓕 H) := hH_int.continuous_fourier
  have hF : MeasureTheory.Integrable (𝓕 H) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Metric.ball 0 1),
      MeasureTheory.integrableOn_union]
    refine ⟨(hF_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall, ?_⟩
    refine (hh_sym.norm.const_mul (2 * Real.pi)⁻¹).integrableOn.mono'
      hF_cont.aestronglyMeasurable.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball.compl fun ξ hξ ↦ ?_)
    have hge1 : 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    rw [norm_smul, show (2 * Real.pi * ‖ξ‖ : ℂ) = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖𝓕 H ξ‖ = (2 * Real.pi)⁻¹ * ((2 * Real.pi * 1) * ‖𝓕 H ξ‖) := by
          field_simp [Real.two_pi_pos.ne']
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi * ‖ξ‖) * ‖𝓕 H ξ‖) := by gcongr
  have hh_inv : ∀ z : EuclideanSpace ℝ (Fin 2), h z = (𝓕⁻ (𝓕 H) z).re := fun z ↦ by
    have hinv := (Complex.continuous_ofReal.comp hh_cont).fourierInv_fourier_eq hH_int hF
    exact (congrArg Complex.re (congrFun hinv z)).symm
  rw [halfLaplacian_eq_fourierInv_of_fourierInv hF hh_sym hh_inv x, sqrtLaplacian_apply]
  have hfn : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi * ‖ξ‖ : ℂ) • 𝓕 H ξ) =
      fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (1 / 2 : ℝ) ξ : ℂ) • 𝓕 H ξ := by
    ext ξ; rw [TauCeti.PDE.fractionalLaplacianSymbol_one_half]; push_cast; rfl
  rw [hfn]

/-- **Unconditional repaired normal-operator Radon inversion formula**: for every smooth compactly
supported function $g \in C_0^\infty(\mathbb{R}^2)$,
$\frac{1}{4\pi} (-\Delta)^{1/2} \int_0^{2\pi} \mathcal{R} g(\alpha,
\langle \cdot, \mathbf{w}(\alpha) \rangle)\,d\alpha = g(x)$ everywhere on $\mathbb{R}^2$. -/
theorem halfLaplacian_integral_scalarRadonTransform_eq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_diff : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) x = g x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) =
      fun y ↦ (4 * Real.pi) * invSqrtLaplacian g y :=
    funext (integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian hg_diff hg_supp)
  rw [hfun, halfLaplacian_const_mul, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul,
    halfLaplacian_invSqrtLaplacian_eq hg_diff hg_supp x]

/-- Explicit backprojection full-data V-line tensor inversion operator implementing the repaired
normal-operator Radon inversion formula with prefactor $\frac{1}{4\pi}$ and hypersingular
half-Laplacian `halfLaplacian`. -/
noncomputable def reconstructTensorFromVLineBackproj (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : SymmetricTensor m :=
  assembleSymmetricTensor m fun k ↦
    (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        ∑ j : Fin (m + 1),
          tensorMatrixA m α k j *
            reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α))) x

lemma reconstructTensorFromVLineBackproj_def (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ) :
    reconstructTensorFromVLineBackproj R θ m L T M = fun x : EuclideanSpace ℝ (Fin 2) ↦
      assembleSymmetricTensor m fun k ↦
        (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            ∑ j : Fin (m + 1),
              tensorMatrixA m α k j *
                reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α))) x := by
  rfl

@[simp, grind =]
theorem reconstructTensorFromVLineBackproj_apply (R θ : ℝ) (m : ℕ)
    (L T : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructTensorFromVLineBackproj R θ m L T M x =
      assembleSymmetricTensor m fun k ↦
        (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            ∑ j : Fin (m + 1),
              tensorMatrixA m α k j *
                reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α))) x := by
  rfl

/-- **Unconditional full-data explicit V-line tensor backprojection inversion**: every smooth
symmetric $m$-tensor field $\mathbf{f} \in C_0^\infty(\mathbb{D}_{R \sin \theta};
S^m(\mathbb{R}^2))$
is explicitly recovered at every $x \in \mathbb{R}^2$ by `reconstructTensorFromVLineBackproj` from
its longitudinal, transverse, and mixed V-line transforms on $[0, 2\pi) \times [0, 2R]$. -/
theorem full_data_recovery_explicit_backprojection {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf : IsSmoothCompactInDisk (R * Real.sin θ) f)
    {L T : ℝ → ℝ → ℝ} {M : ℕ → ℝ → ℝ → ℝ}
    (hL : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      L φ d = longitudinalVLineTransform R θ f φ d)
    (hT : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      T φ d = transverseVLineTransform R θ f φ d)
    (hM : ∀ k, 1 ≤ k → k ≤ m - 1 →
      ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
        M k φ d = mixedVLineTransform R θ k f φ d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reconstructTensorFromVLineBackproj R θ m L T M x = f x := by
  rw [reconstructTensorFromVLineBackproj_apply]
  have hcomp : (fun k : Fin (m + 1) ↦
      (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ∑ j : Fin (m + 1),
            tensorMatrixA m α k j *
              reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α))) x) =
      fun k : Fin (m + 1) ↦ (f x).comp (stdMultiIdx m k) := by
    ext k
    have hrad : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ∑ j : Fin (m + 1),
            tensorMatrixA m α k j *
              reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α))) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            scalarRadonTransform (fun z ↦ (f z).comp (stdMultiIdx m k)) α
              (inner ℝ y (rayUnitNormal α)) := by
      ext y; refine intervalIntegral.integral_congr fun α _ ↦ ?_
      have hray : ∀ j : Fin (m + 1),
          reconstructMixedRay R θ m L T M j α (inner ℝ y (rayUnitNormal α)) =
            mixedRayTransform (j : ℕ) f α (inner ℝ y (rayUnitNormal α)) :=
        fun j ↦ reconstructMixedRay_eq hR hθ₀ hθ₁ hf hL hT hM (Nat.lt_succ_iff.mp j.isLt) α _
      simp_rw [hray]
      exact (scalarRadonTransform_comp_eq_sum_tensorMatrixA hf.1.continuous hf.2.1 k α _).symm
    rw [hrad]
    have hcomp_disk := isSmoothCompactInDisk_comp hf
      ({ toFun := fun T : SymmetricTensor m ↦ T.comp (stdMultiIdx m k)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         cont := continuous_comp_clm (stdMultiIdx m k) } : SymmetricTensor m →L[ℝ] ℝ)
    exact halfLaplacian_integral_scalarRadonTransform_eq hcomp_disk.1 hcomp_disk.2.1 x
  rw [hcomp]
  exact assembleSymmetricTensor_eq_of_comp (f x)

/-- **Counterexample to the $\frac{1}{2\pi}$ Radon backprojection prefactor on a nonnegative radial
bump**: there exists a smooth nonzero tensor field
$\mathbf{f} \in C_0^\infty(\mathbb{D}_{R \sin \theta}; S^2(\mathbb{R}^2))$ ($R = 2$,
$\theta = \pi / 6$) whose scalar component $g(x) = f_{11}(x) \ge 0$ is a radial bump with
$g(0) = 1$, recovered exactly by the $\frac{1}{4\pi}$ hypersingular backprojection formula while
the $\frac{1}{2\pi}$ formula evaluates to $2 g(0) \neq g(0)$. -/
theorem exists_halfLaplacian_radon_two_pi_inv_factor_ne :
    ∃ (R θ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      0 < R ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      IsSmoothCompactInDisk (R * Real.sin θ) f ∧
      f 0 ≠ 0 ∧
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (f x).comp ![0, 0]
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ g x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / (4 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) x = g x) ∧
      (1 / (2 * Real.pi)) * halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          scalarRadonTransform g α (inner ℝ y (rayUnitNormal α))) 0 ≠ g 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_disk : IsSmoothCompactInDisk 1 (b : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ Metric.closedBall_subset_ball (by norm_num)⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let T₀ : SymmetricTensor 2 := SymmetricTensor.symPow e₀ 2
  have he₀ : ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ u = u 0 := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have hT₀00 : T₀.comp ![0, 0] = 1 := by
    rw [SymmetricTensor.comp_apply, SymmetricTensor.symPow_apply]
    simp [he₀, e₀, EuclideanSpace.single]
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ b x • T₀
  have hf_disk : IsSmoothCompactInDisk (2 * Real.sin (Real.pi / 6)) f := by
    rw [show (2 : ℝ) * Real.sin (Real.pi / 6) = 1 by rw [Real.sin_pi_div_six]; norm_num]
    exact isSmoothCompactInDisk_smul_const hb_disk T₀
  have hf0_ne : f 0 ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun T : SymmetricTensor 2 ↦ T.comp ![0, 0]) h0
    change (b 0 • T₀).comp ![0, 0] = (0 : SymmetricTensor 2).comp ![0, 0] at hcomp
    rw [SymmetricTensor.comp_smul, hT₀00, mul_one, hb0, SymmetricTensor.comp_zero] at hcomp
    norm_num at hcomp
  have hfg_pt : ∀ x : EuclideanSpace ℝ (Fin 2), (f x).comp ![0, 0] = b x := fun x ↦ by
    change (b x • T₀).comp ![0, 0] = b x; rw [SymmetricTensor.comp_smul, hT₀00, mul_one]
  have hfg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f x).comp ![0, 0]) =
      (b : EuclideanSpace ℝ (Fin 2) → ℝ) := funext hfg_pt
  refine ⟨2, Real.pi / 6, f, by norm_num, by positivity, by linarith [Real.pi_pos], hf_disk,
    hf0_ne, ?_⟩
  dsimp only
  have hrec := halfLaplacian_integral_scalarRadonTransform_eq b.contDiff b.hasCompactSupport
  rw [hfg]
  simp_rw [hfg_pt]
  refine ⟨fun _ ↦ b.nonneg, hrec, ?_⟩
  have h0 := hrec 0
  set S : ℝ := halfLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      scalarRadonTransform (b : EuclideanSpace ℝ (Fin 2) → ℝ) α
        (inner ℝ y (rayUnitNormal α))) 0
  have hS : (1 / (2 * Real.pi)) * S = 2 * b 0 := by
    calc (1 / (2 * Real.pi)) * S = 2 * ((1 / (4 * Real.pi)) * S) := by ring
      _ = 2 * b 0 := by rw [h0]
  change (1 / (2 * Real.pi)) * S ≠ b 0
  rw [hS, hb0]; norm_num

end HalfLaplacianInversion

end Papers.arxiv_2502_05128
