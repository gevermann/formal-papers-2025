module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2506_19582.BesselProfile
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Dimensional Bessel Convolution, Regularity, and Resolvent PDE Identity

Formalization of the two-dimensional Bessel convolution `B_α * f`, its gradient convolution
`(∇ B_α) * f`, differentiation under the integral sign, uniform gradient bounds, `C²` regularity,
commutation `∇(B_α * f) = (∇ B_α) * f`, Laplace-transform representation via the Cauchy heat
potential, and the exact resolvent elliptic PDE identity `(-Δ + α)(B_α * f) = f` on `ℝ²`, using
standard Lean axioms.

## Main declarations

* `besselConv`, `besselConv_def`, `besselConv_eq_sub`: Bessel convolution `(B_α * f)(x)` and
  change-of-variables identity.
* `besselGradConv`, `besselGradConv_def`: gradient convolution `(∇ B_α * f)(x)`.
* `hasFDerivAt_besselConv`, `gradient_besselConv_eq_integral_gradient`,
  `norm_gradient_besselConv_le`: first-order differentiation under the integral sign and uniform
  gradient bound `‖∇(B_α * f)(x)‖ ≤ α⁻¹ C`.
* `contDiff_two_besselConv`, `gradient_besselConv_eq_besselGradConv`: `C²` regularity of
  `B_α * f` for bounded `C²` densities and commutation `∇(B_α * f) = (∇ B_α) * f`.
* `besselConv_eq_integral_heatCauchyPotential`: Laplace-transform representation
  `(B_α * f)(x) = ∫_{0}^{∞} e^{-α t} (K_t * f)(x) dt` via `TauCeti.heatCauchyPotential`.
* `laplacian_besselConv_eq_besselConv_laplacian`, `neg_laplacian_add_mul_besselConv`:
  Laplacian commutation `Δ(B_α * f) = B_α * (Δ f)` and the elliptic resolvent identity
  `-Δ(B_α * f) + α (B_α * f) = f` linking `(1.2)` `(-Δ + α) c = n` to `c = B_α * n`.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Section 1.1 (`\label{besselkern}`, `\label{ks}`, `c_t = (-Δ + α)^{-1} n_t = B_α * n_t`):
    `besselConv`, `besselGradConv`, `contDiff_two_besselConv`,
    `gradient_besselConv_eq_besselGradConv`, `besselConv_eq_integral_heatCauchyPotential`,
    `neg_laplacian_add_mul_besselConv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped Convolution Topology

/-! ### Bessel convolution and first- and second-order regularity -/

/-- Convolution `(B_α * f)(x) = ∫ B_α(x - y) f(y) dy` of the two-dimensional Bessel kernel with a
density `f` on `ℝ²`. -/
def besselConv (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y, besselKernel2D α (x - y) * f y

/-- Unfolds `besselConv` to its defining convolution integral on `ℝ²`. -/
theorem besselConv_def (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselConv α f x = ∫ y, besselKernel2D α (x - y) * f y := by rfl

/-- Change of variables `z = x - y` in `besselConv`:
`(B_α * f)(x) = ∫ B_α(z) f(x - z) dz`. -/
theorem besselConv_eq_sub (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselConv α f x = ∫ z, besselKernel2D α z * f (x - z) := by
  rw [besselConv_def]
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun z ↦ besselKernel2D α z * f (x - z)) volume x

/-- Convolution `(∇B_α * f)(x) = ∫ f(y) • ∇B_α(x - y) dy` of the gradient of the two-dimensional
Bessel kernel with a density `f` on `ℝ²`. -/
def besselGradConv (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∫ y, f y • gradient (besselKernel2D α) (x - y)

/-- Unfolds `besselGradConv` to its defining convolution integral on `ℝ²`. -/
theorem besselGradConv_def (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselGradConv α f x = ∫ y, f y • gradient (besselKernel2D α) (x - y) := by rfl

private lemma besselGradConv_eq_sub (α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselGradConv α f x = ∫ z, f (x - z) • gradient (besselKernel2D α) z := by
  rw [besselGradConv_def]
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun z ↦ f (x - z) • gradient (besselKernel2D α) z) volume x

private lemma integrable_besselKernel2D_smul_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α C : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z ↦ besselKernel2D α z • g z) := by
  refine ((integrable_besselKernel2D hα).const_mul (max C 0)).mono'
    ((integrable_besselKernel2D hα).aestronglyMeasurable.smul hg_meas)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg_bd z).trans (le_max_left C 0)) (besselKernel2D_nonneg α z)

/-- Differentiating `B_α * f` under the integral sign: for `α > 0` and a bounded `C¹` function `f`
with bounded derivative, `B_α * f` has Fréchet derivative `∫ B_α(z) • Df(x - z) dz` at `x`. -/
theorem hasFDerivAt_besselConv {α C : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (besselConv α f) (∫ z, besselKernel2D α z • fderiv ℝ f (x - z)) x := by
  have heq : besselConv α f = fun w ↦ ∫ z, besselKernel2D α z * f (w - z) :=
    funext (besselConv_eq_sub α f)
  rw [heq]
  have hcont_sub : ∀ w, Continuous (fun z ↦ f (w - z)) :=
    fun w ↦ hf.continuous.comp (continuous_const.sub continuous_id)
  have hF_meas : ∀ w, AEStronglyMeasurable (fun z ↦ besselKernel2D α z * f (w - z)) volume :=
    fun w ↦ (integrable_besselKernel2D hα).aestronglyMeasurable.mul
      (hcont_sub w).aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ besselKernel2D α z * f (x - z)) := by
    simpa only [smul_eq_mul] using integrable_besselKernel2D_smul_bounded hα
      (g := fun z ↦ f (x - z)) (hcont_sub x).aestronglyMeasurable fun z ↦ (hC (x - z)).1
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ besselKernel2D α z • fderiv ℝ f (x - z)) volume :=
    (integrable_besselKernel2D hα).aestronglyMeasurable.smul
      ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w z ↦ besselKernel2D α z * f (w - z))
    (F' := fun w z ↦ besselKernel2D α z • fderiv ℝ f (w - z)) univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun z w _ ↦ ?_)
    ((integrable_besselKernel2D hα).const_mul (max C 0))
    (Eventually.of_forall fun z w _ ↦ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (w - z)).2.trans (le_max_left C 0))
      (besselKernel2D_nonneg α z)
  · have hsub : HasFDerivAt (fun u ↦ f (u - z)) (fderiv ℝ f (w - z)) w := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (hf.differentiable one_ne_zero (w - z)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const z)
    simpa only [smul_eq_mul] using hsub.const_mul (besselKernel2D α z)

/-- For `α > 0` and a bounded `C¹` function `f` with bounded derivative,
`∇(B_α * f)(x) = ∫ B_α(z) • ∇f(x - z) dz`. -/
theorem gradient_besselConv_eq_integral_gradient {α C : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (besselConv α f) x = ∫ z, besselKernel2D α z • gradient f (x - z) := by
  have hint : Integrable (fun z ↦ besselKernel2D α z • fderiv ℝ f (x - z)) :=
    integrable_besselKernel2D_smul_bounded hα
      (g := fun z ↦ fderiv ℝ f (x - z))
      ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      fun z ↦ (hC (x - z)).2
  rw [gradient, (hasFDerivAt_besselConv hα hf hC x).fderiv]
  let L := (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
  have hcomm := L.integral_comp_comm hint
  change L (∫ z, besselKernel2D α z • fderiv ℝ f (x - z)) = _
  rw [← hcomm]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [L, gradient])

/-- Uniform gradient bound for `B_α * f`: if `α > 0`, `f` is `C¹`, and `‖f‖, ‖Df‖ ≤ C`, then
`‖∇(B_α * f)(x)‖ ≤ α⁻¹ * C` for all `x ∈ ℝ²`. -/
theorem norm_gradient_besselConv_le {α C : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (besselConv α f) x‖ ≤ α⁻¹ * C := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0).1
  rw [gradient_besselConv_eq_integral_gradient hα hf hC x]
  calc ‖∫ z, besselKernel2D α z • gradient f (x - z)‖
      ≤ ∫ z, ‖besselKernel2D α z • gradient f (x - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * besselKernel2D α z := integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_besselKernel2D hα).const_mul C)
        (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z),
            TauCeti.norm_gradient_eq_norm_fderiv, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC (x - z)).2 (besselKernel2D_nonneg α z))
    _ = α⁻¹ * C := by rw [integral_const_mul, integral_besselKernel2D hα, mul_comm]

private lemma hasFDerivAt_fderiv_besselConv {α C : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (hC : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ (besselConv α f))
      (∫ z, besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (x - z)) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hC1 : ∀ w, ‖f w‖ ≤ C ∧ ‖fderiv ℝ f w‖ ≤ C := fun w ↦ ⟨(hC w).1, (hC w).2.1⟩
  have hfd_eq : fderiv ℝ (besselConv α f) =
      fun w ↦ ∫ z, besselKernel2D α z • fderiv ℝ f (w - z) :=
    funext fun w ↦ (hasFDerivAt_besselConv hα hf1 hC1 w).fderiv
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [hfd_eq]
  have hF_meas : ∀ w, AEStronglyMeasurable
      (fun z ↦ besselKernel2D α z • fderiv ℝ f (w - z)) volume := fun w ↦
    (integrable_besselKernel2D hα).aestronglyMeasurable.smul
      ((hf1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ besselKernel2D α z • fderiv ℝ f (x - z)) :=
    integrable_besselKernel2D_smul_bounded hα
      (g := fun z ↦ fderiv ℝ f (x - z))
      ((hf1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      fun z ↦ (hC (x - z)).2.1
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (x - z)) volume :=
    (integrable_besselKernel2D hα).aestronglyMeasurable.smul
      ((hfd1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w z ↦ besselKernel2D α z • fderiv ℝ f (w - z))
    (F' := fun w z ↦ besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (w - z)) univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun z w _ ↦ ?_)
    ((integrable_besselKernel2D hα).const_mul (max C 0))
    (Eventually.of_forall fun z w _ ↦ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (w - z)).2.2.trans (le_max_left C 0))
      (besselKernel2D_nonneg α z)
  · have hsub : HasFDerivAt (fun u ↦ fderiv ℝ f (u - z)) (fderiv ℝ (fderiv ℝ f) (w - z)) w := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (hfd1.differentiable one_ne_zero (w - z)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const z)
    exact hsub.const_smul (besselKernel2D α z)

/-- For `α > 0` and a bounded `C²` function `f` with bounded first and second derivatives,
`B_α * f` is `C²` on `ℝ²`. -/
theorem contDiff_two_besselConv {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (hC : ∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    ContDiff ℝ 2 (besselConv α f) := by
  obtain ⟨C, hC⟩ := hC
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hC1 : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C := fun x ↦ ⟨(hC x).1, (hC x).2.1⟩
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2_fderiv : ∀ x, HasFDerivAt (fderiv ℝ (besselConv α f))
      (∫ z, besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (x - z)) x :=
    hasFDerivAt_fderiv_besselConv hα hf hC
  have h2_cont : Continuous (fderiv ℝ (fderiv ℝ (besselConv α f))) := by
    rw [show fderiv ℝ (fderiv ℝ (besselConv α f)) =
        fun x ↦ ∫ z, besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (x - z) from
          funext fun x ↦ (h2_fderiv x).fderiv]
    refine continuous_of_dominated (bound := fun z ↦ max C 0 * besselKernel2D α z)
      (fun x ↦ (integrable_besselKernel2D hα).aestronglyMeasurable.smul
        ((hfd1.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun z ↦ ?_)
      ((integrable_besselKernel2D hα).const_mul (max C 0))
      (Eventually.of_forall fun z ↦ by
        have hcont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (x - z)) :=
          (hfd1.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)
        exact hcont.const_smul (besselKernel2D α z))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC (x - z)).2.2.trans (le_max_left C 0))
      (besselKernel2D_nonneg α z)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨fun x ↦ (hasFDerivAt_besselConv hα hf1 hC1 x).differentiableAt, by simp,
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (h2_fderiv x).differentiableAt, h2_cont⟩⟩

/-! ### Commutation of gradient with Bessel convolution -/

private lemma heatKernel_finTwo_eq_local (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel t z = (4 * π * t)⁻¹ * exp (-(‖z‖ ^ 2) / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]

private lemma gradient_heatKernel_finTwo_local {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin 2)) :
    gradient (TauCeti.heatKernel t) w =
      (-(1 / (8 * π * t ^ 2)) * exp (-(‖w‖ ^ 2) / (4 * t))) • w := by
  have hquad : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2) / (4 * t))
      ((-(2 * t)⁻¹) • w) w := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2) / (4 * t)) =
        fun x ↦ (-(2 * t)⁻¹) / 2 * ‖x‖ ^ 2 + 0 from funext fun x ↦ by ring]
    exact TauCeti.hasGradientAt_mul_norm_sq_add (-(2 * t)⁻¹) 0 w
  have hexp : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ exp (-(‖x‖ ^ 2) / (4 * t)))
      ((exp (-(‖w‖ ^ 2) / (4 * t)) * (-(2 * t)⁻¹)) • w) w := by
    simpa only [Function.comp_def, smul_smul] using
      (hasDerivAt_exp (-(‖w‖ ^ 2) / (4 * t))).comp_hasGradientAt
        (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2) / (4 * t)) hquad
  have hgrad : HasGradientAt (TauCeti.heatKernel t)
      ((-(1 / (8 * π * t ^ 2)) * exp (-(‖w‖ ^ 2) / (4 * t))) • w) w := by
    rw [show (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ (4 * π * t)⁻¹ * exp (-(‖x‖ ^ 2) / (4 * t)) from
          funext fun x ↦ heatKernel_finTwo_eq_local t x]
    rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
    convert hexp.const_mul (4 * π * t)⁻¹ using 1
    rw [← map_smul, smul_smul]; congr 2; field_simp [pi_pos.ne', ht.ne']; ring
  exact hgrad.gradient

private lemma norm_gradient_heatKernel_finTwo_le_local {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (TauCeti.heatKernel t) z‖ ≤
      √8 * t ^ (-(1 : ℝ) / 2) * TauCeti.heatKernel (2 * t) z := by
  set v : ℝ := ‖z‖ / √(8 * t)
  have h8t : 0 < 8 * t := by positivity
  have hv_le : v * exp (-(‖z‖ ^ 2 / (8 * t))) ≤ 1 := by
    rw [show ‖z‖ ^ 2 / (8 * t) = v ^ 2 by rw [div_pow, sq_sqrt h8t.le], exp_neg]
    exact (mul_le_mul_of_nonneg_right
      (le_trans (by nlinarith [sq_nonneg (v - 1 / 2)]) (add_one_le_exp (v ^ 2)))
      (by positivity)).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')
  have hcoef : √(8 * t) / t = √8 * t ^ (-(1 : ℝ) / 2) := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), sqrt_eq_rpow t,
      show -(1 : ℝ) / 2 = 1 / 2 - 1 by norm_num, rpow_sub ht, rpow_one]; ring
  rw [gradient_heatKernel_finTwo_local ht z, norm_smul, norm_mul, norm_neg,
    norm_of_nonneg (by positivity : 0 ≤ 1 / (8 * π * t ^ 2)), norm_of_nonneg (exp_pos _).le,
    heatKernel_finTwo_eq_local (2 * t) z,
    show 1 / (8 * π * t ^ 2) * exp (-(‖z‖ ^ 2) / (4 * t)) * ‖z‖ =
      (√(8 * t) / t) * (v * exp (-(‖z‖ ^ 2 / (8 * t)))) *
        ((4 * π * (2 * t))⁻¹ * exp (-(‖z‖ ^ 2) / (4 * (2 * t)))) by
          rw [show exp (-(‖z‖ ^ 2) / (4 * t)) =
            exp (-(‖z‖ ^ 2 / (8 * t))) * exp (-(‖z‖ ^ 2) / (4 * (2 * t))) by
              rw [← exp_add]; congr 1; ring]
          dsimp only [v]
          have hsq8t : √(8 * t) ≠ 0 := (sqrt_pos.mpr h8t).ne'
          field_simp [pi_pos.ne', ht.ne', hsq8t]; ring, hcoef]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ √8 * t ^ (-(1 : ℝ) / 2)) hv_le) (by positivity)

private lemma integrable_heatKernel_gradient_ibp {t C : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ z, TauCeti.heatKernel t z • gradient f (x - z)) =
      ∫ z, f (x - z) • gradient (TauCeti.heatKernel t) z := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0).1
  have hK_grad_int : Integrable (gradient (TauCeti.heatKernel t) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    ((TauCeti.integrable_heatKernel (by positivity)).const_mul
      (√8 * t ^ (-(1 : ℝ) / 2))).mono'
      (TauCeti.measurable_gradient _).aestronglyMeasurable
      (Eventually.of_forall (norm_gradient_heatKernel_finTwo_le_local ht))
  have hlhs_int : Integrable (fun z ↦ TauCeti.heatKernel t z • gradient f (x - z)) :=
    ((TauCeti.integrable_heatKernel ht).const_mul C).mono'
      ((TauCeti.contDiff_heatKernel t (k := 1)).continuous.aestronglyMeasurable.smul
        ((hf.continuous_gradient one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.heatKernel_pos ht z).le,
          TauCeti.norm_gradient_eq_norm_fderiv, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC (x - z)).2 (TauCeti.heatKernel_pos ht z).le)
  have hrhs_int : Integrable (fun z ↦ f (x - z) • gradient (TauCeti.heatKernel t) z) :=
    (hK_grad_int.norm.const_mul C).mono'
      ((hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hK_grad_int.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC (x - z)).1 (norm_nonneg _))
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [real_inner_comm v (∫ z, TauCeti.heatKernel t z • gradient f (x - z)),
    real_inner_comm v (∫ z, f (x - z) • gradient (TauCeti.heatKernel t) z),
    ← integral_inner hlhs_int v, ← integral_inner hrhs_int v]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ f (x - z)
  have hg_fderiv : ∀ z, HasFDerivAt g (-(fderiv ℝ f (x - z))) z := fun z ↦ by
    have h1 := (hf.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
    simpa [g, ContinuousLinearMap.comp_neg, Function.comp_def] using h1
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := TauCeti.heatKernel t) (g := g) (v := v)
    (by
      refine (hK_grad_int.norm.const_mul (C * ‖v‖)).mono'
        ((((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).mul
          (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (TauCeti.heatKernel t) z v‖ * ‖g z‖
          ≤ (‖fderiv ℝ (TauCeti.heatKernel t) z‖ * ‖v‖) * C :=
            mul_le_mul ((fderiv ℝ (TauCeti.heatKernel t) z).le_opNorm v) (hC (x - z)).1
              (norm_nonneg _) (by positivity)
        _ = C * ‖v‖ * ‖gradient (TauCeti.heatKernel t) z‖ := by
            rw [TauCeti.norm_gradient_eq_norm_fderiv]; ring)
    (by
      have hfg_cont : Continuous (fun z ↦ -(fderiv ℝ f (x - z) v)) :=
        (((hf.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).clm_apply continuous_const).neg
      refine ((TauCeti.integrable_heatKernel ht).const_mul (C * ‖v‖)).mono'
        ((TauCeti.contDiff_heatKernel t (k := 1)).continuous.aestronglyMeasurable.mul
          (hfg_cont.aestronglyMeasurable.congr
            (Eventually.of_forall fun z ↦ by simp [(hg_fderiv z).fderiv])))
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.heatKernel_pos ht z).le,
        (hg_fderiv z).fderiv, neg_apply, norm_neg]
      calc TauCeti.heatKernel t z * ‖fderiv ℝ f (x - z) v‖
          ≤ TauCeti.heatKernel t z * (C * ‖v‖) := mul_le_mul_of_nonneg_left
            (((fderiv ℝ f (x - z)).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hC (x - z)).2 (norm_nonneg v)))
            (TauCeti.heatKernel_pos ht z).le
        _ = C * ‖v‖ * TauCeti.heatKernel t z := by ring)
    (((TauCeti.integrable_heatKernel ht).const_mul C).mono'
      ((TauCeti.contDiff_heatKernel t (k := 1)).continuous.mul
        (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.heatKernel_pos ht z).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC (x - z)).1 (TauCeti.heatKernel_pos ht z).le))
    (fun z _ ↦ (TauCeti.contDiff_heatKernel t (k := 1)).differentiable one_ne_zero z)
    (fun z _ ↦ (hg_fderiv z).differentiableAt)
  have h1 : ∀ z, inner ℝ v (TauCeti.heatKernel t z • gradient f (x - z)) =
      -(TauCeti.heatKernel t z * fderiv ℝ g z v) := fun z ↦ by
    rw [real_inner_comm, real_inner_smul_left, (hg_fderiv z).fderiv, neg_apply,
      inner_gradient_left]
    ring
  have h2 : ∀ z, inner ℝ v (f (x - z) • gradient (TauCeti.heatKernel t) z) =
      fderiv ℝ (TauCeti.heatKernel t) z v * g z := fun z ↦ by
    rw [real_inner_comm, real_inner_smul_left, inner_gradient_left]; dsimp [g]; ring
  simp_rw [h1, h2, integral_neg, hibp, neg_neg]

/-- Commutation of the gradient with Bessel convolution: for `α > 0` and a bounded `C¹` function
`f` with bounded derivative, `∇(B_α * f)(x) = (∇B_α * f)(x)`. -/
theorem gradient_besselConv_eq_besselGradConv {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (besselConv α f) x = besselGradConv α f x := by
  obtain ⟨C, hC⟩ := hC
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0).1
  rw [gradient_besselConv_eq_integral_gradient hα hf hC x, besselGradConv_eq_sub]
  let μT : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hhk_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) =
        fun p ↦ exp (-α * p.1) * ((4 * π * p.1)⁻¹ * exp (-(‖p.2‖ ^ 2) / (4 * p.1))) :=
      funext fun p ↦ by rw [heatKernel_finTwo_eq_local]
    rw [heq]; fun_prop
  have hprod1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) • gradient f (x - p.2)) (μT.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) • gradient f (x - p.2)) (μT.prod volume) :=
      hhk_meas.aestronglyMeasurable.smul
        ((hf.continuous_gradient one_ne_zero).comp
          (continuous_const.sub continuous_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C).mono'
        hmeas.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hmz : AEStronglyMeasurable
          (fun z ↦ (exp (-α * t) * TauCeti.heatKernel t z) • gradient f (x - z)) volume :=
        ((continuous_const.mul (TauCeti.contDiff_heatKernel t (k := 1)).continuous).smul
          ((hf.continuous_gradient one_ne_zero).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact ((TauCeti.integrable_heatKernel ht).const_mul (exp (-α * t) * C)).mono'
        hmz (Eventually.of_forall fun z ↦ by
          have hnn : 0 ≤ exp (-α * t) * TauCeti.heatKernel t z :=
            mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht z).le
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, TauCeti.norm_gradient_eq_norm_fderiv]
          calc exp (-α * t) * TauCeti.heatKernel t z * ‖fderiv ℝ f (x - z)‖
              ≤ exp (-α * t) * TauCeti.heatKernel t z * C :=
                mul_le_mul_of_nonneg_left (hC (x - z)).2 hnn
            _ = exp (-α * t) * C * TauCeti.heatKernel t z := by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hle : (∫ z, ‖(exp (-α * t) * TauCeti.heatKernel t z) • gradient f (x - z)‖) ≤
          ∫ z, (exp (-α * t) * C) * TauCeti.heatKernel t z :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((TauCeti.integrable_heatKernel ht).const_mul (exp (-α * t) * C))
          (Eventually.of_forall fun z ↦ by
            have hnn : 0 ≤ exp (-α * t) * TauCeti.heatKernel t z :=
              mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht z).le
            dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
              TauCeti.norm_gradient_eq_norm_fderiv]
            calc exp (-α * t) * TauCeti.heatKernel t z * ‖fderiv ℝ f (x - z)‖
                ≤ exp (-α * t) * TauCeti.heatKernel t z * C :=
                  mul_le_mul_of_nonneg_left (hC (x - z)).2 hnn
              _ = exp (-α * t) * C * TauCeti.heatKernel t z := by ring)
      rw [integral_const_mul, TauCeti.integral_heatKernel ht, mul_one] at hle
      linarith
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * exp (-α * t)) (Ioi 0) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ exp (-(α * t)) * (α * t) ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ exp (-s) * s ^ ((1 / 2 : ℝ) - 1)) 0 hα).mpr
        (by simpa [mul_zero] using GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2))
    refine (hcomp.const_mul (α ^ (-(1 : ℝ) / 2))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num, mul_rpow hα.le ht.le, neg_mul]
    field_simp [show α ^ (-(1 : ℝ) / 2) ≠ 0 by positivity]
  have hprod2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      f (x - p.2) • (exp (-α * p.1) • gradient (TauCeti.heatKernel p.1) p.2)) (μT.prod volume) := by
    have hcongr : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          f (x - p.2) • (exp (-α * p.1) • gradient (TauCeti.heatKernel p.1) p.2))
        =ᵐ[μT.prod volume]
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (f (x - p.2) * (exp (-α * p.1) *
            (-(1 / (8 * π * p.1 ^ 2)) * exp (-(‖p.2‖ ^ 2) / (4 * p.1))))) • p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).mono fun p hp ↦ by
        dsimp only
        rw [gradient_heatKernel_finTwo_local hp p.2, smul_smul, smul_smul, mul_assoc]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        f (x - p.2) • (exp (-α * p.1) • gradient (TauCeti.heatKernel p.1) p.2)) (μT.prod volume) :=
      ((hf.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul
        (Measurable.aestronglyMeasurable (by fun_prop))).smul
        continuous_snd.aestronglyMeasurable |>.congr hcongr.symm
    have hpt : ∀ {t : ℝ}, 0 < t → ∀ z,
        ‖f (x - z) • (exp (-α * t) • gradient (TauCeti.heatKernel t) z)‖ ≤
          C * √8 * (t ^ (-(1 : ℝ) / 2) * exp (-α * t)) * TauCeti.heatKernel (2 * t) z := by
      intro t ht z
      rw [norm_smul, norm_smul, norm_of_nonneg (exp_pos _).le]
      calc ‖f (x - z)‖ * (exp (-α * t) * ‖gradient (TauCeti.heatKernel t) z‖)
          ≤ C * (exp (-α * t) * (√8 * t ^ (-(1 : ℝ) / 2) * TauCeti.heatKernel (2 * t) z)) :=
            mul_le_mul (hC (x - z)).1
              (mul_le_mul_of_nonneg_left (norm_gradient_heatKernel_finTwo_le_local ht z)
                (exp_pos _).le)
              (by positivity) hC0
        _ = C * √8 * (t ^ (-(1 : ℝ) / 2) * exp (-α * t)) * TauCeti.heatKernel (2 * t) z := by ring
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, (hrpow.const_mul (C * √8)).mono' hmeas.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact ((TauCeti.integrable_heatKernel (by positivity)).const_mul _).mono'
        (((hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
          (((TauCeti.measurable_gradient _).const_smul (exp (-α * t))).aestronglyMeasurable))
        (Eventually.of_forall (hpt ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hle := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((TauCeti.integrable_heatKernel (by positivity)).const_mul _)
        (Eventually.of_forall (hpt ht))
      rw [integral_const_mul, TauCeti.integral_heatKernel (by positivity), mul_one] at hle
      exact hle
  have hstep1 : (∫ z, besselKernel2D α z • gradient f (x - z)) =
      ∫ z, ∫ t in Ioi (0 : ℝ),
        (exp (-α * t) * TauCeti.heatKernel t z) • gradient f (x - z) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [besselKernel2D_eq_heatKernel_integral, ← integral_smul_const]
  rw [hstep1, ← integral_integral_swap hprod1]
  have hstep2 : (∫ t in Ioi (0 : ℝ), ∫ z,
        (exp (-α * t) * TauCeti.heatKernel t z) • gradient f (x - z)) =
      ∫ t in Ioi (0 : ℝ), ∫ z,
        f (x - z) • (exp (-α * t) • gradient (TauCeti.heatKernel t) z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    calc (∫ z, (exp (-α * t) * TauCeti.heatKernel t z) • gradient f (x - z))
        = exp (-α * t) • ∫ z, TauCeti.heatKernel t z • gradient f (x - z) := by
            simp_rw [mul_smul, integral_smul]
      _ = exp (-α * t) • ∫ z, f (x - z) • gradient (TauCeti.heatKernel t) z := by
            rw [integrable_heatKernel_gradient_ibp ht hf hC x]
      _ = ∫ z, f (x - z) • (exp (-α * t) • gradient (TauCeti.heatKernel t) z) := by
            rw [← integral_smul]
            exact integral_congr_ae (Eventually.of_forall fun z ↦ smul_comm _ _ _)
  rw [hstep2, integral_integral_swap hprod2]
  have hae_ne : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume, z ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using
      measure_singleton (0 : EuclideanSpace ℝ (Fin 2))
  refine integral_congr_ae (hae_ne.mono fun z hz ↦ ?_)
  dsimp only
  rw [integral_smul, integral_exp_neg_mul_gradient_heatKernel hα hz]

/-! ### Laplace-transform representation and elliptic resolvent PDE identity -/

/-- Laplace-transform representation of the Bessel convolution in terms of the Cauchy heat
potential: for `α > 0` and a bounded continuous function `f` on `ℝ²`,
`(B_α * f)(x) = ∫_{0}^{∞} e^{-α t} (K_t * f)(x) dt`. -/
theorem besselConv_eq_integral_heatCauchyPotential {α C : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (hC : ∀ x, ‖f x‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselConv α f x =
      ∫ t in Ioi (0 : ℝ), exp (-α * t) * TauCeti.heatCauchyPotential f t x := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  rw [besselConv_eq_sub]
  let μT : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hhk_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) =
        fun p ↦ exp (-α * p.1) * ((4 * π * p.1)⁻¹ * exp (-(‖p.2‖ ^ 2) / (4 * p.1))) :=
      funext fun p ↦ by rw [heatKernel_finTwo_eq_local]
    rw [heq]; fun_prop
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) * f (x - p.2)) (μT.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (exp (-α * p.1) * TauCeti.heatKernel p.1 p.2) * f (x - p.2)) (μT.prod volume) :=
      hhk_meas.aestronglyMeasurable.mul
        (hf.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C).mono'
        hmeas.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hmz : AEStronglyMeasurable
          (fun z ↦ (exp (-α * t) * TauCeti.heatKernel t z) * f (x - z)) volume :=
        ((continuous_const.mul (TauCeti.contDiff_heatKernel t (k := 1)).continuous).mul
          (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact ((TauCeti.integrable_heatKernel ht).const_mul (exp (-α * t) * C)).mono'
        hmz (Eventually.of_forall fun z ↦ by
          have hnn : 0 ≤ exp (-α * t) * TauCeti.heatKernel t z :=
            mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht z).le
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
          calc exp (-α * t) * TauCeti.heatKernel t z * ‖f (x - z)‖
              ≤ exp (-α * t) * TauCeti.heatKernel t z * C :=
                mul_le_mul_of_nonneg_left (hC (x - z)) hnn
            _ = exp (-α * t) * C * TauCeti.heatKernel t z := by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hle : (∫ z, ‖(exp (-α * t) * TauCeti.heatKernel t z) * f (x - z)‖) ≤
          ∫ z, (exp (-α * t) * C) * TauCeti.heatKernel t z :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((TauCeti.integrable_heatKernel ht).const_mul (exp (-α * t) * C))
          (Eventually.of_forall fun z ↦ by
            have hnn : 0 ≤ exp (-α * t) * TauCeti.heatKernel t z :=
              mul_nonneg (exp_pos _).le (TauCeti.heatKernel_pos ht z).le
            dsimp only
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
            calc exp (-α * t) * TauCeti.heatKernel t z * ‖f (x - z)‖
                ≤ exp (-α * t) * TauCeti.heatKernel t z * C :=
                  mul_le_mul_of_nonneg_left (hC (x - z)) hnn
              _ = exp (-α * t) * C * TauCeti.heatKernel t z := by ring)
      rw [integral_const_mul, TauCeti.integral_heatKernel ht, mul_one] at hle
      linarith
  have hstep : (∫ z, besselKernel2D α z * f (x - z)) =
      ∫ z, ∫ t in Ioi (0 : ℝ), (exp (-α * t) * TauCeti.heatKernel t z) * f (x - z) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [besselKernel2D_eq_heatKernel_integral, ← integral_mul_const]
  rw [hstep, ← integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [TauCeti.heatCauchyPotential_eq_convolution f ht x, convolution_def]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Commutation of the Laplacian with Bessel convolution: for `α > 0` and a bounded `C²` function
`f` with bounded first and second derivatives, `Δ(B_α * f)(x) = (B_α * (Δ f))(x)`. -/
theorem laplacian_besselConv_eq_besselConv_laplacian {α M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (besselConv α f) x = besselConv α (Laplacian.laplacian f) x := by
  set C : ℝ := max M₀ (max M₁ M₂)
  have hC : ∀ w, ‖f w‖ ≤ C ∧ ‖fderiv ℝ f w‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ C := fun w ↦
    ⟨(h₀ w).trans (le_max_left _ _),
     (h₁ w).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (h₂ w).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hint : Integrable (fun z ↦ besselKernel2D α z • fderiv ℝ (fderiv ℝ f) (x - z)) :=
    integrable_besselKernel2D_smul_bounded hα
      (g := fun z ↦ fderiv ℝ (fderiv ℝ f) (x - z))
      ((hfd1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      fun z ↦ h₂ (x - z)
  rw [TauCeti.laplacian_eq_traceL, (hasFDerivAt_fderiv_besselConv hα hf hC x).fderiv,
    ← ContinuousLinearMap.integral_comp_comm _ hint, besselConv_eq_sub]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    simp only [map_smul, smul_eq_mul, TauCeti.laplacian_eq_traceL])

/-- **Bessel resolvent PDE identity**: for `α > 0` and a bounded `C²` function `f` with bounded
first and second derivatives, the Bessel convolution `c = B_α * f` satisfies the elliptic PDE
`(-Δ + α) c = f` pointwise on `ℝ²`. -/
theorem neg_laplacian_add_mul_besselConv {α M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin 2)) :
    -Laplacian.laplacian (besselConv α f) x + α * besselConv α f x = f x := by
  have hM₀ : 0 ≤ M₀ := (norm_nonneg (f 0)).trans (h₀ 0)
  have hΔ_bd : ∀ y, ‖Laplacian.laplacian f y‖ ≤ 2 * M₂ := fun y ↦ by
    have hle := TauCeti.norm_laplacian_le f y
    rw [finrank_euclideanSpace_fin] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (h₂ y) (by norm_num))
  have hM₂ : 0 ≤ 2 * M₂ := (norm_nonneg (Laplacian.laplacian f 0)).trans (hΔ_bd 0)
  let u : ℝ → ℝ := fun t ↦ TauCeti.heatCauchyPotential f t x
  let v : ℝ → ℝ := fun t ↦ TauCeti.heatCauchyPotential (Laplacian.laplacian f) t x
  let w : ℝ → ℝ := fun t ↦ exp (-α * t) * u t
  let g : ℝ → ℝ := fun t ↦ exp (-α * t) * v t - α * (exp (-α * t) * u t)
  have hu_cont : Continuous u :=
    (TauCeti.continuous_heatCauchyPotential hf.continuous h₀).comp
      (continuous_id.prodMk continuous_const)
  have hv_cont : Continuous v :=
    (TauCeti.continuous_heatCauchyPotential hf.continuous_laplacian hΔ_bd).comp
      (continuous_id.prodMk continuous_const)
  have hw_cont : Continuous w :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont
  have hg_cont : Continuous g :=
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul hv_cont).sub
      (continuous_const.mul hw_cont)
  have hw_deriv : ∀ t : ℝ, 0 < t → HasDerivAt w (g t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ exp (-α * s)) (exp (-α * t) * (-α)) t := by
      simpa only [mul_one, Function.comp_def] using
        (hasDerivAt_exp (-α * t)).comp t ((hasDerivAt_id t).const_mul (-α))
    have hu_d : HasDerivAt u (v t) t :=
      TauCeti.hasDerivAt_heatCauchyPotential hf h₀ h₁ h₂ ht x
    convert hexp.mul hu_d using 1
    dsimp only [g, u, v]; ring
  have hint_u : IntegrableOn (fun t ↦ exp (-α * t) * u t) (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul M₀).mono'
      hw_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
        rw [norm_mul, norm_of_nonneg (exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (TauCeti.norm_heatCauchyPotential_le h₀ t x)
          (exp_pos _).le)
  have hint_v : IntegrableOn (fun t ↦ exp (-α * t) * v t) (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (2 * M₂)).mono'
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hv_cont).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [norm_mul, norm_of_nonneg (exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (TauCeti.norm_heatCauchyPotential_le hΔ_bd t x)
          (exp_pos _).le)
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := hint_v.sub (hint_u.const_mul α)
  have hftc : ∀ R : ℝ, 0 ≤ R → (∫ t in (0 : ℝ)..R, g t) = w R - f x := fun R hR ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hw_cont.continuousOn
      (fun t ht ↦ hw_deriv t ht.1) (hg_cont.intervalIntegrable 0 R)
    have hw0 : w 0 = f x := by
      dsimp only [w, u]
      rw [mul_zero, exp_zero, one_mul, TauCeti.heatCauchyPotential_zero]
    rw [h1, hw0]
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    have hnorm : Tendsto (fun R : ℝ ↦ M₀ * exp (-α * R)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
        (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    exact squeeze_zero_norm (fun R ↦ by
      dsimp only [w, u]
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (TauCeti.norm_heatCauchyPotential_le h₀ R x) (exp_pos _).le)
      hnorm
  have htend_rhs : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, g t) atTop (𝓝 (-f x)) := by
    have hsub : Tendsto (fun R : ℝ ↦ w R - f x) atTop (𝓝 (0 - f x)) :=
      hw_tend.sub tendsto_const_nhds
    rw [zero_sub] at hsub
    exact hsub.congr' (eventually_atTop.mpr ⟨0, fun R hR ↦ (hftc R hR).symm⟩)
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_g tendsto_id
  have htotal : (∫ t in Ioi (0 : ℝ), g t) = -f x := tendsto_nhds_unique htend_int htend_rhs
  have hsplit : (∫ t in Ioi (0 : ℝ), g t) =
      Laplacian.laplacian (besselConv α f) x - α * besselConv α f x := by
    dsimp only [g]
    rw [integral_sub hint_v (hint_u.const_mul α), integral_const_mul,
      ← besselConv_eq_integral_heatCauchyPotential hα hf.continuous h₀ x,
      ← besselConv_eq_integral_heatCauchyPotential hα hf.continuous_laplacian hΔ_bd x,
      ← laplacian_besselConv_eq_besselConv_laplacian hα hf h₀ h₁ h₂ x]
  linarith

end Papers.arxiv_2506_19582

end
