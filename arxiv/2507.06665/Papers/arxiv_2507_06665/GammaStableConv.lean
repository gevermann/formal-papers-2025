module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "Distributions based
   on Stable Mixtures and Gamma-Stable Convolutions", arXiv:2507.06665,
   https://arxiv.org/abs/2507.06665. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Nomvelo Karabo Sibisi
- Title: Distributions based on Stable Mixtures and Gamma-Stable Convolutions
- Source: arXiv:2507.06665 (v1, 2025-07-09), https://arxiv.org/abs/2507.06665
- Copyright © 2025 Nomvelo Karabo Sibisi, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ and
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided as-is without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: nothing here implies endorsement by the original author or licensor.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2507_06665.GammaBetaPrelim
public import Papers.arxiv_2507_06665.StablePollard

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gamma-Stable Convolutions, Laplace Derivative Identity, and Scale-Kernel Representations

Formalizes (under standard Lean axioms) the Gamma-stable (power-stable) convolution
$\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u)$, its connection to the left-sided Riemann–Liouville
fractional integral $I_{0^+}^\nu f_\alpha(\cdot \mid z)$, its Laplace transform
$x^{-\nu} e^{-z x^\alpha}$, the Laplace-derivative identity equating
$\{\rho_{1 - \alpha} \star f_\alpha(\cdot \mid z)\}(u)$ with $(z \alpha)^{-1} u f_\alpha(u \mid z)$,
and the three scale-mixture integral representations of $\{\rho_\nu \star f_\alpha(\cdot \mid z)\}$
from `arXiv:2507.06665v1`.

## Main declarations

- **Small-argument super-exponential bound (`Papers.arxiv_2507_06665`)**:
  `posStablePDFReal_one_le_const_mul_exp_neg_rpow`, `posStablePDFReal_le_const_mul_exp_neg_rpow`.
- **Gamma-stable / power-stable convolution (`Papers.arxiv_2507_06665`)**:
  `powerStableConv`, `powerStableConv_def`, `powerStableConv_of_pos`, `powerStableConv_of_nonpos`,
  `powerStableConv_of_nonpos_scale`, `powerStableConv_zero_scale`,
  `integrableOn_powerKernel_mul_posStablePDFReal`,
  `integrable_powerKernel_sub_mul_posStablePDFReal`,
  `powerStableConv_eq_div_gamma_integral`, `powerStableConv_eq_riemannLiouvilleIntegral`,
  `powerStableConv_eq_global_integral`, `powerStableConv_eq_unit_integral`,
  `continuous_powerStableConv`, `continuousOn_powerStableConv`, `measurable_powerStableConv`,
  `measurable_uncurry_powerStableConv`, `powerStableConv_nonneg`, `powerStableConv_pos`,
  `powerStableConv_scale`, `powerStableConv_scale_one`,
  `integrableOn_exp_neg_mul_powerStableConv`, `laplace_powerStableConv`.
- **Laplace derivative and $\nu = 1 - \alpha$ identity (`Papers.arxiv_2507_06665`)**:
  `integrableOn_mul_exp_neg_mul_posStablePDFReal`, `laplace_id_mul_posStablePDFReal`,
  `laplace_id_mul_posStablePDFReal_eq_laplace_powerStableConv`, `powerStableConv_one_sub_eq`,
  `integral_sub_rpow_neg_mul_posStablePDFReal`.
- **Scale-kernel representations and $\nu = \alpha = 1 / 2$ benchmark**:
  `integrableOn_posStablePDFReal_mul_shiftedPowerKernel`,
  `integrableOn_posStablePDFReal_mul_powerKernel_Ioi_one`,
  `integrableOn_posStablePDFReal_div_beta_Ioo`,
  `powerStableConv_eq_shiftedPowerKernel_integral`, `powerStableConv_eq_Ioi_one_integral`,
  `powerStableConv_eq_Ioo_zero_one_integral`, `powerStableConv_one_half`,
  `powerStableConv_one_half_one_one`.

## Source correspondence

In `Integral_Representation_2025.tex`:
- Section 1.2 (Second Theorem, lines 264--301): `\label{eq:intro_power_stable_conv}`
  (`powerStableConv_eq_shiftedPowerKernel_integral`),
  `\label{eq:intro_power_stable_conv_betadensity}` (`powerStableConv_eq_Ioo_zero_one_integral`),
  and the Riemann–Liouville fractional integral identification $I_+^\nu f_\alpha$ on line 297
  (`powerStableConv_eq_riemannLiouvilleIntegral`).
- Section 2.5 (`\label{sec:convolution}`, lines 544--582): `\label{eq:rhoconvstable}` and Laplace
  transform $x^{-\nu} e^{-z x^\alpha}$ on line 555 (`powerStableConv`,
  `powerStableConv_eq_div_gamma_integral`, `integrableOn_exp_neg_mul_powerStableConv`,
  `laplace_powerStableConv`), `\label{eq:stableLTderiv}`
  (`integrableOn_mul_exp_neg_mul_posStablePDFReal`, `laplace_id_mul_posStablePDFReal`,
  `laplace_id_mul_posStablePDFReal_eq_laplace_powerStableConv`), and
  `\label{eq:stableLTderivdensity}` (`powerStableConv_one_sub_eq`,
  `integral_sub_rpow_neg_mul_posStablePDFReal`).
- Section 3 (`\label{sec:theorems}`, lines 684--726):
  `\label{eq:power_stable_conv}` (`integrableOn_posStablePDFReal_mul_shiftedPowerKernel`,
  `powerStableConv_eq_shiftedPowerKernel_integral`), `\label{eq:power_stable_conv1}`
  (`integrableOn_posStablePDFReal_mul_powerKernel_Ioi_one`,
  `powerStableConv_eq_Ioi_one_integral`), and `\label{eq:power_stable_conv_betadensity}`
  (`integrableOn_posStablePDFReal_div_beta_Ioo`, `powerStableConv_eq_Ioo_zero_one_integral`).

## Formalization Notes

Minor typographical and domain-convention notes in the compiled source:
- In `\label{eq:stableLTderivdensity}`, the intermediate integral is written
  $\frac{1}{\Gamma(1 - \alpha)} \int_0^u (u - v)^{-\alpha} f_\alpha(u \mid z)\,dv$, with $f_\alpha(u
  \mid z)$ inside the $dv$-integral in place of the convolution integrand $f_\alpha(v \mid z)$ from
  `\label{eq:rhoconvstable}`; `integral_sub_rpow_neg_mul_posStablePDFReal` and
  `powerStableConv_one_sub_eq` formalize the intended integrand $f_\alpha(v \mid z)$.
- In `\label{thm:rho_stable_convolution}`, the ambient stable
  parameter hypotheses $0 < \alpha < 1$ and $z > 0$ from Sections 2.3 and 2.5 are left implicit in
  the theorem display and are stated explicitly in the corresponding theorems here.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Shared Analytic Helpers and Small-Argument Super-Exponential Bound -/

private noncomputable def posStableSmallConst (α : ℝ) : ℝ :=
  2 * Real.exp (1 / 2) * Real.Gamma (α⁻¹) /
    (Real.pi * α * (1 / 2 * Real.cos (Real.pi * α / 2)) ^ (1 / α))
private lemma posStableSmallConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < posStableSmallConst α := by
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG : 0 < Real.Gamma (α⁻¹) := Real.Gamma_pos_of_pos (inv_pos.mpr hα0)
  dsimp only [posStableSmallConst]; positivity
private lemma posStablePDFReal_half_scale_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) :
    posStablePDFReal α (1 / 2) w ≤
      Real.Gamma (α⁻¹) / (Real.pi * α * (1 / 2 * Real.cos (Real.pi * α / 2)) ^ (1 / α)) := by
  have hle := stableSubDensity_le (α := 2 * α) (t := 1 / 2) (by linarith) (by linarith)
    (by norm_num) w
  rwa [← posStablePDFReal_def, show 2 * α / 2 = α by ring,
    stableSubScale_of_pos (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2),
    show 2 * α / 2 = α by ring, show 2 / (2 * α) = 1 / α by field_simp [hα0.ne']] at hle
private lemma integrableOn_exp_neg_mul_posStablePDFReal (α z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(x * v)) * posStablePDFReal α z v) (Ioi 0) := by
  have hm : Measurable fun v : ℝ ↦ Real.exp (-(x * v)) * posStablePDFReal α z v :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_posStablePDFReal α z)
  refine (integrableOn_posStablePDFReal α z).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg α z v))]
  exact mul_le_of_le_one_left (posStablePDFReal_nonneg α z v)
    (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hv]))
private lemma integrableOn_and_integral_of_lintegral_eq {f : ℝ → ℝ} {c : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hc : 0 ≤ c)
    (hl : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) = ENNReal.ofReal c) :
    IntegrableOn f (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f t = c := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := ae_of_all _ hf_nn
  have hint : IntegrableOn f (Ioi 0) := ⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hl ▸ ENNReal.ofReal_lt_top)⟩
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hc).mp
    ((ofReal_integral_eq_lintegral_ofReal hint hnn).trans hl)⟩

private lemma lintegral_laplace_setIntegral_Ioi {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ t u, 0 ≤ K t u)
    (hK_int_u : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (K t) (Ioi 0))
    (hg_int : IntegrableOn g (Ioi 0)) (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hK_lap : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (fun t ↦ Real.exp (-(x * t)) * K t u) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * K t u = g u) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t)) * ∫ u in Ioi (0 : ℝ), K t u)) =
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ), g u) := by
  have hmeas2 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-(x * p.1)) * K p.1 p.2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable.mul
      hK_meas).ennreal_ofReal
  have hlhs : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(x * t)) * ∫ u in Ioi (0 : ℝ), K t u)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(x * t)) * K t u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hmeas_u : Measurable fun u : ℝ ↦ ENNReal.ofReal (K t u) :=
      (hK_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal (hK_int_u t ht) (ae_of_all _ (hK_nn t)),
      ← lintegral_const_mul _ hmeas_u]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [hlhs, lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(x * t)) * K t u)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hK_lap u hu).1
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (hK_nn t u)), (hK_lap u hu).2]
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)]

/-- Super-exponential small-argument bound for the unit-scale positive one-sided $\alpha$-stable
density ($0 < \alpha < 1$, $s > 0$). -/
theorem posStablePDFReal_one_le_const_mul_exp_neg_rpow {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    posStablePDFReal α 1 s ≤
      2 * Real.exp (1 / 2) * Real.Gamma (α⁻¹) /
        (Real.pi * α * (1 / 2 * Real.cos (Real.pi * α / 2)) ^ (1 / α)) *
      Real.exp (-(1 / 2 * s ^ (-α))) := by
  let M : ℝ := Real.Gamma (α⁻¹) / (Real.pi * α * (1 / 2 * Real.cos (Real.pi * α / 2)) ^ (1 / α))
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG : 0 < Real.Gamma (α⁻¹) := Real.Gamma_pos_of_pos (inv_pos.mpr hα0)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let f : ℝ → ℝ := posStablePDFReal α (1 / 2)
  let h : ℝ → ℝ := (Iic (s / 2)).indicator f
  have hf_int : Integrable f volume := integrable_posStablePDFReal α (1 / 2)
  have hh_int : Integrable h volume := hf_int.indicator measurableSet_Iic
  have hconv : posStablePDFReal α 1 s = ∫ v : ℝ, f v * f (s - v) := by
    have hc := stableSubDensity_convolution (α := 2 * α) (t₁ := 1 / 2) (t₂ := 1 / 2)
      (by linarith) (by linarith) (by norm_num) (by norm_num) s
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hc
    simpa only [f, posStablePDFReal_def] using hc.symm
  have hprod_int : Integrable (fun v : ℝ ↦ f v * f (s - v)) volume := by
    refine (hf_int.const_mul M).mono' (((measurable_posStablePDFReal α (1 / 2)).mul
      ((measurable_posStablePDFReal α (1 / 2)).comp (measurable_const.sub measurable_id)))
      |>.aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (posStablePDFReal_nonneg _ _ _)
      (posStablePDFReal_nonneg _ _ _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (posStablePDFReal_half_scale_le hα0 hα1 _)
      (posStablePDFReal_nonneg _ _ _)
  have hpt : ∀ v : ℝ, f v * f (s - v) ≤ M * h v + M * h (s - v) := fun v ↦ by
    have hh1 : 0 ≤ M * h v :=
      mul_nonneg hM_pos.le (indicator_nonneg (fun u _ ↦ posStablePDFReal_nonneg _ _ u) v)
    have hh2 : 0 ≤ M * h (s - v) :=
      mul_nonneg hM_pos.le (indicator_nonneg (fun u _ ↦ posStablePDFReal_nonneg _ _ u) (s - v))
    rcases le_or_gt v (s / 2) with hv | hv
    · have hle : f v * f (s - v) ≤ M * h v := by
        rw [show h v = f v from indicator_of_mem (mem_Iic.mpr hv) f, mul_comm M]
        exact mul_le_mul_of_nonneg_left (posStablePDFReal_half_scale_le hα0 hα1 _)
          (posStablePDFReal_nonneg _ _ _)
      linarith
    · have hle : f v * f (s - v) ≤ M * h (s - v) := by
        rw [show h (s - v) = f (s - v) from indicator_of_mem (mem_Iic.mpr (by linarith)) f]
        exact mul_le_mul_of_nonneg_right (posStablePDFReal_half_scale_le hα0 hα1 _)
          (posStablePDFReal_nonneg _ _ _)
      linarith
  have hh_Ioi : (∫ v : ℝ, h v) = ∫ v in Ioi (0 : ℝ), h v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦
      indicator_apply_eq_zero.mpr fun _ ↦
        posStablePDFReal_of_nonpos_right hα0 hα1 (1 / 2) (not_lt.mp hv)).symm
  have hint_le : posStablePDFReal α 1 s ≤ 2 * M * ∫ v in Ioi (0 : ℝ), h v := by
    rw [← hh_Ioi, hconv]
    calc (∫ v : ℝ, f v * f (s - v))
        ≤ ∫ v : ℝ, (M * h v + M * h (s - v)) :=
          integral_mono hprod_int ((hh_int.const_mul M).add ((hh_int.comp_sub_left s).const_mul M))
            hpt
      _ = 2 * M * ∫ v : ℝ, h v := by
          rw [integral_add (hh_int.const_mul M) ((hh_int.comp_sub_left s).const_mul M),
            integral_const_mul, integral_const_mul, integral_sub_left_eq_self h volume s]; ring
  have hmarkov : (∫ v in Ioi (0 : ℝ), h v) ≤
      Real.exp (1 / 2) * Real.exp (-(1 / 2 * s ^ (-α))) := by
    have hexp_int := integrableOn_exp_neg_mul_posStablePDFReal α (1 / 2) (inv_pos.mpr hs).le
    calc (∫ v in Ioi (0 : ℝ), h v)
        ≤ ∫ v in Ioi (0 : ℝ), Real.exp (1 / 2) * (Real.exp (-(s⁻¹ * v)) * f v) := by
          refine setIntegral_mono_on hh_int.integrableOn (hexp_int.const_mul _) measurableSet_Ioi
            fun v _ ↦ ?_
          by_cases hvs : v ≤ s / 2
          · rw [show h v = f v from indicator_of_mem (mem_Iic.mpr hvs) f, ← mul_assoc,
              ← Real.exp_add]
            have hle_half : s⁻¹ * v ≤ 1 / 2 := (inv_mul_le_iff₀ hs).mpr (by linarith)
            exact le_mul_of_one_le_left (posStablePDFReal_nonneg _ _ _)
              (Real.one_le_exp (by linarith))
          · rw [show h v = 0 from indicator_of_notMem hvs f]
            exact mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg _ _ _))
      _ = _ := by
          rw [integral_const_mul,
            laplace_posStablePDFReal hα0 hα1 (by norm_num) (inv_pos.mpr hs).le,
            Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  calc posStablePDFReal α 1 s ≤ 2 * M * ∫ v in Ioi (0 : ℝ), h v := hint_le
    _ ≤ 2 * M * (Real.exp (1 / 2) * Real.exp (-(1 / 2 * s ^ (-α)))) :=
        mul_le_mul_of_nonneg_left hmarkov (by positivity)
    _ = _ := by dsimp only [M]; ring

/-- Two-parameter super-exponential small-argument bound for `posStablePDFReal` ($0 < \alpha < 1$,
$z > 0$, $u > 0$): $f_\alpha(u \mid z) \le C_\alpha z^{-1 / \alpha} \exp(-\tfrac{1}{2} z
u^{-\alpha})$. -/
theorem posStablePDFReal_le_const_mul_exp_neg_rpow {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    posStablePDFReal α z u ≤
      2 * Real.exp (1 / 2) * Real.Gamma (α⁻¹) /
        (Real.pi * α * (1 / 2 * Real.cos (Real.pi * α / 2)) ^ (1 / α)) *
      z ^ (-1 / α) * Real.exp (-(1 / 2 * z * u ^ (-α))) := by
  have hs : 0 < u * z ^ (-1 / α) := mul_pos hu (Real.rpow_pos_of_pos hz _)
  have h1 := posStablePDFReal_one_le_const_mul_exp_neg_rpow hα0 hα1 hs
  have hexp : (u * z ^ (-1 / α)) ^ (-α) = z * u ^ (-α) := by
    rw [Real.mul_rpow hu.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
      show -1 / α * -α = 1 by field_simp [hα0.ne'], Real.rpow_one, mul_comm]
  rw [posStablePDFReal_scale hα0 hα1 hz u]
  calc posStablePDFReal α 1 (u * z ^ (-1 / α)) * z ^ (-1 / α)
      ≤ (posStableSmallConst α * Real.exp (-(1 / 2 * (u * z ^ (-1 / α)) ^ (-α)))) *
          z ^ (-1 / α) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hz.le _)
    _ = _ := by
        dsimp only [posStableSmallConst]
        rw [hexp, show -(1 / 2 * (z * u ^ (-α))) = -(1 / 2 * z * u ^ (-α)) by ring]; ring

/-! ### Gamma-Stable / Power-Stable Convolution -/

/-- The Gamma-stable (power-stable) convolution
$\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u) = \int_0^u \rho_\nu(u - v) f_\alpha(v \mid z)\,dv$
on $(0, \infty)$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def powerStableConv (ν α z u : ℝ) : ℝ :=
  if 0 < u then ∫ v in Ioo (0 : ℝ) u, powerKernel ν (u - v) * posStablePDFReal α z v else 0

/-- Definitional conditional formula for `powerStableConv`. -/
theorem powerStableConv_def (ν α z u : ℝ) :
    powerStableConv ν α z u =
      if 0 < u then ∫ v in Ioo (0 : ℝ) u, powerKernel ν (u - v) * posStablePDFReal α z v else 0 :=
  rfl
/-- Evaluation of `powerStableConv` on $(0, \infty)$. -/
@[simp, grind =]
theorem powerStableConv_of_pos {ν α z u : ℝ} (hu : 0 < u) :
    powerStableConv ν α z u =
      ∫ v in Ioo (0 : ℝ) u, powerKernel ν (u - v) * posStablePDFReal α z v := by
  rw [powerStableConv_def, ite_eq_left hu]
/-- Evaluation of `powerStableConv` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem powerStableConv_of_nonpos {ν α z u : ℝ} (hu : u ≤ 0) :
    powerStableConv ν α z u = 0 := by rw [powerStableConv_def, ite_eq_right hu.not_gt]
/-- `powerStableConv ν α z u` vanishes whenever $z \le 0$. -/
theorem powerStableConv_of_nonpos_scale (ν α : ℝ) {z : ℝ} (hz : z ≤ 0) (u : ℝ) :
    powerStableConv ν α z u = 0 := by
  rw [powerStableConv_def]; split_ifs
  · exact setIntegral_eq_zero_of_forall_eq_zero fun v _ ↦ by
      rw [posStablePDFReal_of_nonpos_left α hz v, mul_zero]
  · rfl
/-- At zero scale $z = 0$, `powerStableConv ν α 0 u` vanishes identically. -/
@[simp, grind =]
theorem powerStableConv_zero_scale (ν α u : ℝ) : powerStableConv ν α 0 u = 0 :=
  powerStableConv_of_nonpos_scale ν α le_rfl u

/-- Bochner integrability of $v \mapsto \rho_\nu(u - v) f_\alpha(v \mid z)$ on $(0, u)$ for
$\nu > 0$ and all $u \in \mathbb{R}$. -/
theorem integrableOn_powerKernel_mul_posStablePDFReal {ν : ℝ} (hν : 0 < ν) (α z u : ℝ) :
    IntegrableOn (fun v : ℝ ↦ powerKernel ν (u - v) * posStablePDFReal α z v) (Ioo 0 u) := by
  have hrl : MeasureTheory.RiemannLiouvilleIntegrable ν 0 (posStablePDFReal α z) u :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hν
      (continuous_posStablePDFReal α z).continuousOn
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
  refine hrl.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
  dsimp only; rw [powerKernel_of_pos (sub_pos.mpr hv.2), smul_eq_mul]

private lemma powerKernel_mul_posStablePDFReal_eq_zero_of_notMem {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ν z u : ℝ) {v : ℝ} (hv : v ∉ Ioo (0 : ℝ) u) :
    powerKernel ν (u - v) * posStablePDFReal α z v = 0 := by
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [posStablePDFReal_of_nonpos_right hα0 hα1 z hv0, mul_zero]
  · rw [powerKernel_of_nonpos (sub_nonpos.mpr (le_of_not_gt fun hlt ↦ hv ⟨hv0, hlt⟩)), zero_mul]

/-- Global Lebesgue integrability of $v \mapsto \rho_\nu(u - v) f_\alpha(v \mid z)$ on $\mathbb{R}$
for $\nu > 0$ and $0 < \alpha < 1$. -/
theorem integrable_powerKernel_sub_mul_posStablePDFReal {ν α : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (z u : ℝ) :
    Integrable (fun v : ℝ ↦ powerKernel ν (u - v) * posStablePDFReal α z v) volume := by
  rcases le_or_gt u 0 with hu | hu
  · refine (integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun v ↦ ?_)
    exact (powerKernel_mul_posStablePDFReal_eq_zero_of_notMem hα0 hα1 ν z u
      fun h ↦ (h.1.trans h.2).not_ge hu).symm
  · refine ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_powerKernel_mul_posStablePDFReal hν α z u)).congr (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ Ioo (0 : ℝ) u
    · exact indicator_of_mem hv _
    · dsimp only
      rw [indicator_of_notMem hv,
        powerKernel_mul_posStablePDFReal_eq_zero_of_notMem hα0 hα1 ν z u hv]

/-- Explicit $\Gamma(\nu)^{-1}$ integral formula for `powerStableConv` on $(0, \infty)$. -/
theorem powerStableConv_eq_div_gamma_integral (ν α z : ℝ) {u : ℝ} (hu : 0 < u) :
    powerStableConv ν α z u =
      (Real.Gamma ν)⁻¹ * ∫ v in Ioo (0 : ℝ) u, (u - v) ^ (ν - 1) * posStablePDFReal α z v := by
  rw [powerStableConv_of_pos hu, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
    rw [powerKernel_of_pos (sub_pos.mpr hv.2)]; ring
/-- Identification of `powerStableConv ν α z` with `MeasureTheory.riemannLiouvilleIntegral ν 0
(posStablePDFReal α z)` on all of $\mathbb{R}$. -/
theorem powerStableConv_eq_riemannLiouvilleIntegral (ν α z u : ℝ) :
    powerStableConv ν α z u =
      MeasureTheory.riemannLiouvilleIntegral ν 0 (posStablePDFReal α z) u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [powerStableConv_of_nonpos hu, MeasureTheory.riemannLiouvilleIntegral_of_le hu]
  · rw [powerStableConv_of_pos hu, MeasureTheory.riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      rw [powerKernel_of_pos (sub_pos.mpr hv.2), smul_eq_mul]
/-- Global convolution formula for `powerStableConv` on $\mathbb{R}$ when $0 < \alpha < 1$. -/
theorem powerStableConv_eq_global_integral (ν : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (z u : ℝ) :
    powerStableConv ν α z u = ∫ v : ℝ, powerKernel ν (u - v) * posStablePDFReal α z v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [powerStableConv_of_nonpos hu]
    exact (integral_eq_zero_of_ae (ae_of_all _ fun v ↦
      powerKernel_mul_posStablePDFReal_eq_zero_of_notMem hα0 hα1 ν z u
        fun h ↦ (h.1.trans h.2).not_ge hu)).symm
  · rw [powerStableConv_of_pos hu]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦
      powerKernel_mul_posStablePDFReal_eq_zero_of_notMem hα0 hα1 ν z u hv
private lemma image_mul_left_Ioo_zero_one {u : ℝ} (hu : 0 < u) :
    (fun s : ℝ ↦ u * s) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) u := by
  ext v; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨s, ⟨hs0, hs1⟩, h⟩ ↦ h ▸ ⟨mul_pos hu hs0, mul_lt_of_lt_one_right hu hs1⟩,
    fun ⟨hv0, hvu⟩ ↦ ⟨v / u, ⟨div_pos hv0 hu, (div_lt_one hu).mpr hvu⟩, mul_div_cancel₀ v hu.ne'⟩⟩

/-- Unit-interval rescaling of `powerStableConv` on $(0, \infty)$:
$\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u) = (u^\nu / \Gamma(\nu)) \int_0^1 (1 - s)^{\nu - 1}
f_\alpha(u s \mid z)\,ds$. -/
theorem powerStableConv_eq_unit_integral (ν α z : ℝ) {u : ℝ} (hu : 0 < u) :
    powerStableConv ν α z u =
      u ^ ν / Real.Gamma ν *
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (ν - 1) * posStablePDFReal α z (u * s) := by
  rw [powerStableConv_eq_div_gamma_integral ν α z hu, ← image_mul_left_Ioo_zero_one hu,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s _ ↦ by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul u).hasDerivWithinAt)
      (mul_right_injective₀ hu.ne').injOn]
  have hpull : (∫ s in Ioo (0 : ℝ) 1,
        |u| • ((u - u * s) ^ (ν - 1) * posStablePDFReal α z (u * s))) =
      u ^ ν * ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (ν - 1) * posStablePDFReal α z (u * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hu_pow : u * u ^ (ν - 1) = u ^ ν := by
      calc u * u ^ (ν - 1) = u ^ (1 : ℝ) * u ^ (ν - 1) := by rw [Real.rpow_one]
        _ = u ^ ν := by rw [← Real.rpow_add hu]; congr 1; ring
    rw [abs_of_pos hu, smul_eq_mul, show u - u * s = u * (1 - s) by ring,
      Real.mul_rpow hu.le (sub_pos.mpr hs.2).le]
    linear_combination ((1 - s) ^ (ν - 1) * posStablePDFReal α z (u * s)) * hu_pow
  rw [hpull, div_eq_mul_inv]; ring

/-- Global continuity of $u \mapsto \{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u)$ on $\mathbb{R}$
for $\nu > 0$. -/
@[fun_prop]
theorem continuous_powerStableConv {ν : ℝ} (hν : 0 < ν) (α z : ℝ) :
    Continuous (powerStableConv ν α z) := by
  rw [continuous_iff_continuousAt]; intro u₀
  let b : ℝ := max 1 (u₀ + 1)
  have hb0 : 0 ≤ b := zero_le_one.trans (le_max_left 1 (u₀ + 1))
  have hIic : ContinuousOn (powerStableConv ν α z) (Iic 0) :=
    continuousOn_const.congr fun u hu ↦ powerStableConv_of_nonpos hu
  have hIcc : ContinuousOn (powerStableConv ν α z) (Icc 0 b) :=
    (MeasureTheory.continuousOn_riemannLiouvilleIntegral hν hb0
      (continuous_posStablePDFReal α z).continuousOn).congr fun u _ ↦
      powerStableConv_eq_riemannLiouvilleIntegral ν α z u
  have hunion : Iic (0 : ℝ) ∪ Icc 0 b = Iic b := by
    ext u; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ h0.trans hb0) And.right,
      fun hub ↦ (le_total u 0).imp id fun h0 ↦ ⟨h0, hub⟩⟩
  refine ContinuousOn.continuousAt ?_
    (Iic_mem_nhds ((lt_add_one u₀).trans_le (le_max_right 1 (u₀ + 1))))
  rw [← hunion]; exact hIic.union_of_isClosed hIcc isClosed_Iic isClosed_Icc

/-- Continuity of `powerStableConv ν α z` on $(0, \infty)$ for $\nu > 0$. -/
@[fun_prop]
theorem continuousOn_powerStableConv {ν : ℝ} (hν : 0 < ν) (α z : ℝ) :
    ContinuousOn (powerStableConv ν α z) (Ioi 0) :=
  (continuous_powerStableConv hν α z).continuousOn
/-- Borel measurability of `powerStableConv ν α z` on $\mathbb{R}$ for $\nu > 0$. -/
@[fun_prop]
theorem measurable_powerStableConv {ν : ℝ} (hν : 0 < ν) (α z : ℝ) :
    Measurable (powerStableConv ν α z) :=
  (continuous_powerStableConv hν α z).measurable

/-- Joint Borel measurability of $(z, u) \mapsto \{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u)$ on
$\mathbb{R} \times \mathbb{R}$ for $0 < \alpha < 1$. -/
theorem measurable_uncurry_powerStableConv (ν : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (fun p : ℝ × ℝ ↦ powerStableConv ν α p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ powerStableConv ν α p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ v : ℝ, powerKernel ν (p.2 - v) * posStablePDFReal α p.1 v :=
    funext fun p ↦ powerStableConv_eq_global_integral ν hα0 hα1 p.1 p.2
  rw [heq]
  exact ((((measurable_powerKernel ν).comp
    ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
    ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
      |>.integral_prod_right'.measurable

/-- Pointwise nonnegativity of `powerStableConv` for $\nu > 0$. -/
theorem powerStableConv_nonneg {ν : ℝ} (hν : 0 < ν) (α z u : ℝ) :
    0 ≤ powerStableConv ν α z u := by
  rw [powerStableConv_def]; split_ifs
  · exact setIntegral_nonneg measurableSet_Ioo fun v _ ↦
      mul_nonneg (powerKernel_nonneg hν (u - v)) (posStablePDFReal_nonneg α z v)
  · exact le_rfl
/-- Strict positivity of `powerStableConv ν α z u` for $\nu > 0$, $0 < \alpha < 1$, $z > 0$, and
$u > 0$. -/
theorem powerStableConv_pos {ν α z u : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    0 < powerStableConv ν α z u := by
  rw [powerStableConv_of_pos hu]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 u)]
      fun v ↦ powerKernel ν (u - v) * posStablePDFReal α z v :=
    ae_of_all _ fun v ↦ mul_nonneg (powerKernel_nonneg hν _) (posStablePDFReal_nonneg α z v)
  have hsupp : Function.support (fun v ↦ powerKernel ν (u - v) * posStablePDFReal α z v) ∩
      Ioo 0 u = Ioo 0 u := inter_eq_right.mpr fun v hv ↦ ne_of_gt <|
    mul_pos (powerKernel_pos hν (sub_pos.mpr hv.2)) ((posStablePDFReal_pos_iff hα0 hα1 hz).mpr hv.1)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_powerKernel_mul_posStablePDFReal hν α z u), hsupp, Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hu

/-- Multiplicative scale equivariance of `powerStableConv` ($0 < \alpha < 1$, $z, c > 0$):
$\{\rho_\nu \star f_\alpha(\cdot \mid z c)\}(u) = c^{(\nu - 1) / \alpha} \{\rho_\nu \star
f_\alpha(\cdot \mid z)\}(u c^{-1 / \alpha})$. -/
theorem powerStableConv_scale (ν : ℝ) {α z c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hc : 0 < c) (u : ℝ) :
    powerStableConv ν α (z * c) u =
      c ^ ((ν - 1) / α) * powerStableConv ν α z (u * c ^ (-1 / α)) := by
  have hb : 0 < c ^ (-1 / α) := Real.rpow_pos_of_pos hc _
  rcases le_or_gt u 0 with hu | hu
  · rw [powerStableConv_of_nonpos hu,
      powerStableConv_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu hb.le), mul_zero]
  · rw [powerStableConv_eq_unit_integral ν α (z * c) hu,
      powerStableConv_eq_unit_integral ν α z (mul_pos hu hb)]
    have hint_eq : (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (ν - 1) * posStablePDFReal α (z * c) (u * s)) =
        c ^ (-1 / α) * ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ (ν - 1) * posStablePDFReal α z (u * c ^ (-1 / α) * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [posStablePDFReal_scale_mul hα0 hα1 hz hc, show u * s * c ^ (-1 / α) =
        u * c ^ (-1 / α) * s by ring]; ring
    have hc_pow : c ^ ((ν - 1) / α) * (c ^ (-1 / α)) ^ ν = c ^ (-1 / α) := by
      rw [← Real.rpow_mul hc.le, ← Real.rpow_add hc]; congr 1; ring
    rw [hint_eq, Real.mul_rpow hu.le hb.le]
    linear_combination (u ^ ν / Real.Gamma ν * ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ (ν - 1) * posStablePDFReal α z (u * c ^ (-1 / α) * s)) * hc_pow.symm
/-- Unit-scale reduction of `powerStableConv` ($0 < \alpha < 1$, $z > 0$). -/
theorem powerStableConv_scale_one (ν : ℝ) {α z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (u : ℝ) :
    powerStableConv ν α z u =
      z ^ ((ν - 1) / α) * powerStableConv ν α 1 (u * z ^ (-1 / α)) := by
  simpa only [one_mul] using powerStableConv_scale ν hα0 hα1 one_pos hz u

/-! ### Unilateral Laplace Transform of `powerStableConv` -/

private lemma integrableOn_and_laplace_powerStableConv {ν α z x : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * powerStableConv ν α z u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * powerStableConv ν α z u =
        x ^ (-ν) * Real.exp (-(z * x ^ α)) := by
  refine integrableOn_and_integral_of_lintegral_eq
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_powerStableConv hν α z))
    (fun u ↦ mul_nonneg (Real.exp_pos _).le (powerStableConv_nonneg hν α z u))
    (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le) ?_
  let K : ℝ → ℝ → ℝ := fun u v ↦ shiftedPowerKernel ν v u * posStablePDFReal α z v
  let g : ℝ → ℝ := fun v ↦ x ^ (-ν) * (Real.exp (-(x * v)) * posStablePDFReal α z v)
  have hcongr : (∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(x * u)) * powerStableConv ν α z u)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * u)) * ∫ v in Ioi (0 : ℝ), K u v) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [powerStableConv_eq_global_integral ν hα0 hα1 z u,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
        rw [posStablePDFReal_of_nonpos_right hα0 hα1 z (not_lt.mp hv), mul_zero]]
    rfl
  have hton := lintegral_laplace_setIntegral_Ioi (K := K) (g := g) (x := x)
    (((measurable_powerKernel ν).comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_posStablePDFReal α z).comp measurable_snd))
    (fun u v ↦ mul_nonneg (shiftedPowerKernel_nonneg hν v u) (posStablePDFReal_nonneg α z v))
    (fun u _ ↦ (integrable_powerKernel_sub_mul_posStablePDFReal hν hα0 hα1 z u).integrableOn)
    ((integrableOn_exp_neg_mul_posStablePDFReal α z hx.le).const_mul (x ^ (-ν)))
    (fun v _ ↦ mul_nonneg (Real.rpow_nonneg hx.le _)
      (mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg α z v)))
    fun v hv ↦ by
      have hv0 : 0 < v := mem_Ioi.mp hv
      refine ⟨IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_shiftedPowerKernel hν hv0.le hx).mul_const
          (posStablePDFReal α z v)) (fun u _ ↦ by dsimp only [K]; ring) measurableSet_Ioi, ?_⟩
      calc (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * K u v)
          = (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * shiftedPowerKernel ν v u) *
              posStablePDFReal α z v := by
            rw [← integral_mul_const]
            exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [K]; ring
        _ = g v := by
            rw [laplace_shiftedPowerKernel hν hv0.le hx]
            dsimp only [g]; rw [show -(v * x) = -(x * v) by ring]; ring
  rw [hcongr, hton, integral_const_mul, laplace_posStablePDFReal hα0 hα1 hz hx.le]

/-- Half-line Bochner integrability of $u \mapsto e^{-x u} \{\rho_\nu \star f_\alpha(\cdot \mid
z)\}(u)$ on $(0, \infty)$ for $\nu > 0$, $0 < \alpha < 1$, $z > 0$, and $x > 0$. -/
theorem integrableOn_exp_neg_mul_powerStableConv {ν α z x : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * powerStableConv ν α z u) (Ioi 0) :=
  (integrableOn_and_laplace_powerStableConv hν hα0 hα1 hz hx).1
/-- Unilateral Laplace transform of `powerStableConv` ($\nu > 0$, $0 < \alpha < 1$, $z > 0$,
$x > 0$): $\int_0^\infty e^{-x u} \{\rho_\nu \star f_\alpha(\cdot \mid z)\}(u)\,du = x^{-\nu}
e^{-z x^\alpha}$. -/
theorem laplace_powerStableConv {ν α z x : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * powerStableConv ν α z u =
      x ^ (-ν) * Real.exp (-(z * x ^ α)) :=
  (integrableOn_and_laplace_powerStableConv hν hα0 hα1 hz hx).2

/-! ### Laplace Derivative and the $\nu = 1 - \alpha$ Identity -/

private lemma mul_exp_neg_mul_le_inv {a : ℝ} (ha : 0 < a) (u : ℝ) :
    u * Real.exp (-(a * u)) ≤ a⁻¹ := by
  have h2 : a * u * Real.exp (-(a * u)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a * u)] : a * u ≤ Real.exp _)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  exact (show u * Real.exp (-(a * u)) = a⁻¹ * (a * u * Real.exp (-(a * u))) by
    field_simp [ha.ne']).trans_le (mul_le_of_le_one_right (inv_nonneg.mpr ha.le) h2)
/-- Half-line Bochner integrability of $u \mapsto e^{-x u} (u f_\alpha(u \mid z))$ on $(0, \infty)$
for $x > 0$. -/
theorem integrableOn_mul_exp_neg_mul_posStablePDFReal (α z : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * (u * posStablePDFReal α z u)) (Ioi 0) := by
  refine ((integrableOn_posStablePDFReal α z).const_mul x⁻¹).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_id.mul (measurable_posStablePDFReal α z))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg hu0 (posStablePDFReal_nonneg α z u))), show Real.exp (-(x * u)) *
      (u * posStablePDFReal α z u) = (u * Real.exp (-(x * u))) * posStablePDFReal α z u by ring]
  exact mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le_inv hx u) (posStablePDFReal_nonneg α z u)

/-- Unilateral Laplace transform of $u \mapsto u f_\alpha(u \mid z)$ ($0 < \alpha < 1$, $z > 0$,
$x > 0$): $\int_0^\infty e^{-x u} u f_\alpha(u \mid z)\,du = z \alpha x^{\alpha - 1} e^{-z
x^\alpha}$. -/
theorem laplace_id_mul_posStablePDFReal {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * (u * posStablePDFReal α z u) =
      z * α * x ^ (α - 1) * Real.exp (-(z * x ^ α)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun y u ↦ Real.exp (-(y * u)) * posStablePDFReal α z u
  let F' : ℝ → ℝ → ℝ := fun y u ↦ -(Real.exp (-(y * u)) * (u * posStablePDFReal α z u))
  have hx2 : 0 < x / 2 := half_pos hx
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with y hy
    exact (integrableOn_exp_neg_mul_posStablePDFReal α z (hx2.le.trans hy.le)).aestronglyMeasurable
  have hderiv_int : HasDerivAt (fun y ↦ ∫ u, F y u ∂μ) (∫ u, F' x u ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self hx))
      hF_meas (integrableOn_exp_neg_mul_posStablePDFReal α z hx.le)
      (integrableOn_mul_exp_neg_mul_posStablePDFReal α z hx).neg.aestronglyMeasurable ?_
      ((integrableOn_posStablePDFReal α z).const_mul (x / 2)⁻¹) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu y hy
      have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
      have hyx : x / 2 < y := mem_Ioi.mp hy
      dsimp only [F']
      rw [norm_neg, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg hu0 (posStablePDFReal_nonneg α z u)))]
      calc Real.exp (-(y * u)) * (u * posStablePDFReal α z u)
          ≤ Real.exp (-(x / 2 * u)) * (u * posStablePDFReal α z u) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
              (mul_nonneg hu0 (posStablePDFReal_nonneg α z u))
        _ = (u * Real.exp (-(x / 2 * u))) * posStablePDFReal α z u := by ring
        _ ≤ (x / 2)⁻¹ * posStablePDFReal α z u :=
            mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le_inv hx2 u)
              (posStablePDFReal_nonneg α z u)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ y _
      exact ((((hasDerivAt_id' y).mul_const u).neg.exp).mul_const
        (posStablePDFReal α z u)).congr_deriv (by dsimp only [F']; simp only [Pi.neg_apply]; ring)
  have hderiv_rhs : HasDerivAt (fun y : ℝ ↦ Real.exp (-(z * y ^ α)))
      (-(z * α * x ^ (α - 1) * Real.exp (-(z * x ^ α)))) x :=
    (((((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).const_mul z).neg).exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hev : (fun y ↦ ∫ u, F y u ∂μ) =ᶠ[𝓝 x] fun y ↦ Real.exp (-(z * y ^ α)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact laplace_posStablePDFReal hα0 hα1 hz (mem_Ioi.mp hy).le
  have huniq := (hderiv_int.congr_of_eventuallyEq hev.symm).unique hderiv_rhs
  dsimp only [F', μ] at huniq; rw [integral_neg] at huniq; exact neg_inj.mp huniq
/-- Equality between the Laplace transform of $u \mapsto u f_\alpha(u \mid z)$ and $z \alpha$ times
the Laplace transform of `powerStableConv (1 - α) α z` ($0 < \alpha < 1$, $z > 0$, $x > 0$). -/
theorem laplace_id_mul_posStablePDFReal_eq_laplace_powerStableConv {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * (u * posStablePDFReal α z u) =
      z * α * ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * powerStableConv (1 - α) α z u := by
  rw [laplace_id_mul_posStablePDFReal hα0 hα1 hz hx,
    laplace_powerStableConv (sub_pos.mpr hα1) hα0 hα1 hz hx, show -(1 - α) = α - 1 by ring]; ring
/-- Pointwise identity at order $\nu = 1 - \alpha$ ($0 < \alpha < 1$, $z > 0$):
$\{\rho_{1 - \alpha} \star f_\alpha(\cdot \mid z)\}(u) = (z \alpha)^{-1} u f_\alpha(u \mid z)$. -/
theorem powerStableConv_one_sub_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (u : ℝ) :
    powerStableConv (1 - α) α z u = (z * α)⁻¹ * (u * posStablePDFReal α z u) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [powerStableConv_of_nonpos hu, posStablePDFReal_of_nonpos_right hα0 hα1 z hu, mul_zero,
      mul_zero]
  · let g : ℝ → ℝ := fun t ↦ (z * α)⁻¹ * (t * posStablePDFReal α z t)
    have hg_int : IntegrableOn (fun t ↦ Real.exp (-(1 * t)) * g t) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_mul_exp_neg_mul_posStablePDFReal α z one_pos).const_mul (z * α)⁻¹)
        (fun t _ ↦ by dsimp only [g]; ring) measurableSet_Ioi
    refine eq_of_laplace_eq_of_continuousOn (s₀ := 1) (g := g)
      (continuousOn_powerStableConv (sub_pos.mpr hα1) α z)
      (continuous_const.mul (continuous_id.mul (continuous_posStablePDFReal α z))).continuousOn
      (integrableOn_exp_neg_mul_powerStableConv (sub_pos.mpr hα1) hα0 hα1 hz one_pos) hg_int
      (fun s hs ↦ ?_) hu
    have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) =
        (z * α)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * (t * posStablePDFReal α z t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [g]; ring
    rw [hpull, laplace_id_mul_posStablePDFReal_eq_laplace_powerStableConv hα0 hα1 hz
      (one_pos.trans_le hs), inv_mul_cancel_left₀ (mul_pos hz hα0).ne']
/-- Explicit singular-kernel integral form of the $\nu = 1 - \alpha$ identity ($0 < \alpha < 1$,
$z > 0$, $u > 0$): $\Gamma(1 - \alpha)^{-1} \int_0^u (u - v)^{-\alpha} f_\alpha(v \mid z)\,dv =
(z \alpha)^{-1} u f_\alpha(u \mid z)$. -/
theorem integral_sub_rpow_neg_mul_posStablePDFReal {α z u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hu : 0 < u) :
    (Real.Gamma (1 - α))⁻¹ * ∫ v in Ioo (0 : ℝ) u, (u - v) ^ (-α) * posStablePDFReal α z v =
      (z * α)⁻¹ * (u * posStablePDFReal α z u) := by
  have heq := (powerStableConv_eq_div_gamma_integral (1 - α) α z hu).symm
  rw [show (1 : ℝ) - α - 1 = -α by ring] at heq
  rw [heq, powerStableConv_one_sub_eq hα0 hα1 hz u]

/-! ### Three Scale-Kernel Integral Representations of `powerStableConv` -/

private lemma posStablePDFReal_mul_shiftedPowerKernel_le {ν α z t₁ t u : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht0 : 0 < t) (htt₁ : t ≤ t₁) :
    posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u ≤
      (posStableSmallConst α * z ^ (-1 / α)) *
        (Real.exp (-((1 / 2 * z * t₁ ^ (-α)) * u)) * shiftedPowerKernel (ν / α) 1 u) := by
  by_cases hu1 : u ≤ 1
  · rw [shiftedPowerKernel_of_le hu1, mul_zero, mul_zero, mul_zero]
  · push Not at hu1
    have hzu : 0 < z * u := mul_pos hz (zero_lt_one.trans hu1)
    have hu_pow_le : (z * u) ^ (-1 / α) ≤ z ^ (-1 / α) := by
      rw [Real.mul_rpow hz.le (zero_lt_one.trans hu1).le]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hz.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hu1.le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα0.le))
    have ht_pow_ge : t₁ ^ (-α) ≤ t ^ (-α) := by
      rw [Real.rpow_neg (ht0.trans_le htt₁).le, Real.rpow_neg ht0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht0 α) (Real.rpow_le_rpow ht0.le htt₁ hα0.le)
    have hexp_le : Real.exp (-(1 / 2 * (z * u) * t ^ (-α))) ≤
        Real.exp (-((1 / 2 * z * t₁ ^ (-α)) * u)) :=
      Real.exp_le_exp.mpr <| by
        have := mul_le_mul_of_nonneg_left ht_pow_ge (by positivity : 0 ≤ 1 / 2 * (z * u))
        linarith
    have hpdf_le : posStablePDFReal α (z * u) t ≤
        posStableSmallConst α * z ^ (-1 / α) * Real.exp (-((1 / 2 * z * t₁ ^ (-α)) * u)) :=
      (posStablePDFReal_le_const_mul_exp_neg_rpow hα0 hα1 hzu ht0).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left hu_pow_le (posStableSmallConst_pos hα0 hα1).le)
          hexp_le (Real.exp_pos _).le
          (mul_nonneg (posStableSmallConst_pos hα0 hα1).le (Real.rpow_nonneg hz.le _))
    calc posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u
        ≤ (posStableSmallConst α * z ^ (-1 / α) *
            Real.exp (-((1 / 2 * z * t₁ ^ (-α)) * u))) * shiftedPowerKernel (ν / α) 1 u :=
          mul_le_mul_of_nonneg_right hpdf_le (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u)
      _ = _ := by ring

private lemma measurable_uncurry_shiftedKernelIntegrand {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ν z : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      posStablePDFReal α (z * p.2) p.1 * shiftedPowerKernel (ν / α) 1 p.2 :=
  ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
    ((measurable_const.mul measurable_snd).prodMk measurable_fst)).mul
    ((measurable_shiftedPowerKernel (ν / α) 1).comp measurable_snd)

/-- Half-line Bochner integrability of
$u \mapsto f_\alpha(t \mid z u) \{\rho_{\nu / \alpha} \star \delta_1\}(u)$ on $(0, \infty)$ for
$\nu > 0$, $0 < \alpha < 1$, and $z > 0$. -/
theorem integrableOn_posStablePDFReal_mul_shiftedPowerKernel {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u)
      (Ioi 0) := by
  rcases le_or_gt t 0 with ht | ht
  · refine integrableOn_zero.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    rw [posStablePDFReal_of_nonpos_right hα0 hα1 (z * u) ht, zero_mul]
  · have hmeas : Measurable fun u : ℝ ↦
        posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u :=
      (measurable_uncurry_shiftedKernelIntegrand hα0 hα1 ν z).comp
        (measurable_const.prodMk measurable_id)
    refine ((integrableOn_exp_neg_mul_shiftedPowerKernel (div_pos hν hα0) zero_le_one
      (by positivity : 0 < 1 / 2 * z * t ^ (-α))).const_mul
      (posStableSmallConst α * z ^ (-1 / α))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (mul_nonneg (posStablePDFReal_nonneg _ _ _)
      (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u))]
    exact posStablePDFReal_mul_shiftedPowerKernel_le hν hα0 hα1 hz ht le_rfl

private lemma continuousOn_shiftedPowerKernel_integral {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ContinuousOn
      (fun t : ℝ ↦ z ^ (ν / α) *
        ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u)
      (Ioi 0) := by
  refine continuousOn_const.mul (isOpen_Ioi.continuousOn_iff.mpr fun t₀ ht₀ ↦ ?_)
  let t₁ : ℝ := t₀ + 1
  have hdom : Integrable (fun u : ℝ ↦ (posStableSmallConst α * z ^ (-1 / α)) *
      (Real.exp (-((1 / 2 * z * t₁ ^ (-α)) * u)) * shiftedPowerKernel (ν / α) 1 u))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_mul_shiftedPowerKernel (div_pos hν hα0) zero_le_one
      (by have := mem_Ioi.mp ht₀; dsimp only [t₁]; positivity)).const_mul _
  refine continuousAt_of_dominated
    (Eventually.of_forall fun t ↦
      ((measurable_uncurry_shiftedKernelIntegrand hα0 hα1 ν z).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhds (mem_Ioi.mp ht₀) (lt_add_one t₀)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (mul_nonneg (posStablePDFReal_nonneg _ _ _)
      (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u))]
    exact posStablePDFReal_mul_shiftedPowerKernel_le hν hα0 hα1 hz ht.1 ht.2.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact ((continuous_posStablePDFReal α (z * u)).mul continuous_const).continuousAt

private lemma lintegral_exp_neg_mul_shiftedPowerKernel_integral {ν α z x : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 < x) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t)) * (z ^ (ν / α) *
        ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u))) =
      ENNReal.ofReal (x ^ (-ν) * Real.exp (-(z * x ^ α))) := by
  let K : ℝ → ℝ → ℝ := fun t u ↦
    z ^ (ν / α) * (posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u)
  let g : ℝ → ℝ := fun u ↦
    z ^ (ν / α) * (Real.exp (-((z * x ^ α) * u)) * shiftedPowerKernel (ν / α) 1 u)
  have hzxa : 0 < z * x ^ α := mul_pos hz (Real.rpow_pos_of_pos hx α)
  have hcongr : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t)) * (z ^ (ν / α) *
        ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x * t)) * ∫ u in Ioi (0 : ℝ), K t u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [K]; rw [integral_const_mul]
  have hton := lintegral_laplace_setIntegral_Ioi (K := K) (g := g) (x := x)
    (measurable_const.mul (measurable_uncurry_shiftedKernelIntegrand hα0 hα1 ν z))
    (fun _ u ↦ mul_nonneg (Real.rpow_nonneg hz.le _)
      (mul_nonneg (posStablePDFReal_nonneg _ _ _)
        (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u)))
    (fun t _ ↦ (integrableOn_posStablePDFReal_mul_shiftedPowerKernel hν hα0 hα1 hz t).const_mul _)
    ((integrableOn_exp_neg_mul_shiftedPowerKernel (div_pos hν hα0) zero_le_one hzxa).const_mul _)
    (fun u _ ↦ mul_nonneg (Real.rpow_nonneg hz.le _)
      (mul_nonneg (Real.exp_pos _).le (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u)))
    fun u hu ↦ by
      refine ⟨IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_posStablePDFReal α (z * u) hx.le).const_mul
          (z ^ (ν / α) * shiftedPowerKernel (ν / α) 1 u))
        (fun t _ ↦ by dsimp only [K]; ring) measurableSet_Ioi, ?_⟩
      calc (∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * K t u)
          = (z ^ (ν / α) * shiftedPowerKernel (ν / α) 1 u) *
              ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * posStablePDFReal α (z * u) t := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [K]; ring
        _ = g u := by
            rw [laplace_posStablePDFReal hα0 hα1 (mul_pos hz (mem_Ioi.mp hu)) hx.le]
            dsimp only [g]; rw [show -(z * u * x ^ α) = -(z * x ^ α * u) by ring]; ring
  rw [hcongr, hton, integral_const_mul, laplace_shiftedPowerKernel_one (div_pos hν hα0) hzxa]
  congr 1
  rw [Real.mul_rpow hz.le (Real.rpow_nonneg hx.le α), ← Real.rpow_mul hx.le,
    show α * -(ν / α) = -ν by field_simp [hα0.ne']]
  have hzc : z ^ (ν / α) * z ^ (-(ν / α)) = 1 := by
    rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
  linear_combination x ^ (-ν) * Real.exp (-(z * x ^ α)) * hzc
/-- Dirac-shifted power-kernel representation of `powerStableConv` ($\nu > 0$, $0 < \alpha < 1$,
$z > 0$): $\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(t) = z^{\nu / \alpha} \int_0^\infty
f_\alpha(t \mid z u) \{\rho_{\nu / \alpha} \star \delta_1\}(u)\,du$. -/
theorem powerStableConv_eq_shiftedPowerKernel_integral {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    powerStableConv ν α z t =
      z ^ (ν / α) *
        ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t * shiftedPowerKernel (ν / α) 1 u := by
  rcases le_or_gt t 0 with ht | ht
  · rw [powerStableConv_of_nonpos ht]; symm
    rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by
      rw [posStablePDFReal_of_nonpos_right hα0 hα1 (z * u) ht, zero_mul], mul_zero]
  · let R : ℝ → ℝ := fun s ↦ z ^ (ν / α) *
      ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) s * shiftedPowerKernel (ν / α) 1 u
    have hR_nn : ∀ s : ℝ, 0 ≤ R s := fun s ↦
      mul_nonneg (Real.rpow_nonneg hz.le _) <| setIntegral_nonneg measurableSet_Ioi fun u _ ↦
        mul_nonneg (posStablePDFReal_nonneg _ _ _) (shiftedPowerKernel_nonneg (div_pos hν hα0) 1 u)
    have hR_meas : Measurable R :=
      measurable_const.mul ((measurable_uncurry_shiftedKernelIntegrand hα0 hα1 ν z)
        |>.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
    have hR_lap : ∀ x > 0, IntegrableOn (fun s ↦ Real.exp (-(x * s)) * R s) (Ioi 0) ∧
        ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * R s =
          x ^ (-ν) * Real.exp (-(z * x ^ α)) := fun x hx ↦
      integrableOn_and_integral_of_lintegral_eq
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul hR_meas)
        (fun s ↦ mul_nonneg (Real.exp_pos _).le (hR_nn s))
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
        (lintegral_exp_neg_mul_shiftedPowerKernel_integral hν hα0 hα1 hz hx)
    refine eq_of_laplace_eq_of_continuousOn (s₀ := 1) (g := R)
      (continuousOn_powerStableConv hν α z) (continuousOn_shiftedPowerKernel_integral hν hα0 hα1 hz)
      (integrableOn_exp_neg_mul_powerStableConv hν hα0 hα1 hz one_pos)
      (hR_lap 1 one_pos).1 (fun x hx ↦ ?_) ht
    rw [laplace_powerStableConv hν hα0 hα1 hz (one_pos.trans_le hx),
      (hR_lap x (one_pos.trans_le hx)).2]

/-- Bochner integrability of $u \mapsto f_\alpha(t \mid z u) \rho_{\nu / \alpha}(u - 1)$ on
$(1, \infty)$ for $\nu > 0$, $0 < \alpha < 1$, and $z > 0$. -/
theorem integrableOn_posStablePDFReal_mul_powerKernel_Ioi_one {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ posStablePDFReal α (z * u) t * powerKernel (ν / α) (u - 1))
      (Ioi 1) :=
  ((integrableOn_posStablePDFReal_mul_shiftedPowerKernel hν hα0 hα1 hz t).mono_set
    (Ioi_subset_Ioi zero_le_one)).congr_fun
    (fun u _ ↦ by dsimp only; rw [shiftedPowerKernel_def]) measurableSet_Ioi
/-- Shifted $(1, \infty)$ integral representation of `powerStableConv` ($\nu > 0$,
$0 < \alpha < 1$, $z > 0$): $\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(t) = z^{\nu / \alpha}
\int_1^\infty f_\alpha(t \mid z u) \rho_{\nu / \alpha}(u - 1)\,du$. -/
theorem powerStableConv_eq_Ioi_one_integral {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    powerStableConv ν α z t =
      z ^ (ν / α) *
        ∫ u in Ioi (1 : ℝ), posStablePDFReal α (z * u) t * powerKernel (ν / α) (u - 1) := by
  rw [powerStableConv_eq_shiftedPowerKernel_integral hν hα0 hα1 hz t]; congr 1
  have hint := integrableOn_posStablePDFReal_mul_shiftedPowerKernel hν hα0 hα1 hz t
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one] at hint ⊢
  rw [integrableOn_union] at hint
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.1 hint.2,
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [shiftedPowerKernel_of_le hu.2, mul_zero], zero_add]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [shiftedPowerKernel_def]
private lemma image_inv_Ioo_zero_one : (fun u : ℝ ↦ u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
  ext w; simp only [mem_image, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ (one_lt_inv₀ hu0).mpr hu1, fun hw1 ↦
    ⟨w⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hw1), inv_lt_one_of_one_lt₀ hw1⟩, inv_inv w⟩⟩
private lemma beta_kernel_inv_change_of_var (ν α z t : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |-(u ^ 2)⁻¹| • (posStablePDFReal α (z * u⁻¹) t * powerKernel (ν / α) (u⁻¹ - 1)) =
      (Real.Gamma (ν / α))⁻¹ *
        (posStablePDFReal α (z / u) t * u ^ (-(ν / α)) * (1 - u) ^ (ν / α - 1) / u) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hpow : (u⁻¹ - 1) ^ (ν / α - 1) = (1 - u) ^ (ν / α - 1) * u ^ (1 - ν / α) := by
    rw [show u⁻¹ - 1 = (1 - u) * u⁻¹ by field_simp [hu0.ne'],
      Real.mul_rpow hu1.le (inv_nonneg.mpr hu0.le), Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le, show -(ν / α - 1) = 1 - ν / α by ring]
  have hu_comb : (u ^ 2)⁻¹ * u ^ (1 - ν / α) = u ^ (-(ν / α)) / u := by
    have hsq : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
    rw [hsq, ← Real.rpow_add hu0, show -2 + (1 - ν / α) = -(ν / α) + (-1 : ℝ) by ring,
      Real.rpow_add hu0, Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), smul_eq_mul,
    powerKernel_of_pos (sub_pos.mpr ((one_lt_inv₀ hu0).mpr hu.2)), hpow, ← div_eq_mul_inv z u]
  calc (u ^ 2)⁻¹ * (posStablePDFReal α (z / u) t *
          ((1 - u) ^ (ν / α - 1) * u ^ (1 - ν / α) / Real.Gamma (ν / α)))
      = (Real.Gamma (ν / α))⁻¹ * (posStablePDFReal α (z / u) t * ((u ^ 2)⁻¹ * u ^ (1 - ν / α)) *
          (1 - u) ^ (ν / α - 1)) := by ring
    _ = _ := by rw [hu_comb]; ring

/-- Bochner integrability of
$u \mapsto f_\alpha(t \mid z / u) u^{-\nu / \alpha} (1 - u)^{\nu / \alpha - 1} / u$ on $(0, 1)$
for $\nu > 0$, $0 < \alpha < 1$, and $z > 0$. -/
theorem integrableOn_posStablePDFReal_div_beta_Ioo {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ posStablePDFReal α (z / u) t * u ^ (-(ν / α)) * (1 - u) ^ (ν / α - 1) / u)
      (Ioo 0 1) := by
  have hint := integrableOn_posStablePDFReal_mul_powerKernel_Ioi_one hν hα0 hα1 hz t
  rw [← image_inv_Ioo_zero_one,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) inv_injective.injOn] at hint
  have hG : Real.Gamma (ν / α) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hν hα0)).ne'
  refine IntegrableOn.congr_fun (hint.const_mul (Real.Gamma (ν / α))) (fun u hu ↦ ?_)
    measurableSet_Ioo
  rw [beta_kernel_inv_change_of_var ν α z t hu, mul_inv_cancel_left₀ hG]

/-- Beta-type $(0, 1)$ integral representation of `powerStableConv` ($\nu > 0$, $0 < \alpha < 1$,
$z > 0$): $\{\rho_\nu \star f_\alpha(\cdot \mid z)\}(t) = \frac{z^{\nu / \alpha}}{\Gamma(\nu /
\alpha)} \int_0^1 f_\alpha(t \mid z / u) u^{-\nu / \alpha} (1 - u)^{\nu / \alpha - 1}
\,\frac{du}{u}$. -/
theorem powerStableConv_eq_Ioo_zero_one_integral {ν α z : ℝ}
    (hν : 0 < ν) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (t : ℝ) :
    powerStableConv ν α z t =
      z ^ (ν / α) / Real.Gamma (ν / α) *
        ∫ u in Ioo (0 : ℝ) 1,
          posStablePDFReal α (z / u) t * u ^ (-(ν / α)) * (1 - u) ^ (ν / α - 1) / u := by
  rw [powerStableConv_eq_Ioi_one_integral hν hα0 hα1 hz t, ← image_inv_Ioo_zero_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) inv_injective.injOn]
  have hcongr : (∫ u in Ioo (0 : ℝ) 1,
        |-(u ^ 2)⁻¹| • (posStablePDFReal α (z * u⁻¹) t * powerKernel (ν / α) (u⁻¹ - 1))) =
      (Real.Gamma (ν / α))⁻¹ *
        ∫ u in Ioo (0 : ℝ) 1,
          posStablePDFReal α (z / u) t * u ^ (-(ν / α)) * (1 - u) ^ (ν / α - 1) / u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      beta_kernel_inv_change_of_var ν α z t hu
  rw [hcongr, div_eq_mul_inv]; ring

/-! ### Closed-Form Gaussian-Kernel Benchmark at $\nu = \alpha = 1 / 2$ -/

/-- Closed-form evaluation of `powerStableConv (1 / 2) (1 / 2) z u` for $z > 0$:
$(\sqrt{\pi})^{-1} u^{-1 / 2} e^{-z^2 / (4 u)}$ on $(0, \infty)$ and $0$ on $(-\infty, 0]$. -/
theorem powerStableConv_one_half {z : ℝ} (hz : 0 < z) (u : ℝ) :
    powerStableConv (1 / 2) (1 / 2) z u =
      if 0 < u then (√Real.pi)⁻¹ * u ^ (-(1 / 2 : ℝ)) * Real.exp (-z ^ 2 / (4 * u)) else 0 := by
  have h := powerStableConv_one_sub_eq (α := 1 / 2) (by norm_num) (by norm_num) hz u
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [h, posStablePDFReal_one_half hz u]; split_ifs with hu
  · have hu_pow : u * u ^ (-(3 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) := by
      calc u * u ^ (-(3 / 2 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = u ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hu]; norm_num
    calc (z * (1 / 2))⁻¹ * (u * (z / (2 * √Real.pi) * u ^ (-(3 / 2 : ℝ)) *
            Real.exp (-z ^ 2 / (4 * u))))
        = ((z * (1 / 2))⁻¹ * (z / (2 * √Real.pi))) * (u * u ^ (-(3 / 2 : ℝ))) *
            Real.exp (-z ^ 2 / (4 * u)) := by ring
      _ = _ := by
          rw [hu_pow]; congr 2
          field_simp [hz.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  · simp
/-- Concrete benchmark evaluation at $\nu = \alpha = 1 / 2$, $z = 1$, and $u = 1$:
$\{\rho_{1 / 2} \star f_{1 / 2}(\cdot \mid 1)\}(1) = e^{-1 / 4} / \sqrt{\pi}$. -/
theorem powerStableConv_one_half_one_one :
    powerStableConv (1 / 2) (1 / 2) 1 1 = Real.exp (-(1 / 4 : ℝ)) / √Real.pi := by
  rw [powerStableConv_one_half one_pos 1, ite_eq_left one_pos, Real.one_rpow, mul_one,
    show -(1 : ℝ) ^ 2 / (4 * 1) = -(1 / 4 : ℝ) by norm_num]; ring

end Papers.arxiv_2507_06665
