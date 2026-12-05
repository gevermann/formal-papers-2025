module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Positive-Axis Mittag-Leffler Branch-Cut Representation and Kernel Bounds

Develops the branch-cut kernel $G_\alpha(x, y)$ (`mlBranchKernel`), its pointwise and integral
upper bounds, and the positive-axis branch-cut integral representation of the one-parameter
Mittag-Leffler function $E_\alpha(z)$ for $\alpha \in (0, 1)$ and $z > 0$ from
*A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
(`arXiv:2503.06783`):
$$E_\alpha(z) = \frac{1}{\alpha} \exp(z^{1/\alpha}) - \int_0^\infty G_\alpha(x, z)\,dx.$$

## Main declarations

- `mlBranchKernel`, `mlBranchKernel_def`: the branch-cut kernel $G_\alpha(x, y)$.
- `mlBranchKernel_nonneg`, `integrableOn_mlBranchKernel_Ioi`: nonnegativity and half-line
  integrability of $x \mapsto G_\alpha(x, y)$ on $(0, \infty)$.
- `mittagLefflerOne_pos_eq_sub_integral`: positive-axis branch-cut integral representation of
  $E_\alpha(z)$ for $0 < \alpha < 1$ and $z > 0$.
- `mlBranchKernel_le`, `integral_mlBranchKernel_le`: pointwise and half-line integral upper bounds
  for $G_\alpha(x, y)$.

## Source correspondence

Corresponds to Section 2 and Section 3 of `main.tex`:
- Equation `\eqref{DEFGalpha}`: `mlBranchKernel`, `mlBranchKernel_def`.
- Equation `\eqref{INTREalpha}`: `mittagLefflerOne_pos_eq_sub_integral`.
- Display `\eqref{CRUDUBG}`: `mlBranchKernel_le`.
- Equation `\eqref{INTUBG}`: `integral_mlBranchKernel_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval Real Topology

namespace Papers.arxiv_2503_06783

/-! ### Elementary Helpers, Kernel Definition, and Upper Bounds -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma sin_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma one_sub_cos_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 - Real.cos (Real.pi * α) := by
  have hlt : Real.cos (Real.pi * α) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity)
  rw [Real.cos_zero] at hlt; linarith

private lemma negBranchDenom_ge_sin_sq (α x y : ℝ) :
    (y * Real.sin (Real.pi * α)) ^ 2 ≤ x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2 := by
  have hsc : Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hid : x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2 =
      (x - y * Real.cos (Real.pi * α)) ^ 2 + (y * Real.sin (Real.pi * α)) ^ 2 +
        y ^ 2 * (1 - (Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2)) := by ring
  rw [hsc, sub_self, mul_zero, add_zero] at hid
  nlinarith [sq_nonneg (x - y * Real.cos (Real.pi * α))]

private lemma negBranchDenom_pos {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2 := by
  have hc := one_sub_cos_pi_mul_pos hα0 hα1
  have hxy : 0 < 2 * x * y := by positivity
  nlinarith [sq_nonneg (x - y), mul_pos hxy hc]

private lemma rpow_image_and_injOn {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    (fun r : ℝ ↦ (t * r) ^ α) '' Ioi 0 = Ioi 0 ∧ InjOn (fun r : ℝ ↦ (t * r) ^ α) (Ioi 0) := by
  refine ⟨?_, fun r₁ hr₁ r₂ hr₂ h ↦ ?_⟩
  · ext x; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ Real.rpow_pos_of_pos (mul_pos ht hr) α,
      fun hx ↦ ⟨x ^ (1 / α) / t, div_pos (Real.rpow_pos_of_pos hx _) ht, ?_⟩⟩
    rw [mul_div_cancel₀ _ ht.ne', ← Real.rpow_mul hx.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  · dsimp only at h
    have h1 : ((t * r₁) ^ α) ^ (1 / α) = t * r₁ := by
      rw [← Real.rpow_mul (mul_pos ht (mem_Ioi.mp hr₁)).le, mul_one_div_cancel hα0.ne',
        Real.rpow_one]
    have h2 : ((t * r₂) ^ α) ^ (1 / α) = t * r₂ := by
      rw [← Real.rpow_mul (mul_pos ht (mem_Ioi.mp hr₂)).le, mul_one_div_cancel hα0.ne',
        Real.rpow_one]
    exact mul_left_cancel₀ ht.ne' (h1.symm.trans ((congrArg (fun u : ℝ ↦ u ^ (1 / α)) h).trans h2))

private lemma exp_neg_rpow_inv_props {α : ℝ} (hα0 : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ (1 / α))) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-x ^ (1 / α))) = α * Real.Gamma α := by
  obtain ⟨himg, hinj⟩ := rpow_image_and_injOn hα0 zero_lt_one
  simp only [one_mul] at himg hinj
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u ^ α) (α * u ^ (α - 1)) (Ioi 0) u :=
    fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt
  have heq : EqOn (fun u : ℝ ↦ |α * u ^ (α - 1)| • Real.exp (-(u ^ α) ^ (1 / α)))
      (fun u : ℝ ↦ α * (Real.exp (-u) * u ^ (α - 1))) (Ioi 0) := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hpow : (u ^ α) ^ (1 / α) = u := by
      rw [← Real.rpow_mul hu0.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    dsimp only; rw [smul_eq_mul, abs_of_pos (mul_pos hα0 (Real.rpow_pos_of_pos hu0 _)), hpow]; ring
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hα0).const_mul α) heq.symm
      measurableSet_Ioi
  · conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, ← Real.Gamma_eq_integral hα0]

/-- Branch-cut kernel $G_\alpha(x, y) = \frac{1}{\pi \alpha} \exp(-x^{1/\alpha})
\frac{y \sin(\pi \alpha)}{x^2 - 2 x y \cos(\pi \alpha) + y^2}$ for $\alpha, x, y \in \mathbb{R}$. -/
noncomputable def mlBranchKernel (α x y : ℝ) : ℝ :=
  (1 / (Real.pi * α)) * Real.exp (-x ^ (1 / α)) *
    (y * Real.sin (Real.pi * α) / (x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2))

/-- Definitional unfolding of `mlBranchKernel`. -/
lemma mlBranchKernel_def (α x y : ℝ) :
    mlBranchKernel α x y = (1 / (Real.pi * α)) * Real.exp (-x ^ (1 / α)) *
      (y * Real.sin (Real.pi * α) / (x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2)) :=
  rfl

/-- Nonnegativity of $G_\alpha(x, y)$ for $\alpha \in (0, 1)$ and $x, y > 0$. -/
theorem mlBranchKernel_nonneg {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ mlBranchKernel α x y := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hden := negBranchDenom_pos hα0 hα1 hx hy
  rw [mlBranchKernel_def]; positivity

/-- Pointwise bound $G_\alpha(x, y) \le \frac{\exp(-x^{1/\alpha})}{\pi \alpha \sin(\pi\alpha) y}$
for $\alpha \in (0, 1)$ and $x, y > 0$. -/
theorem mlBranchKernel_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y) :
    mlBranchKernel α x y ≤
      Real.exp (-x ^ (1 / α)) / (Real.pi * α * Real.sin (Real.pi * α) * y) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hden_pos := negBranchDenom_pos hα0 hα1 hx hy
  have hden_ge := negBranchDenom_ge_sin_sq α x y
  rw [mlBranchKernel_def]
  calc (1 / (Real.pi * α)) * Real.exp (-x ^ (1 / α)) *
          (y * Real.sin (Real.pi * α) / (x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2))
      ≤ (1 / (Real.pi * α)) * Real.exp (-x ^ (1 / α)) *
          (y * Real.sin (Real.pi * α) / (y * Real.sin (Real.pi * α)) ^ 2) := by gcongr
    _ = Real.exp (-x ^ (1 / α)) / (Real.pi * α * Real.sin (Real.pi * α) * y) := by
        field_simp [Real.pi_ne_zero, hα0.ne', hsin.ne', hy.ne']

/-- Half-line integrability of $x \mapsto G_\alpha(x, y)$ on $(0, \infty)$ for
$\alpha \in (0, 1)$ and $y > 0$. -/
theorem integrableOn_mlBranchKernel_Ioi {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    IntegrableOn (fun x ↦ mlBranchKernel α x y) (Set.Ioi 0) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hden_ne : ∀ x ∈ Ioi (0 : ℝ),
      x ^ 2 - 2 * x * y * Real.cos (Real.pi * α) + y ^ 2 ≠ 0 :=
    fun x hx ↦ (negBranchDenom_pos hα0 hα1 (mem_Ioi.mp hx) hy).ne'
  have hmeas : AEStronglyMeasurable (fun x ↦ mlBranchKernel α x y) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    simp_rw [mlBranchKernel_def]
    refine (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').neg)).mul ?_
    exact continuousOn_const.div (by fun_prop) hden_ne
  refine ((exp_neg_rpow_inv_props hα0).1.const_mul
    (1 / (Real.pi * α * Real.sin (Real.pi * α) * y))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [Real.norm_of_nonneg (mlBranchKernel_nonneg hα0 hα1 hx0 hy)]
  exact (mlBranchKernel_le hα0 hα1 hx0 hy).trans_eq (by ring)

/-- Half-line integral bound $\int_0^\infty G_\alpha(x, y)\,dx \le
\frac{\Gamma(\alpha)}{\pi \sin(\pi\alpha) y}$ for $\alpha \in (0, 1)$ and $y > 0$. -/
theorem integral_mlBranchKernel_le {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    ∫ x in Set.Ioi 0, mlBranchKernel α x y ≤
      Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * y) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hdom : IntegrableOn (fun x : ℝ ↦
      (1 / (Real.pi * α * Real.sin (Real.pi * α) * y)) * Real.exp (-x ^ (1 / α))) (Ioi 0) :=
    (exp_neg_rpow_inv_props hα0).1.const_mul _
  calc ∫ x in Ioi (0 : ℝ), mlBranchKernel α x y
      ≤ ∫ x in Ioi (0 : ℝ),
          (1 / (Real.pi * α * Real.sin (Real.pi * α) * y)) * Real.exp (-x ^ (1 / α)) := by
        refine setIntegral_mono_on (integrableOn_mlBranchKernel_Ioi hα0 hα1 hy) hdom
          measurableSet_Ioi fun x hx ↦ ?_
        exact (mlBranchKernel_le hα0 hα1 (mem_Ioi.mp hx) hy).trans_eq (by ring)
    _ = (1 / (Real.pi * α * Real.sin (Real.pi * α) * y)) * (α * Real.Gamma α) := by
        rw [integral_const_mul, (exp_neg_rpow_inv_props hα0).2]
    _ = Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * y) := by
        field_simp [Real.pi_ne_zero, hα0.ne', hsin.ne', hy.ne']

/-! ### Positive-Axis Spectral Kernel and Stieltjes Transform via Cauchy--Goursat -/

private noncomputable def posSpectralKernel (α r : ℝ) : ℝ :=
  (Real.sin (Real.pi * α) / Real.pi) *
    (r ^ (α - 1) / (r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1))

private lemma posSpectralDenom_ge_rpow {α r : ℝ} (hr : 0 < r) :
    (1 - Real.cos (Real.pi * α)) / 2 * (r ^ α + 1) ^ 2 ≤
      r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 := by
  have h2 : r ^ (2 * α) = (r ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr.le]; congr 1; ring
  have hsq : 0 ≤ (1 + Real.cos (Real.pi * α)) / 2 * (r ^ α - 1) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith [Real.neg_one_le_cos (Real.pi * α)]) zero_le_two)
      (sq_nonneg _)
  have hid : r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 =
      (1 - Real.cos (Real.pi * α)) / 2 * (r ^ α + 1) ^ 2 +
        (1 + Real.cos (Real.pi * α)) / 2 * (r ^ α - 1) ^ 2 := by rw [h2]; ring
  linarith

private lemma posSpectralDenom_pos {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 < r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 := by
  have hc := one_sub_cos_pi_mul_pos hα0 hα1
  have hlow := posSpectralDenom_ge_rpow (α := α) hr
  have hpos : 0 < (1 - Real.cos (Real.pi * α)) / 2 * (r ^ α + 1) ^ 2 := by
    have := Real.rpow_pos_of_pos hr α; positivity
  linarith

private lemma posSpectralKernel_nonneg {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 ≤ posSpectralKernel α r := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hden := posSpectralDenom_pos hα0 hα1 hr
  dsimp only [posSpectralKernel]; positivity

private lemma integrableOn_posSpectralKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (posSpectralKernel α) (Ioi 0) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hc := one_sub_cos_pi_mul_pos hα0 hα1
  set C : ℝ := (Real.sin (Real.pi * α) / Real.pi) * (2 / (1 - Real.cos (Real.pi * α)))
  have hmeas : AEStronglyMeasurable (posSpectralKernel α) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id
      fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').div ?_ fun r hr ↦
        (posSpectralDenom_pos hα0 hα1 (mem_Ioi.mp hr)).ne')
    exact ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').sub
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).mul continuousOn_const)).add continuousOn_const
  have h1 : IntegrableOn (posSpectralKernel α) (Ioc 0 1) := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul C).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (posSpectralKernel_nonneg hα0 hα1 hr.1)]
    have hge1 : (1 - Real.cos (Real.pi * α)) / 2 ≤
        r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 := by
      have hd := posSpectralDenom_ge_rpow (α := α) hr.1
      have : (1 : ℝ) ≤ (r ^ α + 1) ^ 2 := by have := Real.rpow_nonneg hr.1.le α; nlinarith
      nlinarith
    dsimp only [posSpectralKernel, C]
    calc (Real.sin (Real.pi * α) / Real.pi) *
            (r ^ (α - 1) / (r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1))
        ≤ (Real.sin (Real.pi * α) / Real.pi) *
            (r ^ (α - 1) / ((1 - Real.cos (Real.pi * α)) / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.1.le _)
            (by positivity) hge1) (by positivity)
      _ = C * r ^ (α - 1) := by dsimp only [C]; field_simp [hc.ne', Real.pi_ne_zero]
  have h2 : IntegrableOn (posSpectralKernel α) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul
      C).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_of_nonneg (posSpectralKernel_nonneg hα0 hα1 hr0)]
    have hge : (1 - Real.cos (Real.pi * α)) / 2 * (r ^ α) ^ 2 ≤
        r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 := by
      have hd := posSpectralDenom_ge_rpow (α := α) hr0
      have : (r ^ α) ^ 2 ≤ (r ^ α + 1) ^ 2 := by have := Real.rpow_nonneg hr0.le α; nlinarith
      nlinarith
    have h2pow : r ^ (α - 1) / (r ^ α) ^ 2 = r ^ (-α - 1) := by
      rw [← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr0.le, ← Real.rpow_sub hr0]; congr 1; ring
    dsimp only [posSpectralKernel, C]
    calc (Real.sin (Real.pi * α) / Real.pi) *
            (r ^ (α - 1) / (r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1))
        ≤ (Real.sin (Real.pi * α) / Real.pi) *
            (r ^ (α - 1) / ((1 - Real.cos (Real.pi * α)) / 2 * (r ^ α) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _)
            (by positivity) hge) (by positivity)
      _ = C * r ^ (-α - 1) := by
          rw [← h2pow]; dsimp only [C]; field_simp [hc.ne', Real.pi_ne_zero]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

private lemma integrableOn_posSpectralKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    IntegrableOn (fun r : ℝ ↦ posSpectralKernel α r / (s + r)) (Ioi 0) := by
  have hK := integrableOn_posSpectralKernel hα0 hα1
  refine (hK.const_mul s⁻¹).mono'
    (hK.1.mul (measurable_const.add measurable_id).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [Real.norm_of_nonneg (div_nonneg (posSpectralKernel_nonneg hα0 hα1 hr0) (by linarith)),
    div_eq_mul_inv, mul_comm s⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (by linarith))
    (posSpectralKernel_nonneg hα0 hα1 hr0)

private lemma cexp_mul_sub_one_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hne : w ≠ 0) :
    Complex.exp ((β : ℂ) * w) - 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp ((β : ℂ) * w) = Complex.exp 0 by
      rw [Complex.exp_zero]; exact sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
    Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re,
    sub_zero, Complex.I_im, mul_one, Complex.I_re, mul_zero] at him
  have hk0 : k = 0 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs : |β * w.im| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show β * w.im = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul, abs_of_pos h2pi]
    have hbw : |β * w.im| ≤ Real.pi := by rw [abs_mul, abs_of_pos hβ0]; nlinarith [Real.pi_pos]
    rw [habs] at hbw
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0
  simp only [zero_add, Int.cast_zero, zero_mul, mul_eq_zero, Complex.ofReal_eq_zero, hβ0.ne',
    false_or] at hk
  exact hne hk

private lemma cexp_sub_ofReal_ne_zero {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : |w.im| ≤ Real.pi)
    (hne : w ≠ (Real.log s : ℂ)) :
    Complex.exp w - (s : ℂ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp w = Complex.exp (Real.log s : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hs]; exact sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
    add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hk0 : k = 0 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs : |w.im| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show w.im = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul, abs_of_pos h2pi]
    have hle : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by linarith
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hne hk

private noncomputable def posLogNum (α s : ℝ) (w : ℂ) : ℂ :=
  (α : ℂ) * (1 - (s : ℂ)) * Complex.exp ((α : ℂ) * w) * (Complex.exp w - 1) -
    (Complex.exp w - (s : ℂ)) * (Complex.exp ((α : ℂ) * w) - 1)

private noncomputable def posLogZeroAux (α s : ℝ) : ℂ → ℂ :=
  let P₁ := dslope (posLogNum α s) 0
  let P₂ := dslope P₁ 0
  let Eα := dslope (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w)) 0
  let E₁ := dslope Complex.exp 0
  fun w ↦ P₂ w / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp w - (s : ℂ)) * Eα w * E₁ w) -
    ((s ^ α / (s ^ α - 1) : ℝ) : ℂ) / (Complex.exp w - (s : ℂ))

private noncomputable def posLogKernel (α s : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then
    posLogZeroAux α s 0
  else if w = (Real.log s : ℂ) then
    (-((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - 1) ^ 2)) / (s : ℂ) -
      1 / ((α : ℂ) * (1 - (s : ℂ)) * ((s : ℂ) - 1))
  else
    (Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - 1) -
      ((s ^ α / (s ^ α - 1) : ℝ) : ℂ)) / (Complex.exp w - (s : ℂ)) -
      1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp w - 1))

private lemma posLogKernel_continuousAt_zero {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs1 : 1 < s) :
    ContinuousAt (posLogKernel α s) 0 := by
  have hs0 : 0 < s := by linarith
  let P : ℂ → ℂ := posLogNum α s
  let P₁ : ℂ → ℂ := dslope P 0
  let P₂ : ℂ → ℂ := dslope P₁ 0
  let Eα : ℂ → ℂ := dslope (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w)) 0
  let E₁ : ℂ → ℂ := dslope Complex.exp 0
  have hP_diff : Differentiable ℂ P := by
    change Differentiable ℂ (fun w ↦ (α : ℂ) * (1 - (s : ℂ)) * Complex.exp ((α : ℂ) * w) *
      (Complex.exp w - 1) - (Complex.exp w - (s : ℂ)) * (Complex.exp ((α : ℂ) * w) - 1))
    fun_prop
  have hP_zero : P 0 = 0 := by simp [P, posLogNum]
  have hd_eα : HasDerivAt (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w)) (α : ℂ) 0 := by
    have h := (Complex.hasDerivAt_exp ((α : ℂ) * (0 : ℂ))).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_mul (α : ℂ))
    exact h.congr_deriv (by simp)
  have hP_deriv : HasDerivAt P 0 0 := by
    have hd1 := (hd_eα.const_mul ((α : ℂ) * (1 - (s : ℂ)))).mul
      ((Complex.hasDerivAt_exp (0 : ℂ)).sub_const (1 : ℂ))
    have hd2 := ((Complex.hasDerivAt_exp (0 : ℂ)).sub_const (s : ℂ)).mul (hd_eα.sub_const 1)
    exact (hd1.sub hd2).congr_deriv (by simp; ring)
  have hP₁_zero : P₁ 0 = 0 := by dsimp only [P₁]; rw [dslope_same, hP_deriv.deriv]
  have hP₂_diff : DifferentiableOn ℂ P₂ univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr
      ((Complex.differentiableOn_dslope univ_mem).mpr hP_diff.differentiableOn)
  have hEα_diff : DifferentiableOn ℂ Eα univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr (by fun_prop)
  have hE₁_diff : DifferentiableOn ℂ E₁ univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr Complex.differentiable_exp.differentiableOn
  have hEα0 : Eα 0 = (α : ℂ) := by dsimp only [Eα]; rw [dslope_same, hd_eα.deriv]
  have hE₁0 : E₁ 0 = 1 := by
    dsimp only [E₁]; rw [dslope_same, (Complex.hasDerivAt_exp (0 : ℂ)).deriv, Complex.exp_zero]
  have h1s_ne : (1 : ℂ) - (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hden0 : (α : ℂ) * (1 - (s : ℂ)) * (Complex.exp 0 - (s : ℂ)) * Eα 0 * E₁ 0 ≠ 0 := by
    rw [Complex.exp_zero, hEα0, hE₁0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα_ne h1s_ne) h1s_ne) hα_ne)
      one_ne_zero
  have haux_cont : ContinuousAt (posLogZeroAux α s) 0 := by
    refine ContinuousAt.sub ?_ (continuousAt_const.div
      (Complex.continuous_exp.continuousAt.sub continuousAt_const) (by simpa using h1s_ne))
    refine (hP₂_diff.differentiableAt univ_mem).continuousAt.div ?_ hden0
    exact (((continuousAt_const.mul (Complex.continuous_exp.continuousAt.sub
      continuousAt_const)).mul (hEα_diff.differentiableAt univ_mem).continuousAt).mul
      (hE₁_diff.differentiableAt univ_mem).continuousAt)
  have hlogs_ne : (0 : ℂ) ≠ (Real.log s : ℂ) :=
    Ne.symm (Complex.ofReal_ne_zero.mpr (Real.log_pos hs1).ne')
  have hval0 : posLogKernel α s 0 = posLogZeroAux α s 0 := by simp [posLogKernel]
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [hval0]
  refine (haux_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlogs_ne), self_mem_nhdsWithin] with
    w hw_ball hws hw0
  have hw0' : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw0
  have hw_im : |w.im| ≤ Real.pi := by
    have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h2 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    linarith [Real.two_le_pi]
  have hD : Complex.exp w - (s : ℂ) ≠ 0 := cexp_sub_ofReal_ne_zero hs0 hw_im hws
  have hEα_ne : Complex.exp ((α : ℂ) * w) - 1 ≠ 0 :=
    cexp_mul_sub_one_ne_zero hα0 hα1.le hw_im hw0'
  have hE₁_ne : Complex.exp w - 1 ≠ 0 := by
    simpa using cexp_mul_sub_one_ne_zero zero_lt_one le_rfl hw_im hw0'
  have hP₁w : w * P₁ w = P w := by simpa [P₁, hP_zero] using sub_smul_dslope P 0 w
  have hP₂w : w * P₂ w = P₁ w := by simpa [P₂, hP₁_zero] using sub_smul_dslope P₁ 0 w
  have hEαw : Eα w * w = Complex.exp ((α : ℂ) * w) - 1 := by
    rw [mul_comm]; simpa [Eα] using sub_smul_dslope (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) 0 w
  have hE₁w : E₁ w * w = Complex.exp w - 1 := by
    rw [mul_comm]; simpa [E₁] using sub_smul_dslope Complex.exp 0 w
  have hP₂_eq : P₂ w = P w / w ^ 2 := by
    field_simp [hw0']; linear_combination w * hP₂w + hP₁w
  have hEα_eq' : Eα w = (Complex.exp ((α : ℂ) * w) - 1) / w := by field_simp [hw0']; exact hEαw
  have hE₁_eq' : E₁ w = (Complex.exp w - 1) / w := by field_simp [hw0']; exact hE₁w
  dsimp only [posLogKernel, posLogZeroAux]
  rw [ite_eq_right hw0', ite_eq_right hws]
  change P₂ w / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp w - (s : ℂ)) * Eα w * E₁ w) - _ = _
  rw [hP₂_eq, hEα_eq', hE₁_eq']
  dsimp only [P, posLogNum]
  field_simp [hw0', hα_ne, h1s_ne, hD, hEα_ne, hE₁_ne]
  ring

private lemma posLogKernel_continuousAt_log {α s : ℝ} (hα0 : 0 < α) (hs1 : 1 < s) :
    ContinuousAt (posLogKernel α s) (Real.log s : ℂ) := by
  have hs0 : 0 < s := by linarith
  set w₁ : ℂ := (Real.log s : ℂ)
  set c₀ : ℂ := ((s ^ α / (s ^ α - 1) : ℝ) : ℂ)
  let N : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - 1) - c₀
  let D : ℂ → ℂ := fun w ↦ Complex.exp w - (s : ℂ)
  have hw₁_ne : w₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hs1).ne'
  have hew₁ : Complex.exp w₁ = (s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs0]
  have heαw₁ : Complex.exp ((α : ℂ) * w₁) = ((s ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs0, mul_comm]
  have hsα_ne : ((s ^ α : ℝ) : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith [Real.one_lt_rpow hs1 hα0])
  have hs_sub_ne : (s : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1s_ne : (1 : ℂ) - (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w))
      (Complex.exp ((α : ℂ) * w₁) * (α : ℂ)) w₁ :=
    ((Complex.hasDerivAt_exp ((α : ℂ) * w₁)).comp w₁
      ((hasDerivAt_id w₁).const_mul (α : ℂ))).congr_deriv (by simp)
  have hdN : HasDerivAt N (-((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - 1) ^ 2)) w₁ := by
    refine ((h1.div (h1.sub_const 1) (by rw [heαw₁]; exact hsα_ne)).sub_const c₀).congr_deriv ?_
    rw [heαw₁]; ring
  have hdD : HasDerivAt D (s : ℂ) w₁ := by
    have h := (Complex.hasDerivAt_exp w₁).sub_const (s : ℂ); rwa [hew₁] at h
  have hN_sl : Tendsto (fun w : ℂ ↦ (w - w₁)⁻¹ * N w) (𝓝[≠] w₁)
      (𝓝 (-((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - 1) ^ 2))) := by
    have hNw₁ : N w₁ = 0 := by dsimp only [N, c₀]; rw [heαw₁]; push_cast; ring
    refine (hasDerivAt_iff_tendsto_slope.mp hdN).congr fun w ↦ ?_
    rw [slope_def_field, hNw₁, sub_zero, div_eq_inv_mul]
  have hD_sl : Tendsto (fun w : ℂ ↦ (w - w₁)⁻¹ * D w) (𝓝[≠] w₁) (𝓝 (s : ℂ)) := by
    have hDw₁ : D w₁ = 0 := by dsimp only [D]; rw [hew₁, sub_self]
    refine (hasDerivAt_iff_tendsto_slope.mp hdD).congr fun w ↦ ?_
    rw [slope_def_field, hDw₁, sub_zero, div_eq_inv_mul]
  have h2_cont : ContinuousAt
      (fun w : ℂ ↦ 1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp w - 1))) w₁ := by
    refine continuousAt_const.div
      (continuousAt_const.mul (Complex.continuous_exp.continuousAt.sub continuousAt_const)) ?_
    rw [hew₁]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα0.ne') h1s_ne) hs_sub_ne
  have hval : posLogKernel α s w₁ =
      (-((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) - 1) ^ 2)) / (s : ℂ) -
        1 / ((α : ℂ) * (1 - (s : ℂ)) * ((s : ℂ) - 1)) := by
    dsimp only [posLogKernel]; rw [ite_eq_right hw₁_ne, ite_eq_left rfl]
  have h2_val : 1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp w₁ - 1)) =
      1 / ((α : ℂ) * (1 - (s : ℂ)) * ((s : ℂ) - 1)) := by rw [hew₁]
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [hval, ← h2_val]
  refine ((hN_sl.div hD_sl (Complex.ofReal_ne_zero.mpr hs0.ne')).sub
    (h2_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw₁_ne), self_mem_nhdsWithin] with
    w hw0 hw1
  have hw1' : w ≠ w₁ := Set.mem_compl_singleton_iff.mp hw1
  dsimp only [posLogKernel, Pi.sub_apply, Pi.div_apply, N, D, c₀]
  rw [ite_eq_right hw0, ite_eq_right hw1']
  field_simp [sub_ne_zero.mpr hw1']

private lemma posLogKernel_differentiableAt {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs1 : 1 < s)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hw0 : w ≠ 0) (hws : w ≠ (Real.log s : ℂ)) :
    DifferentiableAt ℂ (posLogKernel α s) w := by
  have hs0 : 0 < s := by linarith
  have h1 : DifferentiableAt ℂ (fun z ↦ Complex.exp ((α : ℂ) * z)) w :=
    Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.const_mul (α : ℂ))
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have h1s_ne : (1 : ℂ) - (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hd := (((h1.div (h1.sub_const 1)
    (cexp_mul_sub_one_ne_zero hα0 hα1.le hw hw0)).sub_const
    ((s ^ α / (s ^ α - 1) : ℝ) : ℂ)).div
    (Complex.differentiable_exp.differentiableAt.sub_const (s : ℂ))
    (cexp_sub_ofReal_ne_zero hs0 hw hws)).sub
    ((differentiableAt_const (1 : ℂ)).div
      ((Complex.differentiable_exp.differentiableAt.sub_const (1 : ℂ)).const_mul
        ((α : ℂ) * (1 - (s : ℂ))))
      (mul_ne_zero (mul_ne_zero hα_ne h1s_ne)
        (by simpa using cexp_mul_sub_one_ne_zero zero_lt_one le_rfl hw hw0)))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hw0, hws⟩] with z hz
  dsimp only [posLogKernel, Pi.sub_apply, Pi.div_apply]
  rw [ite_eq_right hz.1, ite_eq_right hz.2]

private lemma posLogKernel_horiz_diff {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s)
    (x : ℝ) :
    posLogKernel α s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) -
        posLogKernel α s ((x : ℂ) + (Real.pi : ℝ) * Complex.I) =
      -2 * Complex.I * (Real.sin (Real.pi * α) : ℂ) *
        ((Real.exp (α * x) / ((Real.exp x + s) *
          (Real.exp (2 * α * x) - 2 * Real.exp (α * x) *
            Real.cos (Real.pi * α) + 1)) : ℝ) : ℂ) := by
  have hne : ∀ c : ℝ, c ≠ 0 →
      (x : ℂ) + (c : ℂ) * Complex.I ≠ 0 ∧ (x : ℂ) + (c : ℂ) * Complex.I ≠ (Real.log s : ℂ) :=
    fun c hc ↦ ⟨fun h ↦ by have := congrArg Complex.im h; simp [hc] at this,
      fun h ↦ by have := congrArg Complex.im h; simp [hc] at this⟩
  obtain ⟨hne01, hnes1⟩ := hne (-Real.pi) (neg_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨hne02, hnes2⟩ := hne Real.pi Real.pi_ne_zero
  dsimp only [posLogKernel]
  rw [ite_eq_right hne01, ite_eq_right hnes1, ite_eq_right hne02, ite_eq_right hnes2]
  set a : ℂ := (Real.exp (α * x) : ℂ)
  set e : ℂ := Complex.exp (((Real.pi * α : ℝ) : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(((Real.pi * α : ℝ) : ℂ) * Complex.I))
  have hex1 : Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp ((x : ℂ) + (Real.pi : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hαx1 : Complex.exp ((α : ℂ) * ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) = a * e' := by
    dsimp only [a, e']; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hαx2 : Complex.exp ((α : ℂ) * ((x : ℂ) + (Real.pi : ℝ) * Complex.I)) = a * e := by
    dsimp only [a, e]; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hE1 : a * e' - 1 ≠ 0 := by
    rw [← hαx1]; exact cexp_mul_sub_one_ne_zero hα0 hα1.le (by simp [abs_of_pos Real.pi_pos]) hne01
  have hE2 : a * e - 1 ≠ 0 := by
    rw [← hαx2]; exact cexp_mul_sub_one_ne_zero hα0 hα1.le (by simp [abs_of_pos Real.pi_pos]) hne02
  have hDpos : (Real.exp x : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod : (a * e' - 1) * (a * e - 1) =
      ((Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1 : ℝ) : ℂ) := by
    have he_inv : e' * e = 1 := by
      dsimp only [e, e']; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcos : e + e' = 2 * (Real.cos (Real.pi * α) : ℂ) := by
      dsimp only [e, e']; rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    have hsq : a * a = (Real.exp (2 * α * x) : ℂ) := by
      dsimp only [a]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    change (a * e' - 1) * (a * e - 1) =
      (Real.exp (2 * α * x) : ℂ) - 2 * a * (Real.cos (Real.pi * α) : ℂ) + 1
    linear_combination a * a * he_inv - a * hcos + hsq
  have hsin : e - e' = 2 * Complex.I * (Real.sin (Real.pi * α) : ℂ) := by
    dsimp only [e, e']; rw [Complex.ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination -(Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * α : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  have hrhs : ((Real.exp (α * x) / ((Real.exp x + s) *
      (Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1)) : ℝ) : ℂ) =
      a / (((Real.exp x : ℂ) + (s : ℂ)) * ((a * e' - 1) * (a * e - 1))) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← hprod]
  have hneg_den : -(Real.exp x : ℂ) - (s : ℂ) = -((Real.exp x : ℂ) + (s : ℂ)) := by ring
  rw [hex1, hex2, hαx1, hαx2, hneg_den, hrhs]
  field_simp [hDpos, hE1, hE2]
  linear_combination -a * hsin

private lemma exp_sub_norm_ge {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ Real.exp x) (y : ℝ) :
    Real.exp x / 2 ≤ ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ := by
  have htri := norm_sub_norm_le (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) (a : ℂ)
  rw [Complex.norm_exp, show ((x : ℂ) + (y : ℂ) * Complex.I).re = x by simp,
    Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
  linarith

private lemma sub_exp_norm_ge {a x : ℝ} (ha : 0 < a) (hx : Real.exp (-x) ≤ a / 2) (y : ℝ) :
    a / 2 ≤ ‖Complex.exp ((-x : ℝ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ := by
  have htri := norm_sub_norm_le (a : ℂ) (Complex.exp ((-x : ℝ) + (y : ℂ) * Complex.I))
  rw [norm_sub_rev, Complex.norm_exp, show ((-x : ℝ) + (y : ℂ) * Complex.I).re = -x by simp,
    Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
  linarith

private lemma intervalIntegrable_posLogKernel_line {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs1 : 1 < s) (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_im : ∀ t, |(f t).im| ≤ Real.pi)
    (hf_ne0 : ∀ t, f t ≠ 0) (hf_nes : ∀ t, f t ≠ (Real.log s : ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ posLogKernel α s (f t)) volume a b :=
  ContinuousOn.intervalIntegrable fun t _ ↦
    (ContinuousAt.comp (g := posLogKernel α s)
      (posLogKernel_differentiableAt hα0 hα1 hs1 (hf_im t) (hf_ne0 t) (hf_nes t)).continuousAt
      hf_cont.continuousAt).continuousWithinAt

private lemma tendsto_posLogKernel_right_edge {α s : ℝ} (hα0 : 0 < α) (hs1 : 1 < s) :
    Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y : ℝ in (-Real.pi)..Real.pi, posLogKernel α s ((M : ℂ) + y * Complex.I))
      atTop (𝓝 0) := by
  have hs0 : 0 < s := by linarith
  set c₀ : ℂ := ((s ^ α / (s ^ α - 1) : ℝ) : ℂ)
  set c₁ : ℂ := 1 / ((α : ℂ) * (1 - (s : ℂ)))
  rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
  refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine squeeze_zero_norm' ?_ (by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (2 * (2 + ‖c₀‖) + 2 * ‖c₁‖)).mul_const (2 * Real.pi))
  filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 * s)))
    (max (Real.log 2) (Real.log 2 / α)))] with M hM
  have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have heM_s : 2 * s ≤ Real.exp M := by
    rw [← Real.exp_log (by positivity : 0 < 2 * s)]
    exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
  have heM_2 : 2 ≤ Real.exp M := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have heαM : 2 ≤ Real.exp (α * M) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
      rw [div_le_iff₀ hα0] at this; linarith)
  rw [norm_norm]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ posLogKernel α s ((M : ℂ) + (y : ℂ) * Complex.I))
    (a := -Real.pi) (b := Real.pi) (C := (2 * (2 + ‖c₀‖) + 2 * ‖c₁‖) * Real.exp (-M))
    fun y _ ↦ ?_
  · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
      show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
  · set z : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM1
    have hne0 : z ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre; linarith
    have hnes : z ≠ (Real.log s : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre; linarith [le_abs_self (Real.log s)]
    have hD : Real.exp M / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := exp_sub_norm_ge hs0 heM_s y
    have hE₁ : Real.exp M / 2 ≤ ‖Complex.exp z - 1‖ := by
      simpa using exp_sub_norm_ge zero_lt_one (by linarith) y
    have hEα : Real.exp (α * M) / 2 ≤ ‖Complex.exp ((α : ℂ) * z) - 1‖ := by
      have hz_eq : (α : ℂ) * z = ((α * M : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I := by
        dsimp only [z]; push_cast; ring
      rw [hz_eq]
      simpa only [Complex.ofReal_one] using exp_sub_norm_ge zero_lt_one (by linarith) (α * y)
    have hN : ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1) - c₀‖ ≤
        2 + ‖c₀‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_div, Complex.norm_exp, show ((α : ℂ) * z).re = α * M by simp [z],
        div_le_iff₀ (lt_of_lt_of_le (by positivity) hEα)]
      linarith
    have h1 : ‖(Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1) - c₀) /
        (Complex.exp z - (s : ℂ))‖ ≤ 2 * (2 + ‖c₀‖) * Real.exp (-M) := by
      rw [norm_div]
      calc ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1) - c₀‖ /
              ‖Complex.exp z - (s : ℂ)‖
          ≤ (2 + ‖c₀‖) / (Real.exp M / 2) := div_le_div₀ (by positivity) hN (by positivity) hD
        _ = 2 * (2 + ‖c₀‖) * Real.exp (-M) := by rw [Real.exp_neg]; field_simp
    have h2 : ‖1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp z - 1))‖ ≤
        2 * ‖c₁‖ * Real.exp (-M) := by
      have h2eq : 1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp z - 1)) =
          c₁ / (Complex.exp z - 1) := by dsimp only [c₁]; rw [← div_div]
      rw [h2eq, norm_div]
      calc ‖c₁‖ / ‖Complex.exp z - 1‖
          ≤ ‖c₁‖ / (Real.exp M / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hE₁
        _ = 2 * ‖c₁‖ * Real.exp (-M) := by rw [Real.exp_neg]; field_simp
    dsimp only [posLogKernel]; rw [ite_eq_right hne0, ite_eq_right hnes]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma tendsto_posLogKernel_left_edge {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs1 : 1 < s) :
    Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y : ℝ in (-Real.pi)..Real.pi,
          posLogKernel α s ((-M : ℝ) + y * Complex.I))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        (((s ^ α / (s ^ α - 1) : ℝ) : ℂ) / (s : ℂ) + 1 / ((α : ℂ) * (1 - (s : ℂ)))))) := by
  have hs0 : 0 < s := by linarith
  set c₀ : ℂ := ((s ^ α / (s ^ α - 1) : ℝ) : ℂ)
  set c₁ : ℂ := 1 / ((α : ℂ) * (1 - (s : ℂ)))
  set L : ℂ := c₀ / (s : ℂ) + c₁
  have hconst : 2 * (Real.pi : ℂ) * Complex.I * L =
      Complex.I • ∫ _y : ℝ in (-Real.pi)..Real.pi, L := by
    simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]; push_cast; ring
  rw [hconst]; refine tendsto_const_nhds.smul ?_
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun M : ℝ ↦
      ((4 / s) * Real.exp (-(α * M)) + (2 * ‖c₀‖ / s ^ 2 + 2 * ‖c₁‖) * Real.exp (-M)) *
        (2 * Real.pi)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα0))).const_mul (4 / s)
    have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (2 * ‖c₀‖ / s ^ 2 + 2 * ‖c₁‖)
    simpa using (h1.add h2).mul_const (2 * Real.pi)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 / s)))
    (max (Real.log 2) (Real.log 2 / α)))] with M hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM)
  have heM_s : Real.exp (-M) ≤ s / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos M) (by positivity)]
    have hle : 2 / s ≤ Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 / s)]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
    exact (by field_simp [hs0.ne'] : (s / 2)⁻¹ = 2 / s).le.trans hle
  have heM_2 : Real.exp (-M) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos M) (by norm_num)]
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have heαM : Real.exp (-(α * M)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
      rw [div_le_iff₀ hα0] at this; linarith)
  have hM1 : |Real.log s| + 1 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hint_q : IntervalIntegrable
      (fun y : ℝ ↦ posLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I))
      volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
    refine (ContinuousAt.comp (g := posLogKernel α s)
      (posLogKernel_differentiableAt hα0 hα1 hs1 (abs_le.mpr (by simpa using hy))
        (fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith)
        (fun h ↦ by
          have hre := congrArg Complex.re h; simp at hre; linarith [neg_abs_le (Real.log s)])
        ).continuousAt
      (by fun_prop : Continuous fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I).continuousAt
      ).continuousWithinAt
  rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ posLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I) - L)
    (a := -Real.pi) (b := Real.pi)
    (C := (4 / s) * Real.exp (-(α * M)) + (2 * ‖c₀‖ / s ^ 2 + 2 * ‖c₁‖) * Real.exp (-M))
    fun y _ ↦ ?_
  · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
      show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
  · set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hne0 : z ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre; linarith
    have hnes : z ≠ (Real.log s : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre; linarith [neg_abs_le (Real.log s)]
    have hαz_re : ((α : ℂ) * z).re = -(α * M) := by simp [z, mul_neg]
    have hD : s / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := sub_exp_norm_ge hs0 heM_s y
    have hE₁ : 1 / 2 ≤ ‖Complex.exp z - 1‖ := by
      simpa only [z, Complex.ofReal_one, Complex.ofReal_neg] using
        sub_exp_norm_ge zero_lt_one heM_2 y
    have hEα : 1 / 2 ≤ ‖Complex.exp ((α : ℂ) * z) - 1‖ := by
      have hz_eq : (α : ℂ) * z = ((-(α * M) : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I := by
        dsimp only [z]; push_cast; ring
      rw [hz_eq]
      simpa only [Complex.ofReal_one, Complex.ofReal_neg] using
        sub_exp_norm_ge zero_lt_one heαM (α * y)
    have hDne : Complex.exp z - (s : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hD)
    have hEαne : Complex.exp ((α : ℂ) * z) - 1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hEα)
    have hE₁ne : Complex.exp z - 1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hE₁)
    have hsplit : posLogKernel α s z - L =
        Complex.exp ((α : ℂ) * z) /
            ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1)) -
          c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ))) -
          c₁ * Complex.exp z / (Complex.exp z - 1) := by
      dsimp only [posLogKernel, L]
      rw [ite_eq_right hne0, ite_eq_right hnes]
      have h2eq : 1 / ((α : ℂ) * (1 - (s : ℂ)) * (Complex.exp z - 1)) =
          c₁ / (Complex.exp z - 1) := by dsimp only [c₁]; rw [← div_div]
      rw [h2eq]
      field_simp [hDne, hEαne, hE₁ne, Complex.ofReal_ne_zero.mpr hs0.ne']
      ring
    have hb1 : ‖Complex.exp ((α : ℂ) * z) /
        ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1))‖ ≤
        4 / s * Real.exp (-(α * M)) := by
      rw [norm_div, norm_mul, Complex.norm_exp, hαz_re]
      calc Real.exp (-(α * M)) /
              (‖Complex.exp z - (s : ℂ)‖ * ‖Complex.exp ((α : ℂ) * z) - 1‖)
          ≤ Real.exp (-(α * M)) / (s / 2 * (1 / 2)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
              (mul_le_mul hD hEα (by positivity) (norm_nonneg _))
        _ = 4 / s * Real.exp (-(α * M)) := by ring
    have hb2 : ‖c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))‖ ≤
        2 * ‖c₀‖ / s ^ 2 * Real.exp (-M) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, show z.re = -M by simp [z],
        (show ‖(s : ℂ)‖ = s by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le])]
      calc ‖c₀‖ * Real.exp (-M) / (s * ‖Complex.exp z - (s : ℂ)‖)
          ≤ ‖c₀‖ * Real.exp (-M) / (s * (s / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hD hs0.le)
        _ = 2 * ‖c₀‖ / s ^ 2 * Real.exp (-M) := by ring
    have hb3 : ‖c₁ * Complex.exp z / (Complex.exp z - 1)‖ ≤ 2 * ‖c₁‖ * Real.exp (-M) := by
      rw [norm_div, norm_mul, Complex.norm_exp, show z.re = -M by simp [z] ]
      calc ‖c₁‖ * Real.exp (-M) / ‖Complex.exp z - 1‖
          ≤ ‖c₁‖ * Real.exp (-M) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hE₁
        _ = 2 * ‖c₁‖ * Real.exp (-M) := by ring
    calc ‖posLogKernel α s z - L‖
        = ‖Complex.exp ((α : ℂ) * z) /
              ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1)) -
            c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ))) -
            c₁ * Complex.exp z / (Complex.exp z - 1)‖ := by rw [hsplit]
      _ ≤ ‖Complex.exp ((α : ℂ) * z) /
              ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1)) -
            c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))‖ +
          ‖c₁ * Complex.exp z / (Complex.exp z - 1)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((α : ℂ) * z) /
              ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1))‖ +
            ‖c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))‖) +
          ‖c₁ * Complex.exp z / (Complex.exp z - 1)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ (4 / s * Real.exp (-(α * M)) + 2 * ‖c₀‖ / s ^ 2 * Real.exp (-M)) +
          2 * ‖c₁‖ * Real.exp (-M) := add_le_add (add_le_add hb1 hb2) hb3
      _ = 4 / s * Real.exp (-(α * M)) + (2 * ‖c₀‖ / s ^ 2 + 2 * ‖c₁‖) * Real.exp (-M) := by ring

private lemma integral_posSpectralKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs1 : 1 < s) :
    (∫ r in Ioi (0 : ℝ), posSpectralKernel α r / (s + r)) =
      1 / (α * (s - 1)) - s ^ (α - 1) / (s ^ α - 1) := by
  have hs0 : 0 < s := by linarith
  let h : ℝ → ℝ := fun x ↦ Real.exp (α * x) / ((Real.exp x + s) *
    (Real.exp (2 * α * x) - 2 * Real.exp (α * x) * Real.cos (Real.pi * α) + 1))
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hr ↦ ⟨Real.log r, Real.exp_log hr⟩⟩
  have hcov_eq : ∀ x : ℝ, |Real.exp x| • (posSpectralKernel α (Real.exp x) / (s + Real.exp x)) =
      (Real.sin (Real.pi * α) / Real.pi) * h x := fun x ↦ by
    have hexp := Real.exp_pos x
    have h1 : Real.exp x ^ (α - 1) = Real.exp (α * x) / Real.exp x := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_sub, mul_one, Real.exp_sub, mul_comm x α]
    have h2 : Real.exp x ^ α = Real.exp (α * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    have h3 : Real.exp x ^ (2 * α) = Real.exp (2 * α * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    dsimp only [posSpectralKernel, h]; rw [smul_eq_mul, abs_of_pos hexp, h1, h2, h3]
    field_simp [hexp.ne']; ring
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun r : ℝ ↦ posSpectralKernel α r / (s + r))).mp
      (by rw [himg]; exact integrableOn_posSpectralKernel_div_add hα0 hα1 hs0)
    rw [integrableOn_univ] at hcov
    refine (hcov.const_mul (Real.pi / Real.sin (Real.pi * α))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hcov_eq x]; field_simp [(sin_pi_mul_pos hα0 hα1).ne', Real.pi_ne_zero]
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, posLogKernel α s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, posLogKernel α s ((x : ℂ) + (Real.pi : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        posLogKernel α s ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        posLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 :=
    fun M ↦ by
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (posLogKernel α s) ⟨-M, -Real.pi⟩ ⟨M, Real.pi⟩ {(0 : ℂ), (Real.log s : ℂ)}
        (by simp)
        (fun w hw ↦ by
          rw [Complex.mem_reProdIm, uIcc_of_le hpi] at hw
          by_cases hw0 : w = 0
          · subst hw0; exact (posLogKernel_continuousAt_zero hα0 hα1 hs1).continuousWithinAt
          · by_cases hws : w = (Real.log s : ℂ)
            · subst hws; exact (posLogKernel_continuousAt_log hα0 hs1).continuousWithinAt
            · exact (posLogKernel_differentiableAt hα0 hα1 hs1 (abs_le.mpr hw.2)
                hw0 hws).continuousAt.continuousWithinAt)
        (fun w hw ↦ by
          have h2 := hw.1.2
          rw [min_eq_left hpi, max_eq_right hpi] at h2
          have hnot : w ≠ 0 ∧ w ≠ (Real.log s : ℂ) := by simpa [not_or] using hw.2
          exact posLogKernel_differentiableAt hα0 hα1 hs1
            (abs_le.mpr ⟨h2.1.le, h2.2.le⟩) hnot.1 hnot.2)
  have hhoriz : Tendsto (fun M : ℝ ↦
        (∫ x : ℝ in (-M)..M, posLogKernel α s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-M)..M, posLogKernel α s ((x : ℂ) + (Real.pi : ℝ) * Complex.I)))
      atTop (𝓝 (-2 * Complex.I * (Real.sin (Real.pi * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    have ht := (tendsto_const_nhds (x := -2 * Complex.I * (Real.sin (Real.pi * α) : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hh_int tendsto_neg_atTop_atBot tendsto_id))
    refine ht.congr fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, c ≠ 0 → |c| ≤ Real.pi →
        IntervalIntegrable (fun x : ℝ ↦ posLogKernel α s ((x : ℂ) + (c : ℂ) * Complex.I))
          volume (-M) M := fun c hc hcpi ↦
      intervalIntegrable_posLogKernel_line hα0 hα1 hs1 _ (by fun_prop)
        (fun _ ↦ by simpa using hcpi)
        (fun x heq ↦ by have := congrArg Complex.im heq; simp [hc] at this)
        (fun x heq ↦ by have := congrArg Complex.im heq; simp [hc] at this) _ _
    rw [← intervalIntegral.integral_sub (hc_edge (-Real.pi) (neg_ne_zero.mpr Real.pi_ne_zero)
        (by simp [abs_of_pos Real.pi_pos]))
      (hc_edge Real.pi Real.pi_ne_zero (by simp [abs_of_pos Real.pi_pos]))]
    simp_rw [posLogKernel_horiz_diff hα0 hα1 hs0, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    rfl
  have heq_c : -2 * Complex.I * (Real.sin (Real.pi * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I *
        (((s ^ α / (s ^ α - 1) : ℝ) : ℂ) / (s : ℂ) + 1 / ((α : ℂ) * (1 - (s : ℂ)))) := by
    have huniq := tendsto_nhds_unique
      ((hhoriz.add (tendsto_posLogKernel_right_edge hα0 hs1)).sub
        (tendsto_posLogKernel_left_edge hα0 hα1 hs1))
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    rw [add_zero] at huniq
    exact sub_eq_zero.mp huniq
  have hc_cancel : (Real.sin (Real.pi * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      -(Real.pi : ℂ) *
        (((s ^ α / (s ^ α - 1) : ℝ) : ℂ) / (s : ℂ) + 1 / ((α : ℂ) * (1 - (s : ℂ)))) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination -heq_c)
  have hr := congrArg Complex.re hc_cancel
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_re] at hr
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq), integral_const_mul]
  have hpow : s ^ α / s = s ^ (α - 1) := by rw [Real.rpow_sub hs0, Real.rpow_one]
  calc (Real.sin (Real.pi * α) / Real.pi) * ∫ x : ℝ, h x
      = (Real.sin (Real.pi * α) * ∫ x : ℝ, h x) / Real.pi := by ring
    _ = (-Real.pi * (s ^ α / (s ^ α - 1) / s + 1 / (α * (1 - s)))) / Real.pi := by rw [hr]
    _ = 1 / (α * (s - 1)) - (s ^ α / s) / (s ^ α - 1) := by
        field_simp [Real.pi_ne_zero, hα0.ne', hs0.ne',
          (by linarith : s - 1 ≠ 0), (by linarith : 1 - s ≠ 0)]
        ring
    _ = 1 / (α * (s - 1)) - s ^ (α - 1) / (s ^ α - 1) := by rw [hpow]

/-! ### Laplace-Transform Matching and Positive-Axis Branch-Cut Representation -/

private lemma eq_of_continuousOn_Ioi_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  by_contra hne
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) := by
    have hsub : {x : ℝ | f x ≠ g x} = (fun x ↦ f x - g x) ⁻¹' {0}ᶜ := by ext x; simp [sub_eq_zero]
    rw [hsub]
    exact (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) :=
    hopen.measure_pos volume ⟨t, ht, hne⟩
  have hnull : volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hae
  exact hpos.ne' hnull

private lemma continuousOn_posSpectralLaplace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (fun u : ℝ ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * posSpectralKernel α r)
      (Ioi 0) :=
  continuousOn_of_dominated
    (fun _ _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (integrableOn_posSpectralKernel hα0 hα1).1)
    (fun u hu ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr)))]
      exact mul_le_of_le_one_left (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
        (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hu).le, (mem_Ioi.mp hr).le])))
    (integrableOn_posSpectralKernel hα0 hα1)
    (ae_of_all _ fun _ ↦
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
        continuous_const).continuousOn)

private lemma posSpectral_laplace_laplace {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs1 : 1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * posSpectralKernel α r) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * posSpectralKernel α r) =
        1 / (α * (s - 1)) - s ^ (α - 1) / (s ^ α - 1) := by
  have hs0 : 0 < s := by linarith
  have hK_int := integrableOn_posSpectralKernel hα0 hα1
  have hK_meas : Measurable (posSpectralKernel α) :=
    measurable_const.mul ((measurable_id.pow_const (α - 1)).div
      (((measurable_id.pow_const (2 * α)).sub
        ((measurable_const.mul (measurable_id.pow_const α)).mul measurable_const)).add
        measurable_const))
  let g : ℝ → ℝ := fun u ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * posSpectralKernel α r
  have hgu_int : ∀ u > 0,
      IntegrableOn (fun r : ℝ ↦ Real.exp (-u * r) * posSpectralKernel α r) (Ioi 0) :=
    fun u hu ↦ hK_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hK_int.1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr)))]
      exact mul_le_of_le_one_left (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, (mem_Ioi.mp hr).le])))
  have hint_g : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi hs0).mul_const
      (∫ r in Ioi (0 : ℝ), posSpectralKernel α r)).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((continuousOn_posSpectralLaplace hα0 hα1).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hgnn : 0 ≤ g u := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.exp_pos _).le (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
    have hgle : g u ≤ ∫ r in Ioi (0 : ℝ), posSpectralKernel α r :=
      setIntegral_mono_on (hgu_int u (mem_Ioi.mp hu)) hK_int measurableSet_Ioi fun r hr ↦
        mul_le_of_le_one_left (posSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
          (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hu).le, (mem_Ioi.mp hr).le]))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgnn), neg_mul]
    exact mul_le_mul_of_nonneg_left hgle (Real.exp_pos _).le
  refine ⟨hint_g, ?_⟩
  let F : ℝ → ℝ → ℝ := fun u r ↦ Real.exp (-(s + r) * u) * posSpectralKernel α r
  have hprod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : Measurable (Function.uncurry F) :=
      (Real.measurable_exp.comp
        ((measurable_const.add measurable_snd).neg.mul measurable_fst)).mul
        (hK_meas.comp measurable_snd)
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_Ioi (by linarith [mem_Ioi.mp hr] : 0 < s + r)).mul_const
          (posSpectralKernel α r))
        (fun u _ ↦ by dsimp only [Function.uncurry_apply_pair, F]; rw [neg_mul])
        measurableSet_Ioi, ?_⟩
    refine (integrableOn_posSpectralKernel_div_add hα0 hα1 hs0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hcongr : (∫ u in Ioi (0 : ℝ), ‖Function.uncurry F (u, r)‖) =
        (∫ u in Ioi (0 : ℝ), Real.exp (-((s + r) * u))) * posSpectralKernel α r := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      dsimp only [Function.uncurry_apply_pair, F]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (posSpectralKernel_nonneg hα0 hα1 hr0)), neg_mul]
    rw [hcongr, integral_exp_neg_mul_Ioi (by linarith), inv_mul_eq_div]
  have hlhs : (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * g u) =
      ∫ u in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F u r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g, F]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hlhs, integral_integral_swap hprod_int, ← integral_posSpectralKernel_div_add hα0 hα1 hs1]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hsr : 0 < s + r := by linarith [mem_Ioi.mp hr]
  dsimp only [F]
  rw [integral_mul_const, show (∫ u in Ioi (0 : ℝ), Real.exp (-(s + r) * u)) = (s + r)⁻¹ by
    simpa only [neg_mul] using integral_exp_neg_mul_Ioi hsr, inv_mul_eq_div]

private lemma mittagLefflerOne_rpow_eq_sub_integral {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Real.mittagLefflerOne α (t ^ α) =
      (1 / α) * Real.exp t - ∫ r in Ioi (0 : ℝ), Real.exp (-t * r) * posSpectralKernel α r := by
  let g : ℝ → ℝ := fun u ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * posSpectralKernel α r
  have hexp_lap : ∀ s : ℝ, 1 < s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * ((1 / α) * Real.exp u)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * ((1 / α) * Real.exp u)) = 1 / (α * (s - 1)) := by
    intro s hs1
    have hs1_pos : 0 < s - 1 := sub_pos.mpr hs1
    have hpt : ∀ u : ℝ, Real.exp (-s * u) * ((1 / α) * Real.exp u) =
        (1 / α) * Real.exp (-((s - 1) * u)) := fun u ↦ by
      rw [← mul_assoc, mul_comm (Real.exp (-s * u)) (1 / α), mul_assoc, ← Real.exp_add]
      congr 2; ring
    refine ⟨IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi hs1_pos).const_mul (1 / α))
      (fun u _ ↦ (hpt u).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hpt u, integral_const_mul,
      integral_exp_neg_mul_Ioi hs1_pos]
    field_simp [hα0.ne', hs1_pos.ne']
  have hbound : ∀ n : ℕ, |(1 : ℝ)| < ((2 : ℝ) + n) ^ α := fun n ↦ by
    rw [abs_one]; exact Real.one_lt_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hα0
  let diff : ℝ → ℝ := fun u ↦ (1 / α) * Real.exp u - Real.mittagLefflerOne α (u ^ α) - g u
  have hdiff_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-((2 : ℝ) * u)) • diff u) (Ioi 0) := by
    have h1 := (hexp_lap 2 (by norm_num)).1
    have h2 : IntegrableOn (fun u : ℝ ↦
        Real.exp (-(2 : ℝ) * u) * Real.mittagLefflerOne α (u ^ α)) (Ioi 0) := by
      simpa only [one_mul] using
        Real.integrableOn_exp_neg_mul_mittagLefflerOne (w := 1) hα0 (by norm_num)
          (by simpa using hbound 0)
    have h3 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(2 : ℝ) * u) * g u) (Ioi 0) :=
      (posSpectral_laplace_laplace hα0 hα1 (s := 2) (by norm_num)).1
    exact ((h1.sub h2).sub h3).congr_fun
      (fun _ _ ↦ by simp only [diff, Pi.sub_apply, smul_eq_mul, neg_mul]; ring) measurableSet_Ioi
  have hdiff_lap : ∀ n : ℕ,
      (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) • diff u) = 0 := fun n ↦ by
    have hs1 : 1 < (2 : ℝ) + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs0 : 0 < (2 : ℝ) + n := by linarith
    have h1 := hexp_lap ((2 : ℝ) + n) hs1
    have h2_int : IntegrableOn (fun u : ℝ ↦
        Real.exp (-((2 : ℝ) + n) * u) * Real.mittagLefflerOne α (u ^ α)) (Ioi 0) := by
      simpa only [one_mul] using
        Real.integrableOn_exp_neg_mul_mittagLefflerOne (w := 1) hα0 hs0 (hbound n)
    have h2_val : (∫ u in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * u) *
        Real.mittagLefflerOne α (u ^ α)) = ((2 : ℝ) + n) ^ (α - 1) / (((2 : ℝ) + n) ^ α - 1) := by
      simpa only [one_mul] using
        Real.integral_exp_neg_mul_mittagLefflerOne (w := 1) hα0 hs0 (hbound n)
    have h3 := posSpectral_laplace_laplace hα0 hα1 (s := (2 : ℝ) + n) hs1
    have h12_int : IntegrableOn (fun u : ℝ ↦
        Real.exp (-((2 : ℝ) + n) * u) * ((1 / α) * Real.exp u) -
          Real.exp (-((2 : ℝ) + n) * u) * Real.mittagLefflerOne α (u ^ α)) (Ioi 0) :=
      h1.1.sub h2_int
    have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) • diff u) =
        ∫ u in Ioi (0 : ℝ),
          ((Real.exp (-((2 : ℝ) + n) * u) * ((1 / α) * Real.exp u) -
            Real.exp (-((2 : ℝ) + n) * u) * Real.mittagLefflerOne α (u ^ α)) -
            Real.exp (-((2 : ℝ) + n) * u) * g u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        simp only [diff, smul_eq_mul, neg_mul]; ring
    rw [hcongr, integral_sub h12_int h3.1, integral_sub h1.1 h2_int, h1.2, h2_val, h3.2]
    ring
  have hae : (fun u : ℝ ↦ Real.mittagLefflerOne α (u ^ α)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun u : ℝ ↦ (1 / α) * Real.exp u - g u) := by
    filter_upwards [ae_eq_zero_of_laplace_eq_zero_nat hdiff_int hdiff_lap] with u hu
    simp only [diff, Pi.zero_apply] at hu; linarith
  have hcont_lhs : ContinuousOn (fun u : ℝ ↦ Real.mittagLefflerOne α (u ^ α)) (Ioi 0) :=
    (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ (1 / α) * Real.exp u - g u) (Ioi 0) :=
    (continuousOn_const.mul Real.continuous_exp.continuousOn).sub
      (continuousOn_posSpectralLaplace hα0 hα1)
  have heq := eq_of_continuousOn_Ioi_of_ae_eq hcont_lhs hcont_rhs hae ht
  linarith

/-- Positive-axis branch-cut integral representation of the one-parameter Mittag-Leffler function:
for $\alpha \in (0, 1)$ and $z > 0$,
$$E_\alpha(z) = \frac{1}{\alpha} \exp(z^{1/\alpha}) - \int_0^\infty G_\alpha(x, z)\,dx.$$ -/
theorem mittagLefflerOne_pos_eq_sub_integral {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    Real.mittagLefflerOne α z =
      (1 / α) * Real.exp (z ^ (1 / α)) - ∫ x in Set.Ioi 0, mlBranchKernel α x z := by
  set t : ℝ := z ^ (1 / α)
  have ht : 0 < t := Real.rpow_pos_of_pos hz _
  have htα : t ^ α = z := by rw [← Real.rpow_mul hz.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  obtain ⟨himg, hinj⟩ := rpow_image_and_injOn hα0 ht
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ (t * u) ^ α) (α * (t * r) ^ (α - 1) * t) (Ioi 0) r :=
    fun r hr ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ t * u) t r := by
        simpa using (hasDerivAt_id r).const_mul t
      exact ((Real.hasDerivAt_rpow_const (Or.inl (mul_pos ht (mem_Ioi.mp hr)).ne')).comp r
        hd1).hasDerivWithinAt
  have hcov : ∫ x in Ioi (0 : ℝ), mlBranchKernel α x z =
      ∫ r in Ioi (0 : ℝ), Real.exp (-t * r) * posSpectralKernel α r := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have htr0 : 0 < t * r := mul_pos ht hr0
    have hpow1 : ((t * r) ^ α) ^ (1 / α) = t * r := by
      rw [← Real.rpow_mul htr0.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    have h2α : ((t * r) ^ α) ^ 2 = z ^ 2 * r ^ (2 * α) := by
      rw [Real.mul_rpow ht.le hr0.le, mul_pow, htα,
        ← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr0.le]
      congr 2; ring
    have ht1 : t * t ^ (α - 1) = z := by
      rw [← htα, ← Real.rpow_one_add' ht.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
    have hden1 : r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1 ≠ 0 :=
      (posSpectralDenom_pos hα0 hα1 hr0).ne'
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos htr0 _)) ht)]
    rw [mlBranchKernel_def]
    dsimp only [posSpectralKernel]
    rw [hpow1, h2α, Real.mul_rpow ht.le hr0.le, Real.mul_rpow ht.le hr0.le, htα]
    have hden_eq : z ^ 2 * r ^ (2 * α) - 2 * (z * r ^ α) * z * Real.cos (Real.pi * α) + z ^ 2 =
        z ^ 2 * (r ^ (2 * α) - 2 * r ^ α * Real.cos (Real.pi * α) + 1) := by ring
    rw [hden_eq]
    have hmul_t : α * (t ^ (α - 1) * r ^ (α - 1)) * t = α * z * r ^ (α - 1) := by
      calc α * (t ^ (α - 1) * r ^ (α - 1)) * t
          = α * (t * t ^ (α - 1)) * r ^ (α - 1) := by ring
        _ = α * z * r ^ (α - 1) := by rw [ht1]
    rw [hmul_t, neg_mul]
    field_simp [hα0.ne', Real.pi_ne_zero, hz.ne', hden1]
  have hmain := mittagLefflerOne_rpow_eq_sub_integral hα0 hα1 ht
  rw [htα] at hmain
  rw [hmain, hcov]

end Papers.arxiv_2503_06783
