module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Pant, Hem Lal Dhungana, Sudip
   Rokaya, "An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of
   Type I and II", arXiv:2508.07939, https://arxiv.org/abs/2508.07939, DOI:
   https://doi.org/10.3126/jnms.v7i2.73105. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import PaperLib.Analysis.SpecialFunctions.InverseSecant
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Papers.arxiv_2508_07939.ErrorFunctionLemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian-Like Integrals of Type I

This module formalizes the logarithmic, Lambert $W$, trigonometric, and modified Bessel integral
results (Theorems 3.1–3.8 and Definition 3) from Section 3 ("Gaussian Like Integral of Type-I") of
Prakash Pant, Hem Lal Dhungana, and Sudip Rokaya, *An Analysis of the Generalized Gaussian Integrals
and Gaussian Like Integrals of Type I and II* (`arXiv:2508.07939v1`), under standard Lean axioms.

## Main declarations

* `integrableOn_Ioi_exp_neg_log_sq`, `integral_Ioi_exp_neg_log_sq`: integrability and evaluation
  $\int_0^\infty e^{-(\ln x)^2}\,dx = e^{1/4}\sqrt{\pi}$.
* `integrableOn_Ioi_exp_neg_lambertW_sq`, `integral_Ioi_exp_neg_lambertW_sq`: integrability and
  evaluation
  $\int_0^\infty e^{-W_0(x)^2}\,dx = e^{1/4}\bigl(\frac{3\sqrt{\pi}}{4} + \frac{e^{-1/4}}{2} -
  \frac{3\sqrt{\pi}}{4}\,\mathrm{erf}(-\frac{1}{2})\bigr)$.
* `integral_exp_neg_tan_sq`, `integral_exp_neg_cot_sq`: evaluations
  $\int_0^{\pi/2} e^{-\tan^2 x}\,dx = \int_0^{\pi/2} e^{-\cot^2 x}\,dx =
  \frac{e\pi}{2}\,\mathrm{erfc}(1)$.
* `integral_exp_neg_sec_sq`, `integral_exp_neg_real_sec_sq`, `integral_exp_neg_csc_sq`,
  `integral_exp_neg_real_csc_sq`: evaluations
  $\int_0^{\pi/2} e^{-\sec^2 x}\,dx = \int_0^{\pi/2} e^{-\csc^2 x}\,dx =
  \frac{\pi}{2}\,\mathrm{erfc}(1)$, in both reciprocal-trigonometric and canonical `Real.sec` /
  `Real.csc` forms.
* `besselI_int_integral_formula`, `real_besselI_int_integral_formula`: Schläfli/Parseval integral
  representations of complex and real integer-order modified Bessel functions $I_n$.
* `integral_exp_neg_sin_sq`, `integral_exp_neg_cos_sq`: evaluations
  $\int_0^{\pi/2} e^{-\sin^2 x}\,dx = \int_0^{\pi/2} e^{-\cos^2 x}\,dx =
  \frac{\pi}{2} e^{-1/2} I_0(\frac{1}{2})$.

## Source correspondence

* `main.tex` (Section 3, "Gaussian Like Integral of Type-I"):
  - Theorem 3.1: `integrableOn_Ioi_exp_neg_log_sq`, `integral_Ioi_exp_neg_log_sq`.
  - Theorem 3.2: `integrableOn_Ioi_exp_neg_lambertW_sq`, `integral_Ioi_exp_neg_lambertW_sq`.
  - Theorem 3.3: `integral_exp_neg_tan_sq`.
  - Theorem 3.4: `integral_exp_neg_cot_sq`.
  - Theorem 3.5: `integral_exp_neg_sec_sq`, `integral_exp_neg_real_sec_sq`.
  - Theorem 3.6: `integral_exp_neg_csc_sq`, `integral_exp_neg_real_csc_sq`.
  - Definition 3: `besselI_int_integral_formula`,
    `real_besselI_int_integral_formula`.
  - Theorem 3.7: `integral_exp_neg_sin_sq`.
  - Theorem 3.8: `integral_exp_neg_cos_sq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2508_07939

/-! ### Private change-of-variables and algebraic helpers -/

private lemma integrableOn_image_of_deriv_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : Set ℝ} {f f' : ℝ → ℝ} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ s, 0 < f' x)
    (hf : InjOn f s) (hst : f '' s = t) (g : ℝ → F) :
    IntegrableOn g t ↔ IntegrableOn (fun x ↦ f' x • g (f x)) s := by
  rw [← hst, integrableOn_image_iff_integrableOn_abs_deriv_smul hs
    (fun x hx ↦ (hf' x hx).hasDerivWithinAt) hf g]
  refine integrableOn_congr_fun (fun x hx ↦ ?_) hs
  rw [abs_of_pos (hf'_pos x hx)]

private lemma integral_image_of_deriv_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : Set ℝ} {f f' : ℝ → ℝ} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ s, 0 < f' x)
    (hf : InjOn f s) (hst : f '' s = t) (g : ℝ → F) :
    ∫ x in t, g x = ∫ x in s, f' x • g (f x) := by
  rw [← hst, integral_image_eq_integral_abs_deriv_smul hs
    (fun x hx ↦ (hf' x hx).hasDerivWithinAt) hf g]
  refine setIntegral_congr_fun hs fun x hx ↦ ?_
  rw [abs_of_pos (hf'_pos x hx)]

private lemma exp_sub_sq_eq (u : ℝ) :
    Real.exp u * Real.exp (-u ^ 2) = Real.exp (1 / 4) * Real.exp (-(u - 1 / 2) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_exp_neg_sub_sq (c : ℝ) :
    Integrable fun u : ℝ ↦ Real.exp (-(u - c) ^ 2) := by
  simpa using (integrable_exp_neg_mul_sq one_pos).comp_sub_right c

private lemma hasDerivAt_neg_inv_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(1 / c) * Real.exp (-c * s)) (Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  refine (h1.exp.const_mul (-(1 / c))).congr_deriv ?_
  field_simp [hc]

private lemma integrableOn_Ioi_exp_neg_mul_const {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    (Real.exp (-c * a) / c) a (fun b ↦ ?_) tendsto_id ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).integrableOn_Ioc
  · have hev : ∀ᶠ b in atTop,
        ∫ t in a..b, ‖Real.exp (-c * t)‖ = Real.exp (-c * a) / c - Real.exp (-c * b) / c := by
      filter_upwards [eventually_ge_atTop a] with b _
      have hcongr : ∫ t in a..b, ‖Real.exp (-c * t)‖ = ∫ t in a..b, Real.exp (-c * t) :=
        intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_neg_inv_mul_exp_neg_mul hc.ne' t)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).intervalIntegrable a b)]
      ring
    have htend0 : Tendsto (fun b : ℝ ↦ Real.exp (-c * b) / c) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).div_const c
    have htend : Tendsto (fun b : ℝ ↦ Real.exp (-c * a) / c - Real.exp (-c * b) / c)
        atTop (𝓝 (Real.exp (-c * a) / c)) := by
      simpa using tendsto_const_nhds.sub htend0
    exact htend.congr' (hev.mono fun _ h ↦ h.symm)

private lemma integral_Ioi_exp_neg_mul_const {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  have htendF : Tendsto (fun t : ℝ ↦ -(1 / c) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ -(1 / c) * Real.exp (-c * t))
        atTop (𝓝 (-(1 / c) * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul (-(1 / c))
    rwa [mul_zero] at ht0
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_neg_inv_mul_exp_neg_mul hc.ne' t)
    (integrableOn_Ioi_exp_neg_mul_const hc a) htendF
  simpa [neg_mul, div_eq_inv_mul] using hres

/-! ### Logarithmic and Lambert $W$ Gaussian-like integrals -/

/-- Integrability of `x ↦ exp (-(log x) ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_log_sq :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(Real.log x) ^ 2)) (Set.Ioi (0 : ℝ)) := by
  rw [integrableOn_image_of_deriv_pos MeasurableSet.univ
    (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ Real.exp_pos u)
    Real.exp_injective.injOn (Set.image_univ.trans Real.range_exp)]
  have hcongr : EqOn (fun u : ℝ ↦ Real.exp u • Real.exp (-(Real.log (Real.exp u)) ^ 2))
      (fun u : ℝ ↦ Real.exp (1 / 4) * Real.exp (-(u - 1 / 2) ^ 2)) Set.univ := by
    intro u _
    simp only [smul_eq_mul, Real.log_exp]
    exact exp_sub_sq_eq u
  rw [integrableOn_congr_fun hcongr MeasurableSet.univ, integrableOn_univ]
  exact (integrable_exp_neg_sub_sq (1 / 2)).const_mul (Real.exp (1 / 4))

/-- Evaluation of the log-Gaussian integral:
`∫ x in Set.Ioi 0, exp (-(log x) ^ 2) = exp (1 / 4) * √π`. -/
theorem integral_Ioi_exp_neg_log_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(Real.log x) ^ 2) =
      Real.exp (1 / 4) * Real.sqrt Real.pi := by
  rw [integral_image_of_deriv_pos MeasurableSet.univ
    (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ Real.exp_pos u)
    Real.exp_injective.injOn (Set.image_univ.trans Real.range_exp)]
  have hcongr : EqOn (fun u : ℝ ↦ Real.exp u • Real.exp (-(Real.log (Real.exp u)) ^ 2))
      (fun u : ℝ ↦ Real.exp (1 / 4) * Real.exp (-(u - 1 / 2) ^ 2)) Set.univ := by
    intro u _
    simp only [smul_eq_mul, Real.log_exp]
    exact exp_sub_sq_eq u
  rw [setIntegral_congr_fun MeasurableSet.univ hcongr, setIntegral_univ, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-u ^ 2)) (1 / 2)]
  simpa using congrArg (Real.exp (1 / 4) * ·) (integral_gaussian 1)

private lemma lambertW_subst_data :
    (∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((u + 1) * Real.exp u) u) ∧
    (∀ u ∈ Set.Ioi (0 : ℝ), 0 < (u + 1) * Real.exp u) ∧
    InjOn (fun t : ℝ ↦ t * Real.exp t) (Set.Ioi (0 : ℝ)) ∧
    (fun t : ℝ ↦ t * Real.exp t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  refine ⟨fun u _ ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩
  · exact ((hasDerivAt_id u).mul (Real.hasDerivAt_exp u)).congr_deriv (by simp; ring)
  · exact mul_pos (by linarith [mem_Ioi.mp hu]) (Real.exp_pos u)
  · dsimp only at huv
    have hu1 : -1 ≤ u := by linarith [mem_Ioi.mp hu]
    have hv1 : -1 ≤ v := by linarith [mem_Ioi.mp hv]
    rw [← Real.lambertW_mul_exp_self hu1, ← Real.lambertW_mul_exp_self hv1, huv]
  · ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hu (Real.exp_pos u)
    · intro hx
      have hx' : -Real.exp (-1) ≤ x :=
        le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hx.le
      exact ⟨Real.lambertW x, Real.lambertW_pos hx, Real.lambertW_mul_exp hx'⟩

private lemma lambertW_pullback_congr :
    EqOn (fun u : ℝ ↦ ((u + 1) * Real.exp u) • Real.exp (-(Real.lambertW (u * Real.exp u)) ^ 2))
      (fun u : ℝ ↦ Real.exp (1 / 4) *
        ((u - 1 / 2) * Real.exp (-(u - 1 / 2) ^ 2) +
          (3 / 2) * Real.exp (-(u - 1 / 2) ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hu1 : -1 ≤ u := by linarith [mem_Ioi.mp hu]
  simp only [smul_eq_mul, Real.lambertW_mul_exp_self hu1]
  calc
    (u + 1) * Real.exp u * Real.exp (-u ^ 2)
        = (u + 1) * (Real.exp u * Real.exp (-u ^ 2)) := by ring
    _ = (u + 1) * (Real.exp (1 / 4) * Real.exp (-(u - 1 / 2) ^ 2)) := by
        rw [exp_sub_sq_eq u]
    _ = Real.exp (1 / 4) *
          ((u - 1 / 2) * Real.exp (-(u - 1 / 2) ^ 2) +
            (3 / 2) * Real.exp (-(u - 1 / 2) ^ 2)) := by ring

private lemma integrable_mul_sub_exp_neg_sub_sq :
    Integrable fun u : ℝ ↦ (u - 1 / 2) * Real.exp (-(u - 1 / 2) ^ 2) := by
  simpa using (integrable_mul_exp_neg_mul_sq one_pos).comp_sub_right (1 / 2)

/-- Integrability of `x ↦ exp (-(lambertW x) ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_lambertW_sq :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(Real.lambertW x) ^ 2)) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨hd, hp, hinj, himg⟩ := lambertW_subst_data
  rw [integrableOn_image_of_deriv_pos measurableSet_Ioi hd hp hinj himg,
    integrableOn_congr_fun lambertW_pullback_congr measurableSet_Ioi]
  exact ((integrable_mul_sub_exp_neg_sub_sq.add
    ((integrable_exp_neg_sub_sq (1 / 2)).const_mul (3 / 2))).const_mul
    (Real.exp (1 / 4))).integrableOn

private lemma integral_Ioi_mul_sub_exp_neg_sub_sq :
    ∫ u in Set.Ioi (0 : ℝ), (u - 1 / 2) * Real.exp (-(u - 1 / 2) ^ 2) =
      Real.exp (-1 / 4) / 2 := by
  let F : ℝ → ℝ := fun u ↦ -(1 / 2) * Real.exp (-(u - 1 / 2) ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((u - 1 / 2) * Real.exp (-(u - 1 / 2) ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 1 / 2) ^ 2) (-2 * (u - 1 / 2)) u := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 u := by
        simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
      convert (hsub.pow 2).neg using 1
      ring
    refine (h1.exp.const_mul (-(1 / 2))).congr_deriv ?_
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsub : Tendsto (fun u : ℝ ↦ u - 1 / 2) atTop atTop := by
      convert tendsto_atTop_add_const_right atTop (-1 / 2 : ℝ) tendsto_id using 1
      ext u
      rw [id_eq]
      ring
    have hbot : Tendsto (fun u : ℝ ↦ -(u - 1 / 2) ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp hsub)
    have ht0 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-(u - 1 / 2) ^ 2))
        atTop (𝓝 (-(1 / 2 : ℝ) * 0)) :=
      (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / 2 : ℝ))
    rw [mul_zero] at ht0
    exact ht0
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv integrable_mul_sub_exp_neg_sub_sq.integrableOn htend
  have h0 : 0 - F 0 = Real.exp (-1 / 4) / 2 := by
    simp only [F]
    have hpow : -(0 - 1 / 2 : ℝ) ^ 2 = -1 / 4 := by norm_num
    rw [hpow]
    ring
  exact hres.trans h0

private lemma integral_Ioi_exp_neg_sub_one_half_sq :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u - 1 / 2) ^ 2) =
      (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erf (-1 / 2)) := by
  have himg : (fun t : ℝ ↦ t + 1 / 2) '' Set.Ioi (-1 / 2 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      linarith
    · intro hu
      exact ⟨u - 1 / 2, by linarith, by ring⟩
  rw [integral_image_of_deriv_pos measurableSet_Ioi
    (fun t _ ↦ by simpa using (hasDerivAt_id t).add_const (1 / 2 : ℝ))
    (fun _ _ ↦ zero_lt_one) (add_left_injective (1 / 2)).injOn himg]
  have hcongr : EqOn (fun t : ℝ ↦ (1 : ℝ) • Real.exp (-((t + 1 / 2) - 1 / 2) ^ 2))
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi (-1 / 2 : ℝ)) := by
    intro t _
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, real_integral_Ioi_exp_neg_sq_eq_erfc (-1 / 2),
    TauCeti.Real.erfc_def (-1 / 2)]

/-- Evaluation of the Lambert $W$ Gaussian-like integral:
`∫ x in Set.Ioi 0, exp (-(lambertW x) ^ 2) =
  exp (1 / 4) * (3 * √π / 4 + exp (-1 / 4) / 2 - 3 * √π / 4 * erf (-1 / 2))`. -/
theorem integral_Ioi_exp_neg_lambertW_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(Real.lambertW x) ^ 2) =
      Real.exp (1 / 4) *
        (3 * Real.sqrt Real.pi / 4 + Real.exp (-1 / 4) / 2 -
          3 * Real.sqrt Real.pi / 4 * TauCeti.Real.erf (-1 / 2)) := by
  obtain ⟨hd, hp, hinj, himg⟩ := lambertW_subst_data
  rw [integral_image_of_deriv_pos measurableSet_Ioi hd hp hinj himg,
    setIntegral_congr_fun measurableSet_Ioi lambertW_pullback_congr, integral_const_mul,
    integral_add integrable_mul_sub_exp_neg_sub_sq.integrableOn
      ((integrable_exp_neg_sub_sq (1 / 2)).const_mul (3 / 2)).integrableOn,
    integral_const_mul, integral_Ioi_mul_sub_exp_neg_sub_sq,
    integral_Ioi_exp_neg_sub_one_half_sq]
  ring

/-! ### Trigonometric Gaussian-like integrals and modified Bessel representation -/

private lemma integrable_tan_fubini_prod :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(1 + p.1 ^ 2) * p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-(1 + p.1 ^ 2) * p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(1 + p.1 ^ 2) * p.2)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hinner : ∀ u : ℝ,
      ∫ t in Set.Ioi (1 : ℝ), ‖Real.exp (-(1 + u ^ 2) * t)‖ =
        Real.exp (-(1 + u ^ 2)) / (1 + u ^ 2) := by
    intro u
    have hcongr : EqOn (fun t : ℝ ↦ ‖Real.exp (-(1 + u ^ 2) * t)‖)
        (fun t : ℝ ↦ Real.exp (-(1 + u ^ 2) * t)) (Set.Ioi (1 : ℝ)) :=
      fun t _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_exp_neg_mul_const (by positivity : 0 < 1 + u ^ 2) 1, mul_one]
  refine ⟨Eventually.of_forall fun u ↦ by
      change IntegrableOn (fun t ↦ Real.exp (-(1 + u ^ 2) * t)) (Set.Ioi 1) volume
      exact integrableOn_Ioi_exp_neg_mul_const (by positivity : 0 < 1 + u ^ 2) 1,
    (integrable_exp_neg_mul_sq one_pos).integrableOn.mono' ?_ (Eventually.of_forall fun u ↦ ?_)⟩
  · simp_rw [hinner]
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun u ↦ by positivity)).aestronglyMeasurable
  · rw [hinner u, Real.norm_of_nonneg (by positivity)]
    have h1 : Real.exp (-(1 + u ^ 2)) ≤ Real.exp (-u ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
    simpa using div_le_div₀ (Real.exp_pos _).le h1 zero_lt_one h2

private lemma integral_Ioi_exp_neg_div_sqrt :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / Real.sqrt t =
      Real.sqrt Real.pi * TauCeti.Real.erfc 1 := by
  have himg : (fun s : ℝ ↦ s ^ 2) '' Set.Ioi (1 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact one_lt_pow₀ hs two_ne_zero
    · intro ht
      exact ⟨Real.sqrt t, Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < t),
        Real.sq_sqrt (zero_le_one.trans ht.le)⟩
  have hinj : InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ioi (1 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ hsq
    have hs1 : 0 ≤ s₁ := zero_le_one.trans (mem_Ioi.mp hs₁).le
    have hs2 : 0 ≤ s₂ := zero_le_one.trans (mem_Ioi.mp hs₂).le
    exact (sq_eq_sq₀ hs1 hs2).mp hsq
  have hderiv : ∀ s ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s :=
    fun s _ ↦ by simpa using hasDerivAt_pow 2 s
  have hpos : ∀ s ∈ Set.Ioi (1 : ℝ), 0 < 2 * s := fun s hs ↦ by linarith [mem_Ioi.mp hs]
  rw [integral_image_of_deriv_pos measurableSet_Ioi hderiv hpos hinj himg]
  have hcongr : EqOn (fun s : ℝ ↦ (2 * s) • (Real.exp (-s ^ 2) / Real.sqrt (s ^ 2)))
      (fun s : ℝ ↦ 2 * Real.exp (-s ^ 2)) (Set.Ioi (1 : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans (mem_Ioi.mp hs)
    simp only [smul_eq_mul, Real.sqrt_sq hs_pos.le]
    field_simp [hs_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    real_integral_Ioi_exp_neg_sq_eq_erfc 1]
  ring

/-- Evaluation of the tangent-Gaussian integral:
`∫ x in 0..(π / 2), exp (-(tan x) ^ 2) = exp 1 * π / 2 * erfc 1`. -/
theorem integral_exp_neg_tan_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.tan x) ^ 2) =
      Real.exp 1 * Real.pi / 2 * TauCeti.Real.erfc 1 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, integral_Ioc_eq_integral_Ioo]
  have himg : Real.arctan '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.arctan_pos.mpr hu, Real.arctan_lt_pi_div_two u⟩
    · rintro ⟨hx0, hxpi⟩
      refine ⟨Real.tan x, Real.tan_pos_of_pos_of_lt_pi_div_two hx0 hxpi, ?_⟩
      exact Real.arctan_tan (by linarith [Real.pi_pos, hx0]) hxpi
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u :=
    fun u _ ↦ Real.hasDerivAt_arctan u
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < (1 : ℝ) / (1 + u ^ 2) :=
    fun u _ ↦ by positivity
  rw [integral_image_of_deriv_pos measurableSet_Ioi hderiv hpos Real.arctan_injective.injOn himg]
  have hcongr1 : EqOn (fun u : ℝ ↦ (1 / (1 + u ^ 2)) • Real.exp (-(Real.tan (Real.arctan u)) ^ 2))
      (fun u : ℝ ↦ Real.exp 1 * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(1 + u ^ 2) * t))
      (Set.Ioi (0 : ℝ)) := by
    intro u _
    have hu : 0 < 1 + u ^ 2 := by positivity
    simp only [smul_eq_mul, Real.tan_arctan]
    rw [integral_Ioi_exp_neg_mul_const hu 1, mul_one, ← mul_div_assoc, ← Real.exp_add]
    have hexp : (1 : ℝ) + -(1 + u ^ 2) = -u ^ 2 := by ring
    rw [hexp, one_div, div_eq_inv_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr1, integral_const_mul,
    integral_integral_swap integrable_tan_fubini_prod]
  have hcongr2 : EqOn (fun t : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + u ^ 2) * t))
      (fun t : ℝ ↦ (Real.sqrt Real.pi / 2) * (Real.exp (-t) / Real.sqrt t))
      (Set.Ioi (1 : ℝ)) := by
    intro t ht
    have hpt : ∀ u : ℝ, Real.exp (-(1 + u ^ 2) * t) = Real.exp (-t) * Real.exp (-t * u ^ 2) := by
      intro u
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hpt, integral_const_mul, integral_gaussian_Ioi t,
      Real.sqrt_div Real.pi_pos.le t]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul,
    integral_Ioi_exp_neg_div_sqrt]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc
    Real.exp 1 * ((Real.sqrt Real.pi / 2) * (Real.sqrt Real.pi * TauCeti.Real.erfc 1))
        = Real.exp 1 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 * TauCeti.Real.erfc 1 := by ring
    _ = Real.exp 1 * Real.pi / 2 * TauCeti.Real.erfc 1 := by rw [hpi_sq]

/-- Evaluation of the cotangent-Gaussian integral via King's reflection property:
`∫ x in 0..(π / 2), exp (-(cot x) ^ 2) = exp 1 * π / 2 * erfc 1`. -/
theorem integral_exp_neg_cot_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.cot x) ^ 2) =
      Real.exp 1 * Real.pi / 2 * TauCeti.Real.erfc 1 := by
  have hcot : ∀ x : ℝ, Real.cot (Real.pi / 2 - x) = Real.tan x := fun x ↦ by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.tan_eq_sin_div_cos]
  rw [king_property_integral (fun x : ℝ ↦ Real.exp (-(Real.cot x) ^ 2)) 0 (Real.pi / 2)]
  simp_rw [zero_add, hcot]
  exact integral_exp_neg_tan_sq

/-- Evaluation of the secant-Gaussian integral:
`∫ x in 0..(π / 2), exp (-(cos x)⁻¹ ^ 2) = π / 2 * erfc 1`. -/
theorem integral_exp_neg_sec_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.cos x)⁻¹ ^ 2) =
      Real.pi / 2 * TauCeti.Real.erfc 1 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(Real.cos x)⁻¹ ^ 2))
      (fun x : ℝ ↦ Real.exp (-1) * Real.exp (-(Real.tan x) ^ 2))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro x hx
    dsimp only
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'
    have hsec : (Real.cos x)⁻¹ ^ 2 = 1 + (Real.tan x) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hid : (Real.sin x) ^ 2 + (Real.cos x) ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      field_simp [hcos]
      linarith
    rw [hsec, show -(1 + (Real.tan x) ^ 2) = -1 + -(Real.tan x) ^ 2 by ring, Real.exp_add]
  rw [intervalIntegral.integral_of_le hpi2, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi2,
    integral_exp_neg_tan_sq]
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-1) * (Real.exp 1 * Real.pi / 2 * TauCeti.Real.erfc 1)
        = (Real.exp (-1) * Real.exp 1) * (Real.pi / 2 * TauCeti.Real.erfc 1) := by ring
    _ = Real.pi / 2 * TauCeti.Real.erfc 1 := by rw [hexp, one_mul]

/-- Evaluation of the secant-Gaussian integral in terms of `Real.sec`:
`∫ x in 0..(π / 2), exp (-(Real.sec x) ^ 2) = π / 2 * erfc 1`. -/
theorem integral_exp_neg_real_sec_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.sec x) ^ 2) =
      Real.pi / 2 * TauCeti.Real.erfc 1 := by
  simp_rw [Real.sec_def]
  exact integral_exp_neg_sec_sq

/-- Evaluation of the cosecant-Gaussian integral via King's reflection property:
`∫ x in 0..(π / 2), exp (-(sin x)⁻¹ ^ 2) = π / 2 * erfc 1`. -/
theorem integral_exp_neg_csc_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.sin x)⁻¹ ^ 2) =
      Real.pi / 2 * TauCeti.Real.erfc 1 := by
  rw [king_property_integral (fun x : ℝ ↦ Real.exp (-(Real.sin x)⁻¹ ^ 2)) 0 (Real.pi / 2)]
  simp_rw [zero_add, Real.sin_pi_div_two_sub]
  exact integral_exp_neg_sec_sq

/-- Evaluation of the cosecant-Gaussian integral in terms of `Real.csc`:
`∫ x in 0..(π / 2), exp (-(Real.csc x) ^ 2) = π / 2 * erfc 1`. -/
theorem integral_exp_neg_real_csc_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.csc x) ^ 2) =
      Real.pi / 2 * TauCeti.Real.erfc 1 := by
  simp_rw [Real.csc_def]
  exact integral_exp_neg_csc_sq

/-- Integral representation of the integer-order complex modified Bessel function of the first kind:
for `n : ℤ` and `z : ℂ` (strictly generalizing the `0 < z.re` hypothesis),
`I_n(z) = (1 / π) * ∫ θ in 0..π, exp (z * cos θ) * cos (n * θ)`. -/
theorem besselI_int_integral_formula (n : ℤ) (z : ℂ) :
    Complex.besselI (n : ℂ) z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (z * Real.cos θ) * Complex.cos (n * θ) := by
  rw [Complex.besselI_int_eq_integral n z]
  simp_rw [← Complex.ofReal_cos]

/-- Integral representation of the integer-order real modified Bessel function of the first kind:
`I_n(x) = (1 / π) * ∫ θ in 0..π, exp (x * cos θ) * cos (n * θ)`. -/
theorem real_besselI_int_integral_formula (n : ℤ) (x : ℝ) :
    Real.besselI n x = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos (n * θ) :=
  Real.besselI_int_eq_integral n x

/-- Evaluation of the sine-Gaussian integral:
`∫ x in 0..(π / 2), exp (-(sin x) ^ 2) = π / 2 * exp (-1 / 2) * besselI 0 (1 / 2)`. -/
theorem integral_exp_neg_sin_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.sin x) ^ 2) =
      Real.pi / 2 * Real.exp (-1 / 2) * Real.besselI 0 (1 / 2) := by
  have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.sin x) ^ 2) =
      Real.exp (-1 / 2) * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (1 / 2 * Real.cos (2 * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.sin_sq_eq_half_sub, ← Real.exp_add]
    congr 1
    ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.exp (1 / 2 * Real.cos θ)) (by norm_num : (2 : ℝ) ≠ 0)]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [mul_zero, hpi]
  have hbessel := real_besselI_int_integral_formula 0 (1 / 2)
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
  have hint : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (1 / 2 * Real.cos θ) =
      Real.pi * Real.besselI 0 (1 / 2) := by
    rw [hbessel]
    field_simp [Real.pi_ne_zero]
  rw [hint, smul_eq_mul]
  ring

/-- Evaluation of the cosine-Gaussian integral via King's reflection property:
`∫ x in 0..(π / 2), exp (-(cos x) ^ 2) = π / 2 * exp (-1 / 2) * besselI 0 (1 / 2)`. -/
theorem integral_exp_neg_cos_sq :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(Real.cos x) ^ 2) =
      Real.pi / 2 * Real.exp (-1 / 2) * Real.besselI 0 (1 / 2) := by
  rw [king_property_integral (fun x : ℝ ↦ Real.exp (-(Real.cos x) ^ 2)) 0 (Real.pi / 2)]
  simp_rw [zero_add, Real.cos_pi_div_two_sub]
  exact integral_exp_neg_sin_sq

end Papers.arxiv_2508_07939

end
