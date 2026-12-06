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

public import PaperLib.Analysis.SpecialFunctions.ComplexArcosh
public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2508_07939.ErrorFunctionLemmas
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Inverse Trigonometric and Inverse Hyperbolic Gaussian-Like Integrals of Type I

Formalizes Theorems 3.9–3.12 of `main.tex` (Section 3, "Gaussian Like
Integral of Type-I", `arXiv:2508.07939v1`) under standard Lean axioms, using `Complex.arcosh`
from `PaperLib.Analysis.SpecialFunctions.ComplexArcosh`.

## Source correspondence

* `integral_exp_neg_arcsin_sq` (Theorem 3.9)
* `integral_exp_neg_arccos_sq` (Theorem 3.10)
* `integrableOn_Ioi_exp_neg_arsinh_sq`, `integral_Ioi_exp_neg_arsinh_sq`
  (Theorem 3.11)
* `integrableOn_Ioi_exp_neg_arcosh_sq`, `integral_Ioi_exp_neg_arcosh_sq`
  (Theorem 3.12)

## Formalization notes

* `integral_Ioi_exp_neg_arcosh_sq` uses the principal complex branch `Complex.arcosh` from
  `PaperLib.Analysis.SpecialFunctions.ComplexArcosh`, matching the logarithmic branch formula
  used on `(0, 1)` in the source proof.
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
  exact integrableOn_congr_fun (fun x hx ↦ by rw [abs_of_pos (hf'_pos x hx)]) hs

private lemma integral_image_of_deriv_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : Set ℝ} {f f' : ℝ → ℝ} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf'_pos : ∀ x ∈ s, 0 < f' x)
    (hf : InjOn f s) (hst : f '' s = t) (g : ℝ → F) :
    ∫ x in t, g x = ∫ x in s, f' x • g (f x) := by
  rw [← hst, integral_image_eq_integral_abs_deriv_smul hs
    (fun x hx ↦ (hf' x hx).hasDerivWithinAt) hf g]
  exact setIntegral_congr_fun hs fun x hx ↦ by rw [abs_of_pos (hf'_pos x hx)]

private lemma integrable_exp_neg_add_sq (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x + c) ^ 2)) := by
  simpa [sub_neg_eq_add] using (integrable_exp_neg_mul_sq one_pos).comp_sub_right (-c)

private lemma integral_Ioi_exp_neg_add_sq (c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2) =
      Real.sqrt Real.pi / 2 * TauCeti.Real.erfc c := by
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2)) = _
  rw [← Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_add_sq c).integrableOn]
  have hpt : (fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-(t + c) ^ 2))) =
      fun t : ℝ ↦ Complex.exp (-((t : ℂ) + (c : ℂ)) ^ 2) := by
    ext t; change ((Real.exp (-(t + c) ^ 2) : ℝ) : ℂ) = _; push_cast; rfl
  rw [hpt, integral_Ioi_exp_neg_sq_add_const (c : ℂ), Complex.erfc_ofReal]; push_cast; rfl

private lemma exp_neg_sq_mul_exp_eq (x s : ℂ) (hs : s ^ 2 = -1) :
    Complex.exp (-x ^ 2) * Complex.exp (x * s) =
      Complex.exp (-1 / 4) * Complex.exp (-(x - s / 2) ^ 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  calc -x ^ 2 + x * s = -1 / 4 + -(x - s / 2) ^ 2 + (1 + s ^ 2) / 4 := by ring
    _ = -1 / 4 + -(x - s / 2) ^ 2 := by rw [hs]; ring

private lemma exp_sq_mul_exp_eq (x s : ℂ) (hs : s ^ 2 = -1) :
    Complex.exp (x ^ 2) * Complex.exp (x * s) =
      Complex.exp (1 / 4) * Complex.exp ((x + s / 2) ^ 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  calc x ^ 2 + x * s = 1 / 4 + (x + s / 2) ^ 2 - (1 + s ^ 2) / 4 := by ring
    _ = 1 / 4 + (x + s / 2) ^ 2 := by rw [hs]; ring

private lemma complex_sin_eq (t : ℝ) :
    Complex.sin (t : ℂ) =
      (Complex.exp ((t : ℂ) * (-Complex.I)) - Complex.exp ((t : ℂ) * Complex.I)) *
        Complex.I / 2 := by
  rw [Complex.sin]; ring_nf

private lemma exp_neg_sq_mul_cos_eq (t : ℝ) :
    Complex.ofRealCLM (Real.exp (-t ^ 2) * Real.cos t) =
      ((1 / 2 : ℂ) * Complex.exp (-1 / 4)) *
        (Complex.exp (-((t : ℂ) + (-Complex.I / 2)) ^ 2) +
          Complex.exp (-((t : ℂ) + Complex.I / 2) ^ 2)) := by
  change ((Real.exp (-t ^ 2) * Real.cos t : ℝ) : ℂ) = _
  have hcos : Complex.cos (t : ℂ) =
      (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp ((t : ℂ) * (-Complex.I))) / 2 := by
    rw [Complex.cos]; ring_nf
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_cos, hcos, mul_div_assoc', mul_add,
    exp_neg_sq_mul_exp_eq (t : ℂ) Complex.I Complex.I_sq,
    exp_neg_sq_mul_exp_eq (t : ℂ) (-Complex.I) (by rw [neg_sq, Complex.I_sq])]
  ring_nf

private lemma exp_neg_sq_mul_sin_eq (t : ℝ) :
    Complex.ofRealCLM (Real.exp (-t ^ 2) * Real.sin t) =
      (Complex.exp (-1 / 4) * Complex.I / 2) *
        (Complex.exp (-((t : ℂ) + Complex.I / 2) ^ 2) -
          Complex.exp (-((t : ℂ) + (-Complex.I / 2)) ^ 2)) := by
  change ((Real.exp (-t ^ 2) * Real.sin t : ℝ) : ℂ) = _
  have hmul : Complex.exp (-(t : ℂ) ^ 2) *
      ((Complex.exp ((t : ℂ) * (-Complex.I)) - Complex.exp ((t : ℂ) * Complex.I)) *
        Complex.I / 2) =
      (Complex.I / 2) * (Complex.exp (-(t : ℂ) ^ 2) * Complex.exp ((t : ℂ) * (-Complex.I)) -
        Complex.exp (-(t : ℂ) ^ 2) * Complex.exp ((t : ℂ) * Complex.I)) := by ring
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_sin, complex_sin_eq, hmul,
    exp_neg_sq_mul_exp_eq (t : ℂ) Complex.I Complex.I_sq,
    exp_neg_sq_mul_exp_eq (t : ℂ) (-Complex.I) (by rw [neg_sq, Complex.I_sq])]
  ring_nf

private lemma exp_sq_mul_sin_eq (t : ℝ) :
    Complex.ofRealCLM (Real.exp (t ^ 2) * Real.sin t) =
      (-Complex.I * Complex.exp (1 / 4) / 2) *
        (Complex.exp (((t : ℂ) + Complex.I / 2) ^ 2) -
          Complex.exp (((t : ℂ) + (-Complex.I / 2)) ^ 2)) := by
  change ((Real.exp (t ^ 2) * Real.sin t : ℝ) : ℂ) = _
  have hmul : Complex.exp ((t : ℂ) ^ 2) *
      ((Complex.exp ((t : ℂ) * (-Complex.I)) - Complex.exp ((t : ℂ) * Complex.I)) *
        Complex.I / 2) =
      (Complex.I / 2) * (Complex.exp ((t : ℂ) ^ 2) * Complex.exp ((t : ℂ) * (-Complex.I)) -
        Complex.exp ((t : ℂ) ^ 2) * Complex.exp ((t : ℂ) * Complex.I)) := by ring
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
    Complex.ofReal_sin, complex_sin_eq, hmul,
    exp_sq_mul_exp_eq (t : ℂ) Complex.I Complex.I_sq,
    exp_sq_mul_exp_eq (t : ℂ) (-Complex.I) (by rw [neg_sq, Complex.I_sq])]
  ring_nf

private lemma erf_pi_div_two_sub_I_div_two :
    Complex.erf ((Real.pi : ℂ) / 2 + (-Complex.I / 2)) =
      -Complex.I * Complex.erfi (1 / 2 + Complex.I * Real.pi / 2) := by
  rw [show (Real.pi : ℂ) / 2 + (-Complex.I / 2) =
    -(Complex.I * (1 / 2 + Complex.I * Real.pi / 2)) by ring_nf; rw [Complex.I_sq]; ring,
    erf_neg_eq, erf_I_mul_eq_I_mul_erfi]; ring

private lemma erf_pi_div_two_add_I_div_two :
    Complex.erf ((Real.pi : ℂ) / 2 + (Complex.I / 2)) =
      Complex.I * Complex.erfi (1 / 2 - Complex.I * Real.pi / 2) := by
  rw [show (Real.pi : ℂ) / 2 + (Complex.I / 2) =
    Complex.I * (1 / 2 - Complex.I * Real.pi / 2) by ring_nf; rw [Complex.I_sq]; ring,
    erf_I_mul_eq_I_mul_erfi]

private lemma intervalIntegral_comp_cos_arccos (h : ℝ → ℝ) (hh : Continuous h) :
    ∫ x in (0 : ℝ)..1, h (Real.arccos x) = ∫ t in (0 : ℝ)..(Real.pi / 2), h t * Real.sin t := by
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.cos) (f' := fun t : ℝ ↦ -Real.sin t)
    (g := fun x : ℝ ↦ h (Real.arccos x))
    (fun t _ ↦ Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn
    (hh.comp Real.continuous_arccos)
  simp only [Function.comp_def, Real.cos_zero, Real.cos_pi_div_two,
    intervalIntegral.integral_symm 0 1, mul_neg, intervalIntegral.integral_neg] at hcomp
  rw [show ∫ x in (0 : ℝ)..1, h (Real.arccos x) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), h (Real.arccos (Real.cos t)) * Real.sin t by linarith]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
  rw [Real.arccos_cos ht.1 (by linarith [ht.2, Real.pi_pos])]

private lemma ii_neg (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) + z) ^ 2)) volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) + z) ^ 2)).intervalIntegrable _ _

private lemma ii_pos (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (((t : ℂ) + z) ^ 2)) volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (((t : ℂ) + z) ^ 2)).intervalIntegrable _ _

/-! ### Inverse trigonometric Gaussian-like integrals -/

/-- Evaluation of the arcsine-Gaussian integral:
`∫ x in 0..1, exp (-(arcsin x) ^ 2)` in `ℂ`. -/
theorem integral_exp_neg_arcsin_sq :
    ((∫ x in (0 : ℝ)..1, Real.exp (-(Real.arcsin x) ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt Real.pi : ℂ) * Complex.exp (-1 / 4) / 4) *
        (Complex.erfc (Complex.I / 2) + Complex.erfc (-Complex.I / 2) +
          Complex.I *
            (Complex.erfi (1 / 2 - Complex.I * Real.pi / 2) -
              Complex.erfi (1 / 2 + Complex.I * Real.pi / 2) + 2 * Complex.I)) := by
  have hsub : ∫ x in (0 : ℝ)..1, Real.exp (-(Real.arcsin x) ^ 2) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-t ^ 2) * Real.cos t := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos) (g := fun x : ℝ ↦ Real.exp (-(Real.arcsin x) ^ 2))
      (fun t _ ↦ Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn (by fun_prop)
    rw [Real.sin_zero, Real.sin_pi_div_two] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    simp only [Function.comp_apply]
    rw [Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) ht.2]
  rw [hsub]
  change Complex.ofRealCLM (∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-t ^ 2) * Real.cos t) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-t ^ 2) * Real.cos t).intervalIntegrable 0 (Real.pi / 2))]
  simp_rw [exp_neg_sq_mul_cos_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ii_neg (-Complex.I / 2)) (ii_neg (Complex.I / 2)),
    integral_interval_exp_neg_sq_add_const 0 (Real.pi / 2) (-Complex.I / 2),
    integral_interval_exp_neg_sq_add_const 0 (Real.pi / 2) (Complex.I / 2)]
  push_cast
  rw [erf_pi_div_two_sub_I_div_two, erf_pi_div_two_add_I_div_two,
    zero_add, zero_add, Complex.erfc_def (Complex.I / 2), Complex.erfc_def (-Complex.I / 2)]
  have hi2sq : (2 : ℂ) * Complex.I * Complex.I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
  linear_combination -((Real.sqrt Real.pi : ℂ) * Complex.exp (-1 / 4) / 4) * hi2sq

/-- Evaluation of the arccosine-Gaussian integral:
`∫ x in 0..1, exp (-(arccos x) ^ 2)` in `ℂ`. -/
theorem integral_exp_neg_arccos_sq :
    ((∫ x in (0 : ℝ)..1, Real.exp (-(Real.arccos x) ^ 2) : ℝ) : ℂ) =
      -((Real.sqrt Real.pi : ℂ) * Complex.exp (-1 / 4) / 4) *
        (Complex.erfi (1 / 2 - Complex.I * Real.pi / 2) +
          Complex.erfi (1 / 2 + Complex.I * Real.pi / 2) - 2 * Complex.erfi (1 / 2)) := by
  rw [intervalIntegral_comp_cos_arccos (fun t : ℝ ↦ Real.exp (-t ^ 2)) (by fun_prop)]
  change Complex.ofRealCLM (∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (-t ^ 2) * Real.sin t) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-t ^ 2) * Real.sin t).intervalIntegrable 0 (Real.pi / 2))]
  simp_rw [exp_neg_sq_mul_sin_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ii_neg (Complex.I / 2)) (ii_neg (-Complex.I / 2)),
    integral_interval_exp_neg_sq_add_const 0 (Real.pi / 2) (Complex.I / 2),
    integral_interval_exp_neg_sq_add_const 0 (Real.pi / 2) (-Complex.I / 2)]
  push_cast
  rw [erf_pi_div_two_sub_I_div_two, erf_pi_div_two_add_I_div_two, zero_add, zero_add,
    show (-Complex.I / 2 : ℂ) = -(Complex.I * (1 / 2 : ℂ)) by ring, erf_neg_eq,
    show (Complex.I / 2 : ℂ) = Complex.I * (1 / 2 : ℂ) by ring, erf_I_mul_eq_I_mul_erfi]
  have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((Real.sqrt Real.pi : ℂ) * Complex.exp (-1 / 4) / 4 *
    (Complex.erfi (1 / 2 - Complex.I * Real.pi / 2) +
      Complex.erfi (1 / 2 + Complex.I * Real.pi / 2) - 2 * Complex.erfi (1 / 2))) * hsq

/-! ### Inverse hyperbolic Gaussian-like integrals -/

private lemma sinh_Ioi_image : Real.sinh '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.sinh_pos_iff.mpr hu,
    fun hx ↦ ⟨Real.arsinh x, by rwa [← Real.sinh_pos_iff, Real.sinh_arsinh], Real.sinh_arsinh x⟩⟩

private lemma exp_neg_sq_mul_exp_real (u s : ℝ) (hs : s ^ 2 = 1) :
    Real.exp (-u ^ 2) * Real.exp (u * s) = Real.exp (1 / 4) * Real.exp (-(u - s / 2) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  calc -u ^ 2 + u * s = 1 / 4 + -(u - s / 2) ^ 2 - (1 - s ^ 2) / 4 := by ring
    _ = 1 / 4 + -(u - s / 2) ^ 2 := by rw [hs]; ring

private lemma exp_neg_sq_mul_cosh_eq (u : ℝ) :
    Real.cosh u * Real.exp (-u ^ 2) = (1 / 2) * Real.exp (1 / 4) *
      (Real.exp (-(u + (-1 / 2)) ^ 2) + Real.exp (-(u + 1 / 2) ^ 2)) := by
  rw [Real.cosh_eq, show (Real.exp u + Real.exp (-u)) / 2 * Real.exp (-u ^ 2) = (1 / 2) *
    (Real.exp (-u ^ 2) * Real.exp (u * 1) + Real.exp (-u ^ 2) * Real.exp (u * (-1))) by ring_nf,
    exp_neg_sq_mul_exp_real u 1 (by norm_num), exp_neg_sq_mul_exp_real u (-1) (by norm_num)]
  ring_nf

private lemma exp_neg_sq_mul_sinh_eq (u : ℝ) :
    Real.sinh u * Real.exp (-u ^ 2) = (1 / 2) * Real.exp (1 / 4) *
      (Real.exp (-(u + (-1 / 2)) ^ 2) - Real.exp (-(u + 1 / 2) ^ 2)) := by
  rw [Real.sinh_eq, show (Real.exp u - Real.exp (-u)) / 2 * Real.exp (-u ^ 2) = (1 / 2) *
    (Real.exp (-u ^ 2) * Real.exp (u * 1) - Real.exp (-u ^ 2) * Real.exp (u * (-1))) by ring_nf,
    exp_neg_sq_mul_exp_real u 1 (by norm_num), exp_neg_sq_mul_exp_real u (-1) (by norm_num)]
  ring_nf

private lemma arsinh_sinh_pullback_congr :
    EqOn (fun u : ℝ ↦ Real.cosh u • Real.exp (-(Real.arsinh (Real.sinh u)) ^ 2))
      (fun u : ℝ ↦ (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(u + (-1 / 2)) ^ 2) + Real.exp (-(u + 1 / 2) ^ 2))) (Set.Ioi (0 : ℝ)) :=
  fun u _ ↦ by simp only [smul_eq_mul, Real.arsinh_sinh]; exact exp_neg_sq_mul_cosh_eq u

/-- Integrability of `x ↦ exp (-(arsinh x) ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_arsinh_sq :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(Real.arsinh x) ^ 2)) (Set.Ioi 0) := by
  rw [integrableOn_image_of_deriv_pos measurableSet_Ioi (fun u _ ↦ Real.hasDerivAt_sinh u)
    (fun u _ ↦ Real.cosh_pos u) Real.sinh_strictMono.injective.injOn sinh_Ioi_image,
    integrableOn_congr_fun arsinh_sinh_pullback_congr measurableSet_Ioi]
  exact (((integrable_exp_neg_add_sq (-1 / 2)).add
    (integrable_exp_neg_add_sq (1 / 2))).const_mul ((1 / 2) * Real.exp (1 / 4))).integrableOn

/-- Evaluation of the inverse hyperbolic sine Gaussian integral:
`∫ x in Set.Ioi 0, exp (-(arsinh x) ^ 2) = √π / 2 * exp (1 / 4)`. -/
theorem integral_Ioi_exp_neg_arsinh_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(Real.arsinh x) ^ 2) =
      Real.sqrt Real.pi / 2 * Real.exp (1 / 4) := by
  rw [integral_image_of_deriv_pos measurableSet_Ioi (fun u _ ↦ Real.hasDerivAt_sinh u)
    (fun u _ ↦ Real.cosh_pos u) Real.sinh_strictMono.injective.injOn sinh_Ioi_image,
    setIntegral_congr_fun measurableSet_Ioi arsinh_sinh_pullback_congr, integral_const_mul,
    integral_add (integrable_exp_neg_add_sq (-1 / 2)).integrableOn
      (integrable_exp_neg_add_sq (1 / 2)).integrableOn,
    integral_Ioi_exp_neg_add_sq (-1 / 2), integral_Ioi_exp_neg_add_sq (1 / 2)]
  have hsum : TauCeti.Real.erfc (-1 / 2) + TauCeti.Real.erfc (1 / 2) = 2 := by
    apply Complex.ofReal_injective; push_cast
    rw [← Complex.erfc_ofReal (-1 / 2), ← Complex.erfc_ofReal (1 / 2)]; push_cast
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, erfc_neg_eq]; ring
  rw [← mul_add, hsum]; ring

private lemma cosh_Ioi_image : Real.cosh '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.one_lt_cosh.mpr hu.ne', fun hx ↦ ⟨Real.arcosh x, ?_,
    Real.cosh_arcosh hx.le⟩⟩
  by_contra hle; push Not at hle
  have h0 : Real.arcosh x = 0 := le_antisymm hle (Real.arcosh_nonneg hx.le)
  linarith [show x = 1 by rw [← Real.cosh_arcosh hx.le, h0, Real.cosh_zero]]

private lemma cosh_injOn_Ioi : InjOn Real.cosh (Set.Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
  rw [← Real.arcosh_cosh (mem_Ioi.mp hu).le, ← Real.arcosh_cosh (mem_Ioi.mp hv).le, huv]

private lemma arcosh_cosh_pullback_congr :
    EqOn (fun u : ℝ ↦ Real.sinh u • Real.exp (-(Real.arcosh (Real.cosh u)) ^ 2))
      (fun u : ℝ ↦ (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(u + (-1 / 2)) ^ 2) - Real.exp (-(u + 1 / 2) ^ 2))) (Set.Ioi (0 : ℝ)) := by
  intro u hu; simp only [smul_eq_mul, Real.arcosh_cosh (mem_Ioi.mp hu).le]
  exact exp_neg_sq_mul_sinh_eq u

private lemma arcosh_Ioc_eqOn :
    EqOn (fun x : ℝ ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2))
      (fun x : ℝ ↦ Complex.ofRealCLM (Real.exp ((Real.arccos x) ^ 2))) (Set.Ioc 0 1) := by
  intro x hx; dsimp only; rw [Complex.arcosh_ofReal_of_mem_Icc (by linarith [hx.1]) hx.2]
  change _ = ((Real.exp ((Real.arccos x) ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_exp]; congr 1; rw [mul_pow, Complex.I_sq]; push_cast; ring

private lemma arcosh_Ioi_one_eqOn :
    EqOn (fun x : ℝ ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2))
      (fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-(Real.arcosh x) ^ 2))) (Set.Ioi 1) := by
  intro x hx; dsimp only; rw [Complex.arcosh_ofReal_of_one_le (mem_Ioi.mp hx).le]
  change _ = ((Real.exp (-(Real.arcosh x) ^ 2) : ℝ) : ℂ); push_cast; rfl

private lemma integrableOn_Ioc_exp_neg_arcosh_sq :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2)) (Set.Ioc 0 1) :=
  (Complex.ofRealCLM.continuous.comp (by fun_prop : Continuous fun x : ℝ ↦
    Real.exp ((Real.arccos x) ^ 2))).integrableOn_Ioc.congr_fun arcosh_Ioc_eqOn.symm
    measurableSet_Ioc

private lemma integrableOn_Ioi_one_exp_neg_arcosh_real :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(Real.arcosh x) ^ 2)) (Set.Ioi 1) := by
  rw [integrableOn_image_of_deriv_pos measurableSet_Ioi
    (fun u _ ↦ Real.hasDerivAt_cosh u) (fun u hu ↦ Real.sinh_pos_iff.mpr (mem_Ioi.mp hu))
    cosh_injOn_Ioi cosh_Ioi_image,
    integrableOn_congr_fun arcosh_cosh_pullback_congr measurableSet_Ioi]
  exact (((integrable_exp_neg_add_sq (-1 / 2)).sub
    (integrable_exp_neg_add_sq (1 / 2))).const_mul ((1 / 2) * Real.exp (1 / 4))).integrableOn

private lemma integrableOn_Ioi_one_exp_neg_arcosh_sq :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2)) (Set.Ioi 1) :=
  IntegrableOn.congr_fun
    (Complex.ofRealCLM.integrable_comp integrableOn_Ioi_one_exp_neg_arcosh_real)
    arcosh_Ioi_one_eqOn.symm measurableSet_Ioi

/-- Integrability of `x ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_arcosh_sq :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact integrableOn_Ioc_exp_neg_arcosh_sq.union integrableOn_Ioi_one_exp_neg_arcosh_sq

private lemma integral_Ioc_exp_neg_arcosh_sq :
    ∫ x in Set.Ioc (0 : ℝ) 1, Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2) =
      ((Real.sqrt Real.pi : ℂ) / 4) * Complex.exp (1 / 4) *
        (Complex.erf (1 / 2 - Complex.I * Real.pi / 2) +
          Complex.erf (1 / 2 + Complex.I * Real.pi / 2) - 2 * Complex.erf (1 / 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioc arcosh_Ioc_eqOn,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    Complex.ofRealCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun x : ℝ ↦
      Real.exp ((Real.arccos x) ^ 2)).intervalIntegrable 0 1),
    intervalIntegral_comp_cos_arccos (fun t : ℝ ↦ Real.exp (t ^ 2)) (by fun_prop)]
  change Complex.ofRealCLM (∫ t in (0 : ℝ)..(Real.pi / 2), Real.exp (t ^ 2) * Real.sin t) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (t ^ 2) * Real.sin t).intervalIntegrable 0 (Real.pi / 2))]
  simp_rw [exp_sq_mul_sin_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ii_pos (Complex.I / 2)) (ii_pos (-Complex.I / 2)),
    integral_interval_exp_sq_add_const 0 (Real.pi / 2) (Complex.I / 2),
    integral_interval_exp_sq_add_const 0 (Real.pi / 2) (-Complex.I / 2)]
  push_cast
  have hi_erfi : ∀ w : ℂ, -Complex.I * Complex.erfi w = Complex.erf (-Complex.I * w) := fun w ↦ by
    rw [show -Complex.I * w = -(Complex.I * w) by ring, erf_neg_eq, erf_I_mul_eq_I_mul_erfi]; ring
  have h2 : -Complex.I * Complex.erfi ((Real.pi : ℂ) / 2 + (Complex.I / 2)) =
      Complex.erf (1 / 2 - Complex.I * Real.pi / 2) := by
    rw [hi_erfi]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have h1 : Complex.I * Complex.erfi ((Real.pi : ℂ) / 2 + (-Complex.I / 2)) =
      Complex.erf (1 / 2 + Complex.I * Real.pi / 2) := by
    rw [← erf_I_mul_eq_I_mul_erfi]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  rw [zero_add, zero_add]
  have h02 : -Complex.I * Complex.erfi (Complex.I / 2) = Complex.erf (1 / 2) := by
    rw [hi_erfi, show -Complex.I * (Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring,
      Complex.I_mul_I]; norm_num
  have h01 : Complex.I * Complex.erfi (-Complex.I / 2) = Complex.erf (1 / 2) := by
    rw [← erf_I_mul_eq_I_mul_erfi, show Complex.I * (-Complex.I / 2) =
      -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]; norm_num
  linear_combination ((Real.sqrt Real.pi : ℂ) / 4) * Complex.exp (1 / 4) * (h2 + h1 - h02 - h01)

private lemma integral_Ioi_one_exp_neg_arcosh_sq :
    ∫ x in Set.Ioi (1 : ℝ), Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2) =
      ((Real.sqrt Real.pi : ℂ) / 4) * Complex.exp (1 / 4) * (2 * Complex.erf (1 / 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi arcosh_Ioi_one_eqOn,
    Complex.ofRealCLM.integral_comp_comm integrableOn_Ioi_one_exp_neg_arcosh_real,
    integral_image_of_deriv_pos measurableSet_Ioi (fun u _ ↦ Real.hasDerivAt_cosh u)
      (fun u hu ↦ Real.sinh_pos_iff.mpr (mem_Ioi.mp hu)) cosh_injOn_Ioi cosh_Ioi_image,
    setIntegral_congr_fun measurableSet_Ioi arcosh_cosh_pullback_congr, integral_const_mul,
    integral_sub (integrable_exp_neg_add_sq (-1 / 2)).integrableOn
      (integrable_exp_neg_add_sq (1 / 2)).integrableOn,
    integral_Ioi_exp_neg_add_sq (-1 / 2), integral_Ioi_exp_neg_add_sq (1 / 2)]
  change (((1 / 2) * Real.exp (1 / 4) * (Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (-1 / 2) -
    Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (1 / 2)) : ℝ) : ℂ) = _
  push_cast; rw [← Complex.erfc_ofReal (-1 / 2), ← Complex.erfc_ofReal (1 / 2)]; push_cast
  rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, erfc_neg_eq, Complex.erfc_def (1 / 2)]; ring

/-- Evaluation of the inverse hyperbolic cosine Gaussian integral using
principal complex `Complex.arcosh`:
`∫ x in Set.Ioi 0, Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2)`. -/
theorem integral_Ioi_exp_neg_arcosh_sq :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(Complex.arcosh (x : ℂ)) ^ 2) =
      ((Real.sqrt Real.pi : ℂ) / 4) * Complex.exp (1 / 4) *
        (Complex.erf (1 / 2 - Complex.I * Real.pi / 2) +
          Complex.erf (1 / 2 + Complex.I * Real.pi / 2)) := by
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩; linarith [hx1.2, mem_Ioi.mp hx2]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union hdisj measurableSet_Ioi integrableOn_Ioc_exp_neg_arcosh_sq
      integrableOn_Ioi_one_exp_neg_arcosh_sq,
    integral_Ioc_exp_neg_arcosh_sq, integral_Ioi_one_exp_neg_arcosh_sq]
  ring

end Papers.arxiv_2508_07939

end
