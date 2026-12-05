/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.CrossingInequalities
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
import PaperLib.InformationTheory.Renyi.LogConcave
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Moments, Tail Decay, and Crossing Utilities for Centered Log-Concave Variables

This module establishes the foundational moment and regularity properties of centered log-concave
real-valued random variables and densities needed for the two-sided exponential reduction:
pointwise exponential tail decay of the open-support density representative, finiteness and
integrability of `|X|^p` for `p > -1` and `log |X|`, positivity of `E|X|`, scaling and reflection
invariance of `measureLpNorm`, a reflected single-crossing lemma on `(-∞, 0)`, and the smooth
oscillating counterexample to finite sign-change patterns on compact subintervals.

## Main declarations

- **Open-support log-concave density & tail decay**: `openSupportDensity`,
  `exists_exp_decay_openSupportDensity`, `exists_openSupportDensity_of_isLogConcave`.
- **Moment integrability & non-degeneracy**: `integrable_abs_rpow_mul_openSupportDensity`,
  `integrable_log_abs_mul_openSupportDensity`, `integrable_abs_rpow_of_isLogConcave`,
  `integrable_log_abs_of_isLogConcave`, `integral_abs_pos_of_isLogConcave`.
- **Scaling, reflection, and crossing utilities**: `measureLpNorm_map_const_mul_ne_zero`,
  `measureLpNorm_map_const_mul_zero`, `measureLpNorm_map_const_mul_of_isLogConcave`,
  `measureLpNorm_map_neg`, `not_hasWeakSignChangesOnIoi_neg_le_one_of_integral_eq_zero`,
  `exists_smooth_no_finite_signChanges_on_Icc`.

## Source correspondence

- `simplex-slicing.tex`, Section 1.2 (lines 200–205) and Section 2.2
  (Remark at lines 324–326 and reflected Lemma `\label{lm:simple-crossings}` at line 328).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Open-Support Log-Concave Density and Pointwise Exponential Tail Decay -/

/-- Canonical open-support representative `(interior (Function.support f)).indicator f` of a
probability density `f : ℝ → ℝ`. For a centered log-concave density, this representative agrees
Lebesgue-a.e. with `f`, is continuous on its open convex support `interior (Function.support f)`
(which contains `0`), and satisfies a pointwise exponential tail bound everywhere on `ℝ`. -/
def openSupportDensity (f : ℝ → ℝ) : ℝ → ℝ :=
  (interior (Function.support f)).indicator f

theorem openSupportDensity_def (f : ℝ → ℝ) :
    openSupportDensity f = (interior (Function.support f)).indicator f := rfl

section OpenSupport

variable {f : ℝ → ℝ}

theorem openSupportDensity_ae_eq (hlc : IsLogConcaveDensity f) :
    openSupportDensity f =ᵐ[volume] f :=
  hlc.indicator_interior_support_ae_eq

theorem isLogConcaveDensity_openSupportDensity (hlc : IsLogConcaveDensity f) :
    IsLogConcaveDensity (openSupportDensity f) :=
  hlc.indicator_interior_support

theorem isCenteredDensity_openSupportDensity (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    IsCenteredDensity (openSupportDensity f) :=
  hcent.indicator_interior_support hlc

theorem zero_mem_support_openSupportDensity (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    (0 : ℝ) ∈ Function.support (openSupportDensity f) := by
  rw [Function.mem_support, ne_eq, openSupportDensity_def,
    indicator_of_mem (hlc.zero_mem_interior_support_of_isCentered hcent)]
  exact (hlc.pos_at_zero_of_isCentered hcent).ne'

theorem support_openSupportDensity_eq (f : ℝ → ℝ) :
    Function.support (openSupportDensity f) = interior (Function.support f) := by
  ext x
  by_cases hx : x ∈ interior (Function.support f)
  · rw [Function.mem_support, openSupportDensity_def, indicator_of_mem hx]
    exact iff_of_true (Function.mem_support.mp (interior_subset hx)) hx
  · rw [Function.mem_support, openSupportDensity_def, indicator_of_notMem hx]
    exact iff_of_false (not_not.mpr rfl) hx

theorem openSupportDensity_nonneg (hlc : IsLogConcaveDensity f) (x : ℝ) :
    0 ≤ openSupportDensity f x :=
  (isLogConcaveDensity_openSupportDensity hlc).isProbabilityDensity.nonneg x

theorem openSupportDensity_pos_of_mem (hlc : IsLogConcaveDensity f) {x : ℝ}
    (hx : x ∈ interior (Function.support f)) :
    0 < openSupportDensity f x := by
  have hx' : x ∈ Function.support (openSupportDensity f) :=
    (support_openSupportDensity_eq f).symm ▸ hx
  exact lt_of_le_of_ne (openSupportDensity_nonneg hlc x) (Function.mem_support.mp hx').symm

theorem openSupportDensity_zero_of_notMem {x : ℝ} (hx : x ∉ interior (Function.support f)) :
    openSupportDensity f x = 0 := by
  rw [openSupportDensity_def, indicator_of_notMem hx]

theorem openSupportDensity_zero_eq (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) :
    openSupportDensity f 0 = f 0 := by
  rw [openSupportDensity_def, indicator_of_mem (hlc.zero_mem_interior_support_of_isCentered hcent)]

theorem openSupportDensity_pos_at_zero (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    0 < openSupportDensity f 0 :=
  openSupportDensity_zero_eq hcent hlc ▸ hlc.pos_at_zero_of_isCentered hcent

theorem continuousOn_openSupportDensity (hlc : IsLogConcaveDensity f) :
    ContinuousOn (openSupportDensity f) (interior (Function.support f)) := by
  refine hlc.continuousOn_interior_support.congr fun x hx ↦ ?_
  rw [openSupportDensity_def, indicator_of_mem hx]

theorem continuousAt_openSupportDensity (hlc : IsLogConcaveDensity f) {x : ℝ}
    (hx : x ∈ interior (Function.support f)) :
    ContinuousAt (openSupportDensity f) x :=
  (continuousOn_openSupportDensity hlc).continuousAt (isOpen_interior.mem_nhds hx)

theorem convex_support_openSupportDensity (hlc : IsLogConcaveDensity f) :
    Convex ℝ (Function.support (openSupportDensity f)) :=
  (support_openSupportDensity_eq f) ▸ hlc.convex_support.interior

theorem concaveOn_log_openSupportDensity (hlc : IsLogConcaveDensity f) :
    ConcaveOn ℝ (Function.support (openSupportDensity f))
      (Real.log ∘ openSupportDensity f) :=
  (isLogConcaveDensity_iff_concaveOn_log.mp (isLogConcaveDensity_openSupportDensity hlc)).2.2

/-- Every log-concave open-support density admits a pointwise exponential decay bound
`openSupportDensity f x ≤ A * Real.exp (-B * |x|)` for all `x : ℝ` with constants `A > 0`
and `B > 0`. -/
theorem exists_exp_decay_openSupportDensity (hlc : IsLogConcaveDensity f) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ x : ℝ, openSupportDensity f x ≤ A * Real.exp (-B * |x|) := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (openSupportDensity f x))
  have hμ_lc : IsLogConcaveMeasure μ :=
    (isLogConcaveDensity_openSupportDensity hlc).isLogConcaveMeasure_withDensity
  obtain ⟨x₀, A₀, B, hA₀, hB, hpt⟩ :=
    IsLogConcaveMeasure.exists_exp_decay_density hμ_lc.isProbabilityMeasure
      (isLogConcaveDensity_openSupportDensity hlc).logConcave rfl
  refine ⟨A₀ * Real.exp (B * |x₀|), B, mul_pos hA₀ (Real.exp_pos _), hB, fun x ↦ ?_⟩
  have hle_x₀ : openSupportDensity f x ≤ A₀ * Real.exp (-B * ‖x - x₀‖) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_pos hA₀ (Real.exp_pos _)).le).mp (hpt x)
  have htri : |x| - |x₀| ≤ ‖x - x₀‖ := by
    simpa [Real.norm_eq_abs] using abs_sub_abs_le_abs_sub x x₀
  have hexp : Real.exp (-B * ‖x - x₀‖) ≤ Real.exp (B * |x₀|) * Real.exp (-B * |x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc openSupportDensity f x
      ≤ A₀ * Real.exp (-B * ‖x - x₀‖) := hle_x₀
    _ ≤ A₀ * (Real.exp (B * |x₀|) * Real.exp (-B * |x|)) :=
        mul_le_mul_of_nonneg_left hexp hA₀.le
    _ = A₀ * Real.exp (B * |x₀|) * Real.exp (-B * |x|) := by ring

end OpenSupport

/-! ### Section 2: Moment Integrability and Positivity of `E|X|` -/

private lemma integrable_abs_pow_nat_mul_exp_neg (n : ℕ) {B : ℝ} (hB : 0 < B) :
    Integrable (fun x : ℝ ↦ |x| ^ n * Real.exp (-B * |x|)) := by
  have hB2 : 0 < B / 2 := half_pos hB
  have hIoi_base : IntegrableOn (fun x : ℝ ↦ Real.exp (-(B / 2) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hB2) 0
  have hIic_base : IntegrableOn (fun x : ℝ ↦ Real.exp (-(B / 2) * (-x))) (Iic 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(B / 2) * (-x))) (Iio 0) := by
      have himg : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ Real.exp (-(B / 2) * x))
        (s := Ioi 0)
      change IntegrableOn (fun x : ℝ ↦ Real.exp (-(B / 2) * (-x))) (Neg.neg ⁻¹' Ioi 0) volume ↔
        IntegrableOn (fun x : ℝ ↦ Real.exp (-(B / 2) * x)) (Ioi 0) volume at hmp
      rw [himg] at hmp
      exact hmp.mpr hIoi_base
    exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(B / 2) * |x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIic_base.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx]) measurableSet_Iic).union
      (hIoi_base.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi)
  let C : ℝ := (Nat.factorial n : ℝ) * (B / 2)⁻¹ ^ n
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ n * Real.exp (-B * |x|)) volume :=
    (by fun_prop : Measurable (fun x : ℝ ↦ |x| ^ n * Real.exp (-B * |x|))).aestronglyMeasurable
  refine (hbase.const_mul C).mono hmeas (ae_of_all volume fun x ↦ ?_)
  have hnn : 0 ≤ |x| ^ n * Real.exp (-B * |x|) :=
    mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  have hpow : (B / 2 * |x|) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (B / 2 * |x|) :=
    Real.pow_div_factorial_le_exp (B / 2 * |x|) (by positivity) n
  have hpow_le : |x| ^ n ≤ C * Real.exp (B / 2 * |x|) := by
    have hfac : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : (B / 2) ^ n * |x| ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (B / 2 * |x|) := by
      rw [← mul_pow]
      exact (div_le_iff₀' hfac).mp hpow
    have h2 : |x| ^ n ≤ ((Nat.factorial n : ℝ) * Real.exp (B / 2 * |x|)) / (B / 2) ^ n :=
      (le_div_iff₀' (pow_pos hB2 n)).mpr h1
    calc |x| ^ n
        ≤ ((Nat.factorial n : ℝ) * Real.exp (B / 2 * |x|)) / (B / 2) ^ n := h2
      _ = C * Real.exp (B / 2 * |x|) := by
          dsimp only [C]
          rw [div_eq_mul_inv, inv_pow]
          ring
  calc |x| ^ n * Real.exp (-B * |x|)
      ≤ (C * Real.exp (B / 2 * |x|)) * Real.exp (-B * |x|) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = C * (Real.exp (B / 2 * |x|) * Real.exp (-B * |x|)) := by ring
    _ = C * Real.exp (-(B / 2) * |x|) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- For every log-concave density `f` and `p > -1`, `|x| ^ p * openSupportDensity f x` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_rpow_mul_openSupportDensity {f : ℝ → ℝ} (hlc : IsLogConcaveDensity f)
    {p : ℝ} (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p * openSupportDensity f x) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_exp_decay_openSupportDensity hlc
  have hmeas_g : Measurable (openSupportDensity f) := hlc.measurable_indicator_interior_support
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p * openSupportDensity f x) volume :=
    (by fun_prop : Measurable (fun x : ℝ ↦ |x| ^ p * openSupportDensity f x)).aestronglyMeasurable
  let N : ℕ := Nat.ceil (max p 0)
  have hpN : p ≤ N := (le_max_left p 0).trans (Nat.le_ceil (max p 0))
  let dom : ℝ → ℝ :=
    ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ A * |(0 : ℝ)| ^ p) +
      ((Ico (-1 : ℝ) 0).indicator (fun y ↦ A * (-y) ^ p) +
        ((Ioc (0 : ℝ) 1).indicator (fun y ↦ A * y ^ p) +
          fun x ↦ A * (|x| ^ N * Real.exp (-B * |x|))))
  have hIoc_pos : IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  have hIco_neg : IntegrableOn (fun x : ℝ ↦ (-x) ^ p) (Ico (-1) 0) := by
    have himg : Neg.neg ⁻¹' Ioc (0 : ℝ) 1 = Ico (-1 : ℝ) 0 := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ x ^ p) (s := Ioc 0 1)
    change IntegrableOn (fun x : ℝ ↦ (-x) ^ p) (Neg.neg ⁻¹' Ioc 0 1) volume ↔
      IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioc 0 1) volume at hmp
    rw [himg] at hmp
    exact hmp.mpr hIoc_pos
  have hZero : Integrable (({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ A * |(0 : ℝ)| ^ p)) := by
    refine (integrable_zero ℝ ℝ volume).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [indicator_of_notMem (by simpa using hx)]
    rfl
  have hIco_ind : Integrable ((Ico (-1 : ℝ) 0).indicator (fun y ↦ A * (-y) ^ p)) :=
    IntegrableOn.integrable_indicator (hIco_neg.const_mul A) measurableSet_Ico
  have hIoc_ind : Integrable ((Ioc (0 : ℝ) 1).indicator (fun y ↦ A * y ^ p)) :=
    IntegrableOn.integrable_indicator (hIoc_pos.const_mul A) measurableSet_Ioc
  have hdom_int : Integrable dom :=
    hZero.add (hIco_ind.add (hIoc_ind.add ((integrable_abs_pow_nat_mul_exp_neg N hB).const_mul A)))
  refine hdom_int.mono hmeas (ae_of_all volume fun x ↦ ?_)
  have hg_nn : 0 ≤ openSupportDensity f x := openSupportDensity_nonneg hlc x
  have hleft_nn : 0 ≤ |x| ^ p * openSupportDensity f x :=
    mul_nonneg (rpow_nonneg (abs_nonneg x) p) hg_nn
  rw [Real.norm_of_nonneg hleft_nn]
  have hterm0 : 0 ≤ ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ A * |(0 : ℝ)| ^ p) x :=
    (indicator_nonneg fun _ _ ↦ by positivity) x
  have hterm1 : 0 ≤ (Ico (-1 : ℝ) 0).indicator (fun y ↦ A * (-y) ^ p) x :=
    (indicator_nonneg fun (y : ℝ) (hy : y ∈ Ico (-1 : ℝ) 0) ↦
      mul_nonneg hA.le (rpow_nonneg (by linarith [hy.2]) p)) x
  have hterm2 : 0 ≤ (Ioc (0 : ℝ) 1).indicator (fun y ↦ A * y ^ p) x :=
    (indicator_nonneg fun (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) ↦
      mul_nonneg hA.le (rpow_nonneg hy.1.le p)) x
  have hterm3 : 0 ≤ A * (|x| ^ N * Real.exp (-B * |x|)) :=
    mul_nonneg hA.le (mul_nonneg (pow_nonneg (abs_nonneg x) N) (Real.exp_pos _).le)
  have hdom_nn : 0 ≤ dom x := add_nonneg hterm0 (add_nonneg hterm1 (add_nonneg hterm2 hterm3))
  rw [Real.norm_of_nonneg hdom_nn]
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · have hexp1 : Real.exp (-B * |x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
    have h1 : |x| ^ p * openSupportDensity f x ≤ A * |x| ^ p := by
      calc |x| ^ p * openSupportDensity f x
          ≤ |x| ^ p * (A * Real.exp (-B * |x|)) :=
            mul_le_mul_of_nonneg_left (hbound x) (rpow_nonneg (abs_nonneg x) p)
        _ ≤ |x| ^ p * (A * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hA.le)
              (rpow_nonneg (abs_nonneg x) p)
        _ = A * |x| ^ p := by ring
    dsimp only [dom, Pi.add_apply]
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hmem : x ∈ Ico (-1 : ℝ) 0 := ⟨hx.1, hx_neg⟩
      rw [indicator_of_mem hmem, abs_of_neg hx_neg] at *
      linarith
    · rw [indicator_of_mem (mem_singleton (0 : ℝ))]
      linarith
    · have hmem : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, hx.2⟩
      rw [indicator_of_mem hmem, abs_of_pos hx_pos] at *
      linarith
  · have hgt : 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    have hrpow : |x| ^ p ≤ |x| ^ N := by
      rw [← rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le hpN
    have h1 : |x| ^ p * openSupportDensity f x ≤ A * (|x| ^ N * Real.exp (-B * |x|)) := by
      calc |x| ^ p * openSupportDensity f x
          ≤ |x| ^ N * (A * Real.exp (-B * |x|)) :=
            mul_le_mul hrpow (hbound x) hg_nn (pow_nonneg (abs_nonneg x) N)
        _ = A * (|x| ^ N * Real.exp (-B * |x|)) := by ring
    dsimp only [dom, Pi.add_apply]
    linarith

/-- For every log-concave density `f`, `Real.log |x| * openSupportDensity f x` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_log_abs_mul_openSupportDensity {f : ℝ → ℝ} (hlc : IsLogConcaveDensity f) :
    Integrable (fun x : ℝ ↦ Real.log |x| * openSupportDensity f x) := by
  have hmeas_g : Measurable (openSupportDensity f) := hlc.measurable_indicator_interior_support
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.log (abs x) * openSupportDensity f x) volume :=
    (by fun_prop :
      Measurable (fun x : ℝ ↦ Real.log (abs x) * openSupportDensity f x)).aestronglyMeasurable
  have hInt_half : Integrable (fun x : ℝ ↦ (abs x) ^ (-1 / 2 : ℝ) * openSupportDensity f x) :=
    integrable_abs_rpow_mul_openSupportDensity hlc (by norm_num)
  have hInt_one : Integrable (fun x : ℝ ↦ (abs x) ^ (1 : ℝ) * openSupportDensity f x) :=
    integrable_abs_rpow_mul_openSupportDensity hlc (by norm_num)
  refine ((hInt_half.const_mul 2).add hInt_one).mono hmeas (ae_of_all volume fun x ↦ ?_)
  have hg_nn : 0 ≤ openSupportDensity f x := openSupportDensity_nonneg hlc x
  have hrhs_nn : 0 ≤ 2 * ((abs x) ^ (-1 / 2 : ℝ) * openSupportDensity f x) +
      (abs x) ^ (1 : ℝ) * openSupportDensity f x :=
    add_nonneg (mul_nonneg zero_le_two (mul_nonneg (rpow_nonneg (abs_nonneg x) _) hg_nn))
      (mul_nonneg (rpow_nonneg (abs_nonneg x) _) hg_nn)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg hrhs_nn, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
  have hlog_bound : abs (Real.log (abs x)) ≤ 2 * (abs x) ^ (-1 / 2 : ℝ) + (abs x) ^ (1 : ℝ) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hpos : 0 < abs x := abs_pos.mpr hx0
      rcases le_or_gt (abs x) 1 with hx1 | hx1
      · have hneg : Real.log (abs x) ≤ 0 := Real.log_nonpos hpos.le hx1
        rw [abs_of_nonpos hneg]
        have hrpow_pos : 0 < (abs x) ^ (-1 / 2 : ℝ) := rpow_pos_of_pos hpos _
        have hlog_eq : -Real.log (abs x) = 2 * Real.log ((abs x) ^ (-1 / 2 : ℝ)) := by
          rw [Real.log_rpow hpos]
          ring
        have hle1 : Real.log ((abs x) ^ (-1 / 2 : ℝ)) ≤ (abs x) ^ (-1 / 2 : ℝ) :=
          (Real.log_le_sub_one_of_pos hrpow_pos).trans (by linarith)
        have hle2 : 0 ≤ (abs x) ^ (1 : ℝ) := rpow_nonneg hpos.le _
        rw [hlog_eq]
        have hle1' : 2 * Real.log ((abs x) ^ (-1 / 2 : ℝ)) ≤ 2 * (abs x) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hle1 zero_le_two
        exact hle1'.trans (le_add_of_nonneg_right hle2)
      · rw [abs_of_pos (Real.log_pos hx1), rpow_one]
        have hle1 : Real.log (abs x) ≤ abs x :=
          (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
        have hle2 : 0 ≤ 2 * (abs x) ^ (-1 / 2 : ℝ) :=
          mul_nonneg zero_le_two (rpow_nonneg hpos.le _)
        linarith
  calc abs (Real.log (abs x)) * openSupportDensity f x
      ≤ (2 * (abs x) ^ (-1 / 2 : ℝ) + (abs x) ^ (1 : ℝ)) * openSupportDensity f x :=
        mul_le_mul_of_nonneg_right hlog_bound hg_nn
    _ = 2 * ((abs x) ^ (-1 / 2 : ℝ) * openSupportDensity f x) +
          (abs x) ^ (1 : ℝ) * openSupportDensity f x := by ring

/-- Every centered log-concave random variable `X` admits a canonical open-support density
representative `f : ℝ → ℝ` with `IsCenteredDensity f`, `IsLogConcaveDensity f`,
`Function.support f = interior (Function.support f)`, and
`P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem exists_openSupportDensity_of_isLogConcave {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0) :
    ∃ f : ℝ → ℝ, IsCenteredDensity f ∧ IsLogConcaveDensity f ∧
      Function.support f = interior (Function.support f) ∧
      (P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  obtain ⟨φ, hφ_lc, hmap⟩ := (isLogConcaveMeasure_iff_exists_isLogConcaveDensity (P.map X)).mp hX
  let f : ℝ → ℝ := openSupportDensity φ
  have hf_lc : IsLogConcaveDensity f := isLogConcaveDensity_openSupportDensity hφ_lc
  have hf_meas : Measurable f := hφ_lc.measurable_indicator_interior_support
  have hf_nn : ∀ x, 0 ≤ f x := openSupportDensity_nonneg hφ_lc
  have hmap_f : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    rw [hmap]
    refine withDensity_congr_ae ?_
    filter_upwards [openSupportDensity_ae_eq hφ_lc] with x hx
    change ENNReal.ofReal (φ x) = ENNReal.ofReal (openSupportDensity φ x)
    rw [hx]
  have hid_int : Integrable (fun x : ℝ ↦ f x • x) volume := by
    rw [← integrable_withDensity_ofReal_iff hf_meas.aemeasurable (ae_of_all volume hf_nn),
      ← hmap_f]
    exact hX.integrable_id
  have hmean_f : InformationTheory.densityFirstMoment f = 0 := by
    rw [InformationTheory.densityFirstMoment_def,
      ← integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all volume hf_nn),
      ← hmap_f]
    exact (integral_map hXm measurable_id.aestronglyMeasurable).trans hmean
  have hf_cent : IsCenteredDensity f :=
    isCenteredDensity_iff.mpr ⟨hf_lc.isProbabilityDensity, hid_int, hmean_f⟩
  refine ⟨f, hf_cent, hf_lc, ?_, hmap_f⟩
  have hsupp_eq : Function.support f = interior (Function.support φ) :=
    support_openSupportDensity_eq φ
  rw [hsupp_eq, interior_interior]

/-- For any centered log-concave random variable `X` and `p > -1`, `|X| ^ p` is `P`-integrable. -/
theorem integrable_abs_rpow_of_isLogConcave {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p : ℝ} (hp : -1 < p) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  obtain ⟨f, _, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
  have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
  have hint_f : Integrable (fun x : ℝ ↦ |x| ^ p * f x) volume := by
    have hae : (fun x : ℝ ↦ |x| ^ p * openSupportDensity f x) =ᵐ[volume]
        (fun x : ℝ ↦ |x| ^ p * f x) := by
      filter_upwards [openSupportDensity_ae_eq hf_lc] with x hx
      rw [hx]
    exact (integrable_abs_rpow_mul_openSupportDensity hf_lc hp).congr hae
  have hint_map : Integrable (fun x : ℝ ↦ |x| ^ p) (P.map X) := by
    rw [hmap, integrable_withDensity_ofReal_iff hf_aem (ae_of_all volume hf_nn)]
    refine hint_f.congr (ae_of_all volume fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  exact (integrable_map_measure
    (measurable_abs_real.pow measurable_const).aestronglyMeasurable hXm).mp hint_map

/-- For any centered log-concave random variable `X`, `Real.log |X|` is `P`-integrable. -/
theorem integrable_log_abs_of_isLogConcave {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω ↦ Real.log |X ω|) P := by
  obtain ⟨f, _, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
  have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
  have hint_f : Integrable (fun x : ℝ ↦ Real.log |x| * f x) volume := by
    have hae : (fun x : ℝ ↦ Real.log |x| * openSupportDensity f x) =ᵐ[volume]
        (fun x : ℝ ↦ Real.log |x| * f x) := by
      filter_upwards [openSupportDensity_ae_eq hf_lc] with x hx
      rw [hx]
    exact (integrable_log_abs_mul_openSupportDensity hf_lc).congr hae
  have hint_map : Integrable (fun x : ℝ ↦ Real.log |x|) (P.map X) := by
    rw [hmap, integrable_withDensity_ofReal_iff hf_aem (ae_of_all volume hf_nn)]
    refine hint_f.congr (ae_of_all volume fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  exact (integrable_map_measure
    (Real.measurable_log.comp measurable_abs_real).aestronglyMeasurable hXm).mp hint_map

/-- For every centered log-concave random variable `X`, the first absolute moment `E|X|` is
strictly positive. -/
theorem integral_abs_pos_of_isLogConcave {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0) :
    0 < ∫ ω, |X ω| ∂P := by
  obtain ⟨f, hf_cent, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
  have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * f x) volume := by
    have hae : (fun x : ℝ ↦ |x| ^ (1 : ℝ) * openSupportDensity f x) =ᵐ[volume]
        (fun x : ℝ ↦ |x| * f x) := by
      filter_upwards [openSupportDensity_ae_eq hf_lc] with x hx
      simp [hx]
    exact (integrable_abs_rpow_mul_openSupportDensity hf_lc (by norm_num)).congr hae
  have h0_mem : (0 : ℝ) ∈ interior (Function.support f) :=
    hf_lc.zero_mem_interior_support_of_isCentered hf_cent
  have hf0_pos : 0 < f 0 := hf_lc.pos_at_zero_of_isCentered hf_cent
  have hcont0 : ContinuousAt f 0 :=
    hf_lc.continuousOn_interior_support.continuousAt (isOpen_interior.mem_nhds h0_mem)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), f 0 / 2 < f x := hcont0.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let s : Set ℝ := Ioo (r / 2) r
  have hs_meas : MeasurableSet s := measurableSet_Ioo
  have hpos_set : ∀ x ∈ s, (f 0 / 2) * (r / 2) ≤ |x| * f x := by
    intro x hx
    have hx_abs : r / 2 ≤ |x| := by
      rw [abs_of_pos (by linarith [hx.1])]
      exact hx.1.le
    have hx_dist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hx.1])]
      exact hx.2
    have hfx : f 0 / 2 ≤ f x := (hr hx_dist).le
    exact (mul_comm _ _).trans_le
      (mul_le_mul hx_abs hfx (half_pos hf0_pos).le (abs_nonneg x))
  have hs_vol_pos : 0 < volume.real s := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    linarith
  have hset_int : 0 < ∫ x in s, |x| * f x := by
    have hconst_int : ∫ x in s, (f 0 / 2) * (r / 2) =
        ((f 0 / 2) * (r / 2)) * volume.real s := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hle : ∫ x in s, (f 0 / 2) * (r / 2) ≤ ∫ x in s, |x| * f x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        hint_abs.integrableOn hs_meas hpos_set
    have hconst_pos : 0 < ((f 0 / 2) * (r / 2)) * volume.real s :=
      mul_pos (mul_pos (half_pos hf0_pos) (half_pos hr_pos)) hs_vol_pos
    linarith
  have hfull_int : ∫ x in s, |x| * f x ≤ ∫ x, |x| * f x :=
    setIntegral_le_integral hint_abs (ae_of_all volume fun x ↦ mul_nonneg (abs_nonneg x) (hf_nn x))
  have heq : ∫ ω, |X ω| ∂P = ∫ x, |x| * f x := by
    have hwd := integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn) (fun y : ℝ ↦ |y|)
    rw [← integral_map hXm measurable_abs_real.aestronglyMeasurable, hmap, hwd]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  linarith

/-! ### Section 3: Scaling, Reflection, and Crossing Utilities -/

/-- Positive scaling invariance `‖c • X‖_p = c * ‖X‖_p` of `measureLpNorm` for `p ≠ 0` and
`c > 0`. -/
theorem measureLpNorm_map_const_mul_ne_zero (μ : Measure ℝ) {c : ℝ} (hc : 0 < c)
    {p : ℝ} (hp : p ≠ 0) :
    measureLpNorm (μ.map (c * ·)) p = c * measureLpNorm μ p := by
  rw [measureLpNorm_of_ne_zero _ hp, measureLpNorm_of_ne_zero _ hp,
    integral_map (by fun_prop) (measurable_abs_real.pow measurable_const).aestronglyMeasurable]
  have hfun : (fun x : ℝ ↦ |c * x| ^ p) = fun x : ℝ ↦ c ^ p * |x| ^ p := by
    ext x
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x)]
  rw [hfun, integral_const_mul,
    Real.mul_rpow (rpow_nonneg hc.le p) (integral_nonneg fun x ↦ rpow_nonneg (abs_nonneg x) p),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp, Real.rpow_one]

/-- Positive scaling invariance `‖c • X‖_0 = c * ‖X‖_0` of `measureLpNorm` at `p = 0` on
probability measures with `μ {0} = 0` and integrable `Real.log |x|`. -/
theorem measureLpNorm_map_const_mul_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hint : Integrable (fun x : ℝ ↦ Real.log |x|) μ)
    {c : ℝ} (hc : 0 < c) :
    measureLpNorm (μ.map (c * ·)) 0 = c * measureLpNorm μ 0 := by
  have haestr : AEStronglyMeasurable (fun x : ℝ ↦ Real.log |x|) (μ.map (c * ·)) :=
    (Real.measurable_log.comp measurable_abs_real).aestronglyMeasurable
  rw [measureLpNorm_zero, measureLpNorm_zero, integral_map (by fun_prop) haestr]
  have hae : (fun x : ℝ ↦ Real.log |c * x|) =ᵐ[μ] (fun x : ℝ ↦ Real.log c + Real.log |x|) := by
    have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := compl_mem_ae_iff.mpr h0
    filter_upwards [hne0] with x hx
    rw [abs_mul, abs_of_pos hc, Real.log_mul hc.ne' (abs_pos.mpr hx).ne']
  rw [integral_congr_ae hae, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul, Real.exp_add, Real.exp_log hc]

/-- Positive scaling invariance `‖c • X‖_p = c * ‖X‖_p` of `measureLpNorm` for all `p : ℝ` on
centered log-concave laws. -/
theorem measureLpNorm_map_const_mul_of_isLogConcave {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (hmean : ∫ x, x ∂μ = 0) {c : ℝ} (hc : 0 < c)
    (p : ℝ) :
    measureLpNorm (μ.map (c * ·)) p = c * measureLpNorm μ p := by
  by_cases hp : p = 0
  · subst hp
    have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    obtain ⟨f, _, hf_lc, _, hmap⟩ :=
      exists_openSupportDensity_of_isLogConcave aemeasurable_id
        (by simpa using hμ) (by simpa using hmean)
    rw [Measure.map_id] at hmap
    have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
    have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
    have h0 : μ {0} = 0 := by
      rw [hmap, withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
      simp
    have hint : Integrable (fun x : ℝ ↦ Real.log |x|) μ := by
      have hae : (fun x : ℝ ↦ Real.log |x| * openSupportDensity f x) =ᵐ[volume]
          (fun x : ℝ ↦ Real.log |x| * f x) := by
        filter_upwards [openSupportDensity_ae_eq hf_lc] with x hx
        rw [hx]
      have hint_f : Integrable (fun x : ℝ ↦ Real.log |x| * f x) volume :=
        (integrable_log_abs_mul_openSupportDensity hf_lc).congr hae
      rw [hmap, integrable_withDensity_ofReal_iff hf_aem (ae_of_all volume hf_nn)]
      refine hint_f.congr (ae_of_all volume fun x ↦ ?_)
      simp [smul_eq_mul, mul_comm]
    exact measureLpNorm_map_const_mul_zero h0 hint hc
  · exact measureLpNorm_map_const_mul_ne_zero μ hc hp

/-- Reflection invariance `‖-X‖_p = ‖X‖_p` of `measureLpNorm` for all `μ : Measure ℝ` and
`p : ℝ`. -/
theorem measureLpNorm_map_neg (μ : Measure ℝ) (p : ℝ) :
    measureLpNorm (μ.map Neg.neg) p = measureLpNorm μ p := by
  by_cases hp : p = 0
  · subst hp
    have haestr : AEStronglyMeasurable (fun x : ℝ ↦ Real.log |x|) (μ.map Neg.neg) :=
      (Real.measurable_log.comp measurable_abs_real).aestronglyMeasurable
    rw [measureLpNorm_zero, measureLpNorm_zero, integral_map measurable_neg.aemeasurable haestr]
    simp_rw [abs_neg]
  · rw [measureLpNorm_of_ne_zero _ hp, measureLpNorm_of_ne_zero _ hp,
      integral_map measurable_neg.aemeasurable
        (measurable_abs_real.pow measurable_const).aestronglyMeasurable]
    simp_rw [abs_neg]

/-- Reflected single-crossing lemma on `(-∞, 0)`: if `h : ℝ → ℝ` has vanishing zeroth and
first moments on `Iio 0` and is not Lebesgue-a.e. zero on `Iio 0`, then `fun y ↦ h (-y)` cannot
have at most one weak sign change on `(0, ∞)`. -/
theorem not_hasWeakSignChangesOnIoi_neg_le_one_of_integral_eq_zero {h : ℝ → ℝ}
    (hInt0 : IntegrableOn h (Iio 0)) (hInt1 : IntegrableOn (fun x ↦ h x * x) (Iio 0))
    (hz0 : ∫ x in Iio 0, h x = 0) (hz1 : ∫ x in Iio 0, h x * x = 0)
    (hne : ¬ (h =ᵐ[volume.restrict (Iio 0)] 0)) :
    ∀ {k : ℕ} {s₀ : ℝ}, k ≤ 1 → ¬ Real.HasWeakSignChangesOnIoi (fun y ↦ h (-y)) k s₀ := by
  let g : ℝ → ℝ := fun y ↦ h (-y)
  have himg : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
  have hgInt0 : IntegrableOn g (Ioi 0) := by
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := h) (s := Iio 0)
    change IntegrableOn g (Neg.neg ⁻¹' Iio 0) volume ↔ IntegrableOn h (Iio 0) volume at hmp
    rw [himg] at hmp
    exact hmp.mpr hInt0
  have hgInt1 : IntegrableOn (fun y ↦ g y * y) (Ioi 0) := by
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ h x * x) (s := Iio 0)
    change IntegrableOn (fun y ↦ h (-y) * (-y)) (Neg.neg ⁻¹' Iio 0) volume ↔
      IntegrableOn (fun x ↦ h x * x) (Iio 0) volume at hmp
    rw [himg] at hmp
    have hneg : (fun y : ℝ ↦ g y * y) = fun y : ℝ ↦ -(h (-y) * (-y)) := by
      ext y; simp [g]
    rw [hneg]
    exact (hmp.mpr hInt1).neg
  have hgz0 : ∫ y in Ioi 0, g y = 0 := by
    have h := integral_comp_neg_Ioi (c := (0 : ℝ)) h
    simp only [neg_zero] at h
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h
    exact h.trans hz0
  have hgz1 : ∫ y in Ioi 0, g y * y = 0 := by
    have h_eq : ∫ x in Ioi (0 : ℝ), -(h (-x) * x) = 0 := by
      have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun x ↦ h x * x)
      simp only [neg_zero, mul_neg] at h0
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h0
      exact h0.trans hz1
    rw [integral_neg, neg_eq_zero] at h_eq
    exact h_eq
  have hgne : ¬ (g =ᵐ[volume.restrict (Ioi 0)] 0) := by
    intro hg0
    apply hne
    have hg0' : ∀ᵐ y ∂volume, y ∈ Ioi (0 : ℝ) → g y = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mp hg0
    have hh0' : ∀ᵐ x ∂volume, x ∈ Iio (0 : ℝ) → h x = 0 := by
      have hqmp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hg0'
      filter_upwards [hqmp] with x hx hx_mem
      have hnegx : -x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp hx_mem))
      simpa [g] using hx hnegx
    exact (ae_restrict_iff' measurableSet_Iio).mpr hh0'
  intro k s₀ hk
  exact Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero hgInt0 hgInt1 hgz0 hgz1 hgne
    hk s₀

private def oscSinCosPoly (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹) * expNegInvGlue x

private lemma tendsto_oscSinCosPoly_zero (p q : ℝ[X]) :
    Tendsto (oscSinCosPoly p q) (𝓝 0) (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ ↦ |p.eval x⁻¹ * expNegInvGlue x|) (𝓝 0) (𝓝 0) := by
    simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm
  have hq : Tendsto (fun x : ℝ ↦ |q.eval x⁻¹ * expNegInvGlue x|) (𝓝 0) (𝓝 0) := by
    simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).norm
  refine squeeze_zero_norm'
    (a := fun x : ℝ ↦ |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x|)
    (Eventually.of_forall fun x ↦ ?_) (by simpa [add_zero] using hp.add hq)
  rw [Real.norm_eq_abs, oscSinCosPoly]
  have hnn : 0 ≤ expNegInvGlue x := expNegInvGlue.nonneg x
  have h1 : |p.eval x⁻¹ * Real.sin x⁻¹| ≤ |p.eval x⁻¹| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |q.eval x⁻¹ * Real.cos x⁻¹| ≤ |q.eval x⁻¹| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc |(p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹) * expNegInvGlue x|
      = |p.eval x⁻¹ * Real.sin x⁻¹ + q.eval x⁻¹ * Real.cos x⁻¹| * expNegInvGlue x := by
          rw [abs_mul, abs_of_nonneg hnn]
    _ ≤ (|p.eval x⁻¹| + |q.eval x⁻¹|) * expNegInvGlue x :=
          mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2)) hnn
    _ = |p.eval x⁻¹| * expNegInvGlue x + |q.eval x⁻¹| * expNegInvGlue x := add_mul _ _ _
    _ = |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hnn]

private lemma hasDerivAt_oscSinCosPoly (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (oscSinCosPoly p q)
      (oscSinCosPoly (X ^ 2 * (p - derivative (R := ℝ) p + q))
        (X ^ 2 * (q - derivative (R := ℝ) q - p)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hz : oscSinCosPoly (X ^ 2 * (p - derivative (R := ℝ) p + q))
        (X ^ 2 * (q - derivative (R := ℝ) q - p)) x = 0 := by
      simp [oscSinCosPoly, expNegInvGlue.zero_of_nonpos hx.le]
    rw [hz]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [oscSinCosPoly, expNegInvGlue.zero_of_nonpos hy.le]
  · have hz' : oscSinCosPoly (X ^ 2 * (p - derivative (R := ℝ) p + q))
        (X ^ 2 * (q - derivative (R := ℝ) q - p)) 0 = 0 := by
      simp [oscSinCosPoly]
    rw [hz', hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_oscSinCosPoly_zero (p * X) (q * X)).mono_left inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp only [slope_def_field, sub_zero, oscSinCosPoly, eval_mul, eval_X,
      expNegInvGlue.zero, mul_zero]
    ring
  · have hp_d := (p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hq_d := (q.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hsin_d := (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hcos_d := (Real.hasDerivAt_cos x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hexp_d := (hasDerivAt_neg x⁻¹).exp.comp x (hasDerivAt_inv hx.ne')
    have hcomb := ((hp_d.mul hsin_d).add (hq_d.mul hcos_d)).mul hexp_d
    refine hcomb.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [oscSinCosPoly, expNegInvGlue, hy.not_ge]
    · simp only [oscSinCosPoly, expNegInvGlue, hx.not_ge, ↓reduceIte, eval_mul, eval_pow, eval_X,
        eval_add, eval_sub, Function.comp_apply, Pi.mul_apply, Pi.add_apply]
      ring

private lemma contDiff_oscSinCosPoly {n : ℕ∞} (p q : ℝ[X]) :
    ContDiff ℝ n (oscSinCosPoly p q) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.2 <|
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_oscSinCosPoly p q x).continuousAt
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_oscSinCosPoly p q x).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (oscSinCosPoly p q) =
        oscSinCosPoly (X ^ 2 * (p - derivative (R := ℝ) p + q))
          (X ^ 2 * (q - derivative (R := ℝ) q - p)) := by
      ext x
      exact (hasDerivAt_oscSinCosPoly p q x).deriv
    rw [hderiv]
    exact ihm _ _

/-- Remark (`simplex-slicing.tex`, lines 324–326): on any nontrivial compact subinterval
`[a, b] ⊂ (0, ∞)`, there exists a smooth function `f : ℝ → ℝ` taking both positive and negative
values on `[a, b]` whose restriction `(Icc a b).indicator f` admits no finite weak sign-change
pattern `Real.HasWeakSignChangesAtOnIoi _ k x s₀` for any `k : ℕ`, `s₀`, and `x : Fin k → ℝ`. -/
theorem exists_smooth_no_finite_signChanges_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∃ t₁ ∈ Icc a b, 0 < f t₁) ∧ (∃ t₂ ∈ Icc a b, f t₂ < 0) ∧
      ∀ (k : ℕ) (x : Fin k → ℝ) (s₀ : ℝ),
        ¬ Real.HasWeakSignChangesAtOnIoi (fun t ↦ if t ∈ Icc a b then f t else 0) k x s₀ := by
  let f : ℝ → ℝ := fun t ↦ oscSinCosPoly 1 0 (t - a)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_oscSinCosPoly (n := (⊤ : ℕ∞)) 1 0).comp (contDiff_id.sub contDiff_const)
  have hf_eq : ∀ t : ℝ, a < t →
      f t = Real.sin (t - a)⁻¹ * Real.exp (-(t - a)⁻¹) := by
    intro t ht
    have hta : ¬ (t - a ≤ 0) := by linarith
    dsimp only [f, oscSinCosPoly]
    rw [expNegInvGlue, ite_eq_right hta]
    simp
  have hpi : 0 < Real.pi := Real.pi_pos
  have exists_osc_pair : ∀ c : ℝ, a < c →
      ∃ t₁ ∈ Ioo a c, ∃ t₂ ∈ Ioo a c, 0 < f t₁ ∧ f t₂ < 0 := by
    intro c hac
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((c - a)⁻¹ / (2 * Real.pi))
    let dPos : ℝ := 2 * Real.pi * ((N₀ + 1 : ℕ) : ℝ) + Real.pi / 2
    let dNeg : ℝ := 2 * Real.pi * ((N₀ + 1 : ℕ) : ℝ) + 3 * Real.pi / 2
    have hdPos : 0 < dPos := by positivity
    have hdNeg : 0 < dNeg := by positivity
    let t₁ : ℝ := a + dPos⁻¹
    let t₂ : ℝ := a + dNeg⁻¹
    have hca : (c - a)⁻¹ < dPos := by
      have h1 : (c - a)⁻¹ < 2 * Real.pi * (N₀ : ℝ) := (div_lt_iff₀' (by positivity)).mp hN₀
      dsimp only [dPos]
      push_cast
      nlinarith
    have ht₁_c : t₁ < c := by
      have h2 : dPos⁻¹ < c - a := inv_lt_of_inv_lt₀ (sub_pos.mpr hac) hca
      linarith
    have ht₂_t₁ : t₂ < t₁ := by
      have hden : dPos < dNeg := by dsimp only [dPos, dNeg]; linarith
      linarith [inv_strictAnti₀ hdPos hden]
    refine ⟨t₁, ⟨by linarith [inv_pos.mpr hdPos], ht₁_c⟩,
      t₂, ⟨by linarith [inv_pos.mpr hdNeg], ht₂_t₁.trans ht₁_c⟩, ?_, ?_⟩
    · rw [hf_eq t₁ (by linarith [inv_pos.mpr hdPos])]
      have harg : (t₁ - a)⁻¹ = dPos := by simp [t₁]
      rw [harg]
      have harg' : dPos = Real.pi / 2 + ((N₀ + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [dPos]; ring
      rw [harg', Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, one_mul]
      exact Real.exp_pos _
    · rw [hf_eq t₂ (by linarith [inv_pos.mpr hdNeg])]
      have harg : (t₂ - a)⁻¹ = dNeg := by simp [t₂]
      rw [harg]
      have harg' : dNeg = (Real.pi / 2 + Real.pi) + ((N₀ + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [dNeg]; ring
      rw [harg', Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      exact neg_one_mul (Real.exp _) ▸ neg_neg_of_pos (Real.exp_pos _)
  obtain ⟨t₁₀, ht₁₀, t₂₀, ht₂₀, hpos₀, hneg₀⟩ := exists_osc_pair b hab
  refine ⟨f, hf_smooth, ⟨t₁₀, Ioo_subset_Icc_self ht₁₀, hpos₀⟩,
    ⟨t₂₀, Ioo_subset_Icc_self ht₂₀, hneg₀⟩, ?_⟩
  intro k x s₀ ⟨hs₀, hx_mono, hx_pos, hsign⟩
  classical
  let aboveA : Finset ℝ := (Finset.univ.image x).filter (fun y ↦ a < y)
  let c : ℝ := if hA : aboveA.Nonempty then min b (aboveA.min' hA) else b
  have hac : a < c := by
    dsimp only [c]
    split_ifs with hA
    · exact lt_min hab (Finset.mem_filter.mp (Finset.min'_mem aboveA hA)).2
    · exact hab
  have hcb : c ≤ b := by
    dsimp only [c]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hdisj : Disjoint (Ioo a c) (Set.range x) := by
    rw [Set.disjoint_left]
    rintro y ⟨hay, hyc⟩ ⟨i, rfl⟩
    have himem : x i ∈ aboveA :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hay⟩
    have hA : aboveA.Nonempty := ⟨x i, himem⟩
    have hle : c ≤ x i := by
      dsimp only [c]
      rw [dite_eq_left hA]
      exact (min_le_right b (aboveA.min' hA)).trans (Finset.min'_le aboveA (x i) himem)
    linarith
  obtain ⟨t₁, ht₁, t₂, ht₂, hf₁, hf₂⟩ := exists_osc_pair c hac
  have ht₁_diff : t₁ ∈ Ioi (0 : ℝ) \ Set.range x :=
    ⟨ha.trans ht₁.1, Set.disjoint_left.mp hdisj ht₁⟩
  rw [← Real.iUnion_signChangeInterval_eq_diff hx_mono hx_pos, mem_iUnion] at ht₁_diff
  obtain ⟨j, hj₁⟩ := ht₁_diff
  have hj_sub : Ioo a c ⊆ Real.signChangeInterval k x j := by
    intro y hy
    have hnot : ∀ i : Fin k, x i ∉ Ioo a c := fun i hi ↦ Set.disjoint_left.mp hdisj hi ⟨i, rfl⟩
    have hj₁' := hj₁
    rw [Real.signChangeInterval_def] at hj₁' ⊢
    split_ifs at hj₁' ⊢ with hk hj0 hjk
    · exact ha.trans hy.1
    · have hlt : c ≤ x ⟨0, Nat.pos_of_ne_zero hk⟩ := by
        by_contra! hgt
        exact hnot ⟨0, Nat.pos_of_ne_zero hk⟩ ⟨by linarith [ht₁.1, hj₁'.2], hgt⟩
      exact ⟨ha.trans hy.1, hy.2.trans_le hlt⟩
    · have hlt1 : x ⟨j.val - 1, by omega⟩ ≤ a := by
        by_contra! hgt
        exact hnot ⟨j.val - 1, by omega⟩ ⟨hgt, hj₁'.1.trans ht₁.2⟩
      have hlt2 : c ≤ x ⟨j.val, hjk⟩ := by
        by_contra! hgt
        exact hnot ⟨j.val, hjk⟩ ⟨ht₁.1.trans hj₁'.2, hgt⟩
      exact ⟨hlt1.trans_lt hy.1, hy.2.trans_le hlt2⟩
    · have hlt1 : x ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ ≤ a := by
        by_contra! hgt
        exact hnot ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos⟩ ⟨hgt, hj₁'.trans ht₁.2⟩
      exact hlt1.trans_lt hy.1
  have hj₂ : t₂ ∈ Real.signChangeInterval k x j := hj_sub ht₂
  have h1 := hsign j t₁ hj₁
  have h2 := hsign j t₂ hj₂
  have ht₁_Icc : t₁ ∈ Icc a b := ⟨ht₁.1.le, ht₁.2.le.trans hcb⟩
  have ht₂_Icc : t₂ ∈ Icc a b := ⟨ht₂.1.le, ht₂.2.le.trans hcb⟩
  dsimp only at h1 h2
  rw [ite_eq_left ht₁_Icc] at h1
  rw [ite_eq_left ht₂_Icc] at h2
  rcases hs₀ with rfl | rfl <;> rcases Nat.even_or_odd j.val with hj_even | hj_odd
  · simp only [hj_even.neg_one_pow, one_mul] at h1 h2; linarith
  · simp only [hj_odd.neg_one_pow] at h1 h2; linarith
  · simp only [hj_even.neg_one_pow, one_mul, neg_mul, neg_nonneg] at h1 h2; linarith
  · simp only [hj_odd.neg_one_pow, neg_mul, neg_neg, one_mul] at h1 h2; linarith

end Papers.arxiv_2505_00944
