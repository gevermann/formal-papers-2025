module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_02169.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zakharov-Shabat Jost Solutions via Volterra Neumann Series

This module formalizes the Volterra Neumann construction, uniqueness, conjugation symmetries,
nonvanishing, and zero-potential evaluations of the Zakharov-Shabat Jost solutions `φ(ρ, x)` and
`ψ(ρ, x)` in `0 ≤ Im ρ` from Section 2 of Vladislav V. Kravchenko, *Spectral parameter power series
for Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex intervalIntegral
open scoped ENNReal Topology

/-! ### 3. Zakharov-Shabat Jost solutions via Volterra Neumann series -/

/-- Volterra Neumann iterates for the normalized left Jost factor `m(ρ, x) = e^{i ρ x} φ(ρ, x)`. -/
@[nolint defsWithUnderscore]
noncomputable def zsVolterraIter (q : ℝ → ℝ) (ρ : ℂ) : ℕ → ℝ → ℂ × ℂ
  | 0, _ => (1, 0)
  | k + 1, x =>
      (∫ t in Set.Iio x, (q t : ℂ) * (zsVolterraIter q ρ k t).2,
       -∫ t in Set.Iio x, Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))) *
         (q t : ℂ) * (zsVolterraIter q ρ k t).1)

@[simp] theorem zsVolterraIter_zero (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsVolterraIter q ρ 0 x = (1, 0) := by rfl
@[simp] theorem zsVolterraIter_succ (q : ℝ → ℝ) (ρ : ℂ) (k : ℕ) (x : ℝ) :
    zsVolterraIter q ρ (k + 1) x =
      (∫ t in Set.Iio x, (q t : ℂ) * (zsVolterraIter q ρ k t).2,
       -∫ t in Set.Iio x, Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))) *
         (q t : ℂ) * (zsVolterraIter q ρ k t).1) := by rfl

/-- Left Jost solution `φ(ρ, x)` normalized by `φ(ρ, x) ~ (1, 0) e^{-i ρ x}` as `x → -∞`. -/
@[nolint defsWithUnderscore]
noncomputable def zsJostPhi (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ × ℂ :=
  Complex.exp (-Complex.I * ρ * (x : ℂ)) • ∑' k : ℕ, zsVolterraIter q ρ k x
theorem zsJostPhi_def :
    zsJostPhi = fun q ρ (x : ℝ) ↦
      Complex.exp (-Complex.I * ρ * (x : ℂ)) • ∑' k : ℕ, zsVolterraIter q ρ k x := by rfl
theorem zsJostPhi_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPhi q ρ x =
      Complex.exp (-Complex.I * ρ * (x : ℂ)) • ∑' k : ℕ, zsVolterraIter q ρ k x := by rfl

/-- Right Jost solution `ψ(ρ, x)` normalized by `ψ(ρ, x) ~ (0, 1) e^{i ρ x}` as `x → +∞`. -/
@[nolint defsWithUnderscore]
noncomputable def zsJostPsi (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ × ℂ :=
  ((zsJostPhi (fun s ↦ q (-s)) ρ (-x)).2, (zsJostPhi (fun s ↦ q (-s)) ρ (-x)).1)
theorem zsJostPsi_def :
    zsJostPsi = fun q ρ x ↦
      ((zsJostPhi (fun s ↦ q (-s)) ρ (-x)).2, (zsJostPhi (fun s ↦ q (-s)) ρ (-x)).1) := by rfl
theorem zsJostPsi_apply (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPsi q ρ x =
      ((zsJostPhi (fun s ↦ q (-s)) ρ (-x)).2, (zsJostPhi (fun s ↦ q (-s)) ρ (-x)).1) := by rfl

private noncomputable def zsTauNeg (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Set.Iio x, |q t|

private theorem hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (x : ℂ)) * c) x := (Complex.hasDerivAt_exp _).comp x hlin
  simpa [mul_comm] using hc

private theorem hasDerivAt_integral_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {x : ℝ}
    (hint : IntegrableOn f (Iio (x + 1)) volume) (hcont : ContinuousAt f x) :
    HasDerivAt (fun u ↦ ∫ s in Iio u, f s) (f x) x := by
  have hlt : x < x + 1 := by linarith
  have hfinite : HasDerivAt (fun u ↦ ∫ s in x..u, f s) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hint.aestronglyMeasurable (Iio_mem_nhds hlt)) hcont
  refine (hfinite.const_add (∫ s in Iio x, f s)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with u hu
  rw [← intervalIntegral.integral_Iio_sub_Iio' (hint.mono_set (Iio_subset_Iio hu.out.le))
    (hint.mono_set (Iio_subset_Iio hlt.le)), add_sub_cancel]

private theorem zsTauNeg_nonneg (q : ℝ → ℝ) (x : ℝ) : 0 ≤ zsTauNeg q x :=
  setIntegral_nonneg measurableSet_Iio fun _ _ ↦ abs_nonneg _

private theorem zsTauNeg_mono {q : ℝ → ℝ} (hq_int : Integrable q volume) {x y : ℝ} (hxy : x ≤ y) :
    zsTauNeg q x ≤ zsTauNeg q y :=
  setIntegral_mono_set hq_int.abs.integrableOn (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ht ↦ lt_of_lt_of_le ht hxy)

private theorem hasDerivAt_zsTauNeg {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : HasDerivAt (zsTauNeg q) |q x| x :=
  hasDerivAt_integral_Iio hq_int.abs.integrableOn hq_cont.abs.continuousAt

private theorem tendsto_zsTauNeg_atBot (q : ℝ → ℝ) : Tendsto (zsTauNeg q) atBot (𝓝 0) :=
  tendsto_integral_Iio_zero tendsto_id

private theorem integrableOn_abs_mul_zsTauNeg_pow {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (k : ℕ) (x : ℝ) :
    IntegrableOn (fun t ↦ |q t| * ((zsTauNeg q t) ^ k / (k.factorial : ℝ))) (Iic x) volume := by
  have hτ_cont : Continuous (zsTauNeg q) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_zsTauNeg hq_cont hq_int t).continuousAt
  refine (hq_int.abs.integrableOn.const_mul ((zsTauNeg q x) ^ k / (k.factorial : ℝ))).mono'
    (hq_cont.abs.mul ((hτ_cont.pow k).div_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ≤ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
    (div_nonneg (pow_nonneg (zsTauNeg_nonneg q t) _) (Nat.cast_nonneg _))), mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (zsTauNeg_nonneg q t) (zsTauNeg_mono hq_int ht) k) (Nat.cast_nonneg _))
    (abs_nonneg _)

private theorem integral_Iio_abs_mul_zsTauNeg_pow {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (k : ℕ) (x : ℝ) :
    (∫ t in Iio x, |q t| * ((zsTauNeg q t) ^ k / (k.factorial : ℝ))) =
      (zsTauNeg q x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ (zsTauNeg q t) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hF_deriv : ∀ t ∈ Iic x,
      HasDerivAt F (|q t| * ((zsTauNeg q t) ^ k / (k.factorial : ℝ))) t := fun t _ ↦ by
    convert ((hasDerivAt_zsTauNeg hq_cont hq_int t).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ) using 1
    simp only [Nat.add_sub_cancel]; rw [Nat.factorial_succ]; push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hF_lim : Tendsto F atBot (𝓝 0) := by
    simpa using ((tendsto_zsTauNeg_atBot q).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_of_hasDerivAt_of_tendsto' hF_deriv
    (integrableOn_abs_mul_zsTauNeg_pow hq_cont hq_int k x) hF_lim, sub_zero]

private theorem norm_exp_two_I_mul_sub_le_one {ρ : ℂ} (hρ : 0 ≤ ρ.im) {t x : ℝ} (htx : t ≤ x) :
    ‖Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))).re = -2 * ρ.im * (x - t) := by
    simp [mul_assoc, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [hre, Real.exp_le_one_iff]; nlinarith

private theorem norm_exp_neg_two_I_mul_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) {t B : ℝ} (htB : t ≤ B) :
    ‖Complex.exp (-2 * Complex.I * ρ * (t : ℂ))‖ ≤ Real.exp (2 * ρ.im * max B 0) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hre : (-2 * Complex.I * ρ * (t : ℂ)).re = 2 * ρ.im * t := by
    simp [mul_assoc, Complex.mul_re]
  rw [hre]; nlinarith [htB.trans (le_max_left B 0)]

private theorem integrableOn_q_mul_of_le {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {g : ℝ → ℂ} (hg : Continuous g) {s : Set ℝ}
    (hs : MeasurableSet s) {C : ℝ} (hb : ∀ t ∈ s, ‖g t‖ ≤ C) :
    IntegrableOn (fun t ↦ (q t : ℂ) * g t) s volume := by
  refine (hq_int.abs.integrableOn.const_mul C).mono'
    ((continuous_ofReal.comp hq_cont).mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

private theorem integrableOn_cexp_q_mul_of_le {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) {g : ℝ → ℂ} (hg : Continuous g)
    {B C : ℝ} (hb : ∀ t ≤ B, ‖g t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * g t)
      (Iic B) volume := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * g t) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul hg
  refine (integrableOn_q_mul_of_le hq_cont hq_int hcont measurableSet_Iic
    (C := Real.exp (2 * ρ.im * max B 0) * C) fun t (ht : t ≤ B) ↦ ?_).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Iic
  rw [norm_mul]
  exact mul_le_mul (norm_exp_neg_two_I_mul_le hρ ht) (hb t ht) (norm_nonneg _) (Real.exp_nonneg _)

private theorem factor_integral_exp_two_I (q : ℝ → ℝ) (ρ : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    (-∫ t in Iio x, Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))) * (q t : ℂ) * g t) =
      (-Complex.exp (2 * Complex.I * ρ * (x : ℂ))) *
        ∫ t in Iio x, Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * g t := by
  rw [neg_mul, neg_inj, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
  have hexp : 2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ)) =
      2 * Complex.I * ρ * (x : ℂ) + (-2 * Complex.I * ρ * (t : ℂ)) := by ring
  rw [hexp, Complex.exp_add]; ring

private theorem zsVolterraIter_cont_and_bound {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    ∀ k : ℕ, Continuous (zsVolterraIter q ρ k) ∧
      ∀ x : ℝ, ‖zsVolterraIter q ρ k x‖ ≤ (zsTauNeg q x) ^ k / (k.factorial : ℝ)
  | 0 => ⟨continuous_const, fun _ ↦ by simp [Prod.norm_def]⟩
  | k + 1 => by
    obtain ⟨hk_cont, hk_bound⟩ := zsVolterraIter_cont_and_bound hq_cont hq_int hρ k
    have hb_Iic : ∀ B t : ℝ, t ≤ B →
        ‖zsVolterraIter q ρ k t‖ ≤ (zsTauNeg q B) ^ k / (k.factorial : ℝ) := fun B t ht ↦
      (hk_bound t).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (zsTauNeg_nonneg q t) (zsTauNeg_mono hq_int ht) k) (Nat.cast_nonneg _))
    have hcont1 : Continuous (fun x ↦ (zsVolterraIter q ρ (k + 1) x).1) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_Iio
        ((integrableOn_q_mul_of_le hq_cont hq_int hk_cont.snd measurableSet_Iic
          fun t ht ↦ (le_max_right _ _).trans (hb_Iic (x + 1) t ht)).mono_set Iio_subset_Iic_self)
        (((continuous_ofReal.comp hq_cont).mul hk_cont.snd).continuousAt)).continuousAt
    have hcont2 : Continuous (fun x ↦ (zsVolterraIter q ρ (k + 1) x).2) := by
      have hfac : (fun x ↦ (zsVolterraIter q ρ (k + 1) x).2) = fun x : ℝ ↦
          (-Complex.exp (2 * Complex.I * ρ * (x : ℂ))) * ∫ t in Iio x,
            Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (zsVolterraIter q ρ k t).1 :=
        funext fun x ↦ factor_integral_exp_two_I q ρ _ x
      rw [hfac]
      refine ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).neg).mul ?_
      exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_Iio
        ((integrableOn_cexp_q_mul_of_le hq_cont hq_int hρ hk_cont.fst
          fun t ht ↦ (le_max_left _ _).trans (hb_Iic (x + 1) t ht)).mono_set Iio_subset_Iic_self)
        ((((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
          (continuous_ofReal.comp hq_cont)).mul hk_cont.fst).continuousAt)).continuousAt
    refine ⟨hcont1.prodMk hcont2, fun x ↦ ?_⟩
    rw [Prod.norm_def, max_le_iff]
    have hdom := (integrableOn_abs_mul_zsTauNeg_pow hq_cont hq_int k x).mono_set Iio_subset_Iic_self
    have hval := integral_Iio_abs_mul_zsTauNeg_pow hq_cont hq_int k x
    refine ⟨?_, ?_⟩
    · rw [← hval]; refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hk_bound t)) (abs_nonneg _)
    · simp only [zsVolterraIter_succ, norm_neg, ← hval]
      refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < x)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (norm_exp_two_I_mul_sub_le_one hρ ht.le)
        (abs_nonneg _)) ((le_max_left _ _).trans (hk_bound t))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)

private noncomputable def zsModPhi (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ × ℂ :=
  ∑' k : ℕ, zsVolterraIter q ρ k x

private theorem summable_zsVolterraIter {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    Summable (fun k ↦ zsVolterraIter q ρ k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (zsTauNeg q x))
    fun k ↦ (zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 x

private theorem continuous_zsModPhi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Continuous (zsModPhi q ρ) := by
  rw [continuous_iff_continuousAt]; intro x₀
  refine (continuousOn_tsum
    (fun k ↦ (zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).1.continuousOn)
    (Real.summable_pow_div_factorial (zsTauNeg q (x₀ + 1))) fun k x (hx : x ≤ x₀ + 1) ↦
      ((zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 x).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (zsTauNeg_nonneg q x) (zsTauNeg_mono hq_int hx) k)
          (Nat.cast_nonneg _))).continuousAt (Iic_mem_nhds (by linarith))

private theorem norm_zsModPhi_le {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) {x B : ℝ} (hxB : x ≤ B) :
    ‖zsModPhi q ρ x‖ ≤ ∑' k : ℕ, (zsTauNeg q B) ^ k / (k.factorial : ℝ) :=
  (norm_tsum_le_tsum_norm (summable_zsVolterraIter hq_cont hq_int hρ x).norm).trans
    (Summable.tsum_le_tsum (fun k ↦
      ((zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 x).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (zsTauNeg_nonneg q x) (zsTauNeg_mono hq_int hxB) k)
          (Nat.cast_nonneg _)))
      (summable_zsVolterraIter hq_cont hq_int hρ x).norm
      (Real.summable_pow_div_factorial (zsTauNeg q B)))

private theorem zsModPhi_volterra {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    (zsModPhi q ρ x).1 = 1 + ∫ t in Iio x, (q t : ℂ) * (zsModPhi q ρ t).2 ∧
    (zsModPhi q ρ x).2 = (-Complex.exp (2 * Complex.I * ρ * (x : ℂ))) *
      ∫ t in Iio x, Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) *
        (q t : ℂ) * (zsModPhi q ρ t).1 := by
  have hsum_x := summable_zsVolterraIter hq_cont hq_int hρ x
  have htsum1 : (zsModPhi q ρ x).1 = 1 + ∑' k : ℕ, (zsVolterraIter q ρ (k + 1) x).1 := by
    have hs1 : Summable (fun k ↦ (zsVolterraIter q ρ k x).1) :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).summable hsum_x
    have hmap : (zsModPhi q ρ x).1 = ∑' k : ℕ, (zsVolterraIter q ρ k x).1 :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).map_tsum hsum_x
    rw [hmap, hs1.tsum_eq_zero_add]; rfl
  have htsum2 : (zsModPhi q ρ x).2 = ∑' k : ℕ, (zsVolterraIter q ρ (k + 1) x).2 := by
    have hs2 : Summable (fun k ↦ (zsVolterraIter q ρ k x).2) :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).summable hsum_x
    have hmap : (zsModPhi q ρ x).2 = ∑' k : ℕ, (zsVolterraIter q ρ k x).2 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).map_tsum hsum_x
    rw [hmap, hs2.tsum_eq_zero_add]; simp
  have hsum_dom : Summable (fun k : ℕ ↦ (zsTauNeg q x) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (zsTauNeg q x))
  have hb_Iic : ∀ k : ℕ, ∀ t ≤ x,
      ‖zsVolterraIter q ρ k t‖ ≤ (zsTauNeg q x) ^ k / (k.factorial : ℝ) := fun k t ht ↦
    ((zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 t).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (zsTauNeg_nonneg q t) (zsTauNeg_mono hq_int ht) k) (Nat.cast_nonneg _))
  constructor
  · rw [htsum1]; congr 1
    let F : ℕ → ℝ → ℂ := fun k t ↦ (q t : ℂ) * (zsVolterraIter q ρ k t).2
    have hF_int : ∀ k, IntegrableOn (F k) (Iio x) volume := fun k ↦
      (integrableOn_q_mul_of_le hq_cont hq_int
        (zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).1.snd measurableSet_Iic
        fun t ht ↦ (le_max_right _ _).trans (hb_Iic k t ht)).mono_set Iio_subset_Iic_self
    have hF_sum : Summable (fun k ↦ ∫ t in Iio x, ‖F k t‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        hsum_dom
      rw [← integral_Iio_abs_mul_zsTauNeg_pow hq_cont hq_int k x]
      refine setIntegral_mono_on (hF_int k).norm
        ((integrableOn_abs_mul_zsTauNeg_pow hq_cont hq_int k x).mono_set Iio_subset_Iic_self)
        measurableSet_Iio fun t _ ↦ ?_
      dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans ((zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 t))
        (abs_nonneg _)
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).trans
      (setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_)
    have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).map_tsum
      (summable_zsVolterraIter hq_cont hq_int hρ t)
    dsimp [F, zsModPhi] at hsnd ⊢; rw [hsnd, ← tsum_mul_left]
  · rw [htsum2]
    let G : ℕ → ℝ → ℂ := fun k t ↦
      Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (zsVolterraIter q ρ k t).1
    let C := Real.exp (2 * ρ.im * max x 0)
    have hG_int : ∀ k, IntegrableOn (G k) (Iio x) volume := fun k ↦
      (integrableOn_cexp_q_mul_of_le hq_cont hq_int hρ
        (zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).1.fst
        fun t ht ↦ (le_max_left _ _).trans (hb_Iic k t ht)).mono_set Iio_subset_Iic_self
    have hG_sum : Summable (fun k ↦ ∫ t in Iio x, ‖G k t‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hsum_dom.mul_left C)
      rw [← integral_Iio_abs_mul_zsTauNeg_pow hq_cont hq_int k x,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hG_int k).norm
        (((integrableOn_abs_mul_zsTauNeg_pow hq_cont hq_int k x).mono_set
          Iio_subset_Iic_self).const_mul C)
        measurableSet_Iio fun t (ht : t < x) ↦ ?_
      dsimp [G]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have he := norm_exp_neg_two_I_mul_le hρ ht.le
      have h1 := (le_max_left _ _).trans ((zsVolterraIter_cont_and_bound hq_cont hq_int hρ k).2 t)
      exact ((mul_le_mul_of_nonneg_right
        (mul_le_mul he h1 (norm_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _)).trans_eq'
        (by ring)).trans_eq (by ring)
    have hfac : ∀ k : ℕ, (zsVolterraIter q ρ (k + 1) x).2 =
        (-Complex.exp (2 * Complex.I * ρ * (x : ℂ))) * ∫ t in Iio x, G k t :=
      fun _ ↦ factor_integral_exp_two_I q ρ _ x
    rw [tsum_congr hfac, tsum_mul_left,
      MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
    congr 1; refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).map_tsum
      (summable_zsVolterraIter hq_cont hq_int hρ t)
    dsimp [G, zsModPhi] at hfst ⊢; rw [hfst, ← tsum_mul_left]

/-- Left Jost function `zsJostPhi q ρ` solves the Zakharov-Shabat system for continuous `L¹`
potentials in `0 ≤ Im ρ`. -/
theorem isZSSolution_zsJostPhi {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : IsZSSolution q ρ (zsJostPhi q ρ) := by
  have hm_cont := continuous_zsModPhi hq_cont hq_int hρ
  rw [isZSSolution_iff]
  intro x
  have hint1 := (integrableOn_q_mul_of_le hq_cont hq_int hm_cont.snd measurableSet_Iic
    fun t (ht : t ≤ x + 1) ↦ (le_max_right _ _).trans
      (norm_zsModPhi_le hq_cont hq_int hρ ht)).mono_set Iio_subset_Iic_self
  have hint2 := (integrableOn_cexp_q_mul_of_le hq_cont hq_int hρ hm_cont.fst
    fun t (ht : t ≤ x + 1) ↦ (le_max_left _ _).trans
      (norm_zsModPhi_le hq_cont hq_int hρ ht)).mono_set Iio_subset_Iic_self
  have hm1_deriv : HasDerivAt (fun t : ℝ ↦ (zsModPhi q ρ t).1)
      ((q x : ℂ) * (zsModPhi q ρ x).2) x := by
    have heq : (fun t : ℝ ↦ (zsModPhi q ρ t).1) =
        fun t : ℝ ↦ 1 + ∫ s in Iio t, (q s : ℂ) * (zsModPhi q ρ s).2 :=
      funext fun t ↦ (zsModPhi_volterra hq_cont hq_int hρ t).1
    rw [heq]; simpa using (hasDerivAt_integral_Iio hint1
      (((continuous_ofReal.comp hq_cont).mul hm_cont.snd).continuousAt)).const_add 1
  have hm2_deriv : HasDerivAt (fun t : ℝ ↦ (zsModPhi q ρ t).2)
      (2 * Complex.I * ρ * (zsModPhi q ρ x).2 - (q x : ℂ) * (zsModPhi q ρ x).1) x := by
    have hd_exp : HasDerivAt (fun t : ℝ ↦ -Complex.exp (2 * Complex.I * ρ * (t : ℂ)))
        (-(2 * Complex.I * ρ * Complex.exp (2 * Complex.I * ρ * (x : ℂ)))) x :=
      (hasDerivAt_cexp_mul_ofReal (2 * Complex.I * ρ) x).neg
    have hd_int := hasDerivAt_integral_Iio hint2
      ((((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
        (continuous_ofReal.comp hq_cont)).mul hm_cont.fst).continuousAt)
    have hprod : HasDerivAt (fun t : ℝ ↦ (-Complex.exp (2 * Complex.I * ρ * (t : ℂ))) *
        ∫ s in Iio t, Complex.exp (-2 * Complex.I * ρ * (s : ℂ)) *
          (q s : ℂ) * (zsModPhi q ρ s).1) _ x := hd_exp.mul hd_int
    have heq : (fun t : ℝ ↦ (zsModPhi q ρ t).2) =
        fun t : ℝ ↦ (-Complex.exp (2 * Complex.I * ρ * (t : ℂ))) *
          ∫ s in Iio t, Complex.exp (-2 * Complex.I * ρ * (s : ℂ)) *
            (q s : ℂ) * (zsModPhi q ρ s).1 :=
      funext fun t ↦ (zsModPhi_volterra hq_cont hq_int hρ t).2
    rw [← heq] at hprod; convert hprod using 1
    have hv2 := (zsModPhi_volterra hq_cont hq_int hρ x).2
    have hexp_cancel : Complex.exp (2 * Complex.I * ρ * (x : ℂ)) *
        Complex.exp (-2 * Complex.I * ρ * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    rw [hv2]; linear_combination ((q x : ℂ) * (zsModPhi q ρ x).1) * hexp_cancel
  have hd_pref := hasDerivAt_cexp_mul_ofReal (-Complex.I * ρ) x
  refine ⟨?_, ?_⟩
  · have hfn : (fun t : ℝ ↦ (zsJostPhi q ρ t).1) =
        fun t : ℝ ↦ Complex.exp (-Complex.I * ρ * (t : ℂ)) * (zsModPhi q ρ t).1 := rfl
    rw [hfn]; convert hd_pref.mul hm1_deriv using 1
    simp only [zsJostPhi_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; dsimp [zsModPhi]; ring
  · have hfn : (fun t : ℝ ↦ (zsJostPhi q ρ t).2) =
        fun t : ℝ ↦ Complex.exp (-Complex.I * ρ * (t : ℂ)) * (zsModPhi q ρ t).2 := rfl
    rw [hfn]; convert hd_pref.mul hm2_deriv using 1
    simp only [zsJostPhi_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; dsimp [zsModPhi]; ring

/-- Right Jost function `zsJostPsi q ρ` solves the Zakharov-Shabat system for continuous `L¹`
potentials in `0 ≤ Im ρ`. -/
theorem isZSSolution_zsJostPsi {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : IsZSSolution q ρ (zsJostPsi q ρ) := by
  have h := (isZSSolution_zsJostPhi (q := fun s ↦ q (-s))
    (hq_cont.comp continuous_neg) hq_int.comp_neg hρ).reflect
  have hq_eq : (fun x ↦ (fun s ↦ q (-s)) (-x)) = q := by ext x; simp
  rw [hq_eq] at h; rwa [zsJostPsi_def]

/-- Left Jost asymptotics `e^{i ρ x} φ(ρ, x) → (1, 0)` as `x → -∞`. -/
theorem tendsto_zsJostPhi_atBot {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * ρ * (x : ℂ)) • zsJostPhi q ρ x)
      atBot (𝓝 ((1 : ℂ), (0 : ℂ))) := by
  have cancel : ∀ x : ℝ, Complex.exp (Complex.I * ρ * (x : ℂ)) • zsJostPhi q ρ x =
      zsModPhi q ρ x := fun x ↦ by
    rw [zsJostPhi_apply, smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * ρ * (x : ℂ) + -Complex.I * ρ * (x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]; rfl
  simp_rw [cancel]; rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun x ↦
    zsTauNeg q x * ∑' k : ℕ, (zsTauNeg q 0) ^ k / (k.factorial : ℝ)) ?_
    (by simpa using (tendsto_zsTauNeg_atBot q).mul_const _)
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with x (hx : x ≤ 0)
  have hsum := summable_zsVolterraIter hq_cont hq_int hρ x
  have hsub : zsModPhi q ρ x - (1, 0) = ∑' k : ℕ, zsVolterraIter q ρ (k + 1) x := by
    dsimp [zsModPhi]; rw [hsum.tsum_eq_zero_add, zsVolterraIter_zero, add_sub_cancel_left]
  rw [hsub]
  have hsum1 : Summable (fun k ↦ zsVolterraIter q ρ (k + 1) x) := (summable_nat_add_iff 1).mpr hsum
  refine (norm_tsum_le_tsum_norm hsum1.norm).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum1.norm
    ((Real.summable_pow_div_factorial (zsTauNeg q 0)).mul_left (zsTauNeg q x))
  calc ‖zsVolterraIter q ρ (k + 1) x‖
    ≤ (zsTauNeg q x) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      (zsVolterraIter_cont_and_bound hq_cont hq_int hρ (k + 1)).2 x
    _ = zsTauNeg q x * ((zsTauNeg q x) ^ k / ((k + 1).factorial : ℝ)) := by
      rw [pow_succ', mul_div_assoc]
    _ ≤ zsTauNeg q x * ((zsTauNeg q 0) ^ k / (k.factorial : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (zsTauNeg_nonneg q x)
      have hpow := pow_le_pow_left₀ (zsTauNeg_nonneg q x) (zsTauNeg_mono hq_int hx) k
      have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
        (div_le_div_of_nonneg_left (pow_nonneg (zsTauNeg_nonneg q 0) k)
          (Nat.cast_pos.mpr k.factorial_pos) hfac)

/-- Right Jost asymptotics `e^{-i ρ x} ψ(ρ, x) → (0, 1)` as `x → +∞`. -/
theorem tendsto_zsJostPsi_atTop {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-Complex.I * ρ * (x : ℂ)) • zsJostPsi q ρ x)
      atTop (𝓝 ((0 : ℂ), (1 : ℂ))) := by
  have hphi := (tendsto_zsJostPhi_atBot (q := fun s ↦ q (-s))
    (hq_cont.comp continuous_neg) hq_int.comp_neg hρ).comp tendsto_neg_atTop_atBot
  refine (continuous_swap.continuousAt.tendsto.comp hphi).congr fun x ↦ ?_
  simp [Function.comp_apply, zsJostPsi_apply, ofReal_neg, Prod.swap]

/-- Uniqueness of the left Jost solution `zsJostPhi q ρ` among solutions with
`e^{i ρ x} n(x) → (1, 0)` as `x → -∞`. -/
theorem eq_zsJostPhi_of_isZSSolution {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n)
    (hasymp : Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * ρ * (x : ℂ)) • n x)
      atBot (𝓝 ((1 : ℂ), (0 : ℂ)))) :
    n = zsJostPhi q ρ := by
  let diff : ℝ → ℂ × ℂ := fun x ↦ n x - zsJostPhi q ρ x
  have hdiff_sol : IsZSSolution q ρ diff := hn.sub (isZSSolution_zsJostPhi hq_cont hq_int hρ)
  let d : ℝ → ℂ × ℂ := fun x ↦ Complex.exp (Complex.I * ρ * (x : ℂ)) • diff x
  have hd_lim : Tendsto d atBot (𝓝 0) := by
    simpa [d, diff, smul_sub] using hasymp.sub (tendsto_zsJostPhi_atBot hq_cont hq_int hρ)
  have hd_cont : Continuous d :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).smul
      hdiff_sol.continuous
  have hd1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (d s).1) ((q t : ℂ) * (d t).2) t := fun t ↦ by
    have hfn : (fun s : ℝ ↦ (d s).1) =
        fun s : ℝ ↦ Complex.exp (Complex.I * ρ * (s : ℂ)) * (diff s).1 := rfl
    rw [hfn]; convert (hasDerivAt_cexp_mul_ofReal (Complex.I * ρ) t).mul
      (isZSSolution_iff.mp hdiff_sol t).1 using 1
    simp [d]; ring
  have hw2_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * (s : ℂ)) * (d s).2)
        (-Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (d t).1) t := fun t ↦ by
    have hfn : (fun s : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * (s : ℂ)) * (d s).2) =
        fun s : ℝ ↦ Complex.exp (-Complex.I * ρ * (s : ℂ)) * (diff s).2 := by
      ext s; simp only [d, Prod.smul_snd, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hfn]; convert (hasDerivAt_cexp_mul_ofReal (-Complex.I * ρ) t).mul
      (isZSSolution_iff.mp hdiff_sol t).2 using 1
    simp only [d, Prod.smul_fst, smul_eq_mul]
    have hexp2 : Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) *
        Complex.exp (Complex.I * ρ * (t : ℂ)) = Complex.exp (-Complex.I * ρ * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -(q t : ℂ) * (diff t).1 * hexp2
  have hd_bound_exist : ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ B, ‖d t‖ ≤ C := fun B ↦ by
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
      ((by simpa using hd_lim.norm : Tendsto (fun t ↦ ‖d t‖) atBot (𝓝 0)).eventually
        (Iic_mem_nhds zero_lt_one))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (min A B) B) hd_cont.continuousOn
    refine ⟨max 1 (max M 0), by positivity, fun t htB ↦ ?_⟩
    by_cases htA : t ≤ A
    · exact (hA t htA).trans (le_max_left _ _)
    · push Not at htA
      exact (hM t ⟨(min_le_left A B).trans htA.le, htB⟩).trans
        ((le_max_left M 0).trans (le_max_right _ _))
  have hd_volterra : ∀ x : ℝ,
      (d x).1 = ∫ t in Iio x, (q t : ℂ) * (d t).2 ∧
      (d x).2 = -∫ t in Iio x,
        Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))) * (q t : ℂ) * (d t).1 := fun x ↦ by
    obtain ⟨C, _, hC⟩ := hd_bound_exist x
    have hv1 : (d x).1 = ∫ t in Iio x, (q t : ℂ) * (d t).2 := by
      have hd1_lim : Tendsto (fun t : ℝ ↦ (d t).1) atBot (𝓝 0) :=
        continuous_fst.continuousAt.tendsto.comp hd_lim
      rw [← integral_Iic_eq_integral_Iio, integral_Iic_of_hasDerivAt_of_tendsto'
        (fun t _ ↦ hd1_deriv t) (integrableOn_q_mul_of_le hq_cont hq_int hd_cont.snd
          measurableSet_Iic fun t ht ↦ (le_max_right _ _).trans (hC t ht)) hd1_lim, sub_zero]
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ -Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (d t).1)
        (Iic x) volume :=
      (integrableOn_cexp_q_mul_of_le hq_cont hq_int hρ hd_cont.fst
        fun t ht ↦ (le_max_left _ _).trans (hC t ht)).neg.congr_fun
        (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Iic
    have hw2_lim : Tendsto (fun s : ℝ ↦ Complex.exp (-2 * Complex.I * ρ * (s : ℂ)) * (d s).2)
        atBot (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s : ℝ ↦ ‖(d s).2‖) ?_
        (by simpa using (continuous_snd.continuousAt.tendsto.comp hd_lim :
          Tendsto (fun s : ℝ ↦ (d s).2) atBot (𝓝 0)).norm)
      filter_upwards [Iic_mem_atBot (0 : ℝ)] with s (hs : s ≤ 0)
      have he := norm_exp_neg_two_I_mul_le hρ hs
      rw [max_self, mul_zero, Real.exp_zero] at he
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)
    have hv2_aux : Complex.exp (-2 * Complex.I * ρ * (x : ℂ)) * (d x).2 =
        ∫ t in Iio x, -Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (d t).1 := by
      rw [← integral_Iic_eq_integral_Iio,
        integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hw2_deriv t) hint2 hw2_lim, sub_zero]
    refine ⟨hv1, ?_⟩
    have hv2_mul := congr_arg (fun z ↦ Complex.exp (2 * Complex.I * ρ * (x : ℂ)) * z) hv2_aux
    have hexp_cancel : Complex.exp (2 * Complex.I * ρ * (x : ℂ)) *
        Complex.exp (-2 * Complex.I * ρ * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    change Complex.exp (2 * Complex.I * ρ * (x : ℂ)) *
        (Complex.exp (-2 * Complex.I * ρ * (x : ℂ)) * (d x).2) =
      Complex.exp (2 * Complex.I * ρ * (x : ℂ)) *
        ∫ t in Iio x, -Complex.exp (-2 * Complex.I * ρ * (t : ℂ)) * (q t : ℂ) * (d t).1 at hv2_mul
    rw [← mul_assoc, hexp_cancel, one_mul, ← MeasureTheory.integral_const_mul] at hv2_mul
    rw [hv2_mul, ← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    have hexp : 2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ)) =
        2 * Complex.I * ρ * (x : ℂ) + (-2 * Complex.I * ρ * (t : ℂ)) := by ring
    rw [hexp, Complex.exp_add]; ring
  have hd_zero_all : ∀ x₀ : ℝ, d x₀ = 0 := fun x₀ ↦ by
    obtain ⟨C, _, hC⟩ := hd_bound_exist x₀
    have hiter : ∀ k : ℕ, ∀ t ≤ x₀,
        ‖d t‖ ≤ C * ((zsTauNeg q t) ^ k / (k.factorial : ℝ)) := by
      intro k; induction k with
      | zero => intro t ht; simpa using hC t ht
      | succ k ih =>
        intro t ht; rw [Prod.norm_def, max_le_iff]
        have hdom_int := ((integrableOn_abs_mul_zsTauNeg_pow hq_cont hq_int k t).mono_set
          Iio_subset_Iic_self).const_mul C
        have hint_val : (∫ s in Iio t, C * (|q s| * ((zsTauNeg q s) ^ k / (k.factorial : ℝ)))) =
            C * ((zsTauNeg q t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          rw [MeasureTheory.integral_const_mul,
            integral_Iio_abs_mul_zsTauNeg_pow hq_cont hq_int k t]
        refine ⟨?_, ?_⟩
        · rw [(hd_volterra t).1, ← hint_val]
          refine MeasureTheory.norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Iio] with s (hs : s < t)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (ih s (hs.le.trans ht)))
            (abs_nonneg _)).trans_eq (by ring)
        · rw [(hd_volterra t).2, norm_neg, ← hint_val]
          refine MeasureTheory.norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Iio] with s (hs : s < t)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul
            (mul_le_mul_of_nonneg_right (norm_exp_two_I_mul_sub_le_one hρ hs.le) (abs_nonneg _))
            ((le_max_left _ _).trans (ih s (hs.le.trans ht)))
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact norm_le_zero_iff.mp (ge_of_tendsto
      (by simpa using
        (Real.summable_pow_div_factorial (zsTauNeg q x₀)).tendsto_atTop_zero.const_mul C)
      (Filter.Eventually.of_forall fun k ↦ hiter k x₀ le_rfl))
  funext x₀
  have hmul : Complex.exp (-Complex.I * ρ * (x₀ : ℂ)) • d x₀ = diff x₀ := by
    simp only [d, smul_smul, ← Complex.exp_add]
    have h0 : -Complex.I * ρ * (x₀ : ℂ) + Complex.I * ρ * (x₀ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hdiff0 : diff x₀ = 0 := by rw [← hmul, hd_zero_all x₀, smul_zero]
  exact sub_eq_zero.mp hdiff0

/-- Uniqueness of the right Jost solution `zsJostPsi q ρ` among solutions with
`e^{-i ρ x} n(x) → (0, 1)` as `x → +∞`. -/
theorem eq_zsJostPsi_of_isZSSolution {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q ρ n)
    (hasymp : Tendsto (fun x : ℝ ↦ Complex.exp (-Complex.I * ρ * (x : ℂ)) • n x)
      atTop (𝓝 ((0 : ℂ), (1 : ℂ)))) :
    n = zsJostPsi q ρ := by
  let n_rev : ℝ → ℂ × ℂ := fun y ↦ ((n (-y)).2, (n (-y)).1)
  have hasymp_rev : Tendsto (fun y : ℝ ↦ Complex.exp (Complex.I * ρ * (y : ℂ)) • n_rev y)
      atBot (𝓝 ((1 : ℂ), (0 : ℂ))) := by
    refine (continuous_swap.continuousAt.tendsto.comp
      (hasymp.comp tendsto_neg_atBot_atTop)).congr fun y ↦ ?_
    simp [Function.comp_apply, n_rev, ofReal_neg, Prod.swap]
  have heq := eq_zsJostPhi_of_isZSSolution (hq_cont.comp continuous_neg) hq_int.comp_neg hρ
    hn.reflect hasymp_rev
  funext x
  have hx : n_rev (-x) = zsJostPhi (fun s ↦ q (-s)) ρ (-x) := congr_fun heq (-x)
  rw [zsJostPsi_apply, ← hx]; simp [n_rev]

private theorem zsVolterraIter_neg_star (q : ℝ → ℝ) (ρ : ℂ) :
    ∀ (k : ℕ) (x : ℝ), zsVolterraIter q (-star ρ) k x =
      (star (zsVolterraIter q ρ k x).1, star (zsVolterraIter q ρ k x).2)
  | 0, _ => by simp
  | k + 1, x => by
    have ih := zsVolterraIter_neg_star q ρ k
    ext
    · simp only [zsVolterraIter_succ, ih]
      have hconj : (fun t : ℝ ↦ (q t : ℂ) * star (zsVolterraIter q ρ k t).2) =
          fun t : ℝ ↦ (starRingEnd ℂ) ((q t : ℂ) * (zsVolterraIter q ρ k t).2) := by ext t; simp
      rw [hconj, integral_conj]; rfl
    · simp only [zsVolterraIter_succ, ih, star_neg, neg_inj]
      change ∫ t in Iio x,
          Complex.exp (2 * Complex.I * -star ρ * ((x : ℂ) - (t : ℂ))) *
            (q t : ℂ) * star (zsVolterraIter q ρ k t).1 =
        (starRingEnd ℂ) (∫ t in Iio x,
          Complex.exp (2 * Complex.I * ρ * ((x : ℂ) - (t : ℂ))) *
            (q t : ℂ) * (zsVolterraIter q ρ k t).1)
      rw [← integral_conj]; refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      simp only [Complex.star_def, map_mul, map_sub, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_conj]
      congr 3; ring

/-- Conjugation symmetry of the left Jost solution: `φ(-conj ρ, x) = conj φ(ρ, x)`. -/
theorem zsJostPhi_neg_star (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPhi q (-star ρ) x = (star (zsJostPhi q ρ x).1, star (zsJostPhi q ρ x).2) := by
  rw [zsJostPhi_apply, zsJostPhi_apply]
  let e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.prodCongr Complex.conjCLE Complex.conjCLE
  have htsum : (∑' k : ℕ, zsVolterraIter q (-star ρ) k x) =
      e (∑' k : ℕ, zsVolterraIter q ρ k x) := by
    rw [e.map_tsum]; exact tsum_congr fun k ↦ zsVolterraIter_neg_star q ρ k x
  have hexp : Complex.exp (-Complex.I * -star ρ * (x : ℂ)) =
      star (Complex.exp (-Complex.I * ρ * (x : ℂ))) := by
    change _ = (starRingEnd ℂ) _; rw [← Complex.exp_conj]; congr 1; simp
  rw [htsum, hexp]; ext <;> simp [e]

/-- Conjugation symmetry of the right Jost solution: `ψ(-conj ρ, x) = conj ψ(ρ, x)`. -/
theorem zsJostPsi_neg_star (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPsi q (-star ρ) x = (star (zsJostPsi q ρ x).1, star (zsJostPsi q ρ x).2) := by
  rw [zsJostPsi_apply, zsJostPsi_apply, zsJostPhi_neg_star]

/-- Real-parameter conjugation symmetry `φ(-r, x) = conj φ(r, x)` for `r : ℝ`. -/
theorem zsJostPhi_neg_real (q : ℝ → ℝ) (r : ℝ) (x : ℝ) :
    zsJostPhi q (-(r : ℂ)) x = (star (zsJostPhi q r x).1, star (zsJostPhi q r x).2) := by
  simpa using zsJostPhi_neg_star q (r : ℂ) x

/-- Real-parameter conjugation symmetry `ψ(-r, x) = conj ψ(r, x)` for `r : ℝ`. -/
theorem zsJostPsi_neg_real (q : ℝ → ℝ) (r : ℝ) (x : ℝ) :
    zsJostPsi q (-(r : ℂ)) x = (star (zsJostPsi q r x).1, star (zsJostPsi q r x).2) := by
  simpa using zsJostPsi_neg_star q (r : ℂ) x

/-- Left Jost solution `φ(ρ, x)` never vanishes on `ℝ` when `0 ≤ Im ρ`. -/
theorem zsJostPhi_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) : zsJostPhi q ρ x ≠ (0, 0) := fun hzero ↦ by
  have hall := (isZSSolution_zsJostPhi hq_cont hq_int hρ).eq_zero_of_apply_eq_zero hq_cont hzero
  have hlim := tendsto_zsJostPhi_atBot hq_cont hq_int hρ
  have hall0 : (fun y : ℝ ↦ Complex.exp (Complex.I * ρ * (y : ℂ)) • zsJostPhi q ρ y) =
      fun _ ↦ ((0 : ℂ), (0 : ℂ)) := by ext y <;> simp [hall y]
  rw [hall0] at hlim
  exact zero_ne_one (congr_arg Prod.fst (tendsto_nhds_unique tendsto_const_nhds hlim))

/-- Right Jost solution `ψ(ρ, x)` never vanishes on `ℝ` when `0 ≤ Im ρ`. -/
theorem zsJostPsi_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) : zsJostPsi q ρ x ≠ (0, 0) := by
  rw [zsJostPsi_apply]; intro h0
  exact zsJostPhi_ne_zero (hq_cont.comp continuous_neg) hq_int.comp_neg hρ (-x)
    (Prod.ext (congr_arg Prod.snd h0) (congr_arg Prod.fst h0))

/-- At `ρ = i / 2`, both components of `φ(i / 2, x)` are real-valued. -/
theorem zsJostPhi_half_I_im_eq_zero (q : ℝ → ℝ) (x : ℝ) :
    ((zsJostPhi q (Complex.I / 2) x).1).im = 0 ∧ ((zsJostPhi q (Complex.I / 2) x).2).im = 0 := by
  have hfixed : -star (Complex.I / 2) = Complex.I / 2 := by simp; ring
  have h := zsJostPhi_neg_star q (Complex.I / 2) x; rw [hfixed] at h
  exact ⟨Complex.conj_eq_iff_im.mp (congr_arg Prod.fst h).symm,
    Complex.conj_eq_iff_im.mp (congr_arg Prod.snd h).symm⟩

/-- At `ρ = i / 2`, both components of `ψ(i / 2, x)` are real-valued. -/
theorem zsJostPsi_half_I_im_eq_zero (q : ℝ → ℝ) (x : ℝ) :
    ((zsJostPsi q (Complex.I / 2) x).1).im = 0 ∧ ((zsJostPsi q (Complex.I / 2) x).2).im = 0 := by
  have hfixed : -star (Complex.I / 2) = Complex.I / 2 := by simp; ring
  have h := zsJostPsi_neg_star q (Complex.I / 2) x; rw [hfixed] at h
  exact ⟨Complex.conj_eq_iff_im.mp (congr_arg Prod.fst h).symm,
    Complex.conj_eq_iff_im.mp (congr_arg Prod.snd h).symm⟩

/-- At `ρ = i / 2`, `φ(i / 2, x)` never vanishes on `ℝ`. -/
theorem zsJostPhi_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsJostPhi q (Complex.I / 2) x ≠ (0, 0) :=
  zsJostPhi_ne_zero hq_cont hq_int (by simp) x

/-- At `ρ = i / 2`, `ψ(i / 2, x)` never vanishes on `ℝ`. -/
theorem zsJostPsi_half_I_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) : zsJostPsi q (Complex.I / 2) x ≠ (0, 0) :=
  zsJostPsi_ne_zero hq_cont hq_int (by simp) x

/-- Left Jost solution for the zero potential: `φ(ρ, x) = (e^{-i ρ x}, 0)`. -/
@[simp] theorem zsJostPhi_zero (ρ : ℂ) (x : ℝ) :
    zsJostPhi 0 ρ x = (Complex.exp (-Complex.I * ρ * (x : ℂ)), 0) := by
  rw [zsJostPhi_apply]
  have hiter : ∀ k ≠ 0, zsVolterraIter 0 ρ k x = 0 := fun k hk ↦ by
    cases k with
    | zero => exact absurd rfl hk
    | succ m => simp [zsVolterraIter_succ]
  rw [tsum_eq_single 0 hiter, zsVolterraIter_zero]; simp

/-- Right Jost solution for the zero potential: `ψ(ρ, x) = (0, e^{i ρ x})`. -/
@[simp] theorem zsJostPsi_zero (ρ : ℂ) (x : ℝ) :
    zsJostPsi 0 ρ x = (0, Complex.exp (Complex.I * ρ * (x : ℂ))) := by
  have hzero : (fun _s : ℝ ↦ (0 : ℝ → ℝ) (-_s)) = 0 := rfl
  rw [zsJostPsi_apply, hzero, zsJostPhi_zero]; simp

end Papers.arxiv_2505_02169
