module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2501_07379.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Infinitesimal Reproduction Operator Moment Algebra

This module formalizes polynomial moment integrability under exponential tail decay, normalized
Gaussian offspring kernel moments, and the exact central-moment algebra of the normalized sexual
reproduction operator `reproductionOp` in `arXiv:2501.07379`. All proofs hold under standard Lean
axioms.

## Main results

* `integrable_abs_pow_mul_of_exp_decay`, `integrable_abs_pow_mul_of_le`,
  `integrable_abs_sub_pow_mul_of_le`, `integrable_sub_pow_mul_of_le`,
  `integrable_abs_pow_mul_offspringKernel`, `integrable_pow_mul_offspringKernel`: integrability
  of polynomial moments for exponentially decaying densities and for `offspringKernel`.
* `gaussianEvenMoment`, `integral_even_pow_mul_offspringKernel`,
  `integral_odd_pow_mul_offspringKernel`: normalized even moments, scaling law, and odd-moment
  vanishing for `offspringKernel`.
* `reproductionOp_nonneg`, `continuous_reproductionOp`, `reproductionOp_le_exp_neg_mul_abs`,
  `integrable_abs_pow_mul_reproductionOp_of_exp_decay`, `integral_reproductionOp_eq_one`,
  `integral_mul_reproductionOp`, `integral_sq_sub_mean_mul_reproductionOp`,
  `integral_sq_sub_mean_mul_reproductionOp_sub`,
  `integral_even_pow_sub_mean_mul_reproductionOp`: positivity, continuity, exponential tail
  preservation, mass conservation, mean preservation, and exact second and higher even central
  moment identities for `reproductionOp`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory
open scoped NNReal ENNReal

/-! ### 1. Polynomial Moment Integrability and Gaussian Offspring Moments -/

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero ℝ ℝ volume
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_add_three {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    (∫ x, f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
  have hfg : Integrable (fun x ↦ f x + g x) := hf.add hg
  exact (integral_add hfg hh).trans (congrArg (· + ∫ x, h x) (integral_add hf hg))

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * b ^ n := mul_pow 2 b n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg ha n]
  · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * a ^ n := mul_pow 2 a n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg hb n]

private lemma abs_pow_le_one_add_abs_pow_of_le {x : ℝ} {j N : ℕ} (hj : j ≤ N) :
    |x| ^ j ≤ 1 + |x| ^ N := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) N]
  · linarith [pow_le_pow_right₀ hx.le hj]

private lemma offspringKernel_le_inv_mul_sqrt_pi {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    offspringKernel ε z ≤ (ε * Real.sqrt Real.pi)⁻¹ := by
  rw [offspringKernel_apply]
  have hexp : Real.exp (-(z ^ 2) / ε ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (sq_nonneg ε))
  have hpre : 0 ≤ (ε * Real.sqrt Real.pi)⁻¹ := by positivity
  simpa using mul_le_mul_of_nonneg_left hexp hpre

private lemma integrable_offspringKernel_mul_prod {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) (volume.prod volume) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (volume.prod volume) := hq.mul_prod hq
  refine (hprod.norm.const_mul (ε * Real.sqrt Real.pi)⁻¹).mono'
    (((continuous_offspringKernel ε).comp
      (continuous_const.sub ((continuous_fst.add continuous_snd).div_const 2))
      |>.aestronglyMeasurable).mul hprod.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change ‖offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)‖ ≤
    (ε * Real.sqrt Real.pi)⁻¹ * ‖q p.1 * q p.2‖
  rw [norm_mul, Real.norm_of_nonneg (offspringKernel_nonneg hε _)]
  exact mul_le_mul_of_nonneg_right (offspringKernel_le_inv_mul_sqrt_pi hε _) (norm_nonneg _)

/-- Exponential tail decay of a nonnegative measurable density implies integrability of all
polynomial moments. -/
theorem integrable_abs_pow_mul_of_exp_decay {q : ℝ → ℝ}
    (hq_meas : AEStronglyMeasurable q volume) (hq_nn : ∀ x, 0 ≤ q x)
    {β C : ℝ} (hβ : 0 < β) (htail : ∀ x, q x ≤ C * Real.exp (-β * |x|))
    (m : ℕ) : Integrable (fun x ↦ |x| ^ m * q x) := by
  have hhalf : 0 < β / 2 := half_pos hβ
  have hdom : Integrable (fun x : ℝ ↦
      C * ((m.factorial : ℝ) / (β / 2) ^ m) * Real.exp (-(β / 2 * |x|))) :=
    (TauCeti.integrable_exp_neg_mul_abs hhalf).const_mul _
  refine hdom.mono' (((continuous_abs.pow m).aestronglyMeasurable).mul hq_meas) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) m) (hq_nn x))]
  have hterm : ((β / 2) * |x|) ^ m / (m.factorial : ℝ) ≤ Real.exp ((β / 2) * |x|) :=
    Real.pow_div_factorial_le_exp ((β / 2) * |x|) (mul_nonneg hhalf.le (abs_nonneg x)) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hb_pos : 0 < (β / 2) ^ m := pow_pos hhalf m
  have hpow : |x| ^ m ≤ ((m.factorial : ℝ) / (β / 2) ^ m) * Real.exp ((β / 2) * |x|) := by
    rw [mul_pow] at hterm
    calc |x| ^ m = (((β / 2) ^ m * |x| ^ m) / (m.factorial : ℝ)) *
            ((m.factorial : ℝ) / (β / 2) ^ m) := by field_simp [hfac_pos.ne', hb_pos.ne']
      _ ≤ Real.exp ((β / 2) * |x|) * ((m.factorial : ℝ) / (β / 2) ^ m) :=
          mul_le_mul_of_nonneg_right hterm (div_nonneg hfac_pos.le hb_pos.le)
      _ = ((m.factorial : ℝ) / (β / 2) ^ m) * Real.exp ((β / 2) * |x|) := mul_comm _ _
  calc |x| ^ m * q x ≤ (((m.factorial : ℝ) / (β / 2) ^ m) * Real.exp ((β / 2) * |x|)) *
          (C * Real.exp (-β * |x|)) :=
        mul_le_mul hpow (htail x) (hq_nn x) (by positivity)
    _ = C * ((m.factorial : ℝ) / (β / 2) ^ m) *
          (Real.exp ((β / 2) * |x|) * Real.exp (-β * |x|)) := by ring
    _ = C * ((m.factorial : ℝ) / (β / 2) ^ m) * Real.exp (-(β / 2 * |x|)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Integrability of `q` and `|x| ^ N * q x` implies integrability of `|x| ^ j * q x` for every
`j ≤ N`. -/
theorem integrable_abs_pow_mul_of_le {q : ℝ → ℝ} (hq : Integrable q)
    {N : ℕ} (hqN : Integrable (fun x ↦ |x| ^ N * q x)) {j : ℕ} (hj : j ≤ N) :
    Integrable (fun x ↦ |x| ^ j * q x) := by
  refine (hq.norm.add hqN.norm).mono'
    (((continuous_abs.pow j).aestronglyMeasurable).mul hq.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change ‖|x| ^ j * q x‖ ≤ ‖q x‖ + ‖|x| ^ N * q x‖
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  linarith [mul_le_mul_of_nonneg_right (abs_pow_le_one_add_abs_pow_of_le hj (x := x))
    (abs_nonneg (q x))]

/-- Integrability of `q` and `|x| ^ N * q x` implies integrability of `|x - c| ^ j * q x` for
every `j ≤ N` and shift `c : ℝ`. -/
theorem integrable_abs_sub_pow_mul_of_le {q : ℝ → ℝ} (hq : Integrable q)
    {N : ℕ} (hqN : Integrable (fun x ↦ |x| ^ N * q x)) (c : ℝ) {j : ℕ} (hj : j ≤ N) :
    Integrable (fun x ↦ |x - c| ^ j * q x) := by
  have hdom : Integrable (fun x ↦ (2 : ℝ) ^ j * (‖|x| ^ j * q x‖ + |c| ^ j * ‖q x‖)) :=
    ((integrable_abs_pow_mul_of_le hq hqN hj).norm.add
      (hq.norm.const_mul (|c| ^ j))).const_mul ((2 : ℝ) ^ j)
  refine hdom.mono'
    ((((continuous_id.sub continuous_const).abs.pow j).aestronglyMeasurable).mul
      hq.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  have htri : |x - c| ≤ |x| + |c| := by simpa [sub_eq_add_neg] using abs_add_le x (-c)
  calc |x - c| ^ j * |q x| ≤ (|x| + |c|) ^ j * |q x| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) htri j) (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ j * (|x| ^ j + |c| ^ j)) * |q x| :=
        mul_le_mul_of_nonneg_right (pow_add_le_two_pow_mul (abs_nonneg x) (abs_nonneg c) j)
          (abs_nonneg _)
    _ = (2 : ℝ) ^ j * (|x| ^ j * |q x| + |c| ^ j * |q x|) := by ring

/-- Integrability of `q` and `|x| ^ N * q x` implies integrability of `(x - c) ^ j * q x` for
every `j ≤ N` and shift `c : ℝ`. -/
theorem integrable_sub_pow_mul_of_le {q : ℝ → ℝ} (hq : Integrable q)
    {N : ℕ} (hqN : Integrable (fun x ↦ |x| ^ N * q x)) (c : ℝ) {j : ℕ} (hj : j ≤ N) :
    Integrable (fun x ↦ (x - c) ^ j * q x) := by
  refine (integrable_abs_sub_pow_mul_of_le hq hqN c hj).norm.mono'
    ((((continuous_id.sub continuous_const).pow j).aestronglyMeasurable).mul
      hq.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs]

/-- Every absolute polynomial moment of `offspringKernel ε` is integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_offspringKernel (ε : ℝ) (m : ℕ) :
    Integrable (fun z ↦ |z| ^ m * offspringKernel ε z) := by
  by_cases hε0 : ε = 0
  · subst hε0
    have heq : (fun z : ℝ ↦ |z| ^ m * offspringKernel 0 z) = 0 := by
      ext z; simp [offspringKernel_apply]
    rw [heq]; exact integrable_zero ℝ ℝ volume
  · have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
    have hgauss : Integrable (fun z : ℝ ↦ |z| ^ m * Real.exp (-(z ^ 2) / ε ^ 2)) := by
      refine integrable_abs_pow_mul_of_exp_decay (C := Real.exp (ε ^ 2 / 4))
        (by fun_prop) (fun z ↦ Real.exp_nonneg _) one_pos (fun z ↦ ?_) m
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (|z| - ε ^ 2 / 2) ^ 2 / ε ^ 2 := div_nonneg (sq_nonneg _) hε2.le
      have hexp : (|z| - ε ^ 2 / 2) ^ 2 / ε ^ 2 = z ^ 2 / ε ^ 2 - |z| + ε ^ 2 / 4 := by
        have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
        field_simp [hε0]; nlinarith [hz2]
      have hsub : -(z ^ 2) / ε ^ 2 = -(z ^ 2 / ε ^ 2) := neg_div _ _
      linarith
    refine (hgauss.const_mul |(ε * Real.sqrt Real.pi)⁻¹|).mono'
      (((continuous_abs.pow m).mul (continuous_offspringKernel ε)).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [offspringKernel_apply]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_pos (Real.exp_pos _)]
    exact (by ring : |z| ^ m * (|(ε * Real.sqrt Real.pi)⁻¹| * Real.exp (-(z ^ 2) / ε ^ 2)) =
      |(ε * Real.sqrt Real.pi)⁻¹| * (|z| ^ m * Real.exp (-(z ^ 2) / ε ^ 2))).le

/-- Every signed polynomial moment of `offspringKernel ε` is integrable on `ℝ`. -/
theorem integrable_pow_mul_offspringKernel (ε : ℝ) (m : ℕ) :
    Integrable (fun z ↦ z ^ m * offspringKernel ε z) := by
  refine (integrable_abs_pow_mul_offspringKernel ε m).norm.mono'
    (((continuous_id.pow m).mul (continuous_offspringKernel ε)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs]

/-- Normalized `2m`-th moment `σ_m = ∫ z, z ^ (2 * m) * offspringKernel 1 z` of the unit-scale
offspring dispersion kernel. -/
noncomputable def gaussianEvenMoment (m : ℕ) : ℝ :=
  ∫ z, z ^ (2 * m) * offspringKernel 1 z

/-- Unapplied definitional equality for `gaussianEvenMoment`. -/
theorem gaussianEvenMoment_def :
    gaussianEvenMoment = fun m ↦ ∫ z, z ^ (2 * m) * offspringKernel 1 z := by
  rfl

/-- Pointwise evaluation of `gaussianEvenMoment`. -/
@[simp]
theorem gaussianEvenMoment_apply (m : ℕ) :
    gaussianEvenMoment m = ∫ z, z ^ (2 * m) * offspringKernel 1 z := by
  rfl

/-- Nonnegativity of `gaussianEvenMoment m` for every `m : ℕ`. -/
theorem gaussianEvenMoment_nonneg (m : ℕ) : 0 ≤ gaussianEvenMoment m := by
  rw [gaussianEvenMoment_apply]
  refine integral_nonneg fun z ↦ mul_nonneg ?_ (offspringKernel_nonneg zero_lt_one z)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg z) m

/-- Zeroth even moment of the unit-scale offspring kernel equals `1`. -/
theorem gaussianEvenMoment_zero : gaussianEvenMoment 0 = 1 := by
  simpa [gaussianEvenMoment_apply] using integral_offspringKernel_eq_one zero_lt_one

/-- First even moment (variance) of the unit-scale offspring kernel equals `1 / 2`. -/
theorem gaussianEvenMoment_one : gaussianEvenMoment 1 = 1 / 2 := by
  let v : ℝ≥0 := ⟨1 ^ 2 / 2, by positivity⟩
  have hv_val : (v : ℝ) = 1 / 2 := by change (1 : ℝ) ^ 2 / 2 = 1 / 2; norm_num
  have hv : v ≠ 0 := by
    intro h0; have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h0; linarith
  have hvar : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 v) = 1 / 2 := by
    rw [ProbabilityTheory.variance_id_gaussianReal, hv_val]
  have hid_int : (∫ x, id x ∂ProbabilityTheory.gaussianReal 0 v) = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable, hid_int,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hvar
  rw [gaussianEvenMoment_apply]
  refine Eq.trans ?_ hvar
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [id_eq, smul_eq_mul]
  rw [offspringKernel_eq_gaussianPDFReal zero_lt_one z, sub_zero]; ring

/-- Scaling law for even moments of `offspringKernel ε` when `0 < ε`. -/
theorem integral_even_pow_mul_offspringKernel {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (∫ z, z ^ (2 * m) * offspringKernel ε z) = gaussianEvenMoment m * ε ^ (2 * m) := by
  have hcomp := Measure.integral_comp_mul_left (fun z ↦ z ^ (2 * m) * offspringKernel ε z) ε
  have hpoint :
      (fun u ↦ (ε * u) ^ (2 * m) * offspringKernel ε (ε * u)) =
        fun u ↦ ε ^ (2 * m) * ε⁻¹ * (u ^ (2 * m) * offspringKernel 1 u) := by
    ext u
    rw [offspringKernel_apply, offspringKernel_apply, mul_pow,
      show -((ε * u) ^ 2) / ε ^ 2 = -(u ^ 2) / 1 ^ 2 by field_simp [hε.ne'],
      show (ε * Real.sqrt Real.pi)⁻¹ = ε⁻¹ * (1 * Real.sqrt Real.pi)⁻¹ by rw [one_mul, mul_inv]]
    ring
  rw [hpoint, integral_const_mul, ← gaussianEvenMoment_apply, abs_of_pos (inv_pos.mpr hε),
    smul_eq_mul] at hcomp
  have hmul := congrArg (ε * ·) hcomp
  have hlhs : ε * (ε ^ (2 * m) * ε⁻¹ * gaussianEvenMoment m) =
      gaussianEvenMoment m * ε ^ (2 * m) := by field_simp [hε.ne']
  have hrhs : ε * (ε⁻¹ * ∫ y, y ^ (2 * m) * offspringKernel ε y) =
      ∫ y, y ^ (2 * m) * offspringKernel ε y := by
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  linarith

/-- Odd polynomial moments of `offspringKernel ε` vanish identically by symmetry. -/
theorem integral_odd_pow_mul_offspringKernel (ε : ℝ) (m : ℕ) :
    (∫ z, z ^ (2 * m + 1) * offspringKernel ε z) = 0 := by
  have hsym := integral_neg_eq_self (fun z ↦ z ^ (2 * m + 1) * offspringKernel ε z) volume
  have hodd :
      (fun z ↦ (-z) ^ (2 * m + 1) * offspringKernel ε (-z)) =
        fun z ↦ -(z ^ (2 * m + 1) * offspringKernel ε z) := by
    ext z; rw [Odd.neg_pow ⟨m, rfl⟩, offspringKernel_neg, neg_mul]
  rw [hodd, integral_neg] at hsym
  linarith

/-! ### 2. Positivity, Tail Decay, and Central Moment Algebra of `reproductionOp` -/

/-- Nonnegativity preservation of `reproductionOp ε` for `0 < ε`. -/
theorem reproductionOp_nonneg {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ} (hq_nn : ∀ x, 0 ≤ q x) (x : ℝ) :
    0 ≤ reproductionOp ε q x := by
  rw [reproductionOp_apply]
  refine integral_nonneg fun y ↦ integral_nonneg fun y' ↦ ?_
  exact mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hq_nn y) (hq_nn y'))

/-- Continuity of `reproductionOp ε q` whenever `0 < ε` and `q` is integrable. -/
theorem continuous_reproductionOp {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ} (hq : Integrable q) :
    Continuous (reproductionOp ε q) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (volume.prod volume) := hq.mul_prod hq
  let F : ℝ → ℝ × ℝ → ℝ := fun x p ↦
    offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)
  have hrepr : reproductionOp ε q = fun x ↦ ∫ p, F x p ∂(volume.prod volume) := by
    ext x
    rw [reproductionOp_apply, integral_prod (F x) (integrable_offspringKernel_mul_prod hε hq x)]
  rw [hrepr]
  refine continuous_of_dominated
    (fun x ↦ (integrable_offspringKernel_mul_prod hε hq x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun p ↦ ?_)
    (hprod.norm.const_mul (ε * Real.sqrt Real.pi)⁻¹)
    (Filter.Eventually.of_forall fun p ↦
      ((continuous_offspringKernel ε).comp
        (continuous_id.sub continuous_const)).mul continuous_const)
  change ‖offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)‖ ≤
    (ε * Real.sqrt Real.pi)⁻¹ * ‖q p.1 * q p.2‖
  rw [norm_mul, Real.norm_of_nonneg (offspringKernel_nonneg hε _)]
  exact mul_le_mul_of_nonneg_right (offspringKernel_le_inv_mul_sqrt_pi hε _) (norm_nonneg _)

/-- Exponential tail decay with rate `β > 0` is preserved by `reproductionOp ε` for `0 < ε`. -/
theorem reproductionOp_le_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_meas : AEStronglyMeasurable q volume) (hq_nn : ∀ x, 0 ≤ q x)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (htail : ∀ x, q x ≤ C * Real.exp (-β * |x|)) :
    ∃ C' ≥ 0, ∀ x, reproductionOp ε q x ≤ C' * Real.exp (-β * |x|) := by
  have hhalf : 0 < β / 2 := half_pos hβ
  let K : ℝ := (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (β ^ 2 * ε ^ 2 / 4)
  have hK : 0 ≤ K := by positivity
  let C' : ℝ := K * C ^ 2 * (4 / β) ^ 2
  refine ⟨C', by positivity, fun x ↦ ?_⟩
  rw [reproductionOp_apply]
  have hexp_int : Integrable (fun y : ℝ ↦ Real.exp (-(β / 2 * |y|))) :=
    TauCeti.integrable_exp_neg_mul_abs hhalf
  have hexp_val : (∫ y : ℝ, Real.exp (-(β / 2 * |y|))) = 4 / β := by
    rw [TauCeti.integral_exp_neg_mul_abs hhalf]; field_simp [hβ.ne']; ring
  have hq_int : Integrable q := by
    simpa using integrable_abs_pow_mul_of_exp_decay hq_meas hq_nn hβ htail 0
  have hker_bound : ∀ z : ℝ, offspringKernel ε z ≤ K * Real.exp (-β * |z|) := by
    intro z
    rw [offspringKernel_apply]; dsimp [K]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (|z| / ε - β * ε / 2) ^ 2 := sq_nonneg _
    have hexpand : (|z| / ε - β * ε / 2) ^ 2 = z ^ 2 / ε ^ 2 - β * |z| + β ^ 2 * ε ^ 2 / 4 := by
      have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
      field_simp [hε.ne']; nlinarith [hz2]
    have hneg : -(z ^ 2) / ε ^ 2 = -(z ^ 2 / ε ^ 2) := neg_div _ _
    linarith
  have hp_bound : ∀ y y' : ℝ,
      offspringKernel ε (x - (y + y') / 2) * (q y * q y') ≤
        K * C ^ 2 * Real.exp (-β * |x|) * Real.exp (-(β / 2 * |y|)) *
          Real.exp (-(β / 2 * |y'|)) := by
    intro y y'
    let z := x - (y + y') / 2
    have hx_le : |x| ≤ |z| + |y| / 2 + |y'| / 2 := by
      have h1 : x = z + (y + y') / 2 := by dsimp [z]; ring
      have h2 : |(y + y') / 2| ≤ |y| / 2 + |y'| / 2 := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← add_div]
        exact div_le_div_of_nonneg_right (abs_add_le y y') zero_le_two
      calc |x| = |z + (y + y') / 2| := congrArg abs h1
        _ ≤ |z| + |(y + y') / 2| := abs_add_le _ _
        _ ≤ |z| + |y| / 2 + |y'| / 2 := by linarith
    have hqq : q y * q y' ≤ C ^ 2 * (Real.exp (-β * |y|) * Real.exp (-β * |y'|)) := by
      calc q y * q y' ≤ (C * Real.exp (-β * |y|)) * (C * Real.exp (-β * |y'|)) :=
            mul_le_mul (htail y) (htail y') (hq_nn y') (mul_nonneg hC (Real.exp_nonneg _))
        _ = C ^ 2 * (Real.exp (-β * |y|) * Real.exp (-β * |y'|)) := by ring
    have hexp_mono : Real.exp (-β * (|z| + |y| / 2 + |y'| / 2)) ≤ Real.exp (-β * |x|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_eq :
        Real.exp (-β * |z|) * (Real.exp (-β * |y|) * Real.exp (-β * |y'|)) =
          Real.exp (-β * (|z| + |y| / 2 + |y'| / 2)) *
            Real.exp (-(β / 2 * |y|)) * Real.exp (-(β / 2 * |y'|)) := by
      simp_rw [← Real.exp_add]; congr 1; ring
    calc offspringKernel ε z * (q y * q y') ≤
            (K * Real.exp (-β * |z|)) *
              (C ^ 2 * (Real.exp (-β * |y|) * Real.exp (-β * |y'|))) :=
          mul_le_mul (hker_bound z) hqq (mul_nonneg (hq_nn y) (hq_nn y'))
            (mul_nonneg hK (Real.exp_nonneg _))
      _ = K * C ^ 2 * (Real.exp (-β * |z|) *
            (Real.exp (-β * |y|) * Real.exp (-β * |y'|))) := by ring
      _ = K * C ^ 2 * Real.exp (-β * (|z| + |y| / 2 + |y'| / 2)) *
            Real.exp (-(β / 2 * |y|)) * Real.exp (-(β / 2 * |y'|)) := by
          rw [hexp_eq]; ring
      _ ≤ K * C ^ 2 * Real.exp (-β * |x|) * Real.exp (-(β / 2 * |y|)) *
            Real.exp (-(β / 2 * |y'|)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
              (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hinner : ∀ y : ℝ,
      (∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y')) ≤
        K * C ^ 2 * Real.exp (-β * |x|) * (4 / β) * Real.exp (-(β / 2 * |y|)) := by
    intro y
    have hint1 : Integrable (fun y' ↦ offspringKernel ε (x - (y + y') / 2) * (q y * q y')) := by
      refine ((hq_int.const_mul (q y)).norm.const_mul (ε * Real.sqrt Real.pi)⁻¹).mono'
        (((continuous_offspringKernel ε).comp
          (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))
          |>.aestronglyMeasurable).mul (hq_int.const_mul (q y)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y' ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (offspringKernel_nonneg hε _)]
      exact mul_le_mul_of_nonneg_right (offspringKernel_le_inv_mul_sqrt_pi hε _) (norm_nonneg _)
    have hle := integral_mono hint1 (hexp_int.const_mul _) (hp_bound y)
    rw [integral_const_mul, hexp_val] at hle
    linarith
  have hout1 : Integrable (fun y ↦ ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y')) :=
    (integrable_offspringKernel_mul_prod hε hq_int x).integral_prod_left
  have hle := integral_mono hout1 (hexp_int.const_mul _) hinner
  rw [integral_const_mul, hexp_val] at hle
  dsimp [C']; linarith

/-- Every polynomial moment of `reproductionOp ε q` is integrable when `q` is nonnegative and has
exponential tail decay. -/
theorem integrable_abs_pow_mul_reproductionOp_of_exp_decay {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_meas : AEStronglyMeasurable q volume) (hq_nn : ∀ x, 0 ≤ q x)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (htail : ∀ x, q x ≤ C * Real.exp (-β * |x|))
    (m : ℕ) : Integrable (fun x ↦ |x| ^ m * reproductionOp ε q x) := by
  have hq_int : Integrable q := by
    simpa using integrable_abs_pow_mul_of_exp_decay hq_meas hq_nn hβ htail 0
  rcases reproductionOp_le_exp_neg_mul_abs hε hq_meas hq_nn hβ hC htail with ⟨C', _, htail'⟩
  exact integrable_abs_pow_mul_of_exp_decay
    (continuous_reproductionOp hε hq_int).aestronglyMeasurable
    (reproductionOp_nonneg hε hq_nn) hβ htail' m

private lemma integrable_triple_sub_pow_reproduction {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) {n : ℕ} (hqn : Integrable (fun x ↦ |x| ^ n * q x)) (c : ℝ) :
    Integrable (fun r : (ℝ × ℝ) × ℝ ↦
      (r.2 - c) ^ n * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (q r.1.1 * q r.1.2)))
      ((volume.prod volume).prod volume) := by
  have hqq : Integrable (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (volume.prod volume) := hq.mul_prod hq
  have hmeas : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
      (r.2 - c) ^ n * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (q r.1.1 * q r.1.2)))
      ((volume.prod volume).prod volume) := by
    have hc1 : Continuous (fun r : (ℝ × ℝ) × ℝ ↦
        (r.2 - c) ^ n * offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2)) :=
      ((continuous_snd.sub continuous_const).pow n).mul
        ((continuous_offspringKernel ε).comp
          (continuous_snd.sub
            (((continuous_fst.comp continuous_fst).add
              (continuous_snd.comp continuous_fst)).div_const 2)))
    exact (hc1.aestronglyMeasurable.mul hqq.aestronglyMeasurable.comp_fst).congr
      (Filter.Eventually.of_forall fun r ↦ by
        change ((r.2 - c) ^ n * offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2)) *
            (q r.1.1 * q r.1.2) = _
        ring)
  rw [integrable_prod_iff hmeas]
  let Gn : ℝ := ∫ z, |z| ^ n * offspringKernel ε z
  have hslice_dom : ∀ p : ℝ × ℝ,
      Integrable (fun x ↦
        (2 : ℝ) ^ n * (|x - (p.1 + p.2) / 2| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2) +
          |(p.1 + p.2) / 2 - c| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2)) *
          (|q p.1| * |q p.2|)) := by
    intro p
    have h1 := (integrable_abs_pow_mul_offspringKernel ε n).comp_sub_right ((p.1 + p.2) / 2)
    have h2 := (integrable_offspringKernel ε).comp_sub_right ((p.1 + p.2) / 2)
    exact ((h1.add (h2.const_mul (|(p.1 + p.2) / 2 - c| ^ n))).const_mul ((2 : ℝ) ^ n)).mul_const
      (|q p.1| * |q p.2|)
  have hslice_le : ∀ (p : ℝ × ℝ) (x : ℝ),
      ‖(x - c) ^ n * (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2))‖ ≤
        (2 : ℝ) ^ n * (|x - (p.1 + p.2) / 2| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2) +
          |(p.1 + p.2) / 2 - c| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2)) *
          (|q p.1| * |q p.2|) := by
    intro p x
    have hk : 0 ≤ offspringKernel ε (x - (p.1 + p.2) / 2) := offspringKernel_nonneg hε _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hk]
    have htri : |x - c| ≤ |x - (p.1 + p.2) / 2| + |(p.1 + p.2) / 2 - c| := by
      rw [show x - c = (x - (p.1 + p.2) / 2) + ((p.1 + p.2) / 2 - c) by ring]
      exact abs_add_le _ _
    have hpow := (pow_le_pow_left₀ (abs_nonneg _) htri n).trans
      (pow_add_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) n)
    calc |x - c| ^ n * (offspringKernel ε (x - (p.1 + p.2) / 2) * (|q p.1| * |q p.2|)) ≤
            ((2 : ℝ) ^ n * (|x - (p.1 + p.2) / 2| ^ n + |(p.1 + p.2) / 2 - c| ^ n)) *
              (offspringKernel ε (x - (p.1 + p.2) / 2) * (|q p.1| * |q p.2|)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ n * (|x - (p.1 + p.2) / 2| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2) +
            |(p.1 + p.2) / 2 - c| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2)) *
            (|q p.1| * |q p.2|) := by ring
  have hslice : ∀ p : ℝ × ℝ,
      Integrable (fun x ↦
        (x - c) ^ n * (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2))) := fun p ↦
    (hslice_dom p).mono'
      ((((continuous_id.sub continuous_const).pow n).mul
        (((continuous_offspringKernel ε).comp
          (continuous_id.sub continuous_const)).mul continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hslice_le p))
  refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
  have h1c : Integrable (fun y ↦ |y - c| ^ n * |q y|) :=
    (integrable_abs_sub_pow_mul_of_le hq hqn c le_rfl).norm.congr
      (Filter.Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
  have hmaj : Integrable (fun p : ℝ × ℝ ↦
      (2 : ℝ) ^ n * (Gn * (|q p.1| * |q p.2|) +
        (|p.1 - c| ^ n * |q p.1|) * |q p.2| +
        |q p.1| * (|p.2 - c| ^ n * |q p.2|))) (volume.prod volume) :=
    ((((hq.norm.mul_prod hq.norm).const_mul Gn).add (h1c.mul_prod hq.norm)).add
      (hq.norm.mul_prod h1c)).const_mul ((2 : ℝ) ^ n)
  refine hmaj.mono' hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
  have hle_int := integral_mono (hslice p).norm (hslice_dom p) (hslice_le p)
  have h1_int : (∫ x, |x - (p.1 + p.2) / 2| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2)) = Gn :=
    integral_sub_right_eq_self (fun z ↦ |z| ^ n * offspringKernel ε z) ((p.1 + p.2) / 2)
  have h2_int : (∫ x, offspringKernel ε (x - (p.1 + p.2) / 2)) = 1 := by
    rw [integral_sub_right_eq_self (offspringKernel ε) ((p.1 + p.2) / 2),
      integral_offspringKernel_eq_one hε]
  have hdom_eval :
      (∫ x, (2 : ℝ) ^ n * (|x - (p.1 + p.2) / 2| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2) +
          |(p.1 + p.2) / 2 - c| ^ n * offspringKernel ε (x - (p.1 + p.2) / 2)) *
          (|q p.1| * |q p.2|)) =
        (2 : ℝ) ^ n * (Gn + |(p.1 + p.2) / 2 - c| ^ n) * (|q p.1| * |q p.2|) := by
    rw [integral_mul_const, integral_const_mul,
      integral_add ((integrable_abs_pow_mul_offspringKernel ε n).comp_sub_right _)
        (((integrable_offspringKernel ε).comp_sub_right _).const_mul _),
      integral_const_mul, h1_int, h2_int, mul_one]
  have hmid_le : |(p.1 + p.2) / 2 - c| ^ n ≤ |p.1 - c| ^ n + |p.2 - c| ^ n := by
    have hmid_tri : |(p.1 + p.2) / 2 - c| ≤ (|p.1 - c| + |p.2 - c|) / 2 := by
      rw [show (p.1 + p.2) / 2 - c = ((p.1 - c) + (p.2 - c)) / 2 by ring,
        abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
    calc |(p.1 + p.2) / 2 - c| ^ n ≤ ((|p.1 - c| + |p.2 - c|) / 2) ^ n :=
          pow_le_pow_left₀ (abs_nonneg _) hmid_tri n
      _ = (|p.1 - c| + |p.2 - c|) ^ n / (2 : ℝ) ^ n := div_pow _ _ n
      _ ≤ ((2 : ℝ) ^ n * (|p.1 - c| ^ n + |p.2 - c| ^ n)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (pow_add_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) n)
            (by positivity)
      _ = |p.1 - c| ^ n + |p.2 - c| ^ n := mul_div_cancel_left₀ _ (by positivity)
  calc (∫ x, ‖(x - c) ^ n * (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2))‖) ≤
          (2 : ℝ) ^ n * (Gn + |(p.1 + p.2) / 2 - c| ^ n) * (|q p.1| * |q p.2|) := by linarith
    _ ≤ (2 : ℝ) ^ n * (Gn + (|p.1 - c| ^ n + |p.2 - c| ^ n)) * (|q p.1| * |q p.2|) := by gcongr
    _ = (2 : ℝ) ^ n * (Gn * (|q p.1| * |q p.2|) +
          (|p.1 - c| ^ n * |q p.1|) * |q p.2| +
          |q p.1| * (|p.2 - c| ^ n * |q p.2|)) := by ring

private lemma integral_sub_pow_mul_reproductionOp_eq_fubini {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) {n : ℕ} (hqn : Integrable (fun x ↦ |x| ^ n * q x)) (c : ℝ) :
    (∫ x, (x - c) ^ n * reproductionOp ε q x) =
      ∫ y, ∫ y', (∫ z, (z + ((y + y') / 2 - c)) ^ n * offspringKernel ε z) *
        (q y * q y') := by
  have htriple := integrable_triple_sub_pow_reproduction hε hq hqn c
  have hrepr : ∀ x,
      (x - c) ^ n * reproductionOp ε q x =
        ∫ p : ℝ × ℝ, (x - c) ^ n *
          (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) ∂(volume.prod volume) := by
    intro x
    rw [reproductionOp_apply, ← integral_prod _ (integrable_offspringKernel_mul_prod hε hq x),
      ← integral_const_mul]
  simp_rw [hrepr]
  rw [← integral_prod_symm _ htriple, integral_prod _ htriple,
    integral_prod _ htriple.integral_prod_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  change (∫ x, (x - c) ^ n * (offspringKernel ε (x - (y + y') / 2) * (q y * q y'))) =
    (∫ z, (z + ((y + y') / 2 - c)) ^ n * offspringKernel ε z) * (q y * q y')
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun z ↦ (z + ((y + y') / 2 - c)) ^ n * offspringKernel ε z) ((y + y') / 2)
  have hinner :
      (∫ x, (x - c) ^ n * (offspringKernel ε (x - (y + y') / 2) * (q y * q y'))) =
        (∫ x, (x - c) ^ n * offspringKernel ε (x - (y + y') / 2)) * (q y * q y') := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hinner, ← hshift]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Mass conservation: `reproductionOp ε` maps any normalized density to total mass `1`. -/
theorem integral_reproductionOp_eq_one {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (hq1 : ∫ x, q x = 1) :
    ∫ x, reproductionOp ε q x = 1 := by
  have hq0 : Integrable (fun x ↦ |x| ^ 0 * q x) := by simpa using hq
  have hfub := integral_sub_pow_mul_reproductionOp_eq_fubini hε hq hq0 0
  simp only [pow_zero, one_mul] at hfub
  rw [hfub]
  simp_rw [integral_offspringKernel_eq_one hε, one_mul, integral_const_mul, hq1, mul_one, hq1]

/-- Mean preservation: `reproductionOp ε` preserves the first moment of any normalized density
with integrable first moment. -/
theorem integral_mul_reproductionOp {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (hq1 : ∫ x, q x = 1) (hq_abs1 : Integrable (fun x ↦ |x| ^ 1 * q x)) :
    (∫ x, x * reproductionOp ε q x) = ∫ x, x * q x := by
  have hxq : Integrable (fun x ↦ x * q x) := by
    simpa using integrable_sub_pow_mul_of_le hq hq_abs1 0 (j := 1) le_rfl
  have hfub := integral_sub_pow_mul_reproductionOp_eq_fubini hε hq hq_abs1 0
  simp only [sub_zero, pow_one] at hfub
  rw [hfub]
  have hinner : ∀ y y' : ℝ,
      (∫ z, (z + (y + y') / 2) * offspringKernel ε z) = (y + y') / 2 := by
    intro y y'
    have hsplit : (fun z ↦ (z + (y + y') / 2) * offspringKernel ε z) =
        fun z ↦ z ^ (2 * 0 + 1) * offspringKernel ε z +
          ((y + y') / 2) * offspringKernel ε z := by ext z; ring
    rw [hsplit, integral_add (integrable_pow_mul_offspringKernel ε 1)
      ((integrable_offspringKernel ε).const_mul _),
      integral_odd_pow_mul_offspringKernel ε 0, zero_add, integral_const_mul,
      integral_offspringKernel_eq_one hε, mul_one]
  simp_rw [hinner]
  have hstep : ∀ y : ℝ,
      (∫ y', (y + y') / 2 * (q y * q y')) =
        (y * q y) / 2 + (q y / 2) * ∫ y', y' * q y' := by
    intro y
    have hsplit : (fun y' ↦ (y + y') / 2 * (q y * q y')) =
        fun y' ↦ (y * q y / 2) * q y' + (q y / 2) * (y' * q y') := by ext y'; ring
    rw [hsplit, integral_add (hq.const_mul _) (hxq.const_mul _),
      integral_const_mul, integral_const_mul, hq1, mul_one]
  simp_rw [hstep]
  rw [integral_add (hxq.div_const 2) ((hq.div_const 2).mul_const _),
    integral_div, integral_mul_const, integral_div, hq1]
  ring

/-- Second central moment identity for `reproductionOp ε`:
`∫ (x - M₁)² T̃_ε[q](x) dx = ε² / 2 + M₂ / 2`. -/
theorem integral_sq_sub_mean_mul_reproductionOp {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (hq1 : ∫ x, q x = 1) (hq2 : Integrable (fun x ↦ |x| ^ 2 * q x)) :
    (∫ x, (x - ∫ y, y * q y) ^ 2 * reproductionOp ε q x) =
      ε ^ 2 / 2 + (∫ y, (y - ∫ z, z * q z) ^ 2 * q y) / 2 := by
  set M₁ : ℝ := ∫ y, y * q y
  set M₂ : ℝ := ∫ y, (y - M₁) ^ 2 * q y
  have hq1_int : Integrable (fun y ↦ (y - M₁) * q y) := by
    simpa using integrable_sub_pow_mul_of_le hq hq2 M₁ (j := 1) (by omega)
  have hq2_int : Integrable (fun y ↦ (y - M₁) ^ 2 * q y) :=
    integrable_sub_pow_mul_of_le hq hq2 M₁ (j := 2) le_rfl
  have hxq : Integrable (fun y ↦ y * q y) := by
    simpa using integrable_sub_pow_mul_of_le hq hq2 0 (j := 1) (by omega)
  have hmean0 : (∫ y, (y - M₁) * q y) = 0 := by
    have hsub : (fun y ↦ (y - M₁) * q y) = fun y ↦ y * q y - M₁ * q y := by ext y; ring
    rw [hsub, integral_sub hxq (hq.const_mul M₁), integral_const_mul, hq1, mul_one, sub_self]
  rw [integral_sub_pow_mul_reproductionOp_eq_fubini hε hq hq2 M₁]
  have hinner : ∀ y y' : ℝ,
      (∫ z, (z + ((y + y') / 2 - M₁)) ^ 2 * offspringKernel ε z) =
        ε ^ 2 / 2 + ((y + y') / 2 - M₁) ^ 2 := by
    intro y y'
    set a := (y + y') / 2 - M₁
    have hexp : (fun z ↦ (z + a) ^ 2 * offspringKernel ε z) =
        fun z ↦ z ^ (2 * 1) * offspringKernel ε z +
          (2 * a) * (z ^ (2 * 0 + 1) * offspringKernel ε z) +
          a ^ 2 * offspringKernel ε z := by ext z; ring
    rw [hexp, integral_add_three (integrable_pow_mul_offspringKernel ε 2)
      ((integrable_pow_mul_offspringKernel ε 1).const_mul (2 * a))
      ((integrable_offspringKernel ε).const_mul (a ^ 2)),
      integral_even_pow_mul_offspringKernel hε 1, gaussianEvenMoment_one,
      integral_const_mul, integral_odd_pow_mul_offspringKernel ε 0,
      integral_const_mul, integral_offspringKernel_eq_one hε]
    ring
  simp_rw [hinner]
  have hstep : ∀ y : ℝ,
      (∫ y', (ε ^ 2 / 2 + ((y + y') / 2 - M₁) ^ 2) * (q y * q y')) =
        (ε ^ 2 / 2) * q y + ((y - M₁) ^ 2 * q y) / 4 + (M₂ / 4) * q y := by
    intro y
    have hexp : (fun y' ↦ (ε ^ 2 / 2 + ((y + y') / 2 - M₁) ^ 2) * (q y * q y')) =
        fun y' ↦ ((ε ^ 2 / 2 + (y - M₁) ^ 2 / 4) * q y) * q y' +
          ((y - M₁) * q y / 2) * ((y' - M₁) * q y') +
          (q y / 4) * ((y' - M₁) ^ 2 * q y') := by ext y'; ring
    rw [hexp, integral_add_three (hq.const_mul _) (hq1_int.const_mul _) (hq2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hq1, hmean0]
    dsimp only [M₂]; ring
  simp_rw [hstep]
  rw [integral_add_three (hq.const_mul _) (hq2_int.div_const 4) (hq.const_mul _),
    integral_const_mul, integral_div, integral_const_mul, hq1]
  dsimp only [M₂]; ring

/-- Difference form of the second central moment identity for `reproductionOp ε`. -/
theorem integral_sq_sub_mean_mul_reproductionOp_sub {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (hq1 : ∫ x, q x = 1) (hq2 : Integrable (fun x ↦ |x| ^ 2 * q x)) :
    (∫ x, (x - ∫ y, y * q y) ^ 2 * (reproductionOp ε q x - q x)) =
      ε ^ 2 / 2 - (∫ y, (y - ∫ z, z * q z) ^ 2 * q y) / 2 := by
  set M₁ : ℝ := ∫ y, y * q y
  have h1 : Integrable (fun x ↦ (x - M₁) ^ 2 * reproductionOp ε q x) := by
    have htriple := integrable_triple_sub_pow_reproduction hε hq hq2 M₁
    refine htriple.integral_prod_right.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (∫ p : ℝ × ℝ, (x - M₁) ^ 2 *
      (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) ∂(volume.prod volume)) =
      (x - M₁) ^ 2 * reproductionOp ε q x
    rw [reproductionOp_apply, ← integral_prod _ (integrable_offspringKernel_mul_prod hε hq x),
      ← integral_const_mul]
  have h2 : Integrable (fun x ↦ (x - M₁) ^ 2 * q x) :=
    integrable_sub_pow_mul_of_le hq hq2 M₁ (j := 2) le_rfl
  have hsub : (fun x ↦ (x - M₁) ^ 2 * (reproductionOp ε q x - q x)) =
      fun x ↦ (x - M₁) ^ 2 * reproductionOp ε q x - (x - M₁) ^ 2 * q x := by ext x; ring
  rw [hsub, integral_sub h1 h2, integral_sq_sub_mean_mul_reproductionOp hε hq hq1 hq2]
  ring

private lemma integral_even_add_pow_mul_offspringKernel {ε : ℝ} (hε : 0 < ε) (k : ℕ) (a : ℝ) :
    (∫ z, (z + a) ^ (2 * k) * offspringKernel ε z) =
      ∑ l ∈ Finset.range (k + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * a ^ (2 * l) := by
  have hexp : ∀ z : ℝ,
      (z + a) ^ (2 * k) * offspringKernel ε z =
        ∑ m ∈ Finset.range (2 * k + 1),
          ((Nat.choose (2 * k) m : ℝ) * a ^ m) *
            (z ^ (2 * k - m) * offspringKernel ε z) := by
    intro z
    rw [add_comm z a, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_real _ fun m _ ↦
    (integrable_pow_mul_offspringKernel ε (2 * k - m)).const_mul _]
  simp_rw [integral_const_mul]
  let f : ℕ → ℝ := fun m ↦
    ((Nat.choose (2 * k) m : ℝ) * a ^ m) * ∫ z, z ^ (2 * k - m) * offspringKernel ε z
  change (∑ m ∈ Finset.range (2 * k + 1), f m) = _
  have heven_odd :
      (∑ m ∈ Finset.range (2 * k + 1), f m) = ∑ l ∈ Finset.range (k + 1), f (2 * l) := by
    have hbij :
        ∑ m ∈ (Finset.range (2 * k + 1)).filter Even, f m =
          ∑ l ∈ Finset.range (k + 1), f (2 * l) := by
      refine Finset.sum_nbij' (fun m ↦ m / 2) (fun l ↦ 2 * l) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
        exact ⟨by omega, ⟨l, by ring⟩⟩
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
        rcases hm.2 with ⟨r, hr⟩; omega
      · intro l _; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
        rcases hm.2 with ⟨r, hr⟩; rw [show 2 * (m / 2) = m by omega]
    rw [← hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1)) Even f]
    have hodd_zero : ∑ m ∈ (Finset.range (2 * k + 1)).filter (fun m ↦ ¬Even m), f m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hm
      rcases hm.2 with ⟨r, hr⟩
      dsimp only [f]
      rw [show 2 * k - m = 2 * (k - 1 - r) + 1 by omega,
        integral_odd_pow_mul_offspringKernel ε (k - 1 - r), mul_zero]
    rw [hodd_zero, add_zero]
  rw [heven_odd]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  dsimp only [f]
  rw [show 2 * k - 2 * l = 2 * (k - l) by omega, integral_even_pow_mul_offspringKernel hε (k - l)]
  ring

/-- Higher even central moment identity for `reproductionOp ε` decomposing the `2k`-th central
moment into contraction `(2 / 4 ^ k) * M_c (2 * k)`, lower-order dispersion sums, and
intermediate product moments. -/
theorem integral_even_pow_sub_mean_mul_reproductionOp {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (hq1 : ∫ x, q x = 1) {k : ℕ} (hk : 1 ≤ k)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k) * q x)) :
    let M₁ : ℝ := ∫ y, y * q y
    let M_c : ℕ → ℝ := fun j ↦ ∫ y, (y - M₁) ^ j * q y
    (∫ x, (x - M₁) ^ (2 * k) * reproductionOp ε q x) =
      (2 / (4 : ℝ) ^ k) * M_c (2 * k) +
      (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          M_c (2 * l - j) * M_c j) +
      (∑ j ∈ Finset.Ico 2 (2 * k - 1),
        (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) * M_c (2 * k - j) * M_c j) := by
  intro M₁ M_c
  have hMc_int : ∀ j ≤ 2 * k, Integrable (fun y ↦ (y - M₁) ^ j * q y) := fun j hj ↦
    integrable_sub_pow_mul_of_le hq hq2k M₁ hj
  have hxq : Integrable (fun y ↦ y * q y) := by
    simpa using integrable_sub_pow_mul_of_le hq hq2k 0 (j := 1) (by omega)
  have hMc0 : M_c 0 = 1 := by simpa [M_c] using hq1
  have hMc1 : M_c 1 = 0 := by
    dsimp [M_c]
    have hsub : (fun y ↦ (y - M₁) ^ 1 * q y) = fun y ↦ y * q y - M₁ * q y := by ext y; ring
    rw [hsub, integral_sub hxq (hq.const_mul M₁), integral_const_mul, hq1, mul_one, sub_self]
  rw [integral_sub_pow_mul_reproductionOp_eq_fubini hε hq hq2k M₁]
  simp_rw [integral_even_add_pow_mul_offspringKernel hε k]
  have hmid_pow : ∀ (l : ℕ) (y y' : ℝ),
      ((y + y') / 2 - M₁) ^ (2 * l) =
        (1 / (4 : ℝ) ^ l) * ∑ j ∈ Finset.range (2 * l + 1),
          (Nat.choose (2 * l) j : ℝ) * (y - M₁) ^ (2 * l - j) * (y' - M₁) ^ j := by
    intro l y y'
    rw [show (y + y') / 2 - M₁ = ((y - M₁) + (y' - M₁)) / 2 by ring, div_pow,
      show (2 : ℝ) ^ (2 * l) = (4 : ℝ) ^ l by rw [pow_mul]; norm_num,
      div_eq_inv_mul, ← one_div]
    congr 1
    rw [add_comm (y - M₁) (y' - M₁), add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner_eval : ∀ y : ℝ,
      (∫ y', (∑ l ∈ Finset.range (k + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * ((y + y') / 2 - M₁) ^ (2 * l)) * (q y * q y')) =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (2 * l + 1),
          (gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
            (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) * M_c j) *
            ((y - M₁) ^ (2 * l - j) * q y) := by
    intro y
    have hrew : ∀ y' : ℝ,
        (∑ l ∈ Finset.range (k + 1),
          gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) *
            (Nat.choose (2 * k) (2 * l) : ℝ) * ((y + y') / 2 - M₁) ^ (2 * l)) * (q y * q y') =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (2 * l + 1),
          (gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
            (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
            ((y - M₁) ^ (2 * l - j) * q y)) * ((y' - M₁) ^ j * q y') := by
      intro y'
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hmid_pow l y y', Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finset_sum_real _ fun l hl ↦ integrable_finset_sum_real _ fun j hj ↦ by
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hj2l : j ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hMc_int j (by omega)).const_mul _]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_finset_sum_real _ fun j hj ↦ by
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hj2l : j ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hMc_int j (by omega)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; dsimp only [M_c]; ring
  simp_rw [hinner_eval]
  rw [integral_finset_sum_real _ fun l hl ↦ integrable_finset_sum_real _ fun j _ ↦ by
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    exact (hMc_int (2 * l - j) (by omega)).const_mul _]
  have hout_eval :
      (∑ l ∈ Finset.range (k + 1),
        ∫ y, ∑ j ∈ Finset.range (2 * l + 1),
          (gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
            (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) * M_c j) *
            ((y - M₁) ^ (2 * l - j) * q y)) =
        ∑ l ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (2 * l + 1),
          gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
            (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
            M_c (2 * l - j) * M_c j := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_finset_sum_real _ fun j _ ↦ by
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact (hMc_int (2 * l - j) (by omega)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; dsimp only [M_c]; ring
  rw [hout_eval, Finset.sum_range_succ]
  have htop :
      (∑ j ∈ Finset.range (2 * k + 1),
        gaussianEvenMoment (k - k) * ε ^ (2 * (k - k)) * (1 / (4 : ℝ) ^ k) *
          (Nat.choose (2 * k) (2 * k) : ℝ) * (Nat.choose (2 * k) j : ℝ) *
          M_c (2 * k - j) * M_c j) =
        (2 / (4 : ℝ) ^ k) * M_c (2 * k) +
          ∑ j ∈ Finset.Ico 2 (2 * k - 1),
            (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) * M_c (2 * k - j) * M_c j := by
    simp only [Nat.sub_self, gaussianEvenMoment_zero, mul_zero, pow_zero, one_mul,
      Nat.choose_self, Nat.cast_one, mul_one]
    let g : ℕ → ℝ := fun j ↦
      (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) * M_c (2 * k - j) * M_c j
    change (∑ j ∈ Finset.range (2 * k + 1), g j) =
      (2 / (4 : ℝ) ^ k) * M_c (2 * k) + ∑ j ∈ Finset.Ico 2 (2 * k - 1), g j
    have hg0 : g 0 = (1 / (4 : ℝ) ^ k) * M_c (2 * k) := by simp [g, hMc0]
    have hg1 : g 1 = 0 := by simp [g, hMc1]
    have hg2k : g (2 * k) = (1 / (4 : ℝ) ^ k) * M_c (2 * k) := by simp [g, hMc0]
    have hg2k1 : g (2 * k - 1) = 0 := by
      rw [show g (2 * k - 1) = (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) (2 * k - 1) : ℝ) *
        M_c (2 * k - (2 * k - 1)) * M_c (2 * k - 1) from rfl,
        show 2 * k - (2 * k - 1) = 1 by omega, hMc1]; ring
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hIco : Finset.Ico 2 (2 * 1 - 1) = ∅ := by decide
      rw [hIco, Finset.sum_empty, add_zero]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hg0, hg1, show g 2 = (1 / (4 : ℝ) ^ 1) * M_c (2 * 1) from hg2k]; ring
    · have hsplit1 :
          ∑ j ∈ Finset.range (2 * k + 1), g j =
            (∑ j ∈ Finset.range (2 * k - 1), g j) + g (2 * k - 1) + g (2 * k) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, show (2 * k - 1) + 1 = 2 * k by omega]
      have hsplit2 :
          ∑ j ∈ Finset.range (2 * k - 1), g j =
            (∑ j ∈ Finset.range 2, g j) + ∑ j ∈ Finset.Ico 2 (2 * k - 1), g j :=
        (Finset.sum_range_add_sum_Ico g (by omega)).symm
      rw [hsplit1, hsplit2, Finset.sum_range_succ, Finset.sum_range_one,
        hg0, hg1, hg2k1, hg2k]
      ring
  rw [htop]; ring

end Papers.arxiv_2501_07379
