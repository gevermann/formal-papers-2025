module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.DiracSystem

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauge-Transformed Volterra Picard Solver

Constructs and analyzes the uniformly convergent Picard iteration for the gauge-transformed
complex Dirac system
$$w_1'(x) = -i\mu w_1(x) + i m e^{-2i\rho(x)} w_2(x), \qquad
  w_2'(x) = i\mu w_2(x) - i m e^{2i\rho(x)} w_1(x)$$
on arbitrary compact intervals $[a, b]$, establishing continuity, fixed-point property, initial
condition, differentiability, and factorial Picard remainder bounds.

## Main declarations

- `Papers.«arxiv-2503.01403».gaugePicardStep`: one step of the Volterra Picard operator.
- `Papers.«arxiv-2503.01403».gaugePicardIter`: $k$-th Picard iterate from initial data
  $(w_{1,0}, w_{2,0})$.
- `Papers.«arxiv-2503.01403».gaugeVolterraSol`: uniformly convergent telescoping Picard series
  solving the gauge-transformed Volterra integral system.
- `Papers.«arxiv-2503.01403».gaugeVolterraSol_fixedPoint`,
  `Papers.«arxiv-2503.01403».gaugeVolterraSol_initial`,
  `Papers.«arxiv-2503.01403».hasDerivWithinAt_gaugeVolterraSol`: core analytical properties.

## Source correspondence

- Successive-approximation method for Volterra integral systems in Section 2:
  `main.tex`, lines 260–348.

## Formalization notes

None in the Picard convergence construction.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace Papers.arxiv_2503_01403

/-- One step of the Volterra Picard operator on $[a, x]$ for the gauge-transformed complex
system $w_1' = -i\mu w_1 + i m e^{-2i\rho(t)} w_2$, $w_2' = i\mu w_2 - i m e^{2i\rho(t)} w_1$
with initial condition $(w_1(a), w_2(a)) = (w_{1,0}, w_{2,0})$. -/
noncomputable def gaugePicardStep (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (a : ℝ) (w₁₀ w₂₀ : ℂ)
    (w : ℝ → ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
      I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * (w t).2,
   Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ -
      I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * (w t).1)

/-- The $k$-th Picard iterate starting from the constant function $(w_{1,0}, w_{2,0})$. -/
noncomputable def gaugePicardIter (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (a : ℝ) (w₁₀ w₂₀ : ℂ) :
    ℕ → ℝ → ℂ × ℂ
  | 0 => fun _ ↦ (w₁₀, w₂₀)
  | k + 1 => gaugePicardStep m V μ a w₁₀ w₂₀ (gaugePicardIter m V μ a w₁₀ w₂₀ k)

/-- Unique continuous solution to the gauge-transformed Volterra integral system on $[a, b]$,
defined by the uniformly convergent telescoping Picard series. -/
noncomputable def gaugeVolterraSol (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (a : ℝ) (w₁₀ w₂₀ : ℂ)
    (x : ℝ) : ℂ × ℂ :=
  (w₁₀, w₂₀) + ∑' k : ℕ,
    (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x)

private lemma norm_exp_sign_I_mul_ofReal (s : ℝ) (μ : ℂ) (u : ℝ) :
    ‖Complex.exp ((s : ℂ) * I * μ * (u : ℂ))‖ = Real.exp (-s * μ.im * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_sign_two_I_real (s r : ℝ) :
    ‖Complex.exp ((s : ℂ) * 2 * I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma integral_sub_anchor_pow {a x : ℝ} (k : ℕ) :
    (∫ t in a..x, (t - a) ^ k) = (x - a) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hd : ∀ t ∈ uIcc a x,
      HasDerivAt (fun s : ℝ ↦ (s - a) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((t - a) ^ k) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    have hpow := hlin.pow (k + 1)
    convert hpow.div_const ((k + 1 : ℕ) : ℝ) using 1
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, mul_one]
    field_simp [hne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ k) volume a x :=
    Continuous.intervalIntegrable (by fun_prop) a x
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

private lemma continuous_gaugePicardStep (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) (a : ℝ) (w₁₀ w₂₀ : ℂ) {w : ℝ → ℂ × ℂ} (hw : Continuous w) :
    Continuous (gaugePicardStep m V μ a w₁₀ w₂₀ w) := by
  have hrho : Continuous (rho V) := continuous_rho hV
  have hcomp_int : ∀ (s : ℝ) (g : ℝ → ℂ), Continuous g →
      Continuous fun x : ℝ ↦ ∫ t in a..x,
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t := by
    intro s g hg
    have hrew : (fun x : ℝ ↦ ∫ t in a..x,
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t) =
        fun x : ℝ ↦ Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) * ∫ t in a..x,
          Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t := by
      ext x
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) =
          Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
            Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hrew]
    refine (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp ((s : ℂ) * I * μ * (x : ℂ))).mul ?_
    exact continuous_primitive (μ := volume)
      (f := fun t : ℝ ↦ Complex.exp (-(s : ℂ) * I * μ * (t : ℂ)) *
        Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t)
      (fun x₀ x₁ ↦ Continuous.intervalIntegrable (by fun_prop (disch := exact hg)) x₀ x₁) a
  have hc1 := hcomp_int (-1) (fun t ↦ (w t).2) (continuous_snd.comp hw)
  have hc2 := hcomp_int 1 (fun t ↦ (w t).1) (continuous_fst.comp hw)
  have heq1 : (fun x : ℝ ↦ ∫ t in a..x,
      Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V t : ℂ)) * (w t).2) =
      fun x : ℝ ↦ ∫ t in a..x,
        Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) * (w t).2 := by
    ext x; refine integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
  have heq2 : (fun x : ℝ ↦ ∫ t in a..x,
      Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V t : ℂ)) * (w t).1) =
      fun x : ℝ ↦ ∫ t in a..x,
        Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) * (w t).1 := by
    ext x; refine integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_one, one_mul]
  rw [← heq1] at hc1
  rw [← heq2] at hc2
  exact Continuous.prodMk
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀).add
      (continuous_const.mul hc1))
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀).sub
      (continuous_const.mul hc2))

lemma continuous_gaugePicardIter (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) (a : ℝ) (w₁₀ w₂₀ : ℂ) (k : ℕ) :
    Continuous (gaugePicardIter m V μ a w₁₀ w₂₀ k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_gaugePicardStep m hV μ a w₁₀ w₂₀ ih

private lemma picard_integral_bound {V : ℝ → ℝ} (hV : Continuous V) (μ : ℂ)
    {a b x : ℝ} (hx : x ∈ Icc a b) (s : ℝ) (hs : |s| = 1)
    {g : ℝ → ℂ} {C : ℝ} {k : ℕ}
    (hg_le : ∀ t ∈ Icc a b, ‖g t‖ ≤ C * (t - a) ^ k / (k.factorial : ℝ)) :
    ‖∫ t in a..x, Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t‖ ≤
      Real.exp (|μ.im| * (b - a)) * C * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hrho : Continuous (rho V) := continuous_rho hV
  have hint_le : ‖∫ t in a..x,
      Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) * g t‖ ≤
      ∫ t in a..x, Real.exp (|μ.im| * (b - a)) * (C * (t - a) ^ k / (k.factorial : ℝ)) := by
    refine norm_integral_le_of_norm_le hx.1 ?_ ?_
    · filter_upwards with t ht
      have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
      have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
      have hxt_le : x - t ≤ b - a := by linarith [hx.2, ht.1]
      rw [norm_mul, norm_mul, norm_exp_sign_I_mul_ofReal, norm_exp_sign_two_I_real, mul_one]
      have hexp_le : Real.exp (-s * μ.im * (x - t)) ≤ Real.exp (|μ.im| * (b - a)) := by
        refine Real.exp_le_exp.mpr ?_
        have hs_im : -s * μ.im ≤ |μ.im| := by
          calc -s * μ.im ≤ |-s * μ.im| := le_abs_self _
            _ = |s| * |μ.im| := by rw [abs_mul, abs_neg]
            _ = |μ.im| := by rw [hs, one_mul]
        calc -s * μ.im * (x - t) ≤ |μ.im| * (x - t) :=
              mul_le_mul_of_nonneg_right hs_im hxt
          _ ≤ |μ.im| * (b - a) :=
              mul_le_mul_of_nonneg_left hxt_le (abs_nonneg _)
      exact mul_le_mul hexp_le (hg_le t htIcc) (norm_nonneg _) (Real.exp_pos _).le
    · refine Continuous.intervalIntegrable ?_ a x
      fun_prop
  have hint_eval : (∫ t in a..x,
      Real.exp (|μ.im| * (b - a)) * (C * (t - a) ^ k / (k.factorial : ℝ))) =
      Real.exp (|μ.im| * (b - a)) * C * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    have hpull : (∫ t in a..x,
        Real.exp (|μ.im| * (b - a)) * (C * (t - a) ^ k / (k.factorial : ℝ))) =
        (Real.exp (|μ.im| * (b - a)) * C / (k.factorial : ℝ)) * ∫ t in a..x, (t - a) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ ↦ ?_; ring
    rw [hpull, integral_sub_anchor_pow k, Nat.factorial_succ, Nat.cast_mul]
    ring
  exact hint_le.trans_eq hint_eval

lemma gaugePicardStep_sub_bound (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (w₁₀ w₂₀ : ℂ)
    {u v : ℝ → ℂ × ℂ} (hu : Continuous u) (hv : Continuous v)
    {C : ℝ} {k : ℕ}
    (huv : ∀ t ∈ Icc a b, ‖u t - v t‖ ≤ C * (t - a) ^ k / (k.factorial : ℝ))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖gaugePicardStep m V μ a w₁₀ w₂₀ u x - gaugePicardStep m V μ a w₁₀ w₂₀ v x‖ ≤
      (|m| * Real.exp (|μ.im| * (b - a)) * C) * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hrho : Continuous (rho V) := continuous_rho hV
  have h1 : ‖(gaugePicardStep m V μ a w₁₀ w₂₀ u x).1 - (gaugePicardStep m V μ a w₁₀ w₂₀ v x).1‖ ≤
      (|m| * Real.exp (|μ.im| * (b - a)) * C) * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    have hdiff : (gaugePicardStep m V μ a w₁₀ w₂₀ u x).1 -
        (gaugePicardStep m V μ a w₁₀ w₂₀ v x).1 =
        I * (m : ℂ) * ∫ t in a..x,
          Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) * ((u t).2 - (v t).2) := by
      simp only [gaugePicardStep]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub]
      · refine congr_arg _ (integral_congr fun t _ ↦ ?_)
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; ring
      · exact Continuous.intervalIntegrable (by fun_prop) a x
      · exact Continuous.intervalIntegrable (by fun_prop) a x
    rw [hdiff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := picard_integral_bound hV μ hx (-1) (by norm_num)
      (fun t ht ↦ (norm_snd_le (u t - v t)).trans (huv t ht))
    calc |m| * ‖∫ t in a..x, _‖
        ≤ |m| * (Real.exp (|μ.im| * (b - a)) * C * (x - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (|m| * Real.exp (|μ.im| * (b - a)) * C) * (x - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ) := by
          ring
  have h2 : ‖(gaugePicardStep m V μ a w₁₀ w₂₀ u x).2 - (gaugePicardStep m V μ a w₁₀ w₂₀ v x).2‖ ≤
      (|m| * Real.exp (|μ.im| * (b - a)) * C) * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    have hdiff : (gaugePicardStep m V μ a w₁₀ w₂₀ u x).2 -
        (gaugePicardStep m V μ a w₁₀ w₂₀ v x).2 =
        -(I * (m : ℂ) * ∫ t in a..x,
          Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) * ((u t).1 - (v t).1)) := by
      simp only [gaugePicardStep]
      rw [sub_sub_sub_cancel_left, ← neg_sub, ← mul_sub, ← intervalIntegral.integral_sub]
      · congr 2; refine integral_congr fun t _ ↦ ?_
        simp only [Complex.ofReal_one, one_mul]; ring
      · exact Continuous.intervalIntegrable (by fun_prop) a x
      · exact Continuous.intervalIntegrable (by fun_prop) a x
    rw [hdiff, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hb := picard_integral_bound hV μ hx 1 (by norm_num)
      (fun t ht ↦ (norm_fst_le (u t - v t)).trans (huv t ht))
    calc |m| * ‖∫ t in a..x, _‖
        ≤ |m| * (Real.exp (|μ.im| * (b - a)) * C * (x - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (|m| * Real.exp (|μ.im| * (b - a)) * C) * (x - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ) := by
          ring
  rw [Prod.norm_def]
  exact max_le h1 h2

lemma gaugePicardIter_diff_bound (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : ℝ), x ∈ Icc a b →
      ‖gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x‖ ≤
        C * ((|m| * Real.exp (|μ.im| * (b - a)) * (b - a)) ^ k / (k.factorial : ℝ)) := by
  set K := |m| * Real.exp (|μ.im| * (b - a))
  have hK : 0 ≤ K := by positivity
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ x ∈ Icc a b,
      ‖gaugePicardIter m V μ a w₁₀ w₂₀ 1 x - gaugePicardIter m V μ a w₁₀ w₂₀ 0 x‖ ≤ M₁ := by
    have hcont : Continuous fun x ↦
        ‖gaugePicardIter m V μ a w₁₀ w₂₀ 1 x - gaugePicardIter m V μ a w₁₀ w₂₀ 0 x‖ :=
      ((continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ 1).sub
        (continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ 0)).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hcont.continuousOn
    exact ⟨_, fun x hx ↦ hx₀ hx⟩
  set C := max M₁ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hind : ∀ (k : ℕ) (x : ℝ), x ∈ Icc a b →
      ‖gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x‖ ≤
        C * K ^ k * (x - a) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      calc ‖gaugePicardIter m V μ a w₁₀ w₂₀ 1 x - gaugePicardIter m V μ a w₁₀ w₂₀ 0 x‖
          ≤ M₁ := hM₁ x hx
        _ ≤ C := le_max_left M₁ 0
        _ = C * K ^ 0 * (x - a) ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
    | succ k ih =>
      intro x hx
      simp only [gaugePicardIter]
      have hstep := gaugePicardStep_sub_bound m hV μ w₁₀ w₂₀
        (continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ (k + 1))
        (continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ k)
        (fun t ht ↦ by
          calc ‖gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) t -
                  gaugePicardIter m V μ a w₁₀ w₂₀ k t‖
              ≤ C * K ^ k * (t - a) ^ k / (k.factorial : ℝ) := ih t ht
            _ = (C * K ^ k) * (t - a) ^ k / (k.factorial : ℝ) := by ring) hx
      calc ‖gaugePicardStep m V μ a w₁₀ w₂₀ (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1)) x -
              gaugePicardStep m V μ a w₁₀ w₂₀ (gaugePicardIter m V μ a w₁₀ w₂₀ k) x‖
          ≤ (K * (C * K ^ k)) * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := hstep
        _ = C * K ^ (k + 1) * (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [pow_succ']; ring
  refine ⟨C, hC, fun k x hx ↦ ?_⟩
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hxa_le : x - a ≤ b - a := sub_le_sub_right hx.2 a
  calc ‖gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x‖
      ≤ C * K ^ k * (x - a) ^ k / (k.factorial : ℝ) := hind k x hx
    _ ≤ C * K ^ k * (b - a) ^ k / (k.factorial : ℝ) := by gcongr
    _ = C * ((K * (b - a)) ^ k / (k.factorial : ℝ)) := by
        rw [mul_assoc, mul_div_assoc, ← mul_pow]

private lemma gaugePicardIter_tendstoUniformlyOn (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) :
    TendstoUniformlyOn (gaugePicardIter m V μ a w₁₀ w₂₀)
      (gaugeVolterraSol m V μ a w₁₀ w₂₀) atTop (Icc a b) := by
  obtain ⟨C, _, hbound⟩ := gaugePicardIter_diff_bound m hV μ hab w₁₀ w₂₀
  set R := |m| * Real.exp (|μ.im| * (b - a)) * (b - a)
  have hsum_R : Summable fun k : ℕ ↦ C * (R ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial R).mul_left C
  have htu_fs := tendstoUniformlyOn_tsum hsum_R fun k x hx ↦ hbound k x hx
  rw [Metric.tendstoUniformlyOn_iff] at htu_fs ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (htu_fs ε hε)
  refine Filter.eventually_atTop.mpr ⟨Finset.sup S id + 1, fun N hN x hx ↦ ?_⟩
  have hsub : S ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) hN)
  have h1 := hS (Finset.range N) hsub x hx
  rw [Finset.sum_range_sub (fun k ↦ gaugePicardIter m V μ a w₁₀ w₂₀ k x)] at h1
  rw [dist_eq_norm] at h1 ⊢
  have heq : (w₁₀, w₂₀) +
      (∑' k : ℕ, (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x -
        gaugePicardIter m V μ a w₁₀ w₂₀ k x)) -
      gaugePicardIter m V μ a w₁₀ w₂₀ N x =
      (∑' k : ℕ, (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x -
        gaugePicardIter m V μ a w₁₀ w₂₀ k x)) -
      (gaugePicardIter m V μ a w₁₀ w₂₀ N x - (w₁₀, w₂₀)) := by abel
  rw [gaugeVolterraSol, heq]
  exact h1

lemma continuousOn_gaugeVolterraSol (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) :
    ContinuousOn (gaugeVolterraSol m V μ a w₁₀ w₂₀) (Icc a b) :=
  (gaugePicardIter_tendstoUniformlyOn m hV μ hab w₁₀ w₂₀).continuousOn
    (Eventually.of_forall fun k ↦
      (continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ k).continuousOn).frequently

lemma gaugeVolterraSol_fixedPoint (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) {x : ℝ} (hx : x ∈ Icc a b) :
    gaugeVolterraSol m V μ a w₁₀ w₂₀ x =
      gaugePicardStep m V μ a w₁₀ w₂₀ (gaugeVolterraSol m V μ a w₁₀ w₂₀) x := by
  have htu := gaugePicardIter_tendstoUniformlyOn m hV μ hab w₁₀ w₂₀
  have hlim_lhs : Tendsto (fun N ↦ gaugePicardIter m V μ a w₁₀ w₂₀ (N + 1) x) atTop
      (𝓝 (gaugeVolterraSol m V μ a w₁₀ w₂₀ x)) :=
    (htu.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
  have hrho : Continuous (rho V) := continuous_rho hV
  have htu_ax : TendstoUniformlyOn (gaugePicardIter m V μ a w₁₀ w₂₀)
      (gaugeVolterraSol m V μ a w₁₀ w₂₀) atTop (Icc a x) :=
    htu.mono (Icc_subset_Icc_right hx.2)
  have hlim_int : ∀ (s : ℝ) (hs : |s| = 1) (proj : ℂ × ℂ →ₗ[ℂ] ℂ)
      (hproj_cont : Continuous proj) (hproj : ∀ p : ℂ × ℂ, ‖proj p‖ ≤ ‖p‖),
      Tendsto (fun N ↦ ∫ t in a..x,
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
          proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t)) atTop
        (𝓝 (∫ t in a..x,
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
            proj (gaugeVolterraSol m V μ a w₁₀ w₂₀ t))) := by
    intro s hs proj hproj_cont hproj
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at htu_ax
    let M := Real.exp (|μ.im| * (b - a)) * (|x - a| + 1) + 1
    have hM : 0 < M := by positivity
    filter_upwards [htu_ax (ε / M) (div_pos hε hM)] with N hN
    rw [dist_eq_norm]
    have hintN : IntervalIntegrable (fun t ↦
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
          proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t)) volume a x := by
      have hc : Continuous (gaugePicardIter m V μ a w₁₀ w₂₀ N) :=
        continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ N
      refine Continuous.intervalIntegrable ?_ a x
      fun_prop (disch := exact hc <|> exact hproj_cont)
    have hintS : IntervalIntegrable (fun t ↦
        Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
          proj (gaugeVolterraSol m V μ a w₁₀ w₂₀ t)) volume a x := by
      have hc := continuousOn_gaugeVolterraSol m hV μ hab w₁₀ w₂₀
      have hc_pre : Continuous fun t : ℝ ↦
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) := by fun_prop
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx.1]
      exact hc_pre.continuousOn.mul
        (hproj_cont.comp_continuousOn (hc.mono (Icc_subset_Icc_right hx.2)))
    rw [← intervalIntegral.integral_sub hintN hintS]
    have hconst : ∀ t ∈ uIcc a x,
        ‖Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
            proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t) -
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
            proj (gaugeVolterraSol m V μ a w₁₀ w₂₀ t)‖ ≤
          Real.exp (|μ.im| * (b - a)) * (ε / M) := by
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      have hfactor : Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
          proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t) -
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
            proj (gaugeVolterraSol m V μ a w₁₀ w₂₀ t) =
          Complex.exp ((s : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp ((s : ℂ) * 2 * I * (rho V t : ℂ)) *
            proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t -
              gaugeVolterraSol m V μ a w₁₀ w₂₀ t) := by
        rw [map_sub]; ring
      rw [hfactor, norm_mul, norm_mul, norm_exp_sign_I_mul_ofReal,
        norm_exp_sign_two_I_real, mul_one]
      have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
      have hxt_le : x - t ≤ b - a := by linarith [hx.2, ht.1]
      have hexp : Real.exp (-s * μ.im * (x - t)) ≤ Real.exp (|μ.im| * (b - a)) := by
        refine Real.exp_le_exp.mpr ?_
        have hs_im : -s * μ.im ≤ |μ.im| := by
          calc -s * μ.im ≤ |-s * μ.im| := le_abs_self _
            _ = |s| * |μ.im| := by rw [abs_mul, abs_neg]
            _ = |μ.im| := by rw [hs, one_mul]
        calc -s * μ.im * (x - t) ≤ |μ.im| * (x - t) := mul_le_mul_of_nonneg_right hs_im hxt
          _ ≤ |μ.im| * (b - a) := mul_le_mul_of_nonneg_left hxt_le (abs_nonneg _)
      have hd_proj : ‖proj (gaugePicardIter m V μ a w₁₀ w₂₀ N t -
          gaugeVolterraSol m V μ a w₁₀ w₂₀ t)‖ ≤ ε / M := by
        have hd := hN t ht
        rw [dist_eq_norm, norm_sub_rev] at hd
        exact (hproj _).trans hd.le
      exact mul_le_mul hexp hd_proj (norm_nonneg _) (Real.exp_pos _).le
    calc ‖∫ t in a..x, _‖
        ≤ (Real.exp (|μ.im| * (b - a)) * (ε / M)) * |x - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            (fun t ht ↦ hconst t (uIoc_subset_uIcc ht))
      _ = (Real.exp (|μ.im| * (b - a)) * |x - a|) * (ε / M) := by ring
      _ < M * (ε / M) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hε hM)
          dsimp only [M]
          nlinarith [Real.exp_pos (|μ.im| * (b - a))]
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hi1 := hlim_int (-1) (by norm_num) (LinearMap.snd ℂ ℂ ℂ) continuous_snd norm_snd_le
  have hi2 := hlim_int 1 (by norm_num) (LinearMap.fst ℂ ℂ ℂ) continuous_fst norm_fst_le
  have hlim_rhs : Tendsto (fun N ↦
      gaugePicardStep m V μ a w₁₀ w₂₀ (gaugePicardIter m V μ a w₁₀ w₂₀ N) x) atTop
      (𝓝 (gaugePicardStep m V μ a w₁₀ w₂₀ (gaugeVolterraSol m V μ a w₁₀ w₂₀) x)) := by
    have hrew_n : (fun N ↦ gaugePicardStep m V μ a w₁₀ w₂₀ (gaugePicardIter m V μ a w₁₀ w₂₀ N) x) =
        fun N ↦ (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
          I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
              (LinearMap.snd ℂ ℂ ℂ) (gaugePicardIter m V μ a w₁₀ w₂₀ N t),
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ -
          I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
              (LinearMap.fst ℂ ℂ ℂ) (gaugePicardIter m V μ a w₁₀ w₂₀ N t)) := by
      funext N
      refine Prod.ext ?_ ?_
      · simp only [gaugePicardStep, LinearMap.snd_apply]
        congr 2; refine integral_congr fun t _ ↦ ?_
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
      · simp only [gaugePicardStep, LinearMap.fst_apply]
        congr 2; refine integral_congr fun t _ ↦ ?_
        simp only [Complex.ofReal_one, one_mul]
    have hrew_lim : gaugePicardStep m V μ a w₁₀ w₂₀ (gaugeVolterraSol m V μ a w₁₀ w₂₀) x =
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
          I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
              (LinearMap.snd ℂ ℂ ℂ) (gaugeVolterraSol m V μ a w₁₀ w₂₀ t),
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ -
          I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V t : ℂ)) *
              (LinearMap.fst ℂ ℂ ℂ) (gaugeVolterraSol m V μ a w₁₀ w₂₀ t)) := by
      refine Prod.ext ?_ ?_
      · simp only [gaugePicardStep, LinearMap.snd_apply]
        congr 2; refine integral_congr fun t _ ↦ ?_
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
      · simp only [gaugePicardStep, LinearMap.fst_apply]
        congr 2; refine integral_congr fun t _ ↦ ?_
        simp only [Complex.ofReal_one, one_mul]
    rw [hrew_n, hrew_lim, nhds_prod_eq]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hi1)).prodMk
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hi2))
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

lemma gaugeVolterraSol_initial (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) :
    gaugeVolterraSol m V μ a w₁₀ w₂₀ a = (w₁₀, w₂₀) := by
  rw [gaugeVolterraSol_fixedPoint m hV μ hab w₁₀ w₂₀ (left_mem_Icc.mpr hab)]
  simp [gaugePicardStep]

lemma hasDerivWithinAt_gaugeVolterraSol (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).1)
      (-I * μ * (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1 +
        I * (m : ℂ) * Complex.exp (-2 * I * (rho V x : ℂ)) *
          (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2) (Icc a b) x ∧
    HasDerivWithinAt (fun t ↦ (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).2)
      (I * μ * (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2 -
        I * (m : ℂ) * Complex.exp (2 * I * (rho V x : ℂ)) *
          (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1) (Icc a b) x := by
  have hrho : Continuous (rho V) := continuous_rho hV
  have hw_cont := continuousOn_gaugeVolterraSol m hV μ hab w₁₀ w₂₀
  set w := gaugeVolterraSol m V μ a w₁₀ w₂₀
  let clamp : ℝ → ℝ := fun s ↦ max a (min s b)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc a b := fun s ↦
    ⟨le_max_left a _, max_le hab (min_le_right s b)⟩
  have hclamp_eq : ∀ s ∈ Icc a b, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let wext : ℝ → ℂ × ℂ := fun s ↦ w (clamp s)
  have hwext_cont : Continuous wext :=
    hw_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem
  have hwext_eq : ∀ s ∈ Icc a b, wext s = w s := fun s hs ↦ by simp [wext, hclamp_eq s hs]
  have hd_step : ∀ (s sgn : ℝ) (w₀ : ℂ) (g : ℝ → ℂ), Continuous g →
      HasDerivAt (fun t : ℝ ↦
        Complex.exp ((s : ℂ) * I * μ * ((t - a : ℝ) : ℂ)) * w₀ +
          (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * I * μ * (t : ℂ)) *
            ∫ u in a..t, Complex.exp (-(s : ℂ) * I * μ * (u : ℂ)) *
              Complex.exp ((s : ℂ) * 2 * I * (rho V u : ℂ)) * g u)
        ((s : ℂ) * I * μ *
            (Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * w₀ +
              (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
                ∫ u in a..x, Complex.exp (-(s : ℂ) * I * μ * (u : ℂ)) *
                  Complex.exp ((s : ℂ) * 2 * I * (rho V u : ℂ)) * g u) +
          (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x) x := by
    intro s sgn w₀ g hg
    have hd0 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((s : ℂ) * I * μ * ((t - a : ℝ) : ℂ)) * w₀)
        ((s : ℂ) * I * μ * Complex.exp ((s : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) * w₀) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (s : ℂ) * I * μ * ((t - a : ℝ) : ℂ))
          ((s : ℂ) * I * μ) x := by
        simpa using (((Complex.ofRealCLM.hasDerivAt).sub_const (a : ℂ)).const_mul
          ((s : ℂ) * I * μ))
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.cexp).mul_const w₀
    have hd_expt : HasDerivAt (fun t : ℝ ↦
        (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * I * μ * (t : ℂ)))
        ((sgn : ℂ) * I * (m : ℂ) *
          ((s : ℂ) * I * μ * Complex.exp ((s : ℂ) * I * μ * (x : ℂ)))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (s : ℂ) * I * μ * (t : ℂ)) ((s : ℂ) * I * μ) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul ((s : ℂ) * I * μ))
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hlin.cexp).const_mul ((sgn : ℂ) * I * (m : ℂ))
    have hc_int : Continuous fun u : ℝ ↦ Complex.exp (-(s : ℂ) * I * μ * (u : ℂ)) *
        Complex.exp ((s : ℂ) * 2 * I * (rho V u : ℂ)) * g u := by
      fun_prop (disch := exact hg)
    have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ u in a..t,
        Complex.exp (-(s : ℂ) * I * μ * (u : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V u : ℂ)) * g u)
        (Complex.exp (-(s : ℂ) * I * μ * (x : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x) x :=
      integral_hasDerivAt_right (hc_int.intervalIntegrable a x)
        (hc_int.stronglyMeasurableAtFilter _ _) hc_int.continuousAt
    have hexp_cancel : Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
        Complex.exp (-(s : ℂ) * I * μ * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hdiag : (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
        (Complex.exp (-(s : ℂ) * I * μ * (x : ℂ)) *
          Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x) =
        (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x := by
      calc (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
              (Complex.exp (-(s : ℂ) * I * μ * (x : ℂ)) *
                Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x)
          = (Complex.exp ((s : ℂ) * I * μ * (x : ℂ)) *
              Complex.exp (-(s : ℂ) * I * μ * (x : ℂ))) *
            ((sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x) := by
            ring
        _ = (sgn : ℂ) * I * (m : ℂ) * Complex.exp ((s : ℂ) * 2 * I * (rho V x : ℂ)) * g x := by
            rw [hexp_cancel, one_mul]
    convert hd0.add (hd_expt.mul hd_int) using 1
    rw [hdiag]; ring
  let g₁ : ℝ → ℂ := fun t ↦
    Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((t - a : ℝ) : ℂ)) * w₁₀ +
      ((1 : ℝ) : ℂ) * I * (m : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) * I * μ * (t : ℂ)) *
        ∫ u in a..t, Complex.exp (-((-1 : ℝ) : ℂ) * I * μ * (u : ℂ)) *
          Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * (rho V u : ℂ)) * (wext u).2
  let g₂ : ℝ → ℂ := fun t ↦
    Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((t - a : ℝ) : ℂ)) * w₂₀ +
      ((-1 : ℝ) : ℂ) * I * (m : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * I * μ * (t : ℂ)) *
        ∫ u in a..t, Complex.exp (-((1 : ℝ) : ℂ) * I * μ * (u : ℂ)) *
          Complex.exp (((1 : ℝ) : ℂ) * 2 * I * (rho V u : ℂ)) * (wext u).1
  have hg₁_eq : ∀ t ∈ Icc a b, (w t).1 = g₁ t := by
    intro t ht
    change (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).1 = g₁ t
    rw [gaugeVolterraSol_fixedPoint m hV μ hab w₁₀ w₂₀ ht]
    simp only [gaugePicardStep, g₁, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, neg_neg]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; refine integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht.1] at hu
    have hexp : Complex.exp (-(I * μ * ((t - u : ℝ) : ℂ))) =
        Complex.exp (-(I * μ * (t : ℂ))) * Complex.exp (I * μ * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_sub]; ring
    rw [hexp, hwext_eq u ⟨hu.1, hu.2.trans ht.2⟩]; dsimp only [w]; ring
  have hg₂_eq : ∀ t ∈ Icc a b, (w t).2 = g₂ t := by
    intro t ht
    change (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).2 = g₂ t
    rw [gaugeVolterraSol_fixedPoint m hV μ hab w₁₀ w₂₀ ht]
    simp only [gaugePicardStep, g₂, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
    rw [sub_eq_add_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 2; refine integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht.1] at hu
    have hexp : Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) =
        Complex.exp (I * μ * (t : ℂ)) * Complex.exp (-(I * μ * (u : ℂ))) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_sub]; ring
    rw [hexp, hwext_eq u ⟨hu.1, hu.2.trans ht.2⟩]; dsimp only [w]; ring
  refine ⟨?_, ?_⟩
  · have hd1 := ((hd_step (-1) 1 w₁₀ (fun u ↦ (wext u).2)
        (continuous_snd.comp hwext_cont)).hasDerivWithinAt
      (s := Icc a b)).congr (fun t ht ↦ hg₁_eq t ht) (hg₁_eq x hx)
    convert hd1 using 1
    rw [hg₁_eq x hx, hwext_eq x hx]
    dsimp only [g₁]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg]
  · have hd2 := ((hd_step 1 (-1) w₂₀ (fun u ↦ (wext u).1)
        (continuous_fst.comp hwext_cont)).hasDerivWithinAt
      (s := Icc a b)).congr (fun t ht ↦ hg₂_eq t ht) (hg₂_eq x hx)
    convert hd2 using 1
    rw [hg₂_eq x hx, hwext_eq x hx]
    dsimp only [g₂]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; ring

end Papers.arxiv_2503_01403
