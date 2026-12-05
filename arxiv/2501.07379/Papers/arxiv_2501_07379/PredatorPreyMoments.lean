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

public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.PredatorPreySteps

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.MortalityInterpolations
import Papers.arxiv_2501_07379.ReproductionMoments

/-!
# Predator-Prey Step 1 Closure Bounds and Step 3 Time-Derivative Estimates

This module formalizes Steps 1 and 3 of the reduced predator-prey asymptotic moment closure proof
in `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong, Fabian
Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main definitions and results

* `abs_taylorRemainder2_le_of_d2`, `abs_integral_sub_eval_mul_le_of_d2`,
  `abs_traitAverage_sub_eval_meanTrait_le`, `abs_traitAverage_f_sub_eval_meanTrait_le_sq`,
  `abs_traitAverage_δ_sub_eval_meanTrait_le_sq`, `abs_traitAverage_f_sub_eval_le`,
  `abs_traitAverage_δ_sub_eval_le`: Step 1 polynomial-growth Taylor remainder and `O(ε ^ 2)`
  trait-average closure estimates around `meanTrait` and reference trait curves.
* `integral_abs_pow_mul_offspringKernel_eq`, `integral_abs_sub_pow_mul_reproductionOp_le`,
  `abs_deriv_traitAverage_predatorPrey_le`, `abs_deriv_meanTrait_predatorPrey_le`,
  `abs_deriv_traitAverage_f_le`, `abs_deriv_traitAverage_δ_le`: Step 3 reproduction moment scaling
  and `(ε, T)`-uniform time-derivative bounds for `meanTrait`, `traitAverage f`, and
  `traitAverage δ`.

## Source correspondence

* Predator-prey Steps 1 and 3: `AsymptoticMomentClosurePredatorPrey.tex` lines 895–957.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Set

/-! ### 1. Polynomial-Growth Taylor Bounds and Step 1 (`traitAverage` Approximation) -/

private lemma pow_add_le_two_pow_mul' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * b) n).trans
      (by rw [mul_pow]; gcongr; linarith [pow_nonneg ha n])
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * a) n).trans
      (by rw [mul_pow]; gcongr; linarith [pow_nonneg hb n])

private lemma abs_le_of_uIcc_zero' {x y : ℝ} (hy : y ∈ uIcc (0 : ℝ) x) : |y| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [uIcc_of_le hx] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2
  · rw [uIcc_of_ge hx] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos hx]; linarith [hy.1]

/-- Polynomial-growth bound on the second-order Taylor integral remainder `taylorRemainder2 φ z x`
whenever `|φ''(y)| ≤ A_φ * (1 + |y| ^ p)`. -/
theorem abs_taylorRemainder2_le_of_d2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) (z x : ℝ) :
    |taylorRemainder2 φ z x| ≤ (A_φ * (2 : ℝ) ^ p / 2) * (1 + |z| ^ p + |x - z| ^ p) := by
  rw [taylorRemainder2_apply, ← Real.norm_eq_abs]
  have hd2c : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 le_rfl
  let M : ℝ := A_φ * ((2 : ℝ) ^ p * (1 + |z| ^ p + |x - z| ^ p))
  have hint_mono :
      (∫ σ in (0 : ℝ)..1, ‖(1 - σ) * iteratedDeriv 2 φ (z + σ * (x - z))‖) ≤
        ∫ σ in (0 : ℝ)..1, (1 - σ) * M := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun σ hσ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hσ.2] : 0 ≤ 1 - σ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hσ.2])
    have hpt : |z + σ * (x - z)| ≤ |z| + |x - z| := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hσ.1]
      linarith [mul_le_of_le_one_left (abs_nonneg (x - z)) hσ.2])
    have hpow := (pow_le_pow_left₀ (abs_nonneg _) hpt p).trans
      (pow_add_le_two_pow_mul' (abs_nonneg z) (abs_nonneg (x - z)) p)
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    exact (hbd2 _).trans (mul_le_mul_of_nonneg_left (by linarith) hAφ)
  have hle := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hint_mono
  have hhalf : (∫ σ in (0 : ℝ)..1, (1 - σ)) = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun σ : ℝ ↦ σ - σ ^ 2 / 2) (f' := fun σ : ℝ ↦ 1 - σ)
      (fun σ _ ↦ ((hasDerivAt_id σ).sub ((hasDerivAt_pow 2 σ).div_const 2)).congr_deriv
        (by ring)) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hftc]; norm_num
  rw [intervalIntegral.integral_mul_const, hhalf] at hle
  exact hle.trans_eq (by dsimp [M]; ring)

private lemma abs_poly_of_deriv_poly' {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {k : ℕ} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ y, |deriv ψ y| ≤ C * (1 + |y| ^ k)) (x : ℝ) :
    |ψ x| ≤ (|ψ 0| + 2 * C) * (1 + |x| ^ (k + 1)) := by
  have hmv := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le (f := ψ)
    (C := C * (1 + |x| ^ k)) (fun y _ ↦ hψ y) (fun y hy ↦ by
      rw [Real.norm_eq_abs]; have := abs_le_of_uIcc_zero' hy; exact (hbd y).trans (by gcongr))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
  have h1 : |x| ≤ 1 + |x| ^ (k + 1) := by
    rcases le_or_gt |x| 1 with hx | hx
    · linarith [pow_nonneg (abs_nonneg x) (k + 1)]
    · linarith [pow_le_pow_right₀ hx.le (by omega : 1 ≤ k + 1), pow_one |x|]
  have h2 : (1 + |x| ^ k) * |x| ≤ 2 * (1 + |x| ^ (k + 1)) := by
    rw [add_mul, one_mul, ← pow_succ]; linarith
  have h0 : |ψ 0| ≤ |ψ 0| * (1 + |x| ^ (k + 1)) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [pow_nonneg (abs_nonneg x) (k + 1)])
  have htri : |ψ x| ≤ |ψ 0| + |ψ x - ψ 0| := by
    simpa [add_sub_cancel] using abs_add_le (ψ 0) (ψ x - ψ 0)
  nlinarith

private lemma abs_deriv_le_poly_of_d2' {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) (x : ℝ) :
    |deriv φ x| ≤ (|deriv φ 0| + 2 * A_φ) * (1 + |x| ^ (p + 1)) :=
  abs_poly_of_deriv_poly'
    (by simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)) hAφ
    (fun y ↦ by rw [show deriv (deriv φ) y = iteratedDeriv 2 φ y by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]; exact hbd2 y) x

private lemma abs_eval_le_poly_of_d2' {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) (x : ℝ) :
    |φ x| ≤ (|φ 0| + 2 * (|deriv φ 0| + 2 * A_φ)) * (1 + |x| ^ (p + 2)) :=
  abs_poly_of_deriv_poly' (hφ.differentiable (by simp)) (by positivity)
    (abs_deriv_le_poly_of_d2' hφ hAφ hbd2) x

private lemma abs_sub_eval_le_of_d2' {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) (z x : ℝ) :
    |φ x - φ z| ≤ (|deriv φ 0| + 2 * A_φ) * (2 : ℝ) ^ (p + 1) *
      ((1 + |z| ^ (p + 1)) * |x - z| + |x - z| ^ (p + 2)) := by
  let C₁ := |deriv φ 0| + 2 * A_φ
  let M := C₁ * (2 : ℝ) ^ (p + 1) * (1 + |z| ^ (p + 1) + |x - z| ^ (p + 1))
  have hmv := (convex_uIcc z x).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := M)
    (fun y _ ↦ (hφ.differentiable (by simp)) y) (fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have hyz : |y - z| ≤ |x - z| := abs_le_of_uIcc_zero' (mem_uIcc.mpr (by
        rcases mem_uIcc.mp hy with ⟨_, _⟩ | ⟨_, _⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩))
      have hy_bd : |y| ≤ |z| + |x - z| := by
        have h := abs_add_le z (y - z); rw [show z + (y - z) = y by ring] at h; linarith
      have hpow := (pow_le_pow_left₀ (abs_nonneg _) hy_bd (p + 1)).trans
        (pow_add_le_two_pow_mul' (abs_nonneg z) (abs_nonneg (x - z)) (p + 1))
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := one_le_pow₀ (by norm_num)
      exact (abs_deriv_le_poly_of_d2' hφ hAφ hbd2 y).trans ((mul_le_mul_of_nonneg_left
        (by linarith : 1 + |y| ^ (p + 1) ≤ (2 : ℝ) ^ (p + 1) * (1 + |z| ^ (p + 1) +
          |x - z| ^ (p + 1))) (by positivity : 0 ≤ C₁)).trans_eq (by dsimp [M]; ring)))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by dsimp [M, C₁]; rw [pow_succ |x - z| (p + 1)]; ring)

/-- Unified second-order Taylor-remainder estimate for `|(∫ x, φ x * μ x) - φ c|` against any
nonnegative normalized density `μ` with finite `(p + 2)`-th moment. -/
theorem abs_integral_sub_eval_mul_le_of_d2 {φ μ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ}
    {A_φ : ℝ} (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_int : Integrable μ) (hμ_one : ∫ x, μ x = 1)
    (hμ_pow : Integrable (fun x ↦ |x| ^ (p + 2) * μ x)) (c : ℝ) :
    |(∫ x, φ x * μ x) - φ c| ≤
      |deriv φ c| * |∫ x, (x - c) * μ x| +
        (A_φ * (2 : ℝ) ^ p / 2) *
          ((1 + |c| ^ p) * (∫ x, (x - c) ^ 2 * μ x) + ∫ x, |x - c| ^ (p + 2) * μ x) := by
  let C₀ := |φ 0| + 2 * (|deriv φ 0| + 2 * A_φ)
  have hφ_int : Integrable (fun x ↦ φ x * μ x) := ((hμ_int.add hμ_pow).const_mul C₀).mono'
    (hφ.continuous.aestronglyMeasurable.mul hμ_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      change |φ x * μ x| ≤ C₀ * (μ x + |x| ^ (p + 2) * μ x)
      rw [abs_mul, abs_of_nonneg (hμ_nn x)]
      exact (mul_le_mul_of_nonneg_right (abs_eval_le_poly_of_d2' hφ hAφ hbd2 x)
        (hμ_nn x)).trans_eq (by ring))
  have hc1_int : Integrable (fun x ↦ (x - c) * μ x) :=
    (integrable_sub_pow_mul_of_le hμ_int hμ_pow c (j := 1) (by omega)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hc2_int := integrable_sub_pow_mul_of_le hμ_int hμ_pow c (j := 2) (by omega)
  have hcp_int := integrable_abs_sub_pow_mul_of_le hμ_int hμ_pow c le_rfl
  have hdiff_eq : (fun x ↦ (φ x - φ c) * μ x) =
      fun x ↦ deriv φ c * ((x - c) * μ x) + (x - c) ^ 2 * taylorRemainder2 φ c x * μ x := by
    ext x; rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hφ c x]; ring
  have hrem_int : Integrable (fun x ↦ (x - c) ^ 2 * taylorRemainder2 φ c x * μ x) :=
    ((hφ_int.sub (hμ_int.const_mul (φ c))).sub (hc1_int.const_mul (deriv φ c))).congr
      (Filter.Eventually.of_forall fun x ↦ by have hx := congrFun hdiff_eq x; dsimp; linarith)
  have hint_sub : (∫ x, φ x * μ x) - φ c =
      deriv φ c * (∫ x, (x - c) * μ x) + ∫ x, (x - c) ^ 2 * taylorRemainder2 φ c x * μ x := by
    rw [← show ∫ x, φ c * μ x = φ c by rw [integral_const_mul, hμ_one, mul_one],
      ← integral_sub hφ_int (hμ_int.const_mul _), show (fun x ↦ φ x * μ x - φ c * μ x) =
        fun x ↦ (φ x - φ c) * μ x from funext fun x ↦ by ring,
      hdiff_eq, integral_add (hc1_int.const_mul _) hrem_int, integral_const_mul]
  let B := A_φ * (2 : ℝ) ^ p / 2
  have hdom_int := ((hc2_int.const_mul (1 + |c| ^ p)).add hcp_int).const_mul B
  have hmono := integral_mono hrem_int.norm hdom_int fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hμ_nn x)]
    have hpow_eq : (x - c) ^ 2 * |x - c| ^ p = |x - c| ^ (p + 2) := by
      rw [← sq_abs (x - c), add_comm p 2, pow_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_taylorRemainder2_le_of_d2 hφ hAφ hbd2 c x) (sq_nonneg _)) (hμ_nn x)).trans_eq
      (by dsimp [B]; rw [← hpow_eq]; ring)
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hc2_int.const_mul _) hcp_int, integral_const_mul] at hmono
  have hrem_bd := ((norm_integral_le_integral_norm _).trans_eq' (Real.norm_eq_abs _)).trans hmono
  rw [hint_sub]; exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add le_rfl hrem_bd)

private lemma traitDist_props' {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x, 0 ≤ traitDist n x t) ∧ Integrable (fun x ↦ traitDist n x t) ∧
      (∫ x, traitDist n x t = 1) ∧ Integrable (fun x ↦ |x| ^ m * traitDist n x t) := by
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  refine ⟨fun x ↦ by rw [traitDist_apply]; exact div_nonneg (hn_nn x t ht) (hpop_pos t ht).le,
    ?_, hss.integral_traitDist_eq_one ht, ?_⟩
  · simp_rw [traitDist_apply]; exact (hss.integrable ht).div_const _
  · simp_rw [traitDist_apply, ← mul_div_assoc]; exact (hss.integrable_pow_abs_mul m ht).div_const _

/-- Moment-based Taylor closure estimate for `|traitAverage φ (traitDist n) t - φ (M₁ t)|`. -/
theorem abs_traitAverage_sub_eval_meanTrait_le
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    {t : ℝ} (ht : 0 ≤ t) :
    |traitAverage φ (traitDist n) t - φ (meanTrait (traitDist n) t)| ≤
      (A_φ * (2 : ℝ) ^ p / 2) *
        ((1 + |meanTrait (traitDist n) t| ^ p) * centralMoment (traitDist n) 2 t +
          absCentralMoment (traitDist n) (p + 2) t) := by
  rcases traitDist_props' hsol (p + 2) ht with ⟨hq_nn, hq_int, hq_one, hq_pow⟩
  have hq1 : Integrable (fun x ↦ x * traitDist n x t) :=
    (integrable_sub_pow_mul_of_le hq_int hq_pow 0 (j := 1) (by omega)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hcm1 : (∫ x, (x - meanTrait (traitDist n) t) * traitDist n x t) = 0 := by
    rw [show (fun x ↦ (x - meanTrait (traitDist n) t) * traitDist n x t) = fun x ↦
      (x - meanTrait (traitDist n) t) ^ 1 * traitDist n x t from funext fun x ↦ by ring,
      ← centralMoment_apply, centralMoment_one hq_one hq1]
  have hta : (∫ x, φ x * traitDist n x t) = traitAverage φ (traitDist n) t := by
    rw [traitAverage_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hmain := abs_integral_sub_eval_mul_le_of_d2 hφ hAφ hbd2 hq_nn hq_int hq_one hq_pow
    (meanTrait (traitDist n) t)
  rwa [hta, hcm1, abs_zero, mul_zero, zero_add, ← centralMoment_apply, ← absCentralMoment_apply]
    at hmain

/-- Quantitative `O(K₂ * H₂ * ε ^ 2)` moment-closure bound
`|traitAverage φ (traitDist n) t - φ (meanTrait (traitDist n) t)|` under moment bounds. -/
theorem abs_traitAverage_sub_eval_meanTrait_le_sq
    {ε r₁ κ₁ h K₁ K₂ H₂ x_star L₁ : ℝ} {p k₀ : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    {t : ℝ} (ht : 0 ≤ t) (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage φ (traitDist n) t - φ (meanTrait (traitDist n) t)| ≤
      (A_φ * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) := by
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  rcases traitDist_props' hsol (2 * k₀) ht with ⟨hq_nn, hq_int, _, hq_2k⟩
  have hK₂ : 0 ≤ K₂ := by linarith
  have hM2_le : centralMoment (traitDist n) 2 t ≤ K₂ * ε ^ 2 * H₂ := hM2.trans (by gcongr)
  have hMp2_le : absCentralMoment (traitDist n) (p + 2) t ≤ K₂ * ε ^ 2 * H₂ :=
    (absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂ hq_int hq_nn hk₀
      (l := p + 2) (by omega) hpk₀ hq_2k hM2 hM2k).trans
      (by have heps := pow_le_pow_of_le_one hε.le hε1 (by omega : 2 ≤ p + 2); gcongr)
  have hM1_abs : |meanTrait (traitDist n) t| ≤ |x_star| + L₁ := by
    have htri := abs_add_le (meanTrait (traitDist n) t - x_star) x_star
    rw [sub_add_cancel] at htri; linarith
  have hM1_pow := pow_le_pow_left₀ (abs_nonneg _) hM1_abs p
  have hL₁_nn : 0 ≤ L₁ := (abs_nonneg _).trans hM1_bd
  have hm1 := mul_le_mul (add_le_add (le_refl (1 : ℝ)) hM1_pow) hM2_le
    (centralMoment_even_nonneg hq_nn 1) (by positivity)
  have hsum : (1 + |meanTrait (traitDist n) t| ^ p) * centralMoment (traitDist n) 2 t +
      absCentralMoment (traitDist n) (p + 2) t ≤ (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) := by
    linarith
  exact (abs_traitAverage_sub_eval_meanTrait_le hsol hφ hAφ hbd2 ht).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

/-- Quantitative `O(K₂ * H₂ * ε ^ 2)` moment-closure bound for
`|traitAverage f (traitDist n) t - f (M₁ t)|`. -/
theorem abs_traitAverage_f_sub_eval_meanTrait_le_sq
    {ε r₁ κ₁ h κ_star A_m K₁ K₂ H₂ x_star L₁ : ℝ} {p k₀ : ℕ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀)
    {t : ℝ} (ht : 0 ≤ t) (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage f (traitDist n) t - f (meanTrait (traitDist n) t)| ≤
      (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) :=
  abs_traitAverage_sub_eval_meanTrait_le_sq hsol hε1 hK₁ hK₁₂ hH₂ hk₀ hpk₀
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le (fun x ↦ (le_add_of_nonneg_right
      (abs_nonneg _)).trans ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x)) ht hM1_bd hM2 hM2k

/-- Second-order Taylor moment closure bound of size `O(K₂ * H₂ * ε ^ 2)` for
`|traitAverage δ (traitDist n) t - δ (meanTrait (traitDist n) t)|`. -/
theorem abs_traitAverage_δ_sub_eval_meanTrait_le_sq
    {ε r₁ κ₁ h κ_star A_m K₁ K₂ H₂ x_star L₁ : ℝ} {p k₀ : ℕ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀)
    {t : ℝ} (ht : 0 ≤ t) (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage δ (traitDist n) t - δ (meanTrait (traitDist n) t)| ≤
      (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) :=
  abs_traitAverage_sub_eval_meanTrait_le_sq hsol hε1 hK₁ hK₁₂ hH₂ hk₀ hpk₀
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le (fun x ↦ (le_add_of_nonneg_left
      (abs_nonneg _)).trans ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x)) ht hM1_bd hM2 hM2k

/-- Uniform `C¹` bounds for `f` and `δ` on `[x_star - L₁, x_star + L₁]` from
`HasPredatorPreyRateRegularity`. -/
theorem exists_rateReg_bounds_on_Icc {r₁ κ₁ h κ_star x_star L₁ : ℝ} {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) (hL₁ : 0 < L₁) :
    ∃ F_max ≥ 0, ∃ F'_max ≥ 0, ∃ K_max ≥ 0, ∃ Δ'_max ≥ 0,
      ∀ x ∈ Icc (x_star - L₁) (x_star + L₁),
        |f x| ≤ F_max ∧ |deriv f x| ≤ F'_max ∧ |κ₁ - δ x| ≤ K_max ∧ |deriv δ x| ≤ Δ'_max := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  have hne : (Icc (x_star - L₁) (x_star + L₁)).Nonempty := ⟨x_star, by linarith, by linarith⟩
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne hf3.continuous.abs.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hf3.continuous_deriv (by norm_num)).abs.continuousOn
  obtain ⟨x₃, _, hx₃⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_const.sub hδ3.continuous).abs.continuousOn
  obtain ⟨x₄, _, hx₄⟩ := isCompact_Icc.exists_isMaxOn hne
    (hδ3.continuous_deriv (by norm_num)).abs.continuousOn
  exact ⟨|f x₁|, abs_nonneg _, |deriv f x₂|, abs_nonneg _, |κ₁ - δ x₃|, abs_nonneg _,
    |deriv δ x₄|, abs_nonneg _, fun x hx ↦ ⟨hx₁ hx, hx₂ hx, hx₃ hx, hx₄ hx⟩⟩

private lemma abs_traitAverage_sub_eval_le_aux
    {ε r₁ κ₁ h A_φ K₁ K₂ H₂ x_star L₁ D_max M_err : ℝ} {p k₀ : ℕ}
    {f δ φ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hφ : ContDiff ℝ 2 φ) (hAφ : 0 ≤ A_φ)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p))
    (hD_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv φ x| ≤ D_max)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂) (hk₀ : 1 < k₀)
    (hpk₀ : p + 2 ≤ 2 * k₀) {t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (x_star - L₁) (x_star + L₁))
    (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM1_z : |meanTrait (traitDist n) t - z| ≤ M_err)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage φ (traitDist n) t - φ z| ≤
      D_max * M_err +
        (A_φ * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) := by
  have h1 := abs_le.mp hM1_bd
  have hm1_mem : meanTrait (traitDist n) t ∈ Icc (x_star - L₁) (x_star + L₁) :=
    ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hmv := (convex_Icc (x_star - L₁) (x_star + L₁)).norm_image_sub_le_of_norm_deriv_le (f := φ)
    (C := D_max) (fun y _ ↦ (hφ.differentiable (by simp)) y)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hD_bd y hy) hz hm1_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hlip := hmv.trans (mul_le_mul_of_nonneg_left hM1_z ((abs_nonneg _).trans (hD_bd z hz)))
  have hta := abs_traitAverage_sub_eval_meanTrait_le_sq hsol hε1 hK₁ hK₁₂ hH₂ hk₀ hpk₀
    hφ hAφ hbd2 ht hM1_bd hM2 hM2k
  exact (abs_sub_le _ (φ (meanTrait (traitDist n) t)) _).trans (by linarith)

/-- Taylor moment closure estimate for `f` around any reference point
`z ∈ [x_star - L₁, x_star + L₁]` with known `|meanTrait (traitDist n) t - z| ≤ M_err`. -/
theorem abs_traitAverage_f_sub_eval_le
    {ε r₁ κ₁ h κ_star A_m K₁ K₂ H₂ x_star L₁ F'_max M_err : ℝ} {p k₀ : ℕ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hF'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv f x| ≤ F'_max)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀)
    {t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (x_star - L₁) (x_star + L₁))
    (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM1_z : |meanTrait (traitDist n) t - z| ≤ M_err)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage f (traitDist n) t - f z| ≤
      F'_max * M_err + (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) :=
  abs_traitAverage_sub_eval_le_aux hsol
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le (fun x ↦ (le_add_of_nonneg_right
      (abs_nonneg _)).trans ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x))
    hF'_bd hε1 hK₁ hK₁₂ hH₂ hk₀ hpk₀ ht hz hM1_bd hM1_z hM2 hM2k

/-- Taylor moment closure estimate for `δ` around any reference point
`z ∈ [x_star - L₁, x_star + L₁]` with known `|meanTrait (traitDist n) t - z| ≤ M_err`. -/
theorem abs_traitAverage_δ_sub_eval_le
    {ε r₁ κ₁ h κ_star A_m K₁ K₂ H₂ x_star L₁ Δ'_max M_err : ℝ} {p k₀ : ℕ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hΔ'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv δ x| ≤ Δ'_max)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hk₀ : 1 < k₀) (hpk₀ : p + 2 ≤ 2 * k₀)
    {t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (x_star - L₁) (x_star + L₁))
    (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM1_z : |meanTrait (traitDist n) t - z| ≤ M_err)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |traitAverage δ (traitDist n) t - δ z| ≤
      Δ'_max * M_err + (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p) * (K₂ * ε ^ 2 * H₂) :=
  abs_traitAverage_sub_eval_le_aux hsol
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le (fun x ↦ (le_add_of_nonneg_left
      (abs_nonneg _)).trans ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x))
    hΔ'_bd hε1 hK₁ hK₁₂ hH₂ hk₀ hpk₀ ht hz hM1_bd hM1_z hM2 hM2k

/-! ### 2. Step 3: Reproduction Moment Scaling and Time-Derivative Bounds -/

/-- Rescaling identity for absolute polynomial moments of `offspringKernel ε` when `0 < ε`. -/
theorem integral_abs_pow_mul_offspringKernel_eq {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (∫ z, |z| ^ m * offspringKernel ε z) =
      (∫ u, |u| ^ m * offspringKernel 1 u) * ε ^ m := by
  have hcomp := Measure.integral_comp_mul_left (fun z ↦ |z| ^ m * offspringKernel ε z) ε
  have hpt : (fun u ↦ |ε * u| ^ m * offspringKernel ε (ε * u)) =
      fun u ↦ ε ^ m * ε⁻¹ * (|u| ^ m * offspringKernel 1 u) := funext fun u ↦ by
    rw [offspringKernel_apply, offspringKernel_apply, abs_mul, abs_of_pos hε, mul_pow,
      show -((ε * u) ^ 2) / ε ^ 2 = -(u ^ 2) / 1 ^ 2 by field_simp [hε.ne'],
      show (ε * Real.sqrt Real.pi)⁻¹ = ε⁻¹ * (1 * Real.sqrt Real.pi)⁻¹ by rw [one_mul, mul_inv]]
    ring
  rw [hpt, integral_const_mul, abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hcomp
  have hm := congrArg (ε * ·) hcomp; field_simp [hε.ne'] at hm; exact hm.symm.trans (mul_comm _ _)

private lemma integrable_offspringKernel_mul_prod' {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) (volume.prod volume) := by
  have hprod := hq.mul_prod hq
  refine (hprod.norm.const_mul (ε * Real.sqrt Real.pi)⁻¹).mono'
    (((continuous_offspringKernel ε).comp (continuous_const.sub
      ((continuous_fst.add continuous_snd).div_const 2))).aestronglyMeasurable.mul
      hprod.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (offspringKernel_nonneg hε _),
    offspringKernel_apply, ← Real.norm_eq_abs]
  have hexp : Real.exp (-((x - (p.1 + p.2) / 2) ^ 2) / ε ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
    (mul_one _)) (norm_nonneg _)

private lemma integrable_and_integral_abs_sub_pow_kernel_le' {ε : ℝ} (hε : 0 < ε)
    (m : ℕ) (y y' c : ℝ) :
    Integrable (fun x ↦ |x - c| ^ m * offspringKernel ε (x - (y + y') / 2)) ∧
      (∫ x, |x - c| ^ m * offspringKernel ε (x - (y + y') / 2)) ≤
        (2 : ℝ) ^ m * ((∫ z, |z| ^ m * offspringKernel ε z) + (|y - c| ^ m + |y' - c| ^ m)) := by
  have hpt : ∀ z, |z + ((y + y') / 2 - c)| ^ m * offspringKernel ε z ≤ (2 : ℝ) ^ m *
      (|z| ^ m * offspringKernel ε z + |(y + y') / 2 - c| ^ m * offspringKernel ε z) := fun z ↦
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) m).trans
      (pow_add_le_two_pow_mul' (abs_nonneg z) (abs_nonneg _) m))
      (offspringKernel_nonneg hε z)).trans_eq (by ring)
  have hdom := ((integrable_abs_pow_mul_offspringKernel ε m).add
    ((integrable_offspringKernel ε).const_mul (|(y + y') / 2 - c| ^ m))).const_mul ((2 : ℝ) ^ m)
  have hfz : Integrable (fun z ↦ |z + ((y + y') / 2 - c)| ^ m * offspringKernel ε z) :=
    hdom.mono' ((((continuous_id.add continuous_const).abs.pow m).mul
      (continuous_offspringKernel ε)).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) m)
        (offspringKernel_nonneg hε z))]; exact hpt z)
  have hshift : (∫ x, |x - c| ^ m * offspringKernel ε (x - (y + y') / 2)) =
      ∫ z, |z + ((y + y') / 2 - c)| ^ m * offspringKernel ε z := by
    rw [← integral_sub_right_eq_self (μ := volume)
      (fun z ↦ |z + ((y + y') / 2 - c)| ^ m * offspringKernel ε z) ((y + y') / 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring_nf)
  have hzm := integral_mono hfz hdom hpt; simp only [Pi.add_apply] at hzm
  rw [integral_const_mul, integral_add (integrable_abs_pow_mul_offspringKernel ε m)
    ((integrable_offspringKernel ε).const_mul _), integral_const_mul,
    integral_offspringKernel_eq_one hε, mul_one] at hzm
  have htri : |(y + y') / 2 - c| ≤ (|y - c| + |y' - c|) / 2 := by
    rw [show (y + y') / 2 - c = ((y - c) + (y' - c)) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
  have hmid : |(y + y') / 2 - c| ^ m ≤ |y - c| ^ m + |y' - c| ^ m := by
    refine (pow_le_pow_left₀ (abs_nonneg _) htri m).trans ?_
    rw [div_pow]; exact (div_le_div_of_nonneg_right (pow_add_le_two_pow_mul'
      (abs_nonneg (y - c)) (abs_nonneg (y' - c)) m) (by positivity)).trans_eq
      (mul_div_cancel_left₀ _ (pow_ne_zero m (by norm_num)))
  refine ⟨(hfz.comp_sub_right ((y + y') / 2)).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; ring_nf), hshift ▸ hzm.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmid) (pow_nonneg zero_le_two m))⟩

private lemma integrable_triple_abs_sub_pow_reproduction' {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) {m : ℕ} (hqm : Integrable (fun x ↦ |x| ^ m * q x)) (c : ℝ) :
    Integrable (fun r : (ℝ × ℝ) × ℝ ↦
      |r.2 - c| ^ m * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (q r.1.1 * q r.1.2)))
      ((volume.prod volume).prod volume) := by
  have hker_c : Continuous (fun r : (ℝ × ℝ) × ℝ ↦
      |r.2 - c| ^ m * offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2)) :=
    ((continuous_snd.sub continuous_const).abs.pow m).mul ((continuous_offspringKernel ε).comp
      (continuous_snd.sub (((continuous_fst.comp continuous_fst).add
        (continuous_snd.comp continuous_fst)).div_const 2)))
  have hmeas : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
      |r.2 - c| ^ m * (offspringKernel ε (r.2 - (r.1.1 + r.1.2) / 2) * (q r.1.1 * q r.1.2)))
      ((volume.prod volume).prod volume) :=
    (hker_c.aestronglyMeasurable.mul (hq.mul_prod hq).aestronglyMeasurable.comp_fst).congr
      (Filter.Eventually.of_forall fun r ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun p ↦
    ((integrable_and_integral_abs_sub_pow_kernel_le' hε m p.1 p.2 c).1.mul_const
      (q p.1 * q p.2)).congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring), ?_⟩
  have h1c : Integrable (fun y ↦ |y - c| ^ m * |q y|) :=
    (integrable_abs_sub_pow_mul_of_le hq hqm c le_rfl).norm.congr
      (Filter.Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
  have hmaj := ((((hq.norm.mul_prod hq.norm).const_mul (∫ z, |z| ^ m * offspringKernel ε z)).add
    (h1c.mul_prod hq.norm)).add (hq.norm.mul_prod h1c)).const_mul ((2 : ℝ) ^ m)
  refine hmaj.mono' hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _),
    show (∫ x, ‖|x - c| ^ m * (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2))‖) =
      (∫ x, |x - c| ^ m * offspringKernel ε (x - (p.1 + p.2) / 2)) * (|q p.1| * |q p.2|) by
      rw [← integral_mul_const]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_abs,
          abs_of_nonneg (offspringKernel_nonneg hε _)]; ring)]
  exact (mul_le_mul_of_nonneg_right (integrable_and_integral_abs_sub_pow_kernel_le'
    hε m p.1 p.2 c).2 (by positivity)).trans_eq
    (by dsimp only [Pi.add_apply, Pi.mul_apply]; simp only [Real.norm_eq_abs]; ring)

private lemma integrable_abs_sub_pow_mul_reproductionOp' {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) {m : ℕ} (hqm : Integrable (fun x ↦ |x| ^ m * q x)) (c : ℝ) :
    Integrable (fun x ↦ |x - c| ^ m * reproductionOp ε q x) :=
  (integrable_triple_abs_sub_pow_reproduction' hε hq hqm c).integral_prod_right.congr
    (Filter.Eventually.of_forall fun x ↦ by
      change (∫ p : ℝ × ℝ, |x - c| ^ m *
        (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) ∂(volume.prod volume)) =
        |x - c| ^ m * reproductionOp ε q x
      rw [reproductionOp_apply, ← integral_prod _ (integrable_offspringKernel_mul_prod' hε hq x),
        ← integral_const_mul])

/-- Absolute centered moment bound for `reproductionOp ε q`: for `0 < ε` and any nonnegative
normalized density `q` with finite `m`-th moment, `∫ |x - c| ^ m * T̃_ε[q](x) dx` is bounded by
`2 ^ m * ((∫ |u| ^ m Γ₁(u) du) * ε ^ m + 2 * ∫ |y - c| ^ m q(y) dy)`. -/
theorem integral_abs_sub_pow_mul_reproductionOp_le {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_nn : ∀ x, 0 ≤ q x) (hq : Integrable q) (hq1 : ∫ x, q x = 1)
    {m : ℕ} (hqm : Integrable (fun x ↦ |x| ^ m * q x)) (c : ℝ) :
    (∫ x, |x - c| ^ m * reproductionOp ε q x) ≤
      (2 : ℝ) ^ m * ((∫ u, |u| ^ m * offspringKernel 1 u) * ε ^ m +
        2 * ∫ y, |y - c| ^ m * q y) := by
  have htriple := integrable_triple_abs_sub_pow_reproduction' hε hq hqm c
  have hrepr : ∀ x, |x - c| ^ m * reproductionOp ε q x = ∫ p : ℝ × ℝ, |x - c| ^ m *
      (offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) ∂(volume.prod volume) :=
    fun x ↦ by rw [reproductionOp_apply,
      ← integral_prod _ (integrable_offspringKernel_mul_prod' hε hq x), ← integral_const_mul]
  simp_rw [hrepr]; rw [← integral_prod_symm _ htriple, integral_prod _ htriple]
  let Gε : ℝ := ∫ z, |z| ^ m * offspringKernel ε z
  have hqc := integrable_abs_sub_pow_mul_of_le hq hqm c le_rfl
  have hdom := (((hq.mul_prod hq).const_mul Gε).add (hqc.mul_prod hq)).add
    (hq.mul_prod hqc) |>.const_mul ((2 : ℝ) ^ m)
  have hm := integral_mono htriple.integral_prod_left hdom fun p ↦ by
    have hin : (∫ x, |x - c| ^ m * (offspringKernel ε (x - (p.1 + p.2) / 2) *
        (q p.1 * q p.2))) =
        (∫ x, |x - c| ^ m * offspringKernel ε (x - (p.1 + p.2) / 2)) * (q p.1 * q p.2) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hin]
    exact (mul_le_mul_of_nonneg_right (integrable_and_integral_abs_sub_pow_kernel_le' hε m
      p.1 p.2 c).2 (mul_nonneg (hq_nn p.1) (hq_nn p.2))).trans_eq (by dsimp; ring)
  have hadd1 := integral_add
    (((hq.mul_prod hq).const_mul Gε).add (hqc.mul_prod hq)) (hq.mul_prod hqc)
  have hadd2 := integral_add ((hq.mul_prod hq).const_mul Gε) (hqc.mul_prod hq)
  simp only [Pi.add_apply] at hadd1 hadd2 hm
  rw [integral_const_mul, hadd1, hadd2, integral_const_mul, integral_prod_mul q q,
    integral_prod_mul (fun y ↦ |y - c| ^ m * q y) q,
    integral_prod_mul q (fun y ↦ |y - c| ^ m * q y), hq1, mul_one, mul_one, one_mul,
    show Gε = (∫ u, |u| ^ m * offspringKernel 1 u) * ε ^ m from
      integral_abs_pow_mul_offspringKernel_eq hε m] at hm
  exact hm.trans_eq (by ring)

private lemma abs_cov_integral_le_sum_sq' {q u v : ℝ → ℝ} (hq_nn : ∀ x, 0 ≤ q x)
    (hq : Integrable q) (hq1 : ∫ x, q x = 1)
    (huq : Integrable (fun x ↦ u x * q x)) (hvq : Integrable (fun x ↦ v x * q x))
    (hu2q : Integrable (fun x ↦ u x ^ 2 * q x)) (hv2q : Integrable (fun x ↦ v x ^ 2 * q x))
    (huvq : Integrable (fun x ↦ u x * v x * q x)) :
    |(∫ x, u x * v x * q x) - (∫ x, u x * q x) * (∫ x, v x * q x)| ≤
      (∫ x, u x ^ 2 * q x) + ∫ x, v x ^ 2 * q x := by
  have hsq : ∀ {w : ℝ → ℝ}, Integrable (fun x ↦ w x * q x) → Integrable (fun x ↦ w x ^ 2 * q x) →
      (∫ x, w x * q x) ^ 2 ≤ ∫ x, w x ^ 2 * q x := fun {w} hw hw2 ↦ by
    let c := ∫ x, w x * q x
    have hnn : 0 ≤ ∫ x, (w x ^ 2 * q x - 2 * c * (w x * q x) + c ^ 2 * q x) :=
      integral_nonneg fun x ↦ (mul_nonneg (sq_nonneg (w x - c)) (hq_nn x)).trans_eq (by ring)
    have h1 := integral_add (hw2.sub (hw.const_mul (2 * c))) (hq.const_mul (c ^ 2))
    have h2 := integral_sub hw2 (hw.const_mul (2 * c)); simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul, hq1] at hnn; dsimp [c] at hnn ⊢; linarith
  have hsu := hsq huq hu2q; have hsv := hsq hvq hv2q
  have hprod : |(∫ x, u x * q x) * (∫ x, v x * q x)| ≤
      ((∫ x, u x ^ 2 * q x) + ∫ x, v x ^ 2 * q x) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|∫ x, u x * q x| - |∫ x, v x * q x|),
      sq_abs (∫ x, u x * q x), sq_abs (∫ x, v x * q x)]
  have hmix : |∫ x, u x * v x * q x| ≤ ((∫ x, u x ^ 2 * q x) + ∫ x, v x ^ 2 * q x) / 2 := by
    refine ((norm_integral_le_integral_norm _).trans_eq' (Real.norm_eq_abs _)).trans
      ((integral_mono huvq.norm ((hu2q.add hv2q).div_const 2) fun x ↦ ?_).trans_eq (by
        simp only [Pi.add_apply]; rw [integral_div, integral_add hu2q hv2q]))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
    have h2 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
      rw [abs_mul]; linarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    exact (mul_le_mul_of_nonneg_right h2 (hq_nn x)).trans_eq (by dsimp; ring)
  exact (abs_sub _ _).trans (by linarith)

private lemma integral_sub_sq_mul_le_Mbd' {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ}
    {A_φ M_bd : ℝ} (hAφ : 0 ≤ A_φ) (hM : 0 ≤ M_bd)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ∃ K_sq ≥ 0, ∀ {q : ℝ → ℝ} {M₁ B : ℝ},
      (∀ x, 0 ≤ q x) → Integrable q → Integrable (fun x ↦ |x| ^ (2 * p + 4) * q x) →
      |M₁| ≤ M_bd → (∫ x, (x - M₁) ^ 2 * q x) ≤ B → (∫ x, |x - M₁| ^ (2 * p + 4) * q x) ≤ B →
      Integrable (fun x ↦ (φ x - φ M₁) ^ 2 * q x) ∧ Integrable (fun x ↦ (φ x - φ M₁) * q x) ∧
        (∫ x, (φ x - φ M₁) ^ 2 * q x) ≤ K_sq * B := by
  let K : ℝ := (|deriv φ 0| + 2 * A_φ) * (2 : ℝ) ^ (p + 1)
  refine ⟨2 * K ^ 2 * ((1 + M_bd ^ (p + 1)) ^ 2 + 1), by positivity,
    fun {q M₁ B} hq_nn hq hq_2p4 hM1 hM2 hM2p4 ↦ ?_⟩
  have hq_2 := integrable_sub_pow_mul_of_le hq hq_2p4 M₁ (j := 2) (by omega)
  have hq_c2p4 := integrable_abs_sub_pow_mul_of_le hq hq_2p4 M₁ le_rfl
  have hdom := ((hq_2.const_mul ((1 + |M₁| ^ (p + 1)) ^ 2)).add hq_c2p4).const_mul (2 * K ^ 2)
  have hpt : ∀ x, (φ x - φ M₁) ^ 2 * q x ≤ 2 * K ^ 2 * ((1 + |M₁| ^ (p + 1)) ^ 2 *
      ((x - M₁) ^ 2 * q x) + |x - M₁| ^ (2 * p + 4) * q x) := fun x ↦ by
    have hsq1 : (φ x - φ M₁) ^ 2 ≤ K ^ 2 *
        ((1 + |M₁| ^ (p + 1)) * |x - M₁| + |x - M₁| ^ (p + 2)) ^ 2 := by
      rw [← sq_abs (φ x - φ M₁), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_eval_le_of_d2' hφ hAφ hbd2 M₁ x) 2
    have hsq2 : ((1 + |M₁| ^ (p + 1)) * |x - M₁| + |x - M₁| ^ (p + 2)) ^ 2 ≤
        2 * (((1 + |M₁| ^ (p + 1)) * |x - M₁|) ^ 2 + (|x - M₁| ^ (p + 2)) ^ 2) := by
      linarith [sq_nonneg ((1 + |M₁| ^ (p + 1)) * |x - M₁| - |x - M₁| ^ (p + 2))]
    have hp2 : (|x - M₁| ^ (p + 2)) ^ 2 = |x - M₁| ^ (2 * p + 4) := by
      rw [← pow_mul]; congr 1; omega
    have hmul : K ^ 2 * ((1 + |M₁| ^ (p + 1)) * |x - M₁| + |x - M₁| ^ (p + 2)) ^ 2 ≤
        2 * K ^ 2 * ((1 + |M₁| ^ (p + 1)) ^ 2 * (x - M₁) ^ 2 + |x - M₁| ^ (2 * p + 4)) :=
      (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg K)).trans_eq (by
        rw [mul_pow (1 + |M₁| ^ (p + 1)) |x - M₁|, sq_abs, hp2]; ring)
    exact (mul_le_mul_of_nonneg_right (hsq1.trans hmul) (hq_nn x)).trans_eq (by ring)
  have hsq_int : Integrable (fun x ↦ (φ x - φ M₁) ^ 2 * q x) := hdom.mono'
    (((hφ.continuous.sub continuous_const).pow 2).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn x))]; exact hpt x)
  have h1_int : Integrable (fun x ↦ (φ x - φ M₁) * q x) := ((hq.add hsq_int).div_const 2).mono'
    ((hφ.continuous.sub continuous_const).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      change |(φ x - φ M₁) * q x| ≤ (q x + (φ x - φ M₁) ^ 2 * q x) / 2
      rw [abs_mul, abs_of_nonneg (hq_nn x)]
      nlinarith [sq_nonneg (|φ x - φ M₁| - 1), sq_abs (φ x - φ M₁), hq_nn x])
  have hm := integral_mono hsq_int hdom hpt; simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (hq_2.const_mul _) hq_c2p4, integral_const_mul] at hm
  have hM1_p1 : (1 + |M₁| ^ (p + 1)) ^ 2 ≤ (1 + M_bd ^ (p + 1)) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hM1 (p + 1)
    nlinarith [pow_nonneg (abs_nonneg M₁) (p + 1), pow_nonneg hM (p + 1)]
  exact ⟨hsq_int, h1_int, hm.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hM1_p1 hM2
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hq_nn x)) (by positivity)) hM2p4)
    (by positivity)).trans_eq (by ring))⟩

private lemma traitAverage_f_nonneg' {ε r₁ κ₁ h κ_star : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ traitAverage f (traitDist n) t := by
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  rw [traitAverage_apply]; refine integral_nonneg fun x ↦ mul_nonneg ?_
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.2.1 x)
  rw [traitDist_apply]; exact div_nonneg (hn_nn x t ht) (hpop_pos t ht).le

private lemma continuousOn_traitAverage_predatorPrey'
    {ε r₁ κ₁ h : ℝ} {p : ℕ} {A_φ : ℝ} {f δ φ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) (hφ : ContDiff ℝ 2 φ) (hAφ : 0 ≤ A_φ)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ContinuousOn (traitAverage φ (traitDist n)) (Ici 0) :=
  continuousOn_traitAverage (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol)
    hφ.continuous (by positivity) (abs_eval_le_poly_of_d2' hφ hAφ hbd2)

private lemma continuousOn_predatorPreyMortality'
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) :
    ContinuousOn (Function.uncurry (predatorPreyMortality f δ h n)) (univ ×ˢ Ici 0) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh_nn, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hbd2, _⟩
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, _, hpop_pos, _, _, _, _, _⟩
  have hρ_c : ContinuousOn (fun p : ℝ × ℝ ↦ popSize n p.2) (univ ×ˢ Ici 0) :=
    (continuousOn_popSize hsol_ss).comp continuousOn_snd fun _ hp ↦ hp.2
  have hC_c : ContinuousOn (fun p : ℝ × ℝ ↦ traitAverage f (traitDist n) p.2) (univ ×ˢ Ici 0) :=
    (continuousOn_traitAverage_predatorPrey' hsol (hf3.of_le (by norm_num)) hAm.le
      (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd2 x))).comp
      continuousOn_snd fun _ hp ↦ hp.2
  have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ predationFactor f h p.1 (popSize n p.2)
      (traitAverage f (traitDist n) p.2)) (univ ×ˢ Ici 0) := by
    simp_rw [predationFactor_apply]
    exact ((hf3.continuous.comp continuous_fst).continuousOn.mul hC_c).div
      ((continuousOn_const.add ((continuousOn_const.mul hC_c).mul hρ_c)).pow 2) fun p hp ↦ by
        have := traitAverage_f_nonneg' hsol hreg hp.2; have := hpop_pos p.2 hp.2; positivity
  exact ((hF_c.sub (hδ3.continuous.comp continuous_fst).continuousOn).mul hρ_c).congr
    fun _ _ ↦ by dsimp [Function.uncurry]; rw [predatorPreyMortality_apply]

private lemma exists_poly_bound_predatorPreyMortality'
    {ε r₁ κ₁ h κ_star A_m T : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ x,
      |predatorPreyMortality f δ h n x s| ≤ M * (1 + |x| ^ (p + 2)) := by
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh_nn, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hbd2, _⟩
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, _, hpop_pos, _, _, _, _, _⟩
  obtain ⟨_, _, ρ_max, _, hρ_bd⟩ := exists_pos_popSize_bounds_Icc hsol_ss hT
  obtain ⟨s₀, hs₀, hC_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    ((continuousOn_traitAverage_predatorPrey' hsol (hf3.of_le (by norm_num)) hAm.le
      (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd2 x))).mono Icc_subset_Ici_self)
  let C_f := |f 0| + 2 * (|deriv f 0| + 2 * A_m); let C_δ := |δ 0| + 2 * (|deriv δ 0| + 2 * A_m)
  let C_max := traitAverage f (traitDist n) s₀
  have hC_max_nn := traitAverage_f_nonneg' hsol hreg hs₀.1
  refine ⟨(C_max * C_f + C_δ) * ρ_max, by positivity, fun s hs x ↦ ?_⟩
  have hCs_nn := traitAverage_f_nonneg' hsol hreg hs.1; have hρs_pos := hpop_pos s hs.1
  have hden_ge : 1 ≤ (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hh_nn hCs_nn) hρs_pos.le]
  have hF_le : |predationFactor f h x (popSize n s) (traitAverage f (traitDist n) s)| ≤
      C_max * C_f * (1 + |x| ^ (p + 2)) := by
    rw [predationFactor_apply, abs_div, abs_mul, abs_of_nonneg hCs_nn,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hden_ge)]
    exact (div_le_self (by positivity) hden_ge).trans ((mul_le_mul (abs_eval_le_poly_of_d2'
      (hf3.of_le (by norm_num)) hAm.le (fun y ↦ (le_add_of_nonneg_right
      (abs_nonneg _)).trans (hbd2 y)) x) (hC_max hs) hCs_nn (by positivity)).trans_eq (by ring))
  have hm_bd : |predationFactor f h x (popSize n s) (traitAverage f (traitDist n) s) - δ x| ≤
      (C_max * C_f + C_δ) * (1 + |x| ^ (p + 2)) :=
    (abs_sub _ _).trans ((add_le_add hF_le (abs_eval_le_poly_of_d2' (hδ3.of_le (by norm_num))
      hAm.le (fun y ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd2 y)) x)).trans_eq
      (by dsimp [C_f, C_δ]; ring))
  rw [predatorPreyMortality_apply, abs_mul, abs_of_pos hρs_pos]
  exact (mul_le_mul hm_bd (hρ_bd s hs).2 hρs_pos.le (by positivity)).trans_eq (by ring)

private lemma abs_reproduction_diff_predatorPrey_le'
    {r₁ A_φ M_bd : ℝ} {p : ℕ} {φ : ℝ → ℝ}
    (hr1 : 0 ≤ r₁) (hφ : ContDiff ℝ 2 φ) (hAφ : 0 ≤ A_φ) (hM : 0 ≤ M_bd)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ∃ C_rep ≥ 0, ∀ {ε K₂ H₂ M₁ : ℝ} {q : ℝ → ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ K₂ * H₂ → (∀ x, 0 ≤ q x) → Integrable q → ∫ x, q x = 1 →
      Integrable (fun x ↦ |x| ^ (p + 2) * q x) → (∫ x, x * q x) = M₁ → |M₁| ≤ M_bd →
      (∫ x, (x - M₁) ^ 2 * q x) ≤ K₂ * ε ^ 2 * H₂ →
      (∫ x, |x - M₁| ^ (p + 2) * q x) ≤ K₂ * ε ^ 2 * H₂ →
      r₁ * |(∫ x, φ x * reproductionOp ε q x) - ∫ x, φ x * q x| ≤ C_rep * (K₂ * ε ^ 2 * H₂) := by
  let Gp2 : ℝ := ∫ u, |u| ^ (p + 2) * offspringKernel 1 u
  have hGp2 : 0 ≤ Gp2 := integral_nonneg fun u ↦ mul_nonneg (pow_nonneg (abs_nonneg u) _)
    (offspringKernel_nonneg zero_lt_one u)
  let B₀ : ℝ := A_φ * (2 : ℝ) ^ p / 2
  let C_rep : ℝ := r₁ * (B₀ * (1 + M_bd ^ p + (2 : ℝ) ^ (p + 2) * (Gp2 + 2)) + B₀ * (2 + M_bd ^ p))
  refine ⟨C_rep, by positivity, fun {ε K₂ H₂ M₁ q} hε hε1 hKH hq_nn hq_int hq1 hq_p2 hM₁_eq
      hM₁_bd hM2_le hMp2_le ↦ ?_⟩
  have hε_sq : ε ^ 2 ≤ K₂ * ε ^ 2 * H₂ := by nlinarith [sq_nonneg ε]
  have heps_p2 := (pow_le_pow_of_le_one hε.le hε1 (by omega : 2 ≤ p + 2)).trans hε_sq
  have hq_2 := integrable_abs_pow_mul_of_le hq_int hq_p2 (by omega : 2 ≤ p + 2)
  have hq_1 := integrable_abs_pow_mul_of_le hq_int hq_p2 (by omega : 1 ≤ p + 2)
  have hrep_int : Integrable (reproductionOp ε q) :=
    (integrable_abs_sub_pow_mul_reproductionOp' hε hq_int (m := 0) (by simpa using hq_int) 0).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hrep_one := integral_reproductionOp_eq_one hε hq_int hq1
  have hrep_p2 : Integrable (fun x ↦ |x| ^ (p + 2) * reproductionOp ε q x) :=
    (integrable_abs_sub_pow_mul_reproductionOp' hε hq_int hq_p2 0).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hm1_zero : ∀ {μ : ℝ → ℝ}, (∀ x, 0 ≤ μ x) → Integrable μ → ∫ x, μ x = 1 →
      Integrable (fun x ↦ |x| ^ 1 * μ x) → (∫ x, x * μ x) = M₁ → (∫ x, (x - M₁) * μ x) = 0 :=
    fun {μ} hμ_nn hμ_int hμ1 hμ_1 hμ_m1 ↦ by
      have hμ_x : Integrable (fun x ↦ x * μ x) := hμ_1.mono'
        (continuous_id.aestronglyMeasurable.mul hμ_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          change |x * μ x| ≤ |x| ^ 1 * μ x; rw [abs_mul, abs_of_nonneg (hμ_nn x), pow_one])
      rw [show (fun x ↦ (x - M₁) * μ x) = fun x ↦ x * μ x - M₁ * μ x from funext fun x ↦ by ring,
        integral_sub hμ_x (hμ_int.const_mul M₁), integral_const_mul, hμ1, hμ_m1, mul_one, sub_self]
  have hrep_1 : Integrable (fun x ↦ |x| ^ 1 * reproductionOp ε q x) :=
    (integrable_abs_sub_pow_mul_reproductionOp' hε hq_int hq_1 0).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have heval : ∀ {μ : ℝ → ℝ} {C_mp : ℝ}, (∀ x, 0 ≤ μ x) → Integrable μ → ∫ x, μ x = 1 →
      Integrable (fun x ↦ |x| ^ (p + 2) * μ x) → (∫ x, (x - M₁) * μ x) = 0 →
      (∫ x, (x - M₁) ^ 2 * μ x) ≤ K₂ * ε ^ 2 * H₂ →
      (∫ x, |x - M₁| ^ (p + 2) * μ x) ≤ C_mp * (K₂ * ε ^ 2 * H₂) →
      |(∫ x, φ x * μ x) - φ M₁| ≤ B₀ * (1 + M_bd ^ p + C_mp) * (K₂ * ε ^ 2 * H₂) :=
    fun {μ C_mp} hμ_nn hμ_int hμ1 hμ_p2 hμ_m1 hμ2 hμp2 ↦ by
      have hb := abs_integral_sub_eval_mul_le_of_d2 hφ hAφ hbd2 hμ_nn hμ_int hμ1 hμ_p2 M₁
      rw [hμ_m1, abs_zero, mul_zero, zero_add] at hb
      have hM1_p : |M₁| ^ p ≤ M_bd ^ p := pow_le_pow_left₀ (abs_nonneg _) hM₁_bd p
      have hm1 := mul_le_mul (add_le_add (le_refl (1 : ℝ)) hM1_p) hμ2
        (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hμ_nn x)) (by positivity)
      exact hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hm1 hμp2) (by positivity)).trans_eq
        (by dsimp [B₀]; ring))
  have hrep_sq : (∫ x, (x - M₁) ^ 2 * reproductionOp ε q x) ≤ K₂ * ε ^ 2 * H₂ := by
    have hsq := integral_sq_sub_mean_mul_reproductionOp hε hq_int hq1 hq_2
    rw [hM₁_eq] at hsq; linarith
  have hrep_mp2 : (∫ x, |x - M₁| ^ (p + 2) * reproductionOp ε q x) ≤
      (2 : ℝ) ^ (p + 2) * (Gp2 + 2) * (K₂ * ε ^ 2 * H₂) :=
    (integral_abs_sub_pow_mul_reproductionOp_le hε hq_nn hq_int hq1 hq_p2 M₁).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left heps_p2 hGp2)
        (mul_le_mul_of_nonneg_left hMp2_le zero_le_two)) (by positivity)).trans_eq (by ring))
  have hrep_eval := heval (reproductionOp_nonneg hε hq_nn) hrep_int hrep_one hrep_p2
    (hm1_zero (reproductionOp_nonneg hε hq_nn) hrep_int hrep_one hrep_1
      ((integral_mul_reproductionOp hε hq_int hq1 hq_1).trans hM₁_eq)) hrep_sq hrep_mp2
  have hq_eval := heval (C_mp := 1) hq_nn hq_int hq1 hq_p2
    (hm1_zero hq_nn hq_int hq1 hq_1 hM₁_eq) hM2_le (by simpa only [one_mul] using hMp2_le)
  have htri : |(∫ x, φ x * reproductionOp ε q x) - ∫ x, φ x * q x| ≤
      B₀ * (1 + M_bd ^ p + (2 : ℝ) ^ (p + 2) * (Gp2 + 2)) * (K₂ * ε ^ 2 * H₂) +
      B₀ * (1 + M_bd ^ p + 1) * (K₂ * ε ^ 2 * H₂) :=
    (abs_sub_le _ (φ M₁) _).trans (by rw [abs_sub_comm (φ M₁)]; exact add_le_add hrep_eval hq_eval)
  exact (mul_le_mul_of_nonneg_left htri hr1).trans_eq (by dsimp [C_rep]; ring)

private lemma abs_cov_mortality_predatorPrey_le'
    {A_m A_φ M_bd ρ_max C_max : ℝ} {p : ℕ} {f δ φ : ℝ → ℝ}
    (hf3 : ContDiff ℝ 3 f) (hδ3 : ContDiff ℝ 3 δ) (hφ : ContDiff ℝ 2 φ)
    (hAm : 0 ≤ A_m) (hAφ : 0 ≤ A_φ) (hM : 0 ≤ M_bd)
    (hbd2_fd : ∀ x, |iteratedDeriv 2 f x| + |iteratedDeriv 2 δ x| ≤ A_m * (1 + |x| ^ p))
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ∃ C_cov ≥ 0, ∀ {q : ℝ → ℝ} {a_t b_t M₁ B : ℝ},
      (∀ x, 0 ≤ q x) → Integrable q → ∫ x, q x = 1 →
      Integrable (fun x ↦ |x| ^ (2 * p + 4) * q x) → |M₁| ≤ M_bd →
      (∫ x, (x - M₁) ^ 2 * q x) ≤ B → (∫ x, |x - M₁| ^ (2 * p + 4) * q x) ≤ B →
      0 ≤ a_t → a_t ≤ C_max * ρ_max → 0 ≤ b_t → b_t ≤ ρ_max →
      |(∫ x, (a_t * f x - b_t * δ x) * φ x * q x) -
          (∫ y, (a_t * f y - b_t * δ y) * q y) * ∫ x, φ x * q x| ≤ C_cov * B := by
  obtain ⟨K_f, _, hf_fn⟩ := integral_sub_sq_mul_le_Mbd' (hf3.of_le (by norm_num)) hAm hM
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd2_fd x))
  obtain ⟨K_δ, _, hδ_fn⟩ := integral_sub_sq_mul_le_Mbd' (hδ3.of_le (by norm_num)) hAm hM
    (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd2_fd x))
  obtain ⟨K_φ, _, hφ_fn⟩ := integral_sub_sq_mul_le_Mbd' hφ hAφ hM hbd2
  refine ⟨2 * (C_max * ρ_max) ^ 2 * K_f + 2 * ρ_max ^ 2 * K_δ + K_φ, by positivity,
    fun {q a_t b_t M₁ B} hq_nn hq_int hq1 hq_2p4 hM1 hM2 hM2p4 ha_nn ha_le hb_nn hb_le ↦ ?_⟩
  have hf_sub := hf_fn hq_nn hq_int hq_2p4 hM1 hM2 hM2p4
  have hδ_sub := hδ_fn hq_nn hq_int hq_2p4 hM1 hM2 hM2p4
  have hφ_sub := hφ_fn hq_nn hq_int hq_2p4 hM1 hM2 hM2p4
  let mT : ℝ → ℝ := fun x ↦ a_t * f x - b_t * δ x
  let u : ℝ → ℝ := fun x ↦ mT x - mT M₁; let v : ℝ → ℝ := fun x ↦ φ x - φ M₁
  have hu_eq : u = fun x ↦ a_t * (f x - f M₁) - b_t * (δ x - δ M₁) := funext fun x ↦ by
    dsimp [u, mT]; ring
  have huq : Integrable (fun x ↦ u x * q x) :=
    ((hf_sub.2.1.const_mul a_t).sub (hδ_sub.2.1.const_mul b_t)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp; rw [congrFun hu_eq x]; ring)
  have hu2_pt : ∀ x, u x ^ 2 * q x ≤ 2 * ((C_max * ρ_max) ^ 2 * ((f x - f M₁) ^ 2 * q x) +
      ρ_max ^ 2 * ((δ x - δ M₁) ^ 2 * q x)) := fun x ↦ by
    have ha2 := pow_le_pow_left₀ ha_nn ha_le 2; have hb2 := pow_le_pow_left₀ hb_nn hb_le 2
    have h1 : u x ^ 2 ≤ 2 * (a_t ^ 2 * (f x - f M₁) ^ 2 + b_t ^ 2 * (δ x - δ M₁) ^ 2) := by
      rw [congrFun hu_eq x]; linarith [sq_nonneg (a_t * (f x - f M₁) + b_t * (δ x - δ M₁))]
    have h2 := add_le_add (mul_le_mul_of_nonneg_right ha2 (sq_nonneg (f x - f M₁)))
      (mul_le_mul_of_nonneg_right hb2 (sq_nonneg (δ x - δ M₁)))
    exact (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
      (hq_nn x)).trans_eq (by ring)
  have hu_cont : Continuous u := hu_eq ▸
    (continuous_const.mul (hf3.continuous.sub continuous_const)).sub
      (continuous_const.mul (hδ3.continuous.sub continuous_const))
  have hu2_dom := ((hf_sub.1.const_mul ((C_max * ρ_max) ^ 2)).add
    (hδ_sub.1.const_mul (ρ_max ^ 2))).const_mul 2
  have hu2q : Integrable (fun x ↦ u x ^ 2 * q x) := hu2_dom.mono'
    ((hu_cont.pow 2).aestronglyMeasurable.mul hq_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn x))]
      exact (hu2_pt x).trans_eq (by dsimp only [Pi.add_apply]))
  have hu2_le :
      (∫ x, u x ^ 2 * q x) ≤ (2 * (C_max * ρ_max) ^ 2 * K_f + 2 * ρ_max ^ 2 * K_δ) * B := by
    have hm := integral_mono hu2q hu2_dom fun x ↦ (hu2_pt x).trans_eq (by dsimp only [Pi.add_apply])
    have hadd := integral_add
      (hf_sub.1.const_mul ((C_max * ρ_max) ^ 2)) (hδ_sub.1.const_mul (ρ_max ^ 2))
    simp only [Pi.add_apply] at hm
    rw [integral_const_mul, hadd, integral_const_mul, integral_const_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf_sub.2.2
      (sq_nonneg (C_max * ρ_max))) (mul_le_mul_of_nonneg_left hδ_sub.2.2 (sq_nonneg ρ_max)))
      zero_le_two).trans_eq (by ring))
  have huvq : Integrable (fun x ↦ u x * v x * q x) := ((hu2q.add hφ_sub.1).div_const 2).mono'
    ((hu_cont.mul (hφ.continuous.sub continuous_const)).aestronglyMeasurable.mul
      hq_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ by
      change |u x * v x * q x| ≤ ((u x ^ 2 * q x + v x ^ 2 * q x) / 2)
      rw [abs_mul, abs_of_nonneg (hq_nn x)]
      have h2 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
        rw [abs_mul]; linarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
      exact (mul_le_mul_of_nonneg_right h2 (hq_nn x)).trans_eq (by ring))
  have hmφ : (∫ x, mT x * φ x * q x) = (∫ x, u x * v x * q x) + mT M₁ * (∫ x, v x * q x) +
      φ M₁ * (∫ x, u x * q x) + mT M₁ * φ M₁ := by
    have hi12 := integral_add (huvq.add (hφ_sub.2.1.const_mul (mT M₁)))
      ((huq.const_mul (φ M₁)).add (hq_int.const_mul (mT M₁ * φ M₁)))
    have hi1 := integral_add huvq (hφ_sub.2.1.const_mul (mT M₁))
    have hi2 := integral_add (huq.const_mul (φ M₁)) (hq_int.const_mul (mT M₁ * φ M₁))
    simp only [Pi.add_apply] at hi12 hi1 hi2
    rw [show (fun x ↦ mT x * φ x * q x) = fun x ↦ (u x * v x * q x + mT M₁ * (v x * q x)) +
        (φ M₁ * (u x * q x) + (mT M₁ * φ M₁) * q x) from funext fun x ↦ by dsimp [u, v]; ring,
      hi12, hi1, hi2, integral_const_mul, integral_const_mul, integral_const_mul, hq1, mul_one]
    ring
  have hlin : ∀ {w : ℝ → ℝ} {c : ℝ}, Integrable (fun x ↦ (w x - c) * q x) →
      (∫ x, w x * q x) = (∫ x, (w x - c) * q x) + c := fun {w c} hw ↦ by
    rw [show (fun x ↦ w x * q x) = fun x ↦ (w x - c) * q x + c * q x from funext fun x ↦ by ring,
      integral_add hw (hq_int.const_mul _), integral_const_mul, hq1, mul_one]
  rw [show (∫ x, mT x * φ x * q x) - (∫ y, mT y * q y) * (∫ x, φ x * q x) =
      (∫ x, u x * v x * q x) - (∫ x, u x * q x) * (∫ x, v x * q x) from
    by rw [hmφ, hlin huq, hlin hφ_sub.2.1]; ring]
  exact (abs_cov_integral_le_sum_sq' hq_nn hq_int hq1 huq hφ_sub.2.1 hu2q hφ_sub.1 huvq).trans
    ((add_le_add hu2_le hφ_sub.2.2).trans_eq (by ring))

/-- Uniform time-derivative bound for `traitAverage φ (traitDist n)` along any
`IsPredatorPreySolution`, with constant `C_φ` independent of `(ε, T, K₁, K₂, H₂, n₀, n)`. -/
theorem abs_deriv_traitAverage_predatorPrey_le
    {r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max A_φ : ℝ} {p k₀ : ℕ} {f δ φ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hL₁ : 0 ≤ L₁) (hC : 0 ≤ C_max)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hφ : ContDiff ℝ 2 φ) (hAφ : 0 ≤ A_φ)
    (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ∃ C_φ ≥ 0, ∀ {ε K₁ K₂ H₂ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
      ∀ {t : ℝ}, 0 ≤ t → popSize n t ≤ ρ_max → traitAverage f (traitDist n) t ≤ C_max →
        |meanTrait (traitDist n) t - x_star| ≤ L₁ →
        centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂ →
        centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ →
        ∃ d : ℝ, HasDerivWithinAt (traitAverage φ (traitDist n)) d (Ici 0) t ∧
          |d| ≤ C_φ * (K₂ * H₂) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨hr1, _, hh_nn, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hbd2_fd, _⟩
  let M_bd : ℝ := |x_star| + L₁
  obtain ⟨C_rep, _, hrep_fn⟩ := abs_reproduction_diff_predatorPrey_le'
    hr1.le hφ hAφ (by positivity : 0 ≤ M_bd) hbd2
  obtain ⟨C_cov, _, hcov_fn⟩ := abs_cov_mortality_predatorPrey_le'
    hf3 hδ3 hφ hAm.le hAφ (by positivity : 0 ≤ M_bd) hbd2_fd hbd2
  refine ⟨C_rep + C_cov, by positivity, fun {ε K₁ K₂ H₂ n₀ n} hsol hε1 hK₁ hK₁₂ hH₂ {t} ht
      hρ_t hC_t hM1_bd hM2 hM2k ↦ ?_⟩
  have hsol_ss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  rcases isPredatorPreySolution_iff.mp hsol with ⟨hε, hn_nn, hpop_pos, _, _, _, _, _⟩
  obtain ⟨M_m, hM_m, hm_bd⟩ := exists_poly_bound_predatorPreyMortality' hsol hreg hpoly
    (show 0 ≤ t + 1 by linarith)
  have hd := hasDerivWithinAt_traitAverage hsol_ss (show 0 ≤ t + 1 by linarith) continuousOn_const
    ((continuousOn_predatorPreyMortality' hsol hreg hpoly).mono (Set.prod_mono Subset.rfl
      Icc_subset_Ici_self)) ⟨M_m, hM_m, p + 2, hm_bd⟩ hφ.continuous (by positivity)
    (fun x ↦ abs_eval_le_poly_of_d2' hφ hAφ hbd2 x) ⟨ht, by linarith⟩
  refine ⟨_, hd, ?_⟩
  let q : ℝ → ℝ := fun y ↦ traitDist n y t; let M₁ : ℝ := meanTrait (traitDist n) t
  rcases traitDist_props' hsol (2 * k₀) ht with ⟨hq_nn, hq_int, hq1, hq_2k⟩
  have hq_2p4 := integrable_abs_pow_mul_of_le hq_int hq_2k hpk₀
  have hq_p2 := integrable_abs_pow_mul_of_le hq_int hq_2k (by omega : p + 2 ≤ 2 * k₀)
  have hM1_abs : |M₁| ≤ M_bd := ((abs_add_le (M₁ - x_star) x_star).trans_eq'
    (congrArg abs (by ring))).trans (by linarith)
  have hK₂ : 0 ≤ K₂ := by linarith
  have hH₂_nn : 0 ≤ H₂ := by linarith
  have hM2_le : (∫ x, (x - M₁) ^ 2 * q x) ≤ K₂ * ε ^ 2 * H₂ := by
    rw [← centralMoment_apply]; exact hM2.trans (by gcongr)
  have hMl_le : ∀ {l : ℕ}, 2 ≤ l → l ≤ 2 * k₀ →
      (∫ x, |x - M₁| ^ l * q x) ≤ K₂ * ε ^ 2 * H₂ := fun {l} hl1 hl2 ↦ by
    have h1 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂ hq_int hq_nn hk₀ hl1 hl2
      hq_2k hM2 hM2k
    have heps := pow_le_pow_of_le_one hε.le hε1 hl1
    rw [absCentralMoment_apply] at h1; exact h1.trans (by gcongr)
  have hta_eq : traitAverage φ (traitDist n) t = ∫ x, φ x * q x := by
    rw [traitAverage_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hrep_diff := hrep_fn hε hε1 (one_le_mul_of_one_le_of_one_le (hK₁.trans hK₁₂) hH₂)
    hq_nn hq_int hq1 hq_p2 (meanTrait_apply ..).symm hM1_abs hM2_le
    (hMl_le (by omega) (by omega))
  have hCt_nn := traitAverage_f_nonneg' hsol hreg ht; have hρ_pos := hpop_pos t ht
  let a_t : ℝ := (traitAverage f (traitDist n) t /
    (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2) * popSize n t
  have ha_le : a_t ≤ C_max * ρ_max := by
    have hden_ge : 1 ≤ (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hh_nn hCt_nn) hρ_pos.le]
    exact (mul_le_mul_of_nonneg_right (div_le_self hCt_nn hden_ge) hρ_pos.le).trans
      (mul_le_mul hC_t hρ_t hρ_pos.le hC)
  have hcov_bd := hcov_fn hq_nn hq_int hq1 hq_2p4 hM1_abs
    hM2_le (hMl_le (by omega) hpk₀) (by dsimp [a_t]; positivity) ha_le hρ_pos.le hρ_t
  have hm_rew1 : (fun x ↦ predatorPreyMortality f δ h n x t * φ x * traitDist n x t) =
      fun x ↦ (a_t * f x - popSize n t * δ x) * φ x * q x := funext fun x ↦ by
    dsimp [q, a_t]; rw [predatorPreyMortality_apply, predationFactor_apply]; ring
  have hm_rew2 : (fun y ↦ predatorPreyMortality f δ h n y t * traitDist n y t) =
      fun y ↦ (a_t * f y - popSize n t * δ y) * q y := funext fun y ↦ by
    dsimp [q, a_t]; rw [predatorPreyMortality_apply, predationFactor_apply]; ring
  rw [hta_eq, hm_rew1, hm_rew2, abs_div, abs_of_pos (sq_pos_of_pos hε)]
  have hnum_bd : |r₁ * ((∫ x, φ x * reproductionOp ε q x) - ∫ x, φ x * q x) -
      ((∫ x, (a_t * f x - popSize n t * δ x) * φ x * q x) -
        (∫ y, (a_t * f y - popSize n t * δ y) * q y) * ∫ x, φ x * q x)| ≤
      (C_rep + C_cov) * (K₂ * ε ^ 2 * H₂) := by
    have habs_r := abs_mul r₁ ((∫ x, φ x * reproductionOp ε q x) - ∫ x, φ x * q x)
    rw [abs_of_pos hr1] at habs_r
    exact (abs_sub _ _).trans ((add_le_add (habs_r ▸ hrep_diff) hcov_bd).trans_eq (by ring))
  exact (div_le_div_of_nonneg_right hnum_bd (sq_nonneg ε)).trans_eq (by field_simp [hε.ne'])

/-- Uniform time-derivative bound for `meanTrait (traitDist n)` along any `IsPredatorPreySolution`,
with constant `C_M1` independent of `(ε, T, K₁, K₂, H₂, n₀, n)`. -/
theorem abs_deriv_meanTrait_predatorPrey_le
    {r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max : ℝ} {p k₀ : ℕ} {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hL₁ : 0 ≤ L₁) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_M1 ≥ 0, ∀ {ε K₁ K₂ H₂ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
      ∀ {t : ℝ}, 0 ≤ t → popSize n t ≤ ρ_max → traitAverage f (traitDist n) t ≤ C_max →
        |meanTrait (traitDist n) t - x_star| ≤ L₁ →
        centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂ →
        centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ →
        ∃ d : ℝ, HasDerivWithinAt (meanTrait (traitDist n)) d (Ici 0) t ∧
          |d| ≤ C_M1 * (K₂ * H₂) := by
  obtain ⟨C_M1, hC_nn, hmain⟩ := abs_deriv_traitAverage_predatorPrey_le (φ := fun x : ℝ ↦ x)
    (A_φ := 0) (ρ_max := ρ_max) (C_max := C_max) hreg hpoly hL₁ hC hk₀ hpk₀ contDiff_id le_rfl
    (fun x ↦ by rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      deriv_id'', deriv_const']; simp)
  refine ⟨C_M1, hC_nn, fun {ε K₁ K₂ H₂ n₀ n} hsol hε1 hK₁ hK₁₂ hH₂ {t} ht
      hρ_t hC_t hM1_bd hM2 hM2k ↦ ?_⟩
  obtain ⟨d, hd, hbd⟩ := hmain hsol hε1 hK₁ hK₁₂ hH₂ ht hρ_t hC_t hM1_bd hM2 hM2k
  have heq : traitAverage (fun x ↦ x) (traitDist n) = meanTrait (traitDist n) := by
    ext s; rw [traitAverage_apply, meanTrait_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ x)
  rw [heq] at hd; exact ⟨d, hd, hbd⟩

/-- Uniform time-derivative bound for `traitAverage f (traitDist n)` along any
`IsPredatorPreySolution`, with constant `C_f` independent of `(ε, T, K₁, K₂, H₂, n₀, n)`. -/
theorem abs_deriv_traitAverage_f_le
    {r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max : ℝ} {p k₀ : ℕ} {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hL₁ : 0 ≤ L₁) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_f ≥ 0, ∀ {ε K₁ K₂ H₂ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
      ∀ {t : ℝ}, 0 ≤ t → popSize n t ≤ ρ_max → traitAverage f (traitDist n) t ≤ C_max →
        |meanTrait (traitDist n) t - x_star| ≤ L₁ →
        centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂ →
        centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ →
        ∃ d : ℝ, HasDerivWithinAt (traitAverage f (traitDist n)) d (Ici 0) t ∧
          |d| ≤ C_f * (K₂ * H₂) :=
  abs_deriv_traitAverage_predatorPrey_le hreg hpoly hL₁ hC hk₀ hpk₀
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x))

/-- Uniform time-derivative bound for `traitAverage δ (traitDist n)` along any
`IsPredatorPreySolution`, with constant `C_δ` independent of `(ε, T, K₁, K₂, H₂, n₀, n)`. -/
theorem abs_deriv_traitAverage_δ_le
    {r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max : ℝ} {p k₀ : ℕ} {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hL₁ : 0 ≤ L₁) (hC : 0 ≤ C_max) (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_δ ≥ 0, ∀ {ε K₁ K₂ H₂ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 1 ≤ H₂ →
      ∀ {t : ℝ}, 0 ≤ t → popSize n t ≤ ρ_max → traitAverage f (traitDist n) t ≤ C_max →
        |meanTrait (traitDist n) t - x_star| ≤ L₁ →
        centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂ →
        centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ →
        ∃ d : ℝ, HasDerivWithinAt (traitAverage δ (traitDist n)) d (Ici 0) t ∧
          |d| ≤ C_δ * (K₂ * H₂) :=
  abs_deriv_traitAverage_predatorPrey_le hreg hpoly hL₁ hC hk₀ hpk₀
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.1.of_le (by norm_num))
    (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1.le
    (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1 x))


end Papers.arxiv_2501_07379
