module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19160.KeyLemmas
public import Papers.arxiv_2505_19160.PolynomialBounds

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Sharp Logarithmic Inverse Hankel Bounds on $\mathcal{P}(M)$ for `arXiv:2505.19160`

Formalization of the sharp upper bound for the second logarithmic inverse Hankel determinant
$|H_{2,1}(F_{f^{-1}} / 2)|$ on the class $\mathcal{P}(M)$ for $0 < M \le 1 / \log 4$,
together with sharpness witnesses across all three parameter regimes and explicit
counterexamples resolving the low-$M$ ($0 < M < 1/6$) erratum in Raju Biswas,
*"On certain subclasses of analytic and harmonic mappings"* (`arXiv:2505.19160`).

## Main declarations

* `funOfCaratheodory`: constructs $f \in \mathcal{P}(M)$ solving $z f''(z) = M (p(z) - 1)$
  from any normalized Carathéodory function $p \in \mathcal{P}$, together with its Taylor
  coefficients and `invLogHankelDet` evaluation.
* `hankelSharpBound`: the true three-regime sharp upper bound on $(0, 1 / \log 4]$.
* `IsClassP.norm_invLogHankelDet_two_one_le`: repaired sharp upper bound for all
  `0 < M ≤ 1 / Real.log 4` and `f ∈ IsClassP M`.
* `IsClassP.norm_invLogHankelDet_two_one_le_biswas_range`: Biswas's original inequality on
  `1 / 6 ≤ M ≤ 1 / Real.log 4`.
* `exists_isClassP_norm_invLogHankelDet_two_one_eq_low`,
  `exists_isClassP_norm_invLogHankelDet_two_one_eq_mid`,
  `exists_isClassP_norm_invLogHankelDet_two_one_eq_high`,
  `exists_isClassP_norm_invLogHankelDet_two_one_eq_sharp`: sharpness across all three regimes.
* `invLogHankelDet_two_one_counterexample_tenth`, `not_biswas_thm5_1_on_low_M`,
  `exists_counterexample_forall_lt_sixth`: explicit counterexamples to the unamended $M^2 / 36$
  claim on $0 < M < 1 / 6$.

## Source correspondence

Corresponds to Section 5 (`\label{Th1}`, `Biswas.tex:351–715`) of
`Biswas.tex` (`arXiv:2505.19160`, submitted 2025-05-25).

## Formalization Notes

Theorem 5.1 (`Biswas.tex:351–356`, `476`, `572`, `664`) claims `|H_{2,1}(F_{f^{-1}}/2)| ≤ M^2/36`
for `0 < M ≤ (6 + √114)/39`, which fails on `0 < M < 1/6` due to an interval reversal for
`Ω₁(t) ≥ 0`; the sharp upper bound on `(0, 1/6)` is `hankelSharpBound M`, attained in
`exists_isClassP_norm_invLogHankelDet_two_one_eq_low` and verified false for `M^2/36` in
`invLogHankelDet_two_one_counterexample_tenth` and `not_biswas_thm5_1_on_low_M`.
-/

public section

namespace Papers.arxiv_2505_19160

open Complex Filter Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### Carathéodory-to-`IsClassP` integration builder -/

section Builder

private lemma eball_zero_one_eq_ball :
    Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

/-- Function `f(z) = z + M * ∑' n, (c_{n+1} / ((n + 1)(n + 2))) z^{n+2}` integrating
`z f''(z) = M * (p(z) - 1)` from a Carathéodory function `p` with Taylor coefficients
`c_k = taylorCoeffZero p k`. -/
@[expose] noncomputable def funOfCaratheodory (M : ℝ) (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  z + (M : ℂ) * ∑' n : ℕ,
    taylorCoeffZero p (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2)

/-- Function-level unfolding of `funOfCaratheodory`. -/
theorem funOfCaratheodory_def (M : ℝ) (p : ℂ → ℂ) :
    funOfCaratheodory M p = fun z ↦ z + (M : ℂ) * ∑' n : ℕ,
      taylorCoeffZero p (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2) :=
  rfl

/-- Pointwise evaluation of `funOfCaratheodory`. -/
@[simp, grind =]
theorem funOfCaratheodory_apply (M : ℝ) (p : ℂ → ℂ) (z : ℂ) :
    funOfCaratheodory M p z = z + (M : ℂ) * ∑' n : ℕ,
      taylorCoeffZero p (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2) :=
  rfl

/-- Every `funOfCaratheodory M p` vanishes at the origin. -/
theorem funOfCaratheodory_zero (M : ℝ) (p : ℂ → ℂ) : funOfCaratheodory M p 0 = 0 := by
  simp

private noncomputable def funOfCaratheodoryCoeff (M : ℝ) (p : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (M : ℂ) * taylorCoeffZero p (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))

private lemma norm_taylorCoeffZero_succ_le_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (n : ℕ) : ‖taylorCoeffZero p (n + 1)‖ ≤ 2 := by
  rw [taylorCoeffZero_def]
  exact hp.norm_iteratedDeriv_zero_div_factorial_le (Nat.succ_pos n)

private lemma norm_funOfCaratheodoryCoeff_le {M : ℝ} {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (k : ℕ) :
    ‖funOfCaratheodoryCoeff M p k‖ ≤ max 1 (2 * |M|) := by
  rcases k with _ | _ | n
  · simp [funOfCaratheodoryCoeff]
  · simp [funOfCaratheodoryCoeff]
  · simp only [funOfCaratheodoryCoeff, norm_div, norm_mul, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs]
    have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hnum : |M| * ‖taylorCoeffZero p (n + 1)‖ ≤ 2 * |M| := by
      have hc := norm_taylorCoeffZero_succ_le_two hp n
      nlinarith [abs_nonneg M]
    exact ((div_le_self (by positivity) hden).trans hnum).trans (le_max_right _ _)

private lemma one_le_radius_funOfCaratheodoryCoeff (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (funOfCaratheodoryCoeff M p)).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ (max 1 (2 * |M|)) (r := 1) fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
  exact norm_funOfCaratheodoryCoeff_le hp k

private lemma hasFPowerSeriesOnBall_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    HasFPowerSeriesOnBall (funOfCaratheodory M p)
      (FormalMultilinearSeries.ofScalars ℂ (funOfCaratheodoryCoeff M p)) 0 1 := by
  have hrad := one_le_radius_funOfCaratheodoryCoeff M hp
  have hfps := ((FormalMultilinearSeries.ofScalars ℂ
    (funOfCaratheodoryCoeff M p)).hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono
    zero_lt_one hrad
  refine hfps.congr fun z hz ↦ ?_
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [← eball_zero_one_eq_ball]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have hsum_full := (hfps.hasSum hz).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [zero_add] at hsum_full
  have hsum_tail :=
    (hasSum_nat_add_iff' (f := fun k ↦ funOfCaratheodoryCoeff M p k * z ^ k) 2).mpr hsum_full
  have hhead : ∑ i ∈ Finset.range 2, funOfCaratheodoryCoeff M p i * z ^ i = z := by
    simp [Finset.sum_range_succ, funOfCaratheodoryCoeff]
  rw [hhead] at hsum_tail
  let g : ℕ → ℂ := fun n ↦
    taylorCoeffZero p (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2)
  have hg_summ : Summable g := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left 2) fun n ↦ ?_
    dsimp only [g]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hcoeff : ‖taylorCoeffZero p (n + 1)‖ / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤ 2 :=
      (div_le_self (norm_nonneg _) hden).trans (norm_taylorCoeffZero_succ_le_two hp n)
    have hpow : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1.le (Nat.le_add_right n 2)
    exact mul_le_mul hcoeff hpow (by positivity) (by norm_num)
  have hsum_g : HasSum (fun n ↦ funOfCaratheodoryCoeff M p (n + 2) * z ^ (n + 2))
      ((M : ℂ) * ∑' n, g n) := by
    refine (HasSum.mul_left (M : ℂ) hg_summ.hasSum).congr_fun fun n ↦ ?_
    simp only [funOfCaratheodoryCoeff, g]
    ring
  have hsub := hsum_tail.unique hsum_g
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (funOfCaratheodoryCoeff M p) z =
    funOfCaratheodory M p z
  rw [FormalMultilinearSeries.ofScalarsSum, funOfCaratheodory_apply]
  linear_combination hsub

private lemma hasSum_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ funOfCaratheodoryCoeff M p k * z ^ k) (funOfCaratheodory M p z) := by
  rw [← eball_zero_one_eq_ball] at hz
  have hs := (hasFPowerSeriesOnBall_funOfCaratheodory M hp).hasSum hz
  rw [zero_add] at hs
  exact hs.congr_fun fun k ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- For any `M : ℝ` and `p ∈ IsNormalizedCaratheodory`, `funOfCaratheodory M p` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    DifferentiableOn ℂ (funOfCaratheodory M p) (Metric.ball 0 1) := by
  have han : AnalyticOnNhd ℂ (funOfCaratheodory M p) (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact (hasFPowerSeriesOnBall_funOfCaratheodory M hp).analyticOnNhd
  exact han.differentiableOn

/-- For any `M : ℝ` and `p ∈ IsNormalizedCaratheodory`, `funOfCaratheodory M p` belongs to
`IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    IsNormalizedAnalytic (funOfCaratheodory M p) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_funOfCaratheodory M hp, funOfCaratheodory_zero M p, ?_⟩
  rw [← Complex.taylorCoeffZero_one,
    taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_funOfCaratheodory M hp hz) 1]
  rfl

/-- Second Taylor coefficient of `funOfCaratheodory M p`: `a₂ = (M / 2) * c₁`. -/
theorem taylorCoeffZero_funOfCaratheodory_two (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (funOfCaratheodory M p) 2 = ((M : ℂ) / 2) * taylorCoeffZero p 1 := by
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_funOfCaratheodory M hp hz) 2]
  simp only [funOfCaratheodoryCoeff, zero_add]; ring

/-- Third Taylor coefficient of `funOfCaratheodory M p`: `a₃ = (M / 6) * c₂`. -/
theorem taylorCoeffZero_funOfCaratheodory_three (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (funOfCaratheodory M p) 3 = ((M : ℂ) / 6) * taylorCoeffZero p 2 := by
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_funOfCaratheodory M hp hz) 3]
  simp only [funOfCaratheodoryCoeff]; ring

/-- Fourth Taylor coefficient of `funOfCaratheodory M p`: `a₄ = (M / 12) * c₃`. -/
theorem taylorCoeffZero_funOfCaratheodory_four (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (funOfCaratheodory M p) 4 = ((M : ℂ) / 12) * taylorCoeffZero p 3 := by
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_funOfCaratheodory M hp hz) 4]
  simp only [funOfCaratheodoryCoeff]; ring

/-- Closed-form expression for `invLogHankelDet (funOfCaratheodory M p) 2 1` in terms of the
first three origin Taylor coefficients of `p ∈ IsNormalizedCaratheodory`. -/
theorem invLogHankelDet_two_one_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    invLogHankelDet (funOfCaratheodory M p) 2 1 =
      ((M : ℂ) ^ 2 / 2304) *
        (39 * (M : ℂ) ^ 2 * taylorCoeffZero p 1 ^ 4 -
          24 * (M : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
          16 * taylorCoeffZero p 2 ^ 2 +
          24 * taylorCoeffZero p 1 * taylorCoeffZero p 3) := by
  rw [(isNormalizedAnalytic_funOfCaratheodory M hp).invLogHankelDet_two_one_eq_taylorCoeffZero,
    taylorCoeffZero_funOfCaratheodory_two M hp, taylorCoeffZero_funOfCaratheodory_three M hp,
    taylorCoeffZero_funOfCaratheodory_four M hp]
  ring

/-- Differential equation `z * f''(z) = M * (p(z) - 1)` satisfied on `Metric.ball (0 : ℂ) 1` by
`f = funOfCaratheodory M p` for `p ∈ IsNormalizedCaratheodory`. -/
theorem mul_deriv_deriv_funOfCaratheodory (M : ℝ) {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (deriv (funOfCaratheodory M p)) z = (M : ℂ) * (p z - 1) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hze : ‖z‖ₑ < 1 := by
    have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by rwa [eball_zero_one_eq_ball]
    simpa [Metric.mem_eball, edist_zero_right] using hz'
  have hfps := hasFPowerSeriesOnBall_funOfCaratheodory M hp
  have h2 := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := z) hze 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hsum_p : HasSum (fun k : ℕ ↦ taylorCoeffZero p k * z ^ k) (p z) :=
    hasSum_taylorCoeffZero_mul_pow hp_diff hz
  have hsum_p1 : HasSum (fun n : ℕ ↦ taylorCoeffZero p (n + 1) * z ^ (n + 1)) (p z - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ taylorCoeffZero p k * z ^ k) 1).mpr hsum_p
    simpa [Finset.sum_range_one, hp0] using h
  have hsum_M : HasSum (fun n : ℕ ↦ (M : ℂ) * taylorCoeffZero p (n + 1) * z ^ (n + 1))
      ((M : ℂ) * (p z - 1)) := by
    refine (hsum_p1.mul_left (M : ℂ)).congr_fun fun n ↦ by ring
  let term : ℕ → ℂ := fun k ↦
    (k.descFactorial 2 : ℂ) * funOfCaratheodoryCoeff M p k * z ^ (k - 2)
  have hterm_eq : ∀ n : ℕ, term (n + 2) = (M : ℂ) * taylorCoeffZero p (n + 1) * z ^ n := by
    intro n
    dsimp only [term, funOfCaratheodoryCoeff]
    have hdesc : (n + 2).descFactorial 2 = (n + 2) * (n + 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one,
        show n + 2 - 1 = n + 1 from rfl, mul_comm]
    have hne1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hne2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [hdesc, Nat.add_sub_cancel]
    push_cast
    field_simp [hne1, hne2]
  have hterm_summ : Summable term := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (2 * |M|)) fun n ↦ ?_
    rw [hterm_eq n, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_succ_le_two hp n)
        (abs_nonneg M)).trans_eq (mul_comm _ _))
      (pow_nonneg (norm_nonneg z) n)
  have hsum_z :
      HasSum (fun k : ℕ ↦ z * term k) (z * deriv (deriv (funOfCaratheodory M p)) z) := by
    rw [h2]; exact hterm_summ.hasSum.mul_left z
  have hsum_z2 : HasSum (fun k : ℕ ↦ z * term k) ((M : ℂ) * (p z - 1)) := by
    refine (hasSum_nat_add_iff' (f := fun k : ℕ ↦ z * term k) 2).mp ?_
    have h0 : ∑ i ∈ Finset.range 2, z * term i = 0 := by
      simp [Finset.sum_range_succ, term]
    rw [h0, sub_zero]
    refine hsum_M.congr_fun fun n ↦ ?_
    rw [hterm_eq n, pow_succ]
    ring
  exact hsum_z.unique hsum_z2

/-- For every `M > 0` and every `p ∈ IsNormalizedCaratheodory`, `funOfCaratheodory M p` belongs
to `IsClassP M`. -/
theorem isClassP_funOfCaratheodory {M : ℝ} (hM : 0 < M) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    IsClassP M (funOfCaratheodory M p) := by
  refine ⟨hM, isNormalizedAnalytic_funOfCaratheodory M hp, fun z hz ↦ ?_⟩
  rw [mul_deriv_deriv_funOfCaratheodory M hp hz, re_ofReal_mul, sub_re, one_re]
  nlinarith [hp.re_pos hz]

end Builder

/-! ### Sharp upper bound functional and algebraic representation -/

section SharpBoundAndRepr

/-- Repaired three-regime sharp upper bound for `‖invLogHankelDet f 2 1‖` on `IsClassP M`
(`0 < M ≤ 1 / Real.log 4`). -/
@[expose] noncomputable def hankelSharpBound (M : ℝ) : ℝ :=
  if M < 1 / 6 then
    M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8))
  else if M ≤ (6 + Real.sqrt 114) / 39 then
    M ^ 2 / 36
  else
    M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2)

/-- Function-level unfolding of `hankelSharpBound`. -/
theorem hankelSharpBound_def :
    hankelSharpBound = fun M : ℝ ↦
      if M < 1 / 6 then
        M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8))
      else if M ≤ (6 + Real.sqrt 114) / 39 then
        M ^ 2 / 36
      else
        M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) :=
  rfl

/-- Pointwise evaluation of `hankelSharpBound`. -/
@[simp, grind =]
theorem hankelSharpBound_apply (M : ℝ) :
    hankelSharpBound M =
      if M < 1 / 6 then
        M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8))
      else if M ≤ (6 + Real.sqrt 114) / 39 then
        M ^ 2 / 36
      else
        M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) :=
  rfl

/-- Evaluation of `hankelSharpBound` in the low-`M` regime `M < 1 / 6`. -/
theorem hankelSharpBound_of_lt_sixth {M : ℝ} (hM : M < 1 / 6) :
    hankelSharpBound M =
      M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8)) := by
  rw [hankelSharpBound_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hM hn)]

/-- Evaluation of `hankelSharpBound` in the middle regime `1 / 6 ≤ M ≤ (6 + √114) / 39`. -/
theorem hankelSharpBound_of_mem_Icc {M : ℝ} (h1 : 1 / 6 ≤ M)
    (h2 : M ≤ (6 + Real.sqrt 114) / 39) :
    hankelSharpBound M = M ^ 2 / 36 := by
  rw [hankelSharpBound_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]

/-- Evaluation of `hankelSharpBound` in the high-`M` regime `(6 + √114) / 39 < M`. -/
theorem hankelSharpBound_of_threshold_lt {M : ℝ} (hM : (6 + Real.sqrt 114) / 39 < M) :
    hankelSharpBound M = M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) := by
  have h1 : 1 / 6 ≤ M := (case4_sixth_lt_threshold.trans hM).le
  rw [hankelSharpBound_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hM))]

private lemma quarter_le_hankelSharpBound {M : ℝ} (hM : 0 < M) :
    M ^ 2 / 36 ≤ hankelSharpBound M := by
  by_cases h1 : M < 1 / 6
  · rw [hankelSharpBound_of_lt_sixth h1]
    exact (case4_sharp_low_gt_quarter ⟨hM, h1⟩).le
  · push Not at h1
    by_cases h2 : M ≤ (6 + Real.sqrt 114) / 39
    · rw [hankelSharpBound_of_mem_Icc h1 h2]
    · push Not at h2
      rw [hankelSharpBound_of_threshold_lt h2]
      exact case4_II_ge h2.le

private lemma high_le_hankelSharpBound {M : ℝ} (hM : 0 < M) :
    M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) ≤ hankelSharpBound M := by
  by_cases h2 : M ≤ (6 + Real.sqrt 114) / 39
  · exact (case4_I_le ⟨hM.le, h2⟩).trans (quarter_le_hankelSharpBound hM)
  · push Not at h2
    rw [hankelSharpBound_of_threshold_lt h2]

private lemma invLogHankelDet_two_one_eq_real_repr {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) :
    ∃ (f₀ : ℂ → ℂ) (p₁ : ℝ) (p₂ p₃ : ℂ),
      IsClassP M f₀ ∧ p₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      p₂ ∈ Metric.closedBall (0 : ℂ) 1 ∧ p₃ ∈ Metric.closedBall (0 : ℂ) 1 ∧
      ‖invLogHankelDet f 2 1‖ = ‖invLogHankelDet f₀ 2 1‖ ∧
      invLogHankelDet f₀ 2 1 =
        (1 / 48 : ℂ) *
          ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * (p₁ : ℂ) ^ 4 -
            (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - (p₁ : ℂ) ^ 2) * (2 + (p₁ : ℂ) ^ 2) * p₂ ^ 2 +
            (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * (p₁ : ℂ) ^ 2 * p₂ * (1 - (p₁ : ℂ) ^ 2) +
            2 * (M : ℂ) ^ 2 * (p₁ : ℂ) * p₃ * (1 - (p₁ : ℂ) ^ 2) *
              ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨f₀, hf₀, hre, him, hnorm⟩ := hf.exists_rotateNormalized_taylorCoeffZero_one_nonneg
  have hp := hf₀.isNormalizedCaratheodory_caratheodoryOfClassP
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hc1, hc2, hc3⟩ :=
    IsNormalizedCaratheodory.exists_coeff_one_two_three_real_repr hp hre him
  refine ⟨f₀, p₁, p₂, p₃, hf₀, hp₁, hp₂, hp₃, hnorm.symm, ?_⟩
  rw [hf₀.isNormalizedAnalytic.invLogHankelDet_two_one_eq_taylorCoeffZero,
    hf₀.taylorCoeffZero_two_eq, hf₀.taylorCoeffZero_three_eq, hf₀.taylorCoeffZero_four_eq,
    hc1, hc2, hc3]
  ring

end SharpBoundAndRepr

/-! ### Case 3: Choi–Kim–Sugawa reduction and Sub-case 3.4.3.2 convexity -/

section CaseThreeAndConvexity

private noncomputable def cksA (M p₁ : ℝ) : ℝ :=
  (39 * M ^ 2 - 12 * M + 2) * p₁ ^ 3 / (6 * (1 - p₁ ^ 2))

private noncomputable def cksB (M p₁ : ℝ) : ℝ := (2 / 3 - 2 * M) * p₁

private noncomputable def cksC (p₁ : ℝ) : ℝ := -(2 + p₁ ^ 2) / (3 * p₁)

private lemma cksA_pos {M p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1) : 0 < cksA M p₁ := by
  have h1p : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1, hp₁.2]
  exact div_pos (mul_pos (quad_39_12_2_pos M) (pow_pos hp₁.1 3)) (by positivity)

private lemma cksC_lt_neg_one {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1) : cksC p₁ < -1 := by
  rw [cksC, neg_div, lt_neg, neg_neg, one_lt_div (by linarith [hp₁.1])]
  nlinarith [mul_pos (sub_pos.mpr hp₁.2) (by linarith [hp₁.2] : 0 < 2 - p₁),
    show 2 + p₁ ^ 2 - 3 * p₁ = (1 - p₁) * (2 - p₁) by ring]

private lemma norm_invLogHankelDet_le_cksY {M p₁ : ℝ} {p₂ p₃ : ℂ} (hM : 0 < M)
    (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hp₃ : p₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 48 : ℂ) *
      ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * (p₁ : ℂ) ^ 4 -
        (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - (p₁ : ℂ) ^ 2) * (2 + (p₁ : ℂ) ^ 2) * p₂ ^ 2 +
        (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * (p₁ : ℂ) ^ 2 * p₂ * (1 - (p₁ : ℂ) ^ 2) +
        2 * (M : ℂ) ^ 2 * (p₁ : ℂ) * p₃ * (1 - (p₁ : ℂ) ^ 2) *
          ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
      (M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24) * choiKimSugawaY (cksA M p₁) (cksB M p₁) (cksC p₁) := by
  have h1p : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1, hp₁.2]
  have h1p_ne : 1 - (p₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1p.ne'
  have hp1_ne : (p₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp₁.1.ne'
  let Q : ℂ := ((cksA M p₁ : ℝ) : ℂ) + ((cksB M p₁ : ℝ) : ℂ) * p₂ +
    ((cksC p₁ : ℝ) : ℂ) * p₂ ^ 2
  let k : ℝ := M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24
  have hk_pos : 0 < k := div_pos (mul_pos (mul_pos (sq_pos_of_pos hM) hp₁.1) h1p) (by norm_num)
  have hfac :
      (1 / 48 : ℂ) *
        ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * (p₁ : ℂ) ^ 4 -
          (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - (p₁ : ℂ) ^ 2) * (2 + (p₁ : ℂ) ^ 2) * p₂ ^ 2 +
          (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * (p₁ : ℂ) ^ 2 * p₂ * (1 - (p₁ : ℂ) ^ 2) +
          2 * (M : ℂ) ^ 2 * (p₁ : ℂ) * p₃ * (1 - (p₁ : ℂ) ^ 2) *
            ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)) =
        (k : ℂ) * (Q + p₃ * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp only [k, Q, cksA, cksB, cksC]
    push_cast
    field_simp [h1p_ne, hp1_ne]
    ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
  have hp2_nn : 0 ≤ 1 - ‖p₂‖ ^ 2 := by
    have := mem_closedBall_zero_iff.mp hp₂
    nlinarith [norm_nonneg p₂]
  have hp3_le : ‖p₃‖ ≤ 1 := mem_closedBall_zero_iff.mp hp₃
  have htri : ‖Q + p₃ * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖Q‖ + 1 - ‖p₂‖ ^ 2 := by
    calc ‖Q + p₃ * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ‖Q‖ + ‖p₃ * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖Q‖ + ‖p₃‖ * (1 - ‖p₂‖ ^ 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp2_nn]
      _ ≤ ‖Q‖ + 1 * (1 - ‖p₂‖ ^ 2) := by gcongr
      _ = ‖Q‖ + 1 - ‖p₂‖ ^ 2 := by ring
  exact htri.trans
    (norm_quad_closedBall_le_choiKimSugawaY (cksA M p₁) (cksB M p₁) (cksC p₁) hp₂)

private lemma cksY_eq_cksR_and_not_first {M p₁ : ℝ} (hM : M ∈ Set.Ioc 0 (361 / 500))
    (hp₁ : p₁ ∈ Set.Ioo 0 1) :
    choiKimSugawaY (cksA M p₁) (cksB M p₁) (cksC p₁) =
      if |cksA M p₁ * cksB M p₁| ≤ |cksC p₁| * (|cksB M p₁| - 4 * |cksA M p₁|) then
        -|cksA M p₁| + |cksB M p₁| + |cksC p₁|
      else
        (|cksA M p₁| + |cksC p₁|) *
          Real.sqrt (1 - cksB M p₁ ^ 2 / (4 * cksA M p₁ * cksC p₁)) := by
  set A := cksA M p₁
  set B := cksB M p₁
  set C := cksC p₁
  have hA : 0 < A := cksA_pos hp₁
  have hC : C < -1 := cksC_lt_neg_one hp₁
  have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA (by linarith)
  have h1_lt_absC : 1 < |C| := by rw [abs_of_neg (by linarith)]; linarith
  have hnot1 : ¬ (|B| < 2 * (1 - |C|)) := by linarith [abs_nonneg B]
  have hCsq_inv : C ^ (-2 : ℤ) - 1 < 0 := by
    have h1C2 : 1 < C ^ 2 := by nlinarith
    have hinv : (C ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1C2
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    linarith
  have hneg4 : -4 * A * C * (C ^ (-2 : ℤ) - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hCsq_inv
  have hnot2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))) := by
    intro hlt
    have : B ^ 2 < 0 := (lt_min_iff.mp hlt).2.trans hneg4
    linarith [sq_nonneg B]
  rw [choiKimSugawaY_neg_case hAC, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
  have h1p : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1, hp₁.2]
  have hnot_first : ¬ (|C| * (|B| + 4 * |A|) ≤ |A * B|) := by
    have hpos_diff : 0 < |C| * (|B| + 4 * |A|) - |A * B| := by
      rw [abs_of_pos hA, abs_of_neg (by linarith), abs_mul, abs_of_pos hA]
      by_cases hM3 : M ≤ 1 / 3
      · have hBnn : 0 ≤ B := mul_nonneg (by linarith) hp₁.1.le
        rw [abs_of_nonneg hBnn]
        have hid : 9 * (1 - p₁ ^ 2) * (-C * (B + 4 * A) - A * B) =
            (117 * M ^ 3 + 3 * M ^ 2) * (p₁ ^ 2) ^ 2 +
              6 * (26 * M ^ 2 - 7 * M + 1) * (p₁ ^ 2) + 4 * (1 - 3 * M) := by
          dsimp only [A, B, C, cksA, cksB, cksC]
          field_simp [h1p.ne', hp₁.1.ne']
          ring
        have hpoly := subcase331_poly_pos ⟨hM.1, hM3⟩
          ⟨sq_pos_of_pos hp₁.1, by nlinarith [hp₁.1, hp₁.2]⟩
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 9) h1p]
      · push Not at hM3
        have hBneg : B < 0 := mul_neg_of_neg_of_pos (by linarith) hp₁.1
        rw [abs_of_neg hBneg]
        have hMcc : M ∈ Set.Icc 0 (361 / 500) := ⟨hM.1.le, hM.2⟩
        have hc2 := c2_neg hMcc
        have hbh := b_half_pos hMcc
        have hid : 9 * (1 - p₁ ^ 2) * (-C * (-B + 4 * A) - A * (-B)) =
            -((117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (p₁ ^ 2) ^ 2 +
              (-156 * M ^ 2 + 54 * M - 10) * (p₁ ^ 2) + 4 * (1 - 3 * M)) := by
          dsimp only [A, B, C, cksA, cksB, cksC]
          field_simp [h1p.ne', hp₁.1.ne']
          ring
        have hp4 : 0 < (p₁ ^ 2) ^ 2 := pow_pos (sq_pos_of_pos hp₁.1) 2
        have hp2 : 0 < p₁ ^ 2 := sq_pos_of_pos hp₁.1
        have h13 : 4 * (1 - 3 * M) < 0 := by linarith
        have hom_neg : (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (p₁ ^ 2) ^ 2 +
            (-156 * M ^ 2 + 54 * M - 10) * (p₁ ^ 2) + 4 * (1 - 3 * M) < 0 := by
          nlinarith [mul_neg_of_neg_of_pos hc2 hp4,
            show (-156 * M ^ 2 + 54 * M - 10) * (p₁ ^ 2) =
              -2 * (78 * M ^ 2 - 27 * M + 5) * (p₁ ^ 2) by ring,
            mul_pos hbh hp2]
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 9) h1p]
    linarith
  by_cases h2 : |A * B| ≤ |C| * (|B| - 4 * |A|)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), choiKimSugawaR_second_branch hAC h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      choiKimSugawaR_otherwise_branch (lt_of_not_ge hnot_first) (lt_of_not_ge h2)]

private lemma branch3_eq_xi1_mul_sqrt_xi2 {M p₁ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1) :
    (M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24) *
        ((|cksA M p₁| + |cksC p₁|) *
          Real.sqrt (1 - cksB M p₁ ^ 2 / (4 * cksA M p₁ * cksC p₁))) =
      M ^ 2 / 144 * (xi1 M (p₁ ^ 2) * Real.sqrt (xi2 M (p₁ ^ 2))) := by
  have h1p : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1, hp₁.2]
  have h2p : (2 + p₁ ^ 2) ≠ 0 := by positivity
  have hq := quad_39_12_2_pos M
  have hA : 0 < cksA M p₁ := cksA_pos hp₁
  have hC : cksC p₁ < 0 := (cksC_lt_neg_one hp₁).trans (by norm_num)
  rw [abs_of_pos hA, abs_of_neg hC]
  have hfac1 : (M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24) * (cksA M p₁ + -cksC p₁) =
      M ^ 2 / 144 * xi1 M (p₁ ^ 2) := by
    dsimp only [cksA, cksC]; rw [xi1_def]
    field_simp [h1p.ne', hp₁.1.ne']
    ring
  have hfac2 : 1 - cksB M p₁ ^ 2 / (4 * cksA M p₁ * cksC p₁) = xi2 M (p₁ ^ 2) := by
    dsimp only [cksA, cksB, cksC]; rw [xi2_def]
    set Q : ℝ := 39 * M ^ 2 - 12 * M + 2
    have hQ : Q ≠ 0 := hq.ne'
    field_simp [h1p.ne', hp₁.1.ne', hQ, h2p]
    ring
  rw [hfac2, ← mul_assoc, hfac1, mul_assoc]

private lemma phi2Poly_le_of_Ioc_half {M x : ℝ} (hM : M ∈ Set.Ioc (1 / 2) (361 / 500)) :
    phi2Poly M x ≤ (64 * M ^ 2 - 12 * M + 3) / (13 * M ^ 2) := by
  have hm_pos : 0 < 13 * M ^ 2 := by nlinarith [hM.1]
  have hnn : 0 ≤ ((64 * M ^ 2 - 12 * M + 3) / (13 * M ^ 2) - phi2Poly M x) * (13 * M ^ 2) := by
    rw [phi2Poly_def, sub_mul, div_mul_cancel₀ _ hm_pos.ne',
      show (64 * M ^ 2 - 12 * M + 3) -
          (-39 * M ^ 2 * x ^ 2 - 6 * (1 - 2 * M) * x + 4) * (13 * M ^ 2) =
        3 * (13 * M ^ 2 * x - (2 * M - 1)) ^ 2 by ring]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  nlinarith

private lemma convexOn_xi1_mul_sqrt_xi2 {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ xi1 M x * Real.sqrt (xi2 M x)) := by
  have hQ := quad_39_12_2_pos M
  let Q : ℝ := 39 * M ^ 2 - 12 * M + 2
  let ξ : ℝ → ℝ := fun x ↦ xi1 M x * Real.sqrt (xi2 M x)
  let ξ₁' : ℝ → ℝ := fun x ↦ 2 * (39 * M ^ 2 - 12 * M) * x - 2
  let ξ₁'' : ℝ := 2 * (39 * M ^ 2 - 12 * M)
  let ξ₂' : ℝ → ℝ := fun x ↦ -6 * (3 * M - 1) ^ 2 / (Q * (2 + x) ^ 2)
  let ξ₂'' : ℝ := 12 * (3 * M - 1) ^ 2
  let N₁ : ℝ → ℝ := fun x ↦ ξ₁' x * xi2 M x + xi1 M x * ξ₂' x / 2
  let ξ' : ℝ → ℝ := fun x ↦ N₁ x / Real.sqrt (xi2 M x)
  let ξ'' : ℝ → ℝ := fun x ↦
    (ξ₁'' * xi2 M x ^ 2 + ξ₁' x * xi2 M x * ξ₂' x +
      xi1 M x * xi2 M x * (ξ₂'' / (Q * (2 + x) ^ 3)) / 2 -
      xi1 M x * ξ₂' x ^ 2 / 4) / (xi2 M x * Real.sqrt (xi2 M x))
  have hcont_xi1 : Continuous fun x : ℝ ↦ xi1 M x := by simp_rw [xi1_def]; fun_prop
  have hcont_xi2 : ContinuousOn (xi2 M) (Set.Icc 0 1) := by
    have heq : xi2 M = fun y ↦
        (21 * M ^ 2 * y + 6 * (16 * M ^ 2 - 6 * M + 1)) /
          ((39 * M ^ 2 - 12 * M + 2) * (2 + y)) := funext (xi2_def M)
    rw [heq]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      (mul_pos hQ (by linarith [hx.1])).ne'
  have hcont_ξ : ContinuousOn ξ (Set.Icc 0 1) := hcont_xi1.continuousOn.mul hcont_xi2.sqrt
  have hd_xi1 : ∀ x : ℝ, HasDerivAt (xi1 M) (ξ₁' x) x := fun x ↦ by
    have heq : xi1 M = fun y ↦ (39 * M ^ 2 - 12 * M) * y ^ 2 - 2 * y + 4 := by
      ext y; exact xi1_def M y
    rw [heq]
    exact (((hasDerivAt_pow 2 x).const_mul (39 * M ^ 2 - 12 * M)).sub
      ((hasDerivAt_id x).const_mul 2)).add_const 4 |>.congr_deriv (by dsimp only [ξ₁']; ring)
  have hd_xi1' : ∀ x : ℝ, HasDerivAt ξ₁' ξ₁'' x := fun x ↦
    (((hasDerivAt_id x).const_mul (2 * (39 * M ^ 2 - 12 * M))).sub_const 2).congr_deriv
      (by dsimp only [ξ₁'']; ring)
  have hd_xi2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (xi2 M) (ξ₂' x) x := fun x hx ↦ by
    have h2x : (2 + x) ≠ 0 := by linarith [hx.1]
    have heq : xi2 M = fun y ↦
        (21 * M ^ 2 * y + 6 * (16 * M ^ 2 - 6 * M + 1)) / (Q * (2 + y)) := by
      ext y; exact xi2_def M y
    rw [heq]
    have hn : HasDerivAt (fun y ↦ 21 * M ^ 2 * y + 6 * (16 * M ^ 2 - 6 * M + 1))
        (21 * M ^ 2) x :=
      ((hasDerivAt_id x).const_mul (21 * M ^ 2)).add_const _ |>.congr_deriv (by ring)
    have hd : HasDerivAt (fun y ↦ Q * (2 + y)) Q x :=
      (((hasDerivAt_id x).const_add 2).const_mul Q).congr_deriv (by ring)
    refine (hn.div hd (mul_ne_zero hQ.ne' h2x)).congr_deriv ?_
    dsimp only [ξ₂', Q]; field_simp [hQ.ne', h2x]; ring
  have hd_xi2' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ξ₂' (ξ₂'' / (Q * (2 + x) ^ 3)) x := fun x hx ↦ by
    have h2x : (2 + x) ≠ 0 := by linarith [hx.1]
    have h2y : HasDerivAt (fun y : ℝ ↦ 2 + y) 1 x := (hasDerivAt_id x).const_add 2
    have hden : HasDerivAt (fun y : ℝ ↦ Q * (2 + y) ^ 2) (Q * (2 * (2 + x))) x :=
      ((h2y.pow 2).const_mul Q).congr_deriv (by ring)
    refine ((hasDerivAt_const x (-6 * (3 * M - 1) ^ 2)).div hden
      (mul_ne_zero hQ.ne' (pow_ne_zero 2 h2x))).congr_deriv ?_
    dsimp only [ξ₂'']; field_simp [hQ.ne', h2x]; ring
  have hd_ξ : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt ξ (ξ' x) (interior (Set.Icc (0 : ℝ) 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hpos2 : 0 < xi2 M x := xi2_pos_of_nonneg M hx.1.le
    have hsqrt_pos : 0 < Real.sqrt (xi2 M x) := Real.sqrt_pos.mpr hpos2
    refine ((hd_xi1 x).mul ((hd_xi2 x hx).sqrt hpos2.ne')).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [ξ', N₁]; field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hpos2.le]; ring
  have hd_ξ' : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt ξ' (ξ'' x) (interior (Set.Icc (0 : ℝ) 1)) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hpos2 : 0 < xi2 M x := xi2_pos_of_nonneg M hx.1.le
    have hsqrt_pos : 0 < Real.sqrt (xi2 M x) := Real.sqrt_pos.mpr hpos2
    have hN1 : HasDerivAt N₁ (ξ₁'' * xi2 M x + ξ₁' x * ξ₂' x +
        (ξ₁' x * ξ₂' x + xi1 M x * (ξ₂'' / (Q * (2 + x) ^ 3))) / 2) x :=
      (((hd_xi1' x).mul (hd_xi2 x hx)).add (((hd_xi1 x).mul (hd_xi2' x hx)).div_const
        2)).congr_deriv (by ring)
    refine (hN1.div ((hd_xi2 x hx).sqrt hpos2.ne') hsqrt_pos.ne').congr_deriv ?_
      |>.hasDerivWithinAt
    dsimp only [ξ'', N₁]; field_simp [hpos2.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hpos2.le]; ring
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ ξ'' x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hpos2 : 0 < xi2 M x := xi2_pos_of_nonneg M hx.1.le
    have h2x : (2 + x) ≠ 0 := by linarith [hx.1]
    have hnum_eq :
        ξ₁'' * xi2 M x ^ 2 + ξ₁' x * xi2 M x * ξ₂' x +
          xi1 M x * xi2 M x * (ξ₂'' / (Q * (2 + x) ^ 3)) / 2 - xi1 M x * ξ₂' x ^ 2 / 4 =
          9 * (x ^ 4 * M ^ 5 * (3822 * M - 1176) +
            x ^ 3 * M ^ 3 * (45318 * M ^ 3 - 23772 * M ^ 2 + 4662 * M - 504) +
            x ^ 2 * M *
              (189657 * M ^ 5 - 129960 * M ^ 4 + 38178 * M ^ 3 - 6372 * M ^ 2 + 549 * M - 36) +
            x * (369408 * M ^ 6 - 312096 * M ^ 5 + 117762 * M ^ 4 - 25464 * M ^ 3 +
              3148 * M ^ 2 - 216 * M + 2) +
            (319488 * M ^ 6 - 337920 * M ^ 5 + 162876 * M ^ 4 - 45456 * M ^ 3 +
              7592 * M ^ 2 - 720 * M + 28)) / (Q ^ 2 * (2 + x) ^ 4) := by
      dsimp only [ξ₁'', ξ₁', ξ₂', ξ₂'', Q]; rw [xi1_def, xi2_def]
      field_simp [hQ.ne', h2x]; ring
    obtain ⟨c1, c2, c3, c4, c5⟩ := subcase3432_convex_coeffs hM
    have hMpos : 0 < M := by linarith [hM.1]
    have hxpos : 0 < x := hx.1
    have hnum_pos :
        0 < ξ₁'' * xi2 M x ^ 2 + ξ₁' x * xi2 M x * ξ₂' x +
          xi1 M x * xi2 M x * (ξ₂'' / (Q * (2 + x) ^ 3)) / 2 - xi1 M x * ξ₂' x ^ 2 / 4 := by
      rw [hnum_eq]
      exact div_pos (by positivity)
        (mul_pos (sq_pos_of_pos hQ) (pow_pos (by linarith [hx.1]) 4))
    exact div_nonneg hnum_pos.le (mul_pos hpos2 (Real.sqrt_pos.mpr hpos2)).le
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont_ξ hd_ξ hd_ξ' hnonneg

private lemma mul_phi1Poly_le_sharpLow {M x : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 6)) :
    M ^ 2 / 144 * phi1Poly M x ≤ hankelSharpBound M := by
  rw [hankelSharpBound_of_lt_sixth hM.2]
  have hden := quad_39_24_8_pos M
  calc M ^ 2 / 144 * phi1Poly M x
      ≤ M ^ 2 / 144 * (3 * (64 * M ^ 2 - 36 * M + 11) / (39 * M ^ 2 - 24 * M + 8)) :=
        mul_le_mul_of_nonneg_left (phi1Poly_le_sharp_low hM) (by positivity)
    _ = M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8)) := by
        field_simp [hden.ne']; ring

private lemma case3_bound {M p₁ : ℝ} {p₂ p₃ : ℂ} (hM : M ∈ Set.Ioc 0 (361 / 500))
    (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hp₃ : p₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 48 : ℂ) *
      ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * (p₁ : ℂ) ^ 4 -
        (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - (p₁ : ℂ) ^ 2) * (2 + (p₁ : ℂ) ^ 2) * p₂ ^ 2 +
        (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * (p₁ : ℂ) ^ 2 * p₂ * (1 - (p₁ : ℂ) ^ 2) +
        2 * (M : ℂ) ^ 2 * (p₁ : ℂ) * p₃ * (1 - (p₁ : ℂ) ^ 2) *
          ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ))‖ ≤ hankelSharpBound M := by
  have h1p : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1, hp₁.2]
  have hp1_sq_Ioo : p₁ ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hp₁.1, by nlinarith [hp₁.1, hp₁.2]⟩
  have hleY := norm_invLogHankelDet_le_cksY hM.1 hp₁ hp₂ hp₃
  rw [cksY_eq_cksR_and_not_first hM hp₁] at hleY
  refine hleY.trans ?_
  split_ifs with hB2
  · by_cases hM3 : M ≤ 1 / 3
    · have hBnn : 0 ≤ cksB M p₁ := mul_nonneg (by linarith) hp₁.1.le
      have hid : (M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24) * (-|cksA M p₁| + |cksB M p₁| + |cksC p₁|) =
          M ^ 2 / 144 * phi1Poly M (p₁ ^ 2) := by
        rw [abs_of_pos (cksA_pos hp₁), abs_of_nonneg hBnn,
          abs_of_neg ((cksC_lt_neg_one hp₁).trans (by norm_num))]
        dsimp only [cksA, cksB, cksC]; rw [phi1Poly_def]; field_simp [h1p.ne', hp₁.1.ne']; ring
      rw [hid]
      by_cases hM6 : M < 1 / 6
      · exact mul_phi1Poly_le_sharpLow ⟨hM.1, hM6⟩
      · push Not at hM6
        have hphi := phi1Poly_le_four hM6 (sq_nonneg p₁)
        exact (show M ^ 2 / 144 * phi1Poly M (p₁ ^ 2) ≤ M ^ 2 / 36 by
          nlinarith [sq_nonneg M]).trans (quarter_le_hankelSharpBound hM.1)
    · push Not at hM3
      have hBneg : cksB M p₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hp₁.1
      have hid : (M ^ 2 * p₁ * (1 - p₁ ^ 2) / 24) * (-|cksA M p₁| + |cksB M p₁| + |cksC p₁|) =
          M ^ 2 / 144 * phi2Poly M (p₁ ^ 2) := by
        rw [abs_of_pos (cksA_pos hp₁), abs_of_neg hBneg,
          abs_of_neg ((cksC_lt_neg_one hp₁).trans (by norm_num))]
        dsimp only [cksA, cksB, cksC]; rw [phi2Poly_def]; field_simp [h1p.ne', hp₁.1.ne']; ring
      rw [hid]
      by_cases hM2 : M ≤ 1 / 2
      · have hphi := phi2Poly_le_of_Ioc_third_half ⟨hM3, hM2⟩ (sq_nonneg p₁)
        exact (show M ^ 2 / 144 * phi2Poly M (p₁ ^ 2) ≤ M ^ 2 / 36 by
          nlinarith [sq_nonneg M]).trans (quarter_le_hankelSharpBound hM.1)
      · push Not at hM2
        have hphi := phi2Poly_le_of_Ioc_half ⟨hM2, hM.2⟩ (x := p₁ ^ 2)
        have hV := case4_V ⟨hM2.le, hM.2⟩
        have hbound : M ^ 2 / 144 * phi2Poly M (p₁ ^ 2) ≤
            M ^ 2 * (39 * M ^ 2 - 12 * M + 2) / 144 := by
          have hm0 : 0 < M ^ 2 := sq_pos_of_pos hM.1
          calc M ^ 2 / 144 * phi2Poly M (p₁ ^ 2)
              ≤ M ^ 2 / 144 * ((64 * M ^ 2 - 12 * M + 3) / (13 * M ^ 2)) :=
                mul_le_mul_of_nonneg_left hphi (by positivity)
            _ = (64 * M ^ 2 - 12 * M + 3) / 1872 := by field_simp [hm0.ne']; ring
            _ ≤ M ^ 2 * (39 * M ^ 2 - 12 * M + 2) / 144 := hV
        exact (hbound.trans_eq (by ring)).trans (high_le_hankelSharpBound hM.1)
  · rw [branch3_eq_xi1_mul_sqrt_xi2 hp₁]
    push Not at hB2
    by_cases hM3 : M < 1 / 3
    · have hBnn : 0 ≤ cksB M p₁ := mul_nonneg (by linarith) hp₁.1.le
      have hom_neg : (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (p₁ ^ 2) ^ 2 +
          (-156 * M ^ 2 + 54 * M - 10) * (p₁ ^ 2) + 4 * (1 - 3 * M) < 0 := by
        have hlt := sub_pos.mpr hB2
        rw [abs_mul, abs_of_pos (cksA_pos hp₁), abs_of_nonneg hBnn,
          abs_of_neg ((cksC_lt_neg_one hp₁).trans (by norm_num))] at hlt
        have hid : 9 * (1 - p₁ ^ 2) *
            (cksA M p₁ * cksB M p₁ - -cksC p₁ * (cksB M p₁ - 4 * cksA M p₁)) =
            -((117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (p₁ ^ 2) ^ 2 +
              (-156 * M ^ 2 + 54 * M - 10) * (p₁ ^ 2) + 4 * (1 - 3 * M)) := by
          dsimp only [cksA, cksB, cksC]; field_simp [h1p.ne', hp₁.1.ne']; ring
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 9) h1p]
      have ht1_lt : hankelRootT1 M < p₁ ^ 2 := by
        by_contra hle; push Not at hle
        linarith [(omega1_nonneg_iff_le_hankelRootT1 ⟨hM.1, hM3⟩ hp1_sq_Ioo).mpr hle]
      have hxi_le := (xi1_mul_sqrt_xi2_le_of_lt_third ⟨hM.1, hM3⟩
        ⟨ht1_lt.le, hp1_sq_Ioo.2.le⟩).trans_eq (xi1_mul_sqrt_xi2_at_t1_eq_phi1Poly ⟨hM.1, hM3⟩)
      have hstep : M ^ 2 / 144 * (xi1 M (p₁ ^ 2) * Real.sqrt (xi2 M (p₁ ^ 2))) ≤
          M ^ 2 / 144 * phi1Poly M (hankelRootT1 M) :=
        mul_le_mul_of_nonneg_left hxi_le (by positivity)
      by_cases hM6 : M < 1 / 6
      · exact hstep.trans (mul_phi1Poly_le_sharpLow ⟨hM.1, hM6⟩)
      · push Not at hM6
        have hfour := phi1Poly_t1_le_four ⟨hM.1, hM3⟩
        exact (hstep.trans (show M ^ 2 / 144 * phi1Poly M (hankelRootT1 M) ≤ M ^ 2 / 36 by
          nlinarith [sq_nonneg M])).trans (quarter_le_hankelSharpBound hM.1)
    · push Not at hM3
      have hMcc : M ∈ Set.Icc (1 / 3) (361 / 500) := ⟨hM3, hM.2⟩
      have ht4_zero : hankelRootT4 (1 / 3) = 0 := by
        rw [hankelRootT4_def, show (3 * (2496 * (1 / 3 : ℝ) ^ 4 - 1236 * (1 / 3 : ℝ) ^ 3 +
            299 * (1 / 3 : ℝ) ^ 2 - 42 * (1 / 3 : ℝ) + 3) : ℝ) = (14 / 3) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num
      have ht4_mem : hankelRootT4 M ∈ Set.Ico 0 1 := by
        rcases eq_or_lt_of_le hM3 with rfl | hgt
        · rw [ht4_zero]; norm_num
        · exact ⟨(hankelRootT4_mem_Ioo ⟨hgt, hM.2⟩).1.le, (hankelRootT4_mem_Ioo ⟨hgt, hM.2⟩).2⟩
      have ht4_le : hankelRootT4 M ≤ p₁ ^ 2 := by
        rcases eq_or_lt_of_le hM3 with rfl | hgt
        · rw [ht4_zero]; exact hp1_sq_Ioo.1.le
        · have hBneg : cksB M p₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hp₁.1
          have hom2_pos : 0 < (117 * M ^ 3 + 3 * M ^ 2) * (p₁ ^ 2) ^ 2 +
              2 * (78 * M ^ 2 - 21 * M + 3) * (p₁ ^ 2) + 4 * (1 - 3 * M) := by
            have hlt := sub_pos.mpr hB2
            rw [abs_mul, abs_of_pos (cksA_pos hp₁), abs_of_neg hBneg,
              abs_of_neg ((cksC_lt_neg_one hp₁).trans (by norm_num))] at hlt
            have hid : 9 * (1 - p₁ ^ 2) *
                (cksA M p₁ * -cksB M p₁ - -cksC p₁ * (-cksB M p₁ - 4 * cksA M p₁)) =
                (117 * M ^ 3 + 3 * M ^ 2) * (p₁ ^ 2) ^ 2 +
                  2 * (78 * M ^ 2 - 21 * M + 3) * (p₁ ^ 2) + 4 * (1 - 3 * M) := by
              dsimp only [cksA, cksB, cksC]; field_simp [h1p.ne', hp₁.1.ne']; ring
            nlinarith [mul_pos (by norm_num : (0 : ℝ) < 9) h1p]
          by_contra hle; push Not at hle
          linarith [(omega2_nonpos_iff_le_hankelRootT4 ⟨hgt, hM.2⟩ hp1_sq_Ioo).mpr hle.le]
      have hconv := convexOn_xi1_mul_sqrt_xi2 hMcc
      set t4 := hankelRootT4 M
      set θ : ℝ := (p₁ ^ 2 - t4) / (1 - t4)
      have h1t4_pos : 0 < 1 - t4 := sub_pos.mpr ht4_mem.2
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht4_le) h1t4_pos.le
      have h1θ0 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one h1t4_pos]; linarith [hp1_sq_Ioo.2]
      have hcomb : (1 - θ) • t4 + θ • (1 : ℝ) = p₁ ^ 2 := by
        dsimp only [θ]; simp only [smul_eq_mul]; field_simp [h1t4_pos.ne']; ring
      have hconv_le :=
        hconv.2 ⟨ht4_mem.1, ht4_mem.2.le⟩ ⟨zero_le_one, le_rfl⟩ h1θ0 hθ0 (by ring)
      rw [hcomb] at hconv_le
      have hmax_le : (1 - θ) * (xi1 M t4 * Real.sqrt (xi2 M t4)) +
            θ * (xi1 M 1 * Real.sqrt (xi2 M 1)) ≤
          max (xi1 M t4 * Real.sqrt (xi2 M t4)) (xi1 M 1 * Real.sqrt (xi2 M 1)) := by
        have h1 := mul_le_mul_of_nonneg_left
          (le_max_left (xi1 M t4 * Real.sqrt (xi2 M t4)) (xi1 M 1 * Real.sqrt (xi2 M 1))) h1θ0
        have h2 := mul_le_mul_of_nonneg_left
          (le_max_right (xi1 M t4 * Real.sqrt (xi2 M t4)) (xi1 M 1 * Real.sqrt (xi2 M 1))) hθ0
        linarith
      have hxi_at_one : xi1 M 1 * Real.sqrt (xi2 M 1) = 39 * M ^ 2 - 12 * M + 2 := by
        rw [xi1_def, xi2_def]
        have hq := quad_39_12_2_pos M
        have hden_ne : (39 * M ^ 2 - 12 * M + 2) * (2 + 1) ≠ 0 := by positivity
        have hq1 : (21 * M ^ 2 * 1 + 6 * (16 * M ^ 2 - 6 * M + 1)) /
            ((39 * M ^ 2 - 12 * M + 2) * (2 + 1)) = 1 := by
          rw [div_eq_one_iff_eq hden_ne]; ring
        rw [hq1, Real.sqrt_one, mul_one]; ring
      have hstep1 : M ^ 2 / 144 * (xi1 M (p₁ ^ 2) * Real.sqrt (xi2 M (p₁ ^ 2))) ≤
          max (M ^ 2 / 36) (M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2)) := by
        have hm0 : 0 ≤ M ^ 2 / 144 := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hconv_le.trans hmax_le) hm0
        rw [mul_max_of_nonneg _ _ hm0, hxi_at_one] at h1
        exact h1.trans (max_le (case4_VI_and_max hMcc) (le_max_right _ _))
      exact hstep1.trans (max_le (quarter_le_hankelSharpBound hM.1)
        (high_le_hankelSharpBound hM.1))

end CaseThreeAndConvexity

/-! ### Main Hankel bounds, sharpness witnesses, and erratum counterexamples -/

section MainTheorems

private lemma inv_log_four_gt_half : (1 : ℝ) / 2 < 1 / Real.log 4 := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact one_div_lt_one_div_of_lt hlog4_pos hlog4_lt

/-- Repaired sharp upper bound on the second logarithmic inverse Hankel determinant: for every
`0 < M ≤ 1 / Real.log 4` and every `f ∈ IsClassP M`,
`‖invLogHankelDet f 2 1‖ ≤ hankelSharpBound M`. -/
theorem IsClassP.norm_invLogHankelDet_two_one_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f)
    (hM_le : M ≤ 1 / Real.log 4) :
    ‖invLogHankelDet f 2 1‖ ≤ hankelSharpBound M := by
  have hM : M ∈ Set.Ioc 0 (361 / 500) := ⟨hf.pos, hM_le.trans inv_log_four_lt.le⟩
  obtain ⟨_, p₁, p₂, p₃, _, hp₁, hp₂, hp₃, hnorm, heq⟩ :=
    invLogHankelDet_two_one_eq_real_repr hf
  rw [hnorm, heq]
  rcases eq_or_lt_of_le hp₁.1 with rfl | hp₁_pos
  · have hsim : (1 / 48 : ℂ) *
        ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * ((0 : ℝ) : ℂ) ^ 4 -
          (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - ((0 : ℝ) : ℂ) ^ 2) * (2 + ((0 : ℝ) : ℂ) ^ 2) *
            p₂ ^ 2 +
          (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * ((0 : ℝ) : ℂ) ^ 2 * p₂ *
            (1 - ((0 : ℝ) : ℂ) ^ 2) +
          2 * (M : ℂ) ^ 2 * ((0 : ℝ) : ℂ) * p₃ * (1 - ((0 : ℝ) : ℂ) ^ 2) *
            ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)) =
        -(((M ^ 2 / 36 : ℝ) : ℂ)) * p₂ ^ 2 := by push_cast; ring
    rw [hsim, norm_mul, norm_neg, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg (by positivity)]
    have hp2_sq : ‖p₂‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.mp hp₂
      nlinarith [norm_nonneg p₂]
    exact (mul_le_of_le_one_right (by positivity) hp2_sq).trans
      (quarter_le_hankelSharpBound hM.1)
  · rcases eq_or_lt_of_le hp₁.2 with rfl | hp₁_lt
    · have hsim : (1 / 48 : ℂ) *
          ((13 * (M : ℂ) ^ 4 - 4 * (M : ℂ) ^ 3 + 2 * (M : ℂ) ^ 2 / 3) * ((1 : ℝ) : ℂ) ^ 4 -
            (2 / 3 : ℂ) * (M : ℂ) ^ 2 * (1 - ((1 : ℝ) : ℂ) ^ 2) * (2 + ((1 : ℝ) : ℂ) ^ 2) *
              p₂ ^ 2 +
            (4 * (M : ℂ) ^ 2 / 3 - 4 * (M : ℂ) ^ 3) * ((1 : ℝ) : ℂ) ^ 2 * p₂ *
              (1 - ((1 : ℝ) : ℂ) ^ 2) +
            2 * (M : ℂ) ^ 2 * ((1 : ℝ) : ℂ) * p₃ * (1 - ((1 : ℝ) : ℂ) ^ 2) *
              ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ)) =
          ((M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hsim, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (quad_39_12_2_pos M).le)]
      exact high_le_hankelSharpBound hM.1
    · exact case3_bound hM ⟨hp₁_pos, hp₁_lt⟩ hp₂ hp₃

/-- Original bound on the exact parameter range `1 / 6 ≤ M ≤ 1 / Real.log 4` where the
two-branch expression holds. -/
theorem IsClassP.norm_invLogHankelDet_two_one_le_biswas_range {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassP M f) (hM_lo : 1 / 6 ≤ M) (hM_hi : M ≤ 1 / Real.log 4) :
    ‖invLogHankelDet f 2 1‖ ≤
      if M ≤ (6 + Real.sqrt 114) / 39 then M ^ 2 / 36
      else M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) := by
  have hle := hf.norm_invLogHankelDet_two_one_le hM_hi
  simpa only [hankelSharpBound_apply, not_lt.mpr hM_lo, ↓reduceIte] using hle

private lemma caratheodoryExtremalTwo_eq_three (t₁ t₂ : ℂ) :
    caratheodoryExtremalTwo t₁ t₂ = caratheodoryExtremalThree t₁ t₂ 0 := by
  ext z
  simp [caratheodoryExtremalTwo_apply, caratheodoryExtremalThree_apply, sub_eq_add_neg]

private lemma invLogHankelDet_funOfCaratheodory_extremalTwo_real (M x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    let p := caratheodoryExtremalTwo (Real.sqrt x : ℂ) (-1)
    IsNormalizedCaratheodory p ∧
      invLogHankelDet (funOfCaratheodory M p) 2 1 =
        -((M ^ 2 / 144 * phi1Poly M x : ℝ) : ℂ) := by
  intro p
  set r : ℝ := Real.sqrt x
  have hr0 : 0 ≤ r := Real.sqrt_nonneg x
  have hrsq : r ^ 2 = x := Real.sq_sqrt hx0
  have hr_lt : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx1)
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_caratheodoryExtremalTwo hr_lt (by norm_num)
  refine ⟨hp, ?_⟩
  have hr_norm : ‖(r : ℂ)‖ ^ 2 = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0, hrsq]
  have hrc : (r : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast hrsq
  have hc1 : taylorCoeffZero p 1 = 2 * (r : ℂ) := by
    dsimp only [p]
    rw [caratheodoryExtremalTwo_eq_three, taylorCoeffZero_caratheodoryExtremalThree_one]
  have hc2 : taylorCoeffZero p 2 = 4 * (x : ℂ) - 2 := by
    dsimp only [p]
    rw [caratheodoryExtremalTwo_eq_three, taylorCoeffZero_caratheodoryExtremalThree_two,
      hr_norm, hrc]
    push_cast; ring
  have hc3 : taylorCoeffZero p 3 = (r : ℂ) * (8 * (x : ℂ) - 6) := by
    dsimp only [p]
    rw [caratheodoryExtremalTwo_eq_three, taylorCoeffZero_caratheodoryExtremalThree_three,
      hr_norm, Complex.conj_ofReal, show (r : ℂ) ^ 3 = (r : ℂ) * (r : ℂ) ^ 2 by ring, hrc]
    push_cast; ring
  rw [invLogHankelDet_two_one_funOfCaratheodory M hp, hc1, hc2, hc3, phi1Poly_def]
  rw [show (2 * (r : ℂ)) ^ 4 = 16 * ((r : ℂ) ^ 2) ^ 2 by ring,
    show (2 * (r : ℂ)) ^ 2 = 4 * (r : ℂ) ^ 2 by ring,
    show 24 * (2 * (r : ℂ)) * ((r : ℂ) * (8 * (x : ℂ) - 6)) =
      48 * (r : ℂ) ^ 2 * (8 * (x : ℂ) - 6) by ring, hrc]
  push_cast; ring

/-- Sharpness in the low-`M` regime (`0 < M < 1 / 6`): attained by
`funOfCaratheodory M (caratheodoryExtremalTwo (Real.sqrt (sharpLowVertex M)) (-1))`. -/
theorem exists_isClassP_norm_invLogHankelDet_two_one_eq_low {M : ℝ}
    (hM : M ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ f : ℂ → ℂ, IsClassP M f ∧ IsSchlicht f ∧
      ‖invLogHankelDet f 2 1‖ = hankelSharpBound M := by
  have hy := sharpLowVertex_lt_hankelRootT1 hM
  have ht1 := hankelRootT1_mem_Ioo ⟨hM.1, hM.2.trans (by norm_num)⟩
  obtain ⟨hp, hdet⟩ := invLogHankelDet_funOfCaratheodory_extremalTwo_real M (sharpLowVertex M)
    hy.1.le (hy.2.trans ht1.2)
  let f := funOfCaratheodory M (caratheodoryExtremalTwo (Real.sqrt (sharpLowVertex M) : ℂ) (-1))
  have hfP : IsClassP M f := isClassP_funOfCaratheodory hM.1 hp
  have hfS : IsSchlicht f :=
    hfP.isSchlicht ((hM.2.le.trans (by norm_num)).trans inv_log_four_gt_half.le)
  refine ⟨f, hfP, hfS, ?_⟩
  have hden := quad_39_24_8_pos M
  have hmul : (39 * M ^ 2 - 24 * M + 8) * sharpLowVertex M = 1 - 6 * M := by
    rw [sharpLowVertex_def]; exact mul_div_cancel₀ _ hden.ne'
  have hphi_eq : phi1Poly M (sharpLowVertex M) =
      3 * (64 * M ^ 2 - 36 * M + 11) / (39 * M ^ 2 - 24 * M + 8) := by
    rw [phi1Poly_def, eq_div_iff hden.ne']
    calc (-(39 * M ^ 2 - 24 * M + 8) * sharpLowVertex M ^ 2 +
            2 * (1 - 6 * M) * sharpLowVertex M + 4) * (39 * M ^ 2 - 24 * M + 8)
        = -((39 * M ^ 2 - 24 * M + 8) * sharpLowVertex M) ^ 2 +
            2 * (1 - 6 * M) * ((39 * M ^ 2 - 24 * M + 8) * sharpLowVertex M) +
            4 * (39 * M ^ 2 - 24 * M + 8) := by ring
      _ = -(1 - 6 * M) ^ 2 + 2 * (1 - 6 * M) * (1 - 6 * M) +
            4 * (39 * M ^ 2 - 24 * M + 8) := by rw [hmul]
      _ = 3 * (64 * M ^ 2 - 36 * M + 11) := by ring
  have hnum_pos : 0 < 64 * M ^ 2 - 36 * M + 11 := by nlinarith [sq_nonneg (16 * M - 9 / 2)]
  have hval_nonneg : 0 ≤ M ^ 2 / 144 * phi1Poly M (sharpLowVertex M) := by
    rw [hphi_eq]; positivity
  change ‖invLogHankelDet f 2 1‖ = hankelSharpBound M
  rw [hdet, norm_neg, Complex.norm_real, Real.norm_of_nonneg hval_nonneg, hphi_eq,
    hankelSharpBound_of_lt_sixth hM.2]
  field_simp [hden.ne']; ring

/-- Sharpness in the middle regime (`M > 0`, covering `1 / 6 ≤ M ≤ (6 + √114) / 39`):
attained by `funOfCaratheodory M (caratheodoryExtremalTwo 0 (-1))`. -/
theorem exists_isClassP_norm_invLogHankelDet_two_one_eq_mid {M : ℝ} (hM : 0 < M) :
    ∃ f : ℂ → ℂ, IsClassP M f ∧ ‖invLogHankelDet f 2 1‖ = M ^ 2 / 36 := by
  obtain ⟨hp, hdet⟩ := invLogHankelDet_funOfCaratheodory_extremalTwo_real M 0 le_rfl zero_lt_one
  rw [Real.sqrt_zero, ofReal_zero] at hp hdet
  refine ⟨funOfCaratheodory M (caratheodoryExtremalTwo 0 (-1)),
    isClassP_funOfCaratheodory hM hp, ?_⟩
  rw [hdet, phi1Poly_def]; norm_num; ring

/-- Sharpness in the high-`M` regime (`M > 0`, covering `(6 + √114) / 39 < M ≤ 1 / log 4`):
attained by `funOfCaratheodory M cayleyCaratheodoryKernel`. -/
theorem exists_isClassP_norm_invLogHankelDet_two_one_eq_high {M : ℝ} (hM : 0 < M) :
    ∃ f : ℂ → ℂ, IsClassP M f ∧
      ‖invLogHankelDet f 2 1‖ = M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) := by
  have hp := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  let f := funOfCaratheodory M cayleyCaratheodoryKernel
  refine ⟨f, isClassP_funOfCaratheodory hM hp, ?_⟩
  have h1 : taylorCoeffZero cayleyCaratheodoryKernel 1 = 2 := by
    rw [taylorCoeffZero_def]
    simpa using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have h2 : taylorCoeffZero cayleyCaratheodoryKernel 2 = 2 := by
    rw [taylorCoeffZero_def]
    simpa using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by norm_num)
  have h3 : taylorCoeffZero cayleyCaratheodoryKernel 3 = 2 := by
    rw [taylorCoeffZero_def]
    simpa using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 3) (by norm_num)
  have hdet := invLogHankelDet_two_one_funOfCaratheodory M hp
  change ‖invLogHankelDet f 2 1‖ = M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2)
  rw [hdet, h1, h2, h3]
  have hid : ((M : ℂ) ^ 2 / 2304) *
      (39 * (M : ℂ) ^ 2 * 2 ^ 4 - 24 * (M : ℂ) * 2 ^ 2 * 2 - 16 * 2 ^ 2 + 24 * 2 * 2) =
      ((M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hid, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (quad_39_12_2_pos M).le)]

/-- Unified sharpness across the full univalence range `0 < M ≤ 1 / Real.log 4`: for every
`M ∈ Set.Ioc 0 (1 / Real.log 4)`, there exists `f ∈ IsClassP M` (and `IsSchlicht f`) attaining
`‖invLogHankelDet f 2 1‖ = hankelSharpBound M`. -/
theorem exists_isClassP_norm_invLogHankelDet_two_one_eq_sharp {M : ℝ}
    (hM : M ∈ Set.Ioc 0 (1 / Real.log 4)) :
    ∃ f : ℂ → ℂ, IsClassP M f ∧ IsSchlicht f ∧
      ‖invLogHankelDet f 2 1‖ = hankelSharpBound M := by
  by_cases h1 : M < 1 / 6
  · exact exists_isClassP_norm_invLogHankelDet_two_one_eq_low ⟨hM.1, h1⟩
  · push Not at h1
    by_cases h2 : M ≤ (6 + Real.sqrt 114) / 39
    · obtain ⟨f, hfP, hdet⟩ := exists_isClassP_norm_invLogHankelDet_two_one_eq_mid hM.1
      exact ⟨f, hfP, hfP.isSchlicht hM.2, hdet.trans (hankelSharpBound_of_mem_Icc h1 h2).symm⟩
    · push Not at h2
      obtain ⟨f, hfP, hdet⟩ := exists_isClassP_norm_invLogHankelDet_two_one_eq_high hM.1
      exact ⟨f, hfP, hfP.isSchlicht hM.2, hdet.trans (hankelSharpBound_of_threshold_lt h2).symm⟩

/-- Explicit counterexample at `M = 1 / 10`:
`f = funOfCaratheodory (1 / 10) (caratheodoryExtremalTwo (3 / 10) (-1))` belongs to
`IsClassP (1 / 10)` and `IsSchlicht`, yet
`‖invLogHankelDet f 2 1‖ = 4023481 / 14400000000 > 1 / 3600 = (1 / 10) ^ 2 / 36`. -/
theorem invLogHankelDet_two_one_counterexample_tenth :
    let f := funOfCaratheodory (1 / 10) (caratheodoryExtremalTwo (3 / 10 : ℂ) (-1))
    IsClassP (1 / 10) f ∧ IsSchlicht f ∧
      ‖invLogHankelDet f 2 1‖ = 4023481 / 14400000000 ∧
      (1 / 10 : ℝ) ^ 2 / 36 < ‖invLogHankelDet f 2 1‖ := by
  intro f
  obtain ⟨hp, hdet⟩ := invLogHankelDet_funOfCaratheodory_extremalTwo_real (1 / 10) (9 / 100)
    (by norm_num) (by norm_num)
  have hsqrt : (Real.sqrt (9 / 100) : ℂ) = (3 / 10 : ℂ) := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsqrt] at hp hdet
  have hfP : IsClassP (1 / 10) f := isClassP_funOfCaratheodory (by norm_num) hp
  have hfS : IsSchlicht f := hfP.isSchlicht (by linarith [inv_log_four_gt_half])
  have hnorm : ‖invLogHankelDet f 2 1‖ = 4023481 / 14400000000 := by
    change ‖invLogHankelDet (funOfCaratheodory (1 / 10)
      (caratheodoryExtremalTwo (3 / 10 : ℂ) (-1))) 2 1‖ = _
    rw [hdet, phi1Poly_def]; norm_num
  refine ⟨hfP, hfS, hnorm, by rw [hnorm]; norm_num⟩

/-- **Erratum refutation**: the claim that `‖invLogHankelDet f 2 1‖ ≤ M ^ 2 / 36` for all
`0 < M ≤ (6 + √114) / 39` and all `f ∈ IsClassP M` fails on `0 < M < 1 / 6`. -/
theorem not_biswas_thm5_1_on_low_M :
    ¬ ∀ (M : ℝ) (f : ℂ → ℂ), 0 < M → M ≤ 1 / Real.log 4 → IsClassP M f →
      ‖invLogHankelDet f 2 1‖ ≤
        if M ≤ (6 + Real.sqrt 114) / 39 then M ^ 2 / 36
        else M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) := by
  intro h
  obtain ⟨hfP, _, _, hgt⟩ := invLogHankelDet_two_one_counterexample_tenth
  have hbd := h (1 / 10) _ (by norm_num) (by linarith [inv_log_four_gt_half]) hfP
  have hthr : (1 / 10 : ℝ) ≤ (6 + Real.sqrt 114) / 39 :=
    (by norm_num : (1 / 10 : ℝ) ≤ 1 / 6).trans case4_sixth_lt_threshold.le
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hthr hn)] at hbd
  linarith

/-- Universal low-`M` counterexample: for EVERY `M ∈ Set.Ioo 0 (1 / 6)`, there exists
`f ∈ IsClassP M` (and `IsSchlicht f`) with `M ^ 2 / 36 < ‖invLogHankelDet f 2 1‖`. -/
theorem exists_counterexample_forall_lt_sixth {M : ℝ} (hM : M ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ f : ℂ → ℂ, IsClassP M f ∧ IsSchlicht f ∧ M ^ 2 / 36 < ‖invLogHankelDet f 2 1‖ := by
  obtain ⟨f, hfP, hfS, hdet⟩ := exists_isClassP_norm_invLogHankelDet_two_one_eq_low hM
  refine ⟨f, hfP, hfS, ?_⟩
  rw [hdet, hankelSharpBound_of_lt_sixth hM.2]
  exact case4_sharp_low_gt_quarter hM

end MainTheorems

end Papers.arxiv_2505_19160
