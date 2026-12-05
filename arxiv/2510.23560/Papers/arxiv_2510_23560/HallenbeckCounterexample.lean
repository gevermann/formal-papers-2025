module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_23560.LiteralCounterexample

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Counterexample to Unconvex Hallenbeck–Ruscheweyh Subordination for the Cardioid Map

Constructs an asymptotic positive-real Laplace kernel and an explicit rational Schwarz map on
`Metric.ball (0 : ℂ) 1` showing that Hallenbeck–Ruscheweyh differential subordination fails on the
full unit disc for the non-convex cardioid map $h_c(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$ of
Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential subordinations of analytic
functions involving the Mittag-Leffler function defined in Cardioid domain"*
(`arXiv:2510.23560v1`), using only standard Lean axioms.

## Main declarations

- `hallenbeckRuscheweyh_cardioid_counterexample`: refutes the unconvex Hallenbeck–Ruscheweyh
  subordination for the cardioid map $h_c$ on the full unit disc.

## Source correspondence

In `arXiv:2510.23560v1`:
- Lemma 1.2 (`\label{lem2}`, applied to non-convex $h_c$):
  `hallenbeckRuscheweyh_cardioid_counterexample`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private lemma cont_exp_neg : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
  Real.continuous_exp.comp continuous_neg

private lemma cont_exp_neg_div (c : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-s / c)) :=
  Real.continuous_exp.comp (continuous_neg.div_const c)

/-! ### Part 3: Asymptotic positive-real kernel and explicit sign separation (Step A) -/

section AsymptoticKernel

private noncomputable def asympY : ℝ := 1 / 100
private lemma asympY_pos : (0 : ℝ) < asympY := by unfold asympY; norm_num
private noncomputable def asympQ (s : ℝ) : ℂ := ((s : ℂ) - (asympY : ℂ) * I)⁻¹

private lemma sub_asympY_I_ne_zero (s : ℝ) : (s : ℂ) - (asympY : ℂ) * I ≠ 0 := fun h0 ↦ by
  have him := congrArg im h0
  simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_sub, zero_im] at him
  linarith [asympY_pos]

private lemma asympQ_re (s : ℝ) : (asympQ s).re = s / (s ^ 2 + asympY ^ 2) := by
  rw [asympQ, inv_re, normSq_apply]; simp; ring

private lemma asympQ_im (s : ℝ) : (asympQ s).im = asympY / (s ^ 2 + asympY ^ 2) := by
  rw [asympQ, inv_im, normSq_apply]; simp; ring

private lemma norm_asympQ_le (s : ℝ) : ‖asympQ s‖ ≤ asympY⁻¹ := by
  rw [asympQ, norm_inv]
  refine inv_anti₀ asympY_pos ?_
  simpa [abs_of_pos asympY_pos] using Complex.abs_im_le_norm ((s : ℂ) - (asympY : ℂ) * I)

private lemma continuous_asympQ : Continuous asympQ :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀ sub_asympY_I_ne_zero

lemma exp_neg_mul_pow_le {a : ℝ} (ha : 0 < a) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-a * s) * s ^ k ≤
      ((2 / a) ^ k * (k.factorial : ℝ)) * Real.exp (-(a / 2) * s) := by
  have h1 := Real.pow_div_factorial_le_exp (a / 2 * s) (by positivity) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul := (div_le_iff₀ hfac).mp h1; rw [mul_pow] at hmul
  have hca : (2 / a) ^ k * (a / 2) ^ k = 1 := by
    rw [← mul_pow, show 2 / a * (a / 2) = 1 by field_simp [ha.ne'], one_pow]
  have h2 : s ^ k ≤ (2 / a) ^ k * (k.factorial : ℝ) * Real.exp (a / 2 * s) :=
    calc s ^ k = (2 / a) ^ k * ((a / 2) ^ k * s ^ k) := by rw [← mul_assoc, hca, one_mul]
      _ ≤ (2 / a) ^ k * (Real.exp (a / 2 * s) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 / a) ^ k * (k.factorial : ℝ) * Real.exp (a / 2 * s) := by ring
  calc Real.exp (-a * s) * s ^ k
      ≤ Real.exp (-a * s) * ((2 / a) ^ k * (k.factorial : ℝ) * Real.exp (a / 2 * s)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = ((2 / a) ^ k * (k.factorial : ℝ)) * (Real.exp (-a * s) * Real.exp (a / 2 * s)) := by ring
    _ = ((2 / a) ^ k * (k.factorial : ℝ)) * Real.exp (-(a / 2) * s) := by
        rw [← Real.exp_add]; congr 2; ring

lemma integrableOn_exp_neg_mul_pow_rate {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s) * s ^ k) (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul
    ((2 / a) ^ k * (k.factorial : ℝ))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_pow k)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt hs) k))]
  exact exp_neg_mul_pow_le ha k (le_of_lt hs)

lemma tendsto_exp_neg_mul_pow_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun s : ℝ ↦ Real.exp (-a * s) * s ^ k) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ by positivity)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ exp_neg_mul_pow_le ha k hs) ?_
  have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-(a / 2) * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  simpa using h1.const_mul ((2 / a) ^ k * (k.factorial : ℝ))

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ k) (Set.Ioi 0) volume := by
  simpa using integrableOn_exp_neg_mul_pow_rate one_pos k

private lemma integral_exp_neg_Ioi : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) = 1 := by
  simpa using integral_exp_neg_Ioi_zero

lemma integral_exp_neg_mul_pow_succ (k : ℕ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ (k + 1) =
      ((k + 1 : ℕ) : ℝ) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ k := by
  let F : ℝ → ℝ := fun s ↦ -(Real.exp (-s) * s ^ (k + 1))
  have hF_cont : Continuous F := by fun_prop
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-s) * s ^ (k + 1) -
        ((k + 1 : ℕ) : ℝ) * (Real.exp (-s) * s ^ k)) s :=
    fun s _ ↦ ((by simpa using (hasDerivAt_id' s).neg.exp : HasDerivAt (fun t ↦ Real.exp (-t)) _ s
      ).fun_mul (hasDerivAt_pow (k + 1) s)).neg.congr_deriv (by push_cast; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    hF_cont.continuousWithinAt hderiv
    ((integrableOn_exp_neg_mul_pow (k + 1)).sub ((integrableOn_exp_neg_mul_pow k).const_mul _))
    (by simpa [F] using (tendsto_exp_neg_mul_pow_atTop one_pos (k + 1)).neg)
  rw [integral_sub (integrableOn_exp_neg_mul_pow (k + 1))
    ((integrableOn_exp_neg_mul_pow k).const_mul _), integral_const_mul] at hftc
  change (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ (k + 1)) -
    ((k + 1 : ℕ) : ℝ) * (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ k) = 0 - F 0 at hftc
  simp only [F, zero_pow (Nat.succ_ne_zero k), mul_zero, neg_zero, sub_zero] at hftc; linarith

private lemma integral_exp_neg_mul_s : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s = 1 := by
  have h := integral_exp_neg_mul_pow_succ 0
  simp only [zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, integral_exp_neg_Ioi] at h
  exact h

private lemma integral_exp_neg_mul_sq : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ 2 = 2 := by
  have h := integral_exp_neg_mul_pow_succ 1
  simp only [pow_one, integral_exp_neg_mul_s] at h; norm_num at h; exact h

private lemma integral_exp_neg_mul_cube : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ 3 = 6 := by
  have h := integral_exp_neg_mul_pow_succ 2
  rw [integral_exp_neg_mul_sq] at h; norm_num at h; exact h

private lemma integrableOn_exp_neg_smul_asympQ :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • asympQ s) (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_neg_mul_pow 0).const_mul asympY⁻¹).mono'
    (cont_exp_neg.smul continuous_asympQ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_asympQ_le s) (Real.exp_pos _).le

private lemma integrableOn_exp_neg_smul_asympQ_sq :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (asympQ s) ^ 2) (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_neg_mul_pow 0).const_mul (asympY⁻¹ ^ 2)).mono'
    (cont_exp_neg.smul (continuous_asympQ.pow 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, pow_zero, mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_asympQ_le s) 2)
    (Real.exp_pos _).le

/-- First asymptotic Laplace integral for the positive-real counterexample kernel. -/
noncomputable def asympI₁ : ℂ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • asympQ s
/-- Second asymptotic Laplace integral for the positive-real counterexample kernel. -/
noncomputable def asympI₂ : ℂ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (asympQ s) ^ 2

private lemma asympI₂_eq : asympI₂ = ((asympY⁻¹ : ℝ) : ℂ) * I - asympI₁ := by
  let F : ℝ → ℂ := fun s ↦ -((Real.exp (-s) : ℝ) : ℂ) * asympQ s
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-s) • asympQ s + Real.exp (-s) • (asympQ s) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((Real.exp (-t) : ℝ) : ℂ)) ((Real.exp (-s) : ℝ) : ℂ) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id' s).neg.exp
      exact ha.ofReal_comp.neg.congr_deriv (by simp)
    have h2 : HasDerivAt asympQ (-(asympQ s) ^ 2) s := by
      have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (asympY : ℂ) * I) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const ((asympY : ℂ) * I)
      exact (hl.fun_inv (sub_asympY_I_ne_zero s)).congr_deriv
        (by simp [asympQ, inv_pow, div_eq_mul_inv])
    exact (h1.fun_mul h2).congr_deriv (by simp only [Complex.real_smul]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (by simpa using (tendsto_exp_neg_mul_pow_atTop one_pos 0).mul_const asympY⁻¹)
    dsimp only [F]; rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_asympQ_le s) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    ((Complex.continuous_ofReal.comp cont_exp_neg).neg.mul continuous_asympQ).continuousWithinAt
    hderiv (integrableOn_exp_neg_smul_asympQ.add integrableOn_exp_neg_smul_asympQ_sq) htop
  rw [integral_add integrableOn_exp_neg_smul_asympQ integrableOn_exp_neg_smul_asympQ_sq] at hftc
  have hF0 : -F 0 = ((asympY⁻¹ : ℝ) : ℂ) * I := by
    simp only [F, neg_zero, Real.exp_zero, ofReal_one, asympQ, ofReal_zero, zero_sub, inv_neg,
      mul_inv, inv_I, ofReal_inv]; ring
  change asympI₁ + asympI₂ = 0 - F 0 at hftc
  rw [zero_sub, hF0] at hftc; linear_combination hftc

private lemma integrableOn_asympI₁_re :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2))) (Set.Ioi 0) volume :=
  (Complex.reCLM.integrable_comp integrableOn_exp_neg_smul_asympQ).congr
    (ae_of_all _ fun s ↦ by simp only [Complex.reCLM_apply, Complex.real_smul, re_ofReal_mul,
      asympQ_re])

private lemma integrableOn_asympI₁_im :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * (asympY / (s ^ 2 + asympY ^ 2))) (Set.Ioi 0) volume :=
  (Complex.imCLM.integrable_comp integrableOn_exp_neg_smul_asympQ).congr
    (ae_of_all _ fun s ↦ by simp only [Complex.imCLM_apply, Complex.real_smul, im_ofReal_mul,
      asympQ_im])

private lemma asympI₁_re_eq :
    asympI₁.re = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2)) := by
  have h := Complex.reCLM.integral_comp_comm integrableOn_exp_neg_smul_asympQ
  change (∫ s in Set.Ioi (0 : ℝ), (Real.exp (-s) • asympQ s).re) = asympI₁.re at h
  rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [Complex.real_smul, re_ofReal_mul, asympQ_re]

private lemma asympI₁_im_eq :
    asympI₁.im = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * (asympY / (s ^ 2 + asympY ^ 2)) := by
  have h := Complex.imCLM.integral_comp_comm integrableOn_exp_neg_smul_asympQ
  change (∫ s in Set.Ioi (0 : ℝ), (Real.exp (-s) • asympQ s).im) = asympI₁.im at h
  rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [Complex.real_smul, im_ofReal_mul, asympQ_im]

private lemma asympI₁_re_pos : 0 < asympI₁.re := by
  rw [asympI₁_re_eq]
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hs ↦ zero_lt_one.trans hs.1
  have hmono := setIntegral_mono_set integrableOn_asympI₁_re
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (div_nonneg (le_of_lt hs) (by positivity)))
    (Eventually.of_forall hsub)
  have hlow : (Real.exp (-2) / 5 : ℝ) ≤
      ∫ s in Set.Ioc (1 : ℝ) 2, Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2)) := by
    rw [show (Real.exp (-2) / 5 : ℝ) = ∫ _ in Set.Ioc (1 : ℝ) 2, (Real.exp (-2) / 5 : ℝ) by
      simp [show (2 : ℝ) - 1 = 1 by norm_num]]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_asympI₁_re.mono_set hsub) measurableSet_Ioc fun s hs ↦ ?_
    have hy2 : asympY ^ 2 ≤ 1 := by unfold asympY; norm_num
    have hfrac : (1 : ℝ) / 5 ≤ s / (s ^ 2 + asympY ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [sq_nonneg s, sq_pos_of_pos asympY_pos])]
      nlinarith [hs.1, hs.2]
    exact (show Real.exp (-2) / 5 = Real.exp (-2) * (1 / 5) by ring).le.trans
      (mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) hfrac (by norm_num)
        (Real.exp_pos _).le)
  linarith [div_pos (Real.exp_pos (-2)) (by norm_num : (0 : ℝ) < 5)]

private lemma asympI₁_re_le : asympI₁.re ≤ 8 := by
  rw [asympI₁_re_eq, ← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_asympI₁_re.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_asympI₁_re.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hpart1 : (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2))) ≤ 7 := by
    have hcont : Continuous (fun s : ℝ ↦ s / (s ^ 2 + asympY ^ 2)) :=
      continuous_id.div ((continuous_pow 2).add continuous_const) fun s ↦ by
        linarith [sq_nonneg s, sq_pos_of_pos asympY_pos]
    have hle1 : (∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2))) ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, s / (s ^ 2 + asympY ^ 2) :=
      setIntegral_mono_on (integrableOn_asympI₁_re.mono_set Set.Ioc_subset_Ioi_self)
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun s hs ↦
          mul_le_of_le_one_left (div_nonneg hs.1.le (by positivity))
            (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have hftc : (∫ s in Set.Ioc (0 : ℝ) 1, s / (s ^ 2 + asympY ^ 2)) =
        (1 / 2 : ℝ) * Real.log ((1 + asympY ^ 2) / asympY ^ 2) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t ^ 2 + asympY ^ 2))
            (s / (s ^ 2 + asympY ^ 2)) s := fun s _ ↦ by
        have hp : s ^ 2 + asympY ^ 2 ≠ 0 := by linarith [sq_nonneg s, sq_pos_of_pos asympY_pos]
        exact ((((hasDerivAt_pow 2 s).add_const (asympY ^ 2)).log hp).const_mul (1 / 2 : ℝ)
          ).congr_deriv (by field_simp [hp]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
        Real.log_div (by positivity) (by linarith [sq_pos_of_pos asympY_pos])]; simp; ring
    have hlog : Real.log ((1 + asympY ^ 2) / asympY ^ 2) ≤ 14 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 14 ≤ Real.exp 14 :=
        (pow_le_pow_left₀ (by norm_num) h2e 14).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
      have hnum : (1 + asympY ^ 2) / asympY ^ 2 = 10001 := by unfold asympY; norm_num
      have hrat : (1 + asympY ^ 2) / asympY ^ 2 ≤ Real.exp 14 := by
        rw [hnum]; linarith [show (10001 : ℝ) ≤ (2 : ℝ) ^ 14 by norm_num]
      exact (Real.log_le_log (by rw [hnum]; norm_num) hrat).trans (by rw [Real.log_exp])
    linarith
  have hpart2 : (∫ s in Set.Ioi (1 : ℝ), Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2))) ≤ 1 := by
    have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    have hle1 : (∫ s in Set.Ioi (1 : ℝ), Real.exp (-s) * (s / (s ^ 2 + asympY ^ 2))) ≤
        ∫ s in Set.Ioi (1 : ℝ), Real.exp (-s) :=
      setIntegral_mono_on (integrableOn_asympI₁_re.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        (hexp_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun s hs ↦ by
          have hs1 : (1 : ℝ) < s := hs
          exact mul_le_of_le_one_right (Real.exp_pos _).le
            ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg asympY]))
    have hle2 := setIntegral_mono_set hexp_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
    linarith [integral_exp_neg_Ioi]
  linarith

private lemma asympI₁_im_le : asympI₁.im ≤ 2 := by
  rw [asympI₁_im_eq, ← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := asympY) asympY_pos.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_asympI₁_im.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_asympI₁_im.mono_set (Set.Ioi_subset_Ioi asympY_pos.le))]
  have hpart1 : (∫ s in Set.Ioc (0 : ℝ) asympY, Real.exp (-s) * (asympY / (s ^ 2 + asympY ^ 2))) ≤
      1 := by
    rw [show (1 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) asympY, asympY⁻¹ by
      simp [asympY_pos.le, mul_inv_cancel₀ asympY_pos.ne']]
    refine setIntegral_mono_on (integrableOn_asympI₁_im.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦ ?_
    have hd : 0 < s ^ 2 + asympY ^ 2 := by linarith [sq_nonneg s, sq_pos_of_pos asympY_pos]
    exact (mul_le_of_le_one_left (div_nonneg asympY_pos.le hd.le)
      (Real.exp_le_one_iff.mpr (by linarith [hs.1]))).trans <| by
        rw [div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀ asympY_pos]
        nlinarith [sq_nonneg s, asympY_pos]
  have hpart2 : (∫ s in Set.Ioi asympY, Real.exp (-s) * (asympY / (s ^ 2 + asympY ^ 2))) ≤ 1 := by
    have hint_rpow : IntegrableOn (fun s : ℝ ↦ asympY * s ^ (-2 : ℝ)) (Set.Ioi asympY) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) asympY_pos).const_mul asympY
    have hint : IntegrableOn (fun s : ℝ ↦ asympY / s ^ 2) (Set.Ioi asympY) volume :=
      hint_rpow.congr_fun (fun s hs ↦ by
        have hs0 : 0 < s := asympY_pos.trans hs
        dsimp only
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_two,
          div_eq_mul_inv]) measurableSet_Ioi
    have hle : (∫ s in Set.Ioi asympY, Real.exp (-s) * (asympY / (s ^ 2 + asympY ^ 2))) ≤
        ∫ s in Set.Ioi asympY, asympY / s ^ 2 :=
      setIntegral_mono_on (integrableOn_asympI₁_im.mono_set (Set.Ioi_subset_Ioi asympY_pos.le))
        hint measurableSet_Ioi fun s hs ↦ by
          have hs0 : 0 < s := asympY_pos.trans hs
          exact (mul_le_of_le_one_left (div_nonneg asympY_pos.le (by positivity))
            (Real.exp_le_one_iff.mpr (by linarith))).trans
            (div_le_div_of_nonneg_left asympY_pos.le (sq_pos_of_pos hs0)
              (by nlinarith [sq_nonneg asympY]))
    have hd : ∀ s ∈ Set.Ioi asympY, HasDerivAt (fun t : ℝ ↦ -(asympY / t)) (asympY / s ^ 2) s :=
      fun s hs ↦ ((hasDerivAt_inv (asympY_pos.trans hs).ne').const_mul asympY).neg.congr_deriv
        (by rw [div_eq_mul_inv]; ring)
    have hF_cont : ContinuousWithinAt (fun t : ℝ ↦ -(asympY / t)) (Set.Ici asympY) asympY := by
      fun_prop (disch := exact asympY_pos.ne')
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hd hint
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul asympY).neg)
    rw [zero_sub, neg_neg, div_self asympY_pos.ne'] at heval
    linarith
  linarith

private noncomputable def asympP (b : ℝ) (Z : ℂ) : ℂ := (b : ℂ) * I + (Z - (asympY : ℂ) * I)⁻¹
/-- Asymptotic quadratic Laplace integral `J(b)` used for sign separation. -/
noncomputable def asympJ (b : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (asympP b (s : ℂ)) ^ 2

private lemma integrableOn_exp_neg_smul_asympP_sq (b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (asympP b (s : ℂ)) ^ 2) (Set.Ioi 0) volume := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (-(b : ℂ) ^ 2)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
  refine ((h1.add (integrableOn_exp_neg_smul_asympQ.const_mul (2 * (b : ℂ) * I))).add
    integrableOn_exp_neg_smul_asympQ_sq).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  change (Real.exp (-s) • (-(b : ℂ) ^ 2) + (2 * (b : ℂ) * I) * (Real.exp (-s) • asympQ s)) +
      Real.exp (-s) • (asympQ s) ^ 2 = Real.exp (-s) • (asympP b (s : ℂ)) ^ 2
  simp only [asympP, asympQ, Complex.real_smul]; ring_nf; rw [I_sq]; ring

lemma asympJ_eq (b : ℝ) :
    asympJ b = -(b : ℂ) ^ 2 + 2 * (b : ℂ) * I * asympI₁ + asympI₂ := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (-(b : ℂ) ^ 2)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
  have h2 : IntegrableOn (fun s : ℝ ↦ (2 * (b : ℂ) * I) * (Real.exp (-s) • asympQ s))
      (Set.Ioi 0) volume :=
    integrableOn_exp_neg_smul_asympQ.const_mul (2 * (b : ℂ) * I)
  have h12 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (-(b : ℂ) ^ 2) +
      (2 * (b : ℂ) * I) * (Real.exp (-s) • asympQ s)) (Set.Ioi 0) volume := h1.add h2
  rw [asympJ, setIntegral_congr_fun measurableSet_Ioi (g := fun s : ℝ ↦
      (Real.exp (-s) • (-(b : ℂ) ^ 2) + (2 * (b : ℂ) * I) * (Real.exp (-s) • asympQ s)) +
        Real.exp (-s) • (asympQ s) ^ 2) fun s _ ↦ by
      simp only [asympP, asympQ, Complex.real_smul]; ring_nf; rw [I_sq]; ring,
    integral_add h12 integrableOn_exp_neg_smul_asympQ_sq, integral_add h1 h2,
    integral_smul_const, integral_exp_neg_Ioi, one_smul, integral_const_mul]; rfl

lemma continuous_asympJ : Continuous asympJ := by
  have hJ : asympJ = fun b : ℝ ↦ -(b : ℂ) ^ 2 + 2 * (b : ℂ) * I * asympI₁ + asympI₂ :=
    funext asympJ_eq
  rw [hJ]; fun_prop

private noncomputable def asympBStar : ℝ := -(asympY⁻¹ - asympI₁.im) / (2 * asympI₁.re)
/-- Lower endpoint of the sign-separation interval for `asympJ`. -/
noncomputable def asympB₁ : ℝ := asympBStar - 1 / 4
/-- Upper endpoint of the sign-separation interval for `asympJ`. -/
noncomputable def asympB₂ : ℝ := asympBStar + 1 / 4

private lemma asympB₁_lt_asympB₂ : asympB₁ < asympB₂ := by unfold asympB₁ asympB₂; linarith

private lemma asympJ_re (b : ℝ) : (asympJ b).re = -b ^ 2 - 2 * b * asympI₁.im - asympI₁.re := by
  rw [asympJ_eq, asympI₂_eq]; simp [sq]; ring

private lemma asympJ_im (b : ℝ) : (asympJ b).im = 2 * b * asympI₁.re + (asympY⁻¹ - asympI₁.im) := by
  rw [asympJ_eq, asympI₂_eq]; simp [sq]

private lemma asympBStar_lt_neg_six : asympBStar < -6 := by
  unfold asympBStar; rw [div_lt_iff₀ (by linarith [asympI₁_re_pos])]
  have hy : asympY⁻¹ = 100 := by unfold asympY; norm_num
  linarith [asympI₁_im_le, asympI₁_re_le]

lemma asympJ_b₁_im_neg : (asympJ asympB₁).im < 0 := by
  rw [asympJ_im]; unfold asympB₁ asympBStar
  have halg : 2 * (-(asympY⁻¹ - asympI₁.im) / (2 * asympI₁.re) - 1 / 4) * asympI₁.re +
      (asympY⁻¹ - asympI₁.im) = -(1 / 2 : ℝ) * asympI₁.re := by
    field_simp [asympI₁_re_pos.ne']; ring
  linarith [asympI₁_re_pos]

lemma asympJ_b₂_im_pos : 0 < (asympJ asympB₂).im := by
  rw [asympJ_im]; unfold asympB₂ asympBStar
  have halg : 2 * (-(asympY⁻¹ - asympI₁.im) / (2 * asympI₁.re) + 1 / 4) * asympI₁.re +
      (asympY⁻¹ - asympI₁.im) = (1 / 2 : ℝ) * asympI₁.re := by
    field_simp [asympI₁_re_pos.ne']; ring
  linarith [asympI₁_re_pos]

private lemma asympJ_re_lt_neg_five {b : ℝ} (hb : b ∈ Set.Icc asympB₁ asympB₂) :
    (asympJ b).re < -5 := by
  rw [asympJ_re]
  have hb_lt : b < -5 := by have : b ≤ asympBStar + 1 / 4 := hb.2; linarith [asympBStar_lt_neg_six]
  have hsum : b + 2 * asympI₁.im < -1 := by linarith [asympI₁_im_le]
  nlinarith [asympI₁_re_pos]

lemma exists_mem_cardioidExterior_of_approx {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc asympB₁ asympB₂)) {scale err : ℝ} (hscale : 0 < scale)
    (herr_im : err < min (-(asympJ asympB₁).im) (asympJ asympB₂).im) (herr_re : err < 4)
    (happrox : ∀ b ∈ Set.Icc asympB₁ asympB₂,
      ‖((scale : ℂ)) * (f b - 1 / 3) - asympJ b‖ ≤ err) :
    ∃ b ∈ Set.Icc asympB₁ asympB₂,
      4 * (‖3 * f b - 1‖ + 3 * (f b).re - 1) < ‖3 * f b - 1‖ ^ 2 := by
  have him₁ : (f asympB₁).im < 0 := by
    have h := (Complex.abs_im_le_norm _).trans
      (happrox asympB₁ (left_mem_Icc.mpr asympB₁_lt_asympB₂.le))
    rw [sub_im, im_ofReal_mul, sub_im] at h
    simp only [div_ofNat_im, one_im, zero_div, sub_zero, abs_le] at h
    have h1 : err < -(asympJ asympB₁).im := lt_of_lt_of_le herr_im (min_le_left _ _)
    exact neg_of_mul_neg_right (by linarith : scale * (f asympB₁).im < 0) hscale.le
  have him₂ : 0 < (f asympB₂).im := by
    have h := (Complex.abs_im_le_norm _).trans
      (happrox asympB₂ (right_mem_Icc.mpr asympB₁_lt_asympB₂.le))
    rw [sub_im, im_ofReal_mul, sub_im] at h
    simp only [div_ofNat_im, one_im, zero_div, sub_zero, abs_le] at h
    have h2 : err < (asympJ asympB₂).im := lt_of_lt_of_le herr_im (min_le_right _ _)
    exact pos_of_mul_pos_right (by linarith : 0 < scale * (f asympB₂).im) hscale.le
  obtain ⟨b, hb_mem, hb_im⟩ := intermediate_value_Icc asympB₁_lt_asympB₂.le
    (Complex.continuous_im.comp_continuousOn hf) ⟨him₁.le, him₂.le⟩
  have hre : (f b).re < 1 / 3 := by
    have h := (Complex.abs_re_le_norm _).trans (happrox b hb_mem)
    rw [sub_re, re_ofReal_mul, sub_re] at h; simp only [div_ofNat_re, one_re, abs_le] at h
    have hp : scale * ((f b).re - 1 / 3) < 0 := by linarith [asympJ_re_lt_neg_five hb_mem]
    linarith [neg_of_mul_neg_right hp hscale.le]
  exact ⟨b, hb_mem, mem_cardioidExterior_of_re_lt_one_third_of_im_eq_zero hre hb_im⟩

end AsymptoticKernel

/-! ### Part 4: Rational Schwarz map and uniform `O(1 / L)` approximation (Step B) -/

section RationalSchwarzMap

private noncomputable def cayleyZ (c : ℝ) (w : ℂ) : ℂ := ((2 * c : ℝ) : ℂ) * (1 - w) / (1 + w)
private noncomputable def rationalF (c L b : ℝ) (w : ℂ) : ℂ :=
  (asympP b (cayleyZ c w) - (L : ℂ)) / (asympP b (cayleyZ c w) + (L : ℂ))
/-- Rational Schwarz map used in the unit-disc cardioid counterexamples. -/
noncomputable def rationalTheta (c L b : ℝ) (w : ℂ) : ℂ := w * rationalF c L b w

private lemma one_add_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 + w ≠ 0 :=
  fun h0 ↦ by
    have h1 : w = -1 := by linear_combination h0
    rw [h1, mem_ball_zero_iff, norm_neg, norm_one] at hw; exact lt_irrefl 1 hw

private lemma re_cayleyZ_pos {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cayleyZ c w).re := by
  have h1w := one_add_ne_zero_of_mem_ball hw
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [cayleyZ, div_re, ← add_div]
  have hnum : (((2 * c : ℝ) : ℂ) * (1 - w)).re * (1 + w).re +
      (((2 * c : ℝ) : ℂ) * (1 - w)).im * (1 + w).im = 2 * c * (1 - ‖w‖ ^ 2) := by
    rw [show ‖w‖ ^ 2 = w.re * w.re + w.im * w.im by rw [← normSq_eq_norm_sq, normSq_apply]]
    simp; ring
  rw [hnum]
  exact div_pos (mul_pos (by linarith) (by nlinarith [norm_nonneg w])) (normSq_pos.mpr h1w)

private lemma re_asympP_pos {Z : ℂ} (hZ : 0 < Z.re) (b : ℝ) : 0 < (asympP b Z).re := by
  rw [asympP, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
    zero_add, inv_re]
  have hsub_re : (Z - (asympY : ℂ) * I).re = Z.re := by simp
  have hne : Z - (asympY : ℂ) * I ≠ 0 := fun h0 ↦ by
    have h := congrArg re h0; rw [hsub_re, zero_re] at h; linarith
  rw [hsub_re]; exact div_pos hZ (normSq_pos.mpr hne)

lemma isSchwarzMap_rationalTheta {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (b : ℝ) :
    IsSchwarzMap (rationalTheta c L b) := by
  rw [isSchwarzMap_iff]; refine ⟨?_, ?_, by simp [rationalTheta]⟩
  · have hZ : DifferentiableOn ℂ (cayleyZ c) (Metric.ball 0 1) :=
      (((differentiableOn_const 1).sub differentiableOn_id).const_mul ((2 * c : ℝ) : ℂ)).div
        ((differentiableOn_const 1).add differentiableOn_id)
        fun _ hw ↦ one_add_ne_zero_of_mem_ball hw
    have hP : DifferentiableOn ℂ (fun w ↦ asympP b (cayleyZ c w)) (Metric.ball 0 1) :=
      (differentiableOn_const ((b : ℂ) * I)).add
        ((hZ.sub (differentiableOn_const ((asympY : ℂ) * I))).inv fun w hw h0 ↦ by
          change cayleyZ c w - (asympY : ℂ) * I = 0 at h0
          have h := congrArg re h0; simp at h; linarith [re_cayleyZ_pos hc hw])
    exact differentiableOn_id.mul ((hP.sub (differentiableOn_const (L : ℂ))).div
      (hP.add (differentiableOn_const (L : ℂ))) fun w hw h0 ↦ by
        change asympP b (cayleyZ c w) + (L : ℂ) = 0 at h0
        have h := congrArg re h0; simp at h; linarith [re_asympP_pos (re_cayleyZ_pos hc hw) b])
  · intro w hw
    set P : ℂ := asympP b (cayleyZ c w)
    have hPre : 0 < P.re := re_asympP_pos (re_cayleyZ_pos hc hw) b
    have hden_ne : P + (L : ℂ) ≠ 0 := fun h0 ↦ by have h := congrArg re h0; simp at h; linarith
    have hF_lt : ‖rationalF c L b w‖ < 1 := by
      rw [rationalF, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      have hsq : ‖P + (L : ℂ)‖ ^ 2 - ‖P - (L : ℂ)‖ ^ 2 = 4 * L * P.re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, ofReal_re, add_im, sub_im,
          ofReal_im]; ring
      nlinarith [norm_nonneg (P - (L : ℂ)), norm_nonneg (P + (L : ℂ)), mul_pos hL hPre]
    rw [mem_ball_zero_iff, rationalTheta, norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg (rationalF c L b w), mem_ball_zero_iff.mp hw]

lemma continuous_rationalTheta_b {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : Continuous (fun b : ℝ ↦ rationalTheta c L b w) := by
  have hP : Continuous (fun b : ℝ ↦ asympP b (cayleyZ c w)) :=
    (Complex.continuous_ofReal.mul continuous_const).add continuous_const
  exact continuous_const.mul ((hP.sub continuous_const).div (hP.add continuous_const) fun b h0 ↦ by
    have h := congrArg re h0; simp at h; linarith [re_asympP_pos (re_cayleyZ_pos hc hw) b])

lemma r_bounds {L : ℝ} (hL : 2 ≤ L) :
    L ≤ L ^ 3 ∧ L ≤ L ^ 4 ∧ 16 ≤ L ^ 4 ∧ 0 < 1 - 1 / L ^ 4 ∧ 1 - 1 / L ^ 4 < 1 := by
  have hL_pos : 0 < L := by linarith
  have h1 : L ≤ L ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by norm_num : 1 ≤ 3)
  have h2 : L ≤ L ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by norm_num : 1 ≤ 4)
  have h16 : (16 : ℝ) ≤ L ^ 4 := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num) hL 4
  have h4 : 1 / L ^ 4 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
  exact ⟨h1, h2, h16, by linarith, by linarith [one_div_pos.mpr (pow_pos hL_pos 4)]⟩

lemma exp_mul_r_mem_ball {L s : ℝ} (hL : 2 ≤ L) (hs : 0 ≤ s) :
    ((Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  have hc_pos : 0 < L ^ 3 := pow_pos (by linarith) 3
  obtain ⟨-, -, -, hr0, hr1⟩ := r_bounds hL
  have he : Real.exp (-s / L ^ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le)
  rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hr0.le)]
  nlinarith [Real.exp_pos (-s / L ^ 3)]

lemma integral_pow_sub_one_eq_Ioi {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) :
    (c : ℂ) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * f u =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • f (Real.exp (-s / c)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s / c)
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioi, mem_Ioo]; refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hc)⟩
    · refine ⟨-c * Real.log u,
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) (Real.log_neg hu0 hu1), ?_⟩
      dsimp only [g]; rw [show -(-c * Real.log u) / c = Real.log u by field_simp [hc.ne'],
        Real.exp_log hu0]
  have hg_inj : Set.InjOn g (Set.Ioi 0) := fun s₁ _ s₂ _ h ↦ by
    have h2 : -s₁ = -s₂ := mul_right_cancel₀ (inv_ne_zero hc.ne')
      (by simpa [div_eq_mul_inv] using Real.exp_injective h)
    linarith
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt g (-(1 / c) * Real.exp (-s / c)) (Set.Ioi 0) s := fun s _ ↦
    ((by simpa [div_eq_mul_inv] using (hasDerivAt_id' s).neg.div_const c :
      HasDerivAt (fun t ↦ -t / c) _ s).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
    (fun u : ℝ ↦ (u : ℂ) ^ ((c : ℂ) - 1) * f u)
  rw [hg_img] at hcov
  rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have habs : |-(1 / c) * Real.exp (-s / c)| = (1 / c) * Real.exp (-s / c) := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hc), abs_of_pos (Real.exp_pos _)]
  have hcpow : ((Real.exp (-s / c) : ℝ) : ℂ) ^ ((c : ℂ) - 1) =
      ((Real.exp ((-s / c) * (c - 1)) : ℝ) : ℂ) := by
    rw [show ((c : ℂ) - 1) = (((c - 1 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]
  have hexp :
      c * ((1 / c) * Real.exp (-s / c)) * Real.exp ((-s / c) * (c - 1)) = Real.exp (-s) := by
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul, ← Real.exp_add]; congr 1
    field_simp [hc.ne']; ring
  dsimp only [g]; rw [habs, Complex.real_smul, Complex.real_smul, hcpow]
  rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, hexp]

/-- Rescaled rational Schwarz evaluation along the exponential ray `e^{-s/L^3}(1 - L^{-4})`. -/
noncomputable def scaledU (L b s : ℝ) : ℂ :=
  ((L / 2 : ℝ) : ℂ) *
    (1 + rationalTheta (L ^ 3) L b (((Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ)))

lemma scaledU_apply (L b s : ℝ) :
    scaledU L b s = ((L / 2 : ℝ) : ℂ) *
      (1 + rationalTheta (L ^ 3) L b
        (((Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ))) := by rfl

/-- Finite-`L` Laplace integral approximating `asympJ b`. -/
noncomputable def approxK (L b : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (scaledU L b s) ^ 2

lemma approxK_apply (L b : ℝ) :
    approxK L b = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (scaledU L b s) ^ 2 := by rfl

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t + t ^ 2 / 2
  have hd : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - 1 + t) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).fun_sub (by simpa using (hasDerivAt_id' t).neg.exp)).fun_sub
      (hasDerivAt_id' t)).fun_add (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv
      (by ring))).congr_deriv (by ring)
  have hgx := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t _ ↦ (hd t).differentiableAt.continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
    (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [g, neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at hgx; linarith

private lemma abs_cayleyZ_sub_le {L s : ℝ} (hL : 2 ≤ L) (hs : 0 < s) :
    let w := Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4)
    0 < w ∧ w < 1 ∧ 1 - w ≤ s / L ^ 3 + 1 / L ^ 4 ∧
      |2 * L ^ 3 * (1 - w) / (1 + w) - s| ≤ (2 * s ^ 2 + s + 2) / L := by
  intro w
  have hL_pos : 0 < L := by linarith
  have hc_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  obtain ⟨hL3, hL4, -, hr0, hr1⟩ := r_bounds hL
  have he_le : Real.exp (-s / L ^ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le)
  have hw0 : 0 < w := mul_pos (Real.exp_pos _) hr0
  have hw1 : w < 1 := by dsimp only [w]; nlinarith
  have hexp_b := one_sub_exp_neg_bounds (x := s / L ^ 3) (div_nonneg hs.le hc_pos.le)
  rw [show -(s / L ^ 3) = -s / L ^ 3 from (neg_div (L ^ 3) s).symm] at hexp_b
  have h1w : 1 - w ≤ s / L ^ 3 + 1 / L ^ 4 := by
    have h2 : Real.exp (-s / L ^ 3) * (1 / L ^ 4) ≤ 1 / L ^ 4 :=
      mul_le_of_le_one_left (by positivity) he_le
    have hdec : 1 - w = (1 - Real.exp (-s / L ^ 3)) + Real.exp (-s / L ^ 3) * (1 / L ^ 4) := by
      dsimp only [w]; ring
    linarith [hexp_b.2]
  refine ⟨hw0, hw1, h1w, ?_⟩
  have hc1w : |L ^ 3 * (1 - w) - s| ≤ s ^ 2 / (2 * L ^ 3) + 1 / L := by
    rw [show L ^ 3 * (1 - w) - s = L ^ 3 * ((1 - Real.exp (-s / L ^ 3)) - s / L ^ 3) +
        Real.exp (-s / L ^ 3) * (1 / L) by dsimp only [w]; field_simp [hL_pos.ne']; ring]
    have h1 : |L ^ 3 * ((1 - Real.exp (-s / L ^ 3)) - s / L ^ 3)| ≤ s ^ 2 / (2 * L ^ 3) := by
      rw [abs_mul, abs_of_pos hc_pos]
      have ha : |1 - Real.exp (-s / L ^ 3) - s / L ^ 3| ≤ (s / L ^ 3) ^ 2 / 2 :=
        abs_le.mpr ⟨by linarith [hexp_b.1], by linarith [hexp_b.2]⟩
      exact (mul_le_mul_of_nonneg_left ha hc_pos.le).trans_eq (by field_simp [hL_pos.ne'])
    have h2 : |Real.exp (-s / L ^ 3) * (1 / L)| ≤ 1 / L := by
      rw [abs_of_pos (mul_pos (Real.exp_pos _) (one_div_pos.mpr hL_pos))]
      exact mul_le_of_le_one_left (by positivity) he_le
    exact (abs_add_le _ _).trans (by linarith)
  rw [show 2 * L ^ 3 * (1 - w) / (1 + w) - s =
      (L ^ 3 * (1 - w) - s) * (2 / (1 + w)) + s * ((1 - w) / (1 + w)) by
        field_simp [show (1 : ℝ) + w ≠ 0 by linarith]; ring]
  have hA : |(L ^ 3 * (1 - w) - s) * (2 / (1 + w))| ≤ s ^ 2 / L ^ 3 + 2 / L := by
    rw [abs_mul, abs_of_pos (show 0 < 2 / (1 + w) by positivity)]
    have h2w : 2 / (1 + w) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hle := mul_le_mul hc1w h2w (div_nonneg zero_le_two (by linarith)) (by positivity)
    linarith [show (s ^ 2 / (2 * L ^ 3) + 1 / L) * 2 = s ^ 2 / L ^ 3 + 2 / L by ring]
  have hB : |s * ((1 - w) / (1 + w))| ≤ s ^ 2 / L ^ 3 + s / L ^ 4 := by
    rw [abs_mul, abs_of_pos hs, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have hdiv : (1 - w) / (1 + w) ≤ 1 - w := div_le_self (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hdiv.trans h1w) hs.le
    linarith [show s * (s / L ^ 3 + 1 / L ^ 4) = s ^ 2 / L ^ 3 + s / L ^ 4 by ring]
  have hs2 : s ^ 2 / L ^ 3 ≤ s ^ 2 / L := div_le_div_of_nonneg_left (sq_nonneg s) hL_pos hL3
  have hs1 : s / L ^ 4 ≤ s / L := div_le_div_of_nonneg_left hs.le hL_pos hL4
  exact (abs_add_le _ _).trans (by
    linarith [show (2 * s ^ 2 + s + 2) / L = 2 * (s ^ 2 / L) + s / L + 2 / L by ring])

private lemma norm_scaledU_sub_asympP_le {B L b s : ℝ} (hB : 0 < B) (hL : 2 ≤ L) (hb : |b| ≤ B)
    (hs : 0 < s) :
    let M := B + asympY⁻¹
    ‖scaledU L b s - asympP b (s : ℂ)‖ ≤
        (1 + M + M ^ 2 + 2 * asympY⁻¹ ^ 2) * (1 + s + s ^ 2) / L ∧
      ‖scaledU L b s‖ ≤ M + s + 1 := by
  intro M
  have hM_pos : 0 < M := add_pos hB (inv_pos.mpr asympY_pos)
  have hL_pos : 0 < L := by linarith
  have hc_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  obtain ⟨hL3, hL4, -, -, -⟩ := r_bounds hL
  obtain ⟨hw0, hw1, h1w, hZ_diff⟩ := abs_cayleyZ_sub_le hL hs
  set w : ℝ := Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4)
  set Z : ℝ := 2 * L ^ 3 * (1 - w) / (1 + w)
  have hw_ball : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := exp_mul_r_mem_ball hL hs.le
  have hZ_eq : cayleyZ (L ^ 3) (w : ℂ) = (Z : ℂ) := by rw [cayleyZ]; dsimp only [Z]; push_cast; ring
  set PZ : ℂ := asympP b (Z : ℂ)
  have hPZ_re : 0 < PZ.re := by
    dsimp only [PZ]; rw [← hZ_eq]; exact re_asympP_pos (re_cayleyZ_pos hc_pos hw_ball) b
  have hPZ_norm : ‖PZ‖ ≤ M := by
    have h1 : ‖(b : ℂ) * I‖ = |b| := by simp
    have hq := norm_asympQ_le Z; rw [asympQ] at hq
    dsimp only [PZ, asympP]; exact (norm_add_le _ _).trans (by linarith)
  have hPZ_sub : ‖PZ - asympP b (s : ℂ)‖ ≤ asympY⁻¹ ^ 2 * (2 * s ^ 2 + s + 2) / L := by
    rw [show PZ - asympP b (s : ℂ) = (((s - Z : ℝ) : ℂ)) * (asympQ Z * asympQ s) by
      dsimp only [PZ, asympP, asympQ]
      rw [add_sub_add_left_eq_sub]; push_cast
      field_simp [sub_asympY_I_ne_zero Z, sub_asympY_I_ne_zero s]; ring,
      norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hq : ‖asympQ Z‖ * ‖asympQ s‖ ≤ asympY⁻¹ ^ 2 := by
      nlinarith [norm_asympQ_le Z, norm_asympQ_le s, norm_nonneg (asympQ Z), norm_nonneg (asympQ s),
        inv_pos.mpr asympY_pos]
    exact (mul_le_mul hZ_diff hq (by positivity) (by positivity)).trans_eq (by ring)
  have h1PL_ge : 1 ≤ ‖(1 : ℂ) + PZ / (L : ℂ)‖ :=
    (show 1 < ((1 : ℂ) + PZ / (L : ℂ)).re by
      rw [add_re, one_re, div_ofReal_re]; linarith [div_pos hPZ_re hL_pos]).le.trans
      (Complex.re_le_norm _)
  have hPL_ne : PZ + (L : ℂ) ≠ 0 := fun h0 ↦ by have h := congrArg re h0; simp at h; linarith
  have hLP_ne : (L : ℂ) + PZ ≠ 0 := by rwa [add_comm]
  have h1PL_ne : (1 : ℂ) + PZ / (L : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h1PL_ge)
  have hU_eq : scaledU L b s =
      ((L / 2 * (1 - w) : ℝ) : ℂ) + (w : ℂ) * (PZ / (1 + PZ / (L : ℂ))) := by
    unfold scaledU rationalTheta rationalF
    change ((L / 2 : ℝ) : ℂ) * (1 + (w : ℂ) * ((asympP b (cayleyZ (L ^ 3) (w : ℂ)) - (L : ℂ)) /
      (asympP b (cayleyZ (L ^ 3) (w : ℂ)) + (L : ℂ)))) = _
    rw [hZ_eq]
    change ((L / 2 : ℝ) : ℂ) * (1 + (w : ℂ) * ((PZ - (L : ℂ)) / (PZ + (L : ℂ)))) = _
    have hq : PZ / (1 + PZ / (L : ℂ)) = PZ * (L : ℂ) / (PZ + (L : ℂ)) := by
      field_simp [h1PL_ne, hPL_ne, hLP_ne, ofReal_ne_zero.mpr hL_pos.ne']; ring
    rw [hq]; push_cast; field_simp [hPL_ne]; ring
  have hq_norm : ‖PZ / (1 + PZ / (L : ℂ))‖ ≤ M := by
    rw [norm_div]; exact (div_le_self (norm_nonneg PZ) h1PL_ge).trans hPZ_norm
  have hL1w : L / 2 * (1 - w) ≤ (s + 1) / L := by
    have h1 := mul_le_mul_of_nonneg_left h1w (show 0 ≤ L / 2 by positivity)
    have h2 : L / 2 * (s / L ^ 3 + 1 / L ^ 4) = s / (2 * L ^ 2) + 1 / (2 * L ^ 3) := by
      field_simp [hL_pos.ne']
    have h3 : s / (2 * L ^ 2) ≤ s / L := div_le_div_of_nonneg_left hs.le hL_pos (by nlinarith)
    have h4 : 1 / (2 * L ^ 3) ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos (by linarith)
    linarith [add_div s 1 L]
  refine ⟨?_, ?_⟩
  · rw [show scaledU L b s - asympP b (s : ℂ) =
        ((L / 2 * (1 - w) : ℝ) : ℂ) + (((w - 1 : ℝ) : ℂ)) * (PZ / (1 + PZ / (L : ℂ))) +
          (PZ / (1 + PZ / (L : ℂ)) - PZ) + (PZ - asympP b (s : ℂ)) by rw [hU_eq]; push_cast; ring]
    have hT1 : ‖((L / 2 * (1 - w) : ℝ) : ℂ)‖ ≤ (s + 1) / L := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]; exact hL1w
    have hT2 : ‖(((w - 1 : ℝ) : ℂ)) * (PZ / (1 + PZ / (L : ℂ)))‖ ≤ M * (s + 1) / L := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have hs3 : s / L ^ 3 ≤ s / L := div_le_div_of_nonneg_left hs.le hL_pos hL3
      have h14 : 1 / L ^ 4 ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos hL4
      have hmw : -(w - 1) ≤ (s + 1) / L := by linarith [add_div s 1 L]
      exact (mul_le_mul hmw hq_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hT3 : ‖PZ / (1 + PZ / (L : ℂ)) - PZ‖ ≤ M ^ 2 / L := by
      rw [show PZ / (1 + PZ / (L : ℂ)) - PZ = -(PZ ^ 2) / ((L : ℂ) * (1 + PZ / (L : ℂ))) by
          rw [eq_div_iff (mul_ne_zero (ofReal_ne_zero.mpr hL_pos.ne') h1PL_ne)]
          field_simp [h1PL_ne, hLP_ne, ofReal_ne_zero.mpr hL_pos.ne']; ring,
        norm_div, norm_neg, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hL_pos.le]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hL_pos
        (le_mul_of_one_le_right hL_pos.le h1PL_ge)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hPZ_norm 2) hL_pos.le)
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hPZ_sub)
    refine htri.trans ?_
    rw [show (s + 1) / L + M * (s + 1) / L + M ^ 2 / L + asympY⁻¹ ^ 2 * (2 * s ^ 2 + s + 2) / L =
        ((s + 1) + M * (s + 1) + M ^ 2 + asympY⁻¹ ^ 2 * (2 * s ^ 2 + s + 2)) / L by ring]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg s, sq_nonneg M, sq_nonneg asympY⁻¹, hM_pos]) hL_pos.le
  · rw [hU_eq]
    have h1 : ‖((L / 2 * (1 - w) : ℝ) : ℂ)‖ ≤ s + 1 := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      exact hL1w.trans (div_le_self (by positivity) (by linarith))
    have h2 : ‖(w : ℂ) * (PZ / (1 + PZ / (L : ℂ)))‖ ≤ M := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hw0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw1.le).trans hq_norm
    exact (norm_add_le _ _).trans (by linarith)

private lemma continuousOn_scaledU {L : ℝ} (hL : 2 ≤ L) (b : ℝ) :
    ContinuousOn (scaledU L b) (Set.Ioi 0) :=
  continuousOn_const.mul (continuousOn_const.add
    ((isSchwarzMap_rationalTheta (pow_pos (by linarith) 3) (by linarith) b
      ).differentiableOn.continuousOn.comp
      (Complex.continuous_ofReal.comp ((cont_exp_neg_div (L ^ 3)).mul continuous_const)
        ).continuousOn fun _ hs ↦ exp_mul_r_mem_ball hL (le_of_lt hs)))

private lemma norm_scaledU_le {L : ℝ} (hL : 2 ≤ L) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖scaledU L b s‖ ≤ L := by
  have hL_pos : 0 < L := by linarith
  have hth := mem_ball_zero_iff.mp ((isSchwarzMap_rationalTheta (pow_pos hL_pos 3)
    hL_pos b).mapsTo (exp_mul_r_mem_ball hL hs.le))
  have h1 : ‖(1 : ℂ) + rationalTheta (L ^ 3) L b
      (((Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ))‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  dsimp only [scaledU]; rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith

lemma integrableOn_exp_neg_smul_scaledU_sq {L : ℝ} (hL : 2 ≤ L) (b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (scaledU L b s) ^ 2) (Set.Ioi 0) volume := by
  refine ((integrableOn_exp_neg_mul_pow 0).const_mul (L ^ 2)).mono'
    ((cont_exp_neg.continuousOn.smul ((continuousOn_scaledU hL b).pow 2)
      ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, pow_zero, mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_scaledU_le hL b hs) 2)
    (Real.exp_pos _).le

private lemma continuous_approxK {L : ℝ} (hL : 2 ≤ L) : Continuous (approxK L) := by
  refine continuous_of_dominated (bound := fun s : ℝ ↦ Real.exp (-s) * L ^ 2)
    (fun b ↦ ((cont_exp_neg.continuousOn.smul ((continuousOn_scaledU hL b).pow 2)
      ).aestronglyMeasurable measurableSet_Ioi))
    (fun b ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_scaledU_le hL b hs) 2) (Real.exp_pos _).le)
    ((integrableOn_exp_neg_mul_pow 0 |>.mul_const (L ^ 2)).congr (ae_of_all _ fun s ↦ by simp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hU : Continuous (fun b : ℝ ↦ scaledU L b s) :=
    continuous_const.mul (continuous_const.add (continuous_rationalTheta_b
      (pow_pos (by linarith) 3) (by linarith) (exp_mul_r_mem_ball hL (le_of_lt hs))))
  exact (hU.pow 2).const_smul (Real.exp (-s))

lemma exists_const_norm_approxK_sub_asympJ_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 ≤ L → ∀ b ∈ Set.Icc asympB₁ asympB₂,
      ‖approxK L b - asympJ b‖ ≤ C / L := by
  set B : ℝ := max |asympB₁| |asympB₂| + 1; have hB_pos : 0 < B := by positivity
  set M : ℝ := B + asympY⁻¹; have hM_pos : 0 < M := add_pos hB_pos (inv_pos.mpr asympY_pos)
  set C₁ : ℝ := 1 + M + M ^ 2 + 2 * asympY⁻¹ ^ 2
  set C₂ : ℝ := C₁ * (2 * M + 1); have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂ * 20, by positivity, fun L hL b hb ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hb_le : |b| ≤ B := abs_le.mpr
    ⟨by linarith [hb.1, neg_le_abs asympB₁, le_max_left |asympB₁| |asympB₂|],
     by linarith [hb.2, le_abs_self asympB₂, le_max_right |asympB₁| |asympB₂|]⟩
  have hdom01 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ 0 + Real.exp (-s) * s ^ 1)
      (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_pow 0).add (integrableOn_exp_neg_mul_pow 1)
  have hdom012 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) * s ^ 0 + Real.exp (-s) * s ^ 1) +
      Real.exp (-s) * s ^ 2) (Set.Ioi 0) volume :=
    hdom01.add (integrableOn_exp_neg_mul_pow 2)
  have hdom_sum : IntegrableOn (fun s : ℝ ↦ ((Real.exp (-s) * s ^ 0 + Real.exp (-s) * s ^ 1) +
      Real.exp (-s) * s ^ 2) + Real.exp (-s) * s ^ 3) (Set.Ioi 0) volume :=
    hdom012.add (integrableOn_exp_neg_mul_pow 3)
  have hint_dom : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * (2 * C₂ * (1 + s + s ^ 2 + s ^ 3) / L))
      (Set.Ioi 0) volume :=
    (hdom_sum.const_mul (2 * C₂ / L)).congr (ae_of_all _ fun s ↦ by ring)
  rw [show approxK L b - asympJ b = ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-s) • ((scaledU L b s) ^ 2 - (asympP b (s : ℂ)) ^ 2) by
    rw [approxK, asympJ, ← integral_sub (integrableOn_exp_neg_smul_scaledU_sq hL b)
      (integrableOn_exp_neg_smul_asympP_sq b)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [smul_sub]]
  refine (norm_integral_le_of_norm_le hint_dom ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    obtain ⟨hdiff_s, hU_s⟩ := norm_scaledU_sub_asympP_le hB_pos hL hb_le hs0
    have hP_s : ‖asympP b (s : ℂ)‖ ≤ M := by
      have h1 : ‖(b : ℂ) * I‖ = |b| := by simp
      have hq := norm_asympQ_le s; rw [asympQ] at hq
      dsimp only [asympP]; exact (norm_add_le _ _).trans (by linarith)
    have hsum_s : ‖scaledU L b s + asympP b (s : ℂ)‖ ≤ (2 * M + 1) * (1 + s) := by
      have := (norm_add_le (scaledU L b s) (asympP b (s : ℂ))).trans (add_le_add hU_s hP_s)
      nlinarith [hs0.le, hM_pos]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (scaledU L b s) ^ 2 - (asympP b (s : ℂ)) ^ 2 =
        (scaledU L b s - asympP b (s : ℂ)) * (scaledU L b s + asympP b (s : ℂ)) by ring, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 := mul_le_mul (show ‖scaledU L b s - asympP b (s : ℂ)‖ ≤ C₁ * (1 + s + s ^ 2) / L from
      hdiff_s) hsum_s (norm_nonneg _) (by positivity)
    have h2 : C₁ * (1 + s + s ^ 2) / L * ((2 * M + 1) * (1 + s)) =
        C₂ * ((1 + s + s ^ 2) * (1 + s)) / L := by dsimp only [C₂]; ring
    have h3 : (1 + s + s ^ 2) * (1 + s) ≤ 2 * (1 + s + s ^ 2 + s ^ 3) := by
      nlinarith [sq_nonneg s, hs0.le]
    have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC₂_pos.le) hL_pos.le
    linarith [show C₂ * (2 * (1 + s + s ^ 2 + s ^ 3)) / L =
      2 * C₂ * (1 + s + s ^ 2 + s ^ 3) / L by ring]
  · rw [show (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * (2 * C₂ * (1 + s + s ^ 2 + s ^ 3) / L)) =
        (2 * C₂ / L) * ∫ s in Set.Ioi (0 : ℝ),
          (((Real.exp (-s) * s ^ 0 + Real.exp (-s) * s ^ 1) + Real.exp (-s) * s ^ 2) +
            Real.exp (-s) * s ^ 3) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      integral_add hdom012 (integrableOn_exp_neg_mul_pow 3),
      integral_add hdom01 (integrableOn_exp_neg_mul_pow 2),
      integral_add (integrableOn_exp_neg_mul_pow 0) (integrableOn_exp_neg_mul_pow 1)]
    simp only [pow_zero, pow_one, mul_one, integral_exp_neg_Ioi, integral_exp_neg_mul_s,
      integral_exp_neg_mul_sq, integral_exp_neg_mul_cube]; ring

end RationalSchwarzMap

/-! ### Part 5: Counterexample to unconvex Hallenbeck–Ruscheweyh for `cardioidMap` -/

section HallenbeckRuscheweyhCounterexample

/-- **Full-unit-disc counterexample to unconvex Hallenbeck–Ruscheweyh subordination for the
cardioid map** (`arXiv:2510.23560v1`, Lemma 1.2 applied to non-convex `h_c`): there exist a real
parameter `1 ≤ c` and a holomorphic function `φ` on `Metric.ball 0 1` with `φ 0 = 1` such that
`φ z + c⁻¹ * (z * deriv φ z)` is subordinate to `cardioidMap`, yet `φ` takes a value outside
`cardioidMap '' Metric.ball 0 1` and is therefore not subordinate to `cardioidMap`. -/
theorem hallenbeckRuscheweyh_cardioid_counterexample :
    ∃ (c : ℝ) (φ : ℂ → ℂ), 1 ≤ c ∧
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      φ 0 = 1 ∧
      IsSubordinate (fun z ↦ φ z + ((c : ℂ)⁻¹) * (z * deriv φ z)) cardioidMap ∧
      (∃ w ∈ φ '' Metric.ball (0 : ℂ) 1, w ∉ cardioidMap '' Metric.ball (0 : ℂ) 1) ∧
      ¬ IsSubordinate φ cardioidMap := by
  obtain ⟨C, -, hC⟩ := exists_const_norm_approxK_sub_asympJ_le
  set δ : ℝ := min (-(asympJ asympB₁).im) (asympJ asympB₂).im
  have hδ_pos : 0 < δ := lt_min (neg_pos.mpr asympJ_b₁_im_neg) asympJ_b₂_im_pos
  set L : ℝ := max 2 (max (C / δ + 1) (C / 4 + 1))
  have hL2 : 2 ≤ L := le_max_left _ _; have hL_pos : 0 < L := by linarith
  have hc_ge : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith); have hc_pos : 0 < L ^ 3 := by linarith
  have hCL_δ : C / L < δ := (div_lt_iff₀ hL_pos).mpr <| by
    have h1 : C / δ < L := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hCL_4 : C / L < 4 := (div_lt_iff₀ hL_pos).mpr <| by
    have h1 : C / 4 < L :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  set r : ℝ := 1 - 1 / L ^ 4
  obtain ⟨-, -, -, hr0, hr1⟩ := r_bounds hL2
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  let ψ : ℝ → ℂ := fun b ↦
    hallenbeckRuscheweyhTransform ((L ^ 3 : ℝ) : ℂ) (cardioidMap ∘ rationalTheta (L ^ 3) L b) r
  have hψ_eq : ∀ b : ℝ,
      ψ b = (1 / 3 : ℂ) + (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b := fun b ↦ by
    have hdiff : DifferentiableOn ℂ (cardioidMap ∘ rationalTheta (L ^ 3) L b) (Metric.ball 0 1) :=
      differentiableOn_cardioidMap.comp
        (isSchwarzMap_rationalTheta hc_pos hL_pos b).differentiableOn (mapsTo_univ _ _)
    change hallenbeckRuscheweyhTransform ((L ^ 3 : ℝ) : ℂ) _ r = _
    rw [hallenbeckRuscheweyhTransform_eq_integral (by rw [ofReal_re]; exact hc_pos) hdiff hr_ball,
      integral_pow_sub_one_eq_Ioi hc_pos
        (fun u : ℝ ↦ (cardioidMap ∘ rationalTheta (L ^ 3) L b) ((u : ℂ) * (r : ℂ)))]
    have h13 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (1 / 3 : ℂ)) (Set.Ioi 0) volume :=
      ((integrableOn_exp_neg_mul_pow 0).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s : ℝ ↦ Real.exp (-s) • (1 / 3 : ℂ) +
        (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * (Real.exp (-s) • (scaledU L b s) ^ 2)) fun s _ ↦ by
        simp only [Function.comp_apply]
        rw [cardioidMap_eq_one_third_add, ← ofReal_mul]
        dsimp only [scaledU, r]; simp only [Complex.real_smul]; push_cast
        field_simp [ofReal_ne_zero.mpr hL_pos.ne'],
      integral_add h13 ((integrableOn_exp_neg_smul_scaledU_sq hL2 b).const_mul _),
      integral_smul_const, integral_exp_neg_Ioi, one_smul, integral_const_mul]; rfl
  obtain ⟨b, -, hb_ext⟩ := exists_mem_cardioidExterior_of_approx (f := ψ)
    (by rw [show ψ = _ from funext hψ_eq]
        exact (continuous_const.add (continuous_const.mul (continuous_approxK hL2))).continuousOn)
    (scale := (3 / 2 : ℝ) * (L / 2) ^ 2) (by positivity) hCL_δ hCL_4 fun b hb ↦ by
      rw [hψ_eq b, show (((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) *
          (1 / 3 + (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b - 1 / 3) = approxK L b by
        push_cast; field_simp [ofReal_ne_zero.mpr hL_pos.ne']; ring]
      exact hC L hL2 b hb
  let θ := rationalTheta (L ^ 3) L b
  have hθ : IsSchwarzMap θ := isSchwarzMap_rationalTheta hc_pos hL_pos b
  have hdiff_h : DifferentiableOn ℂ (cardioidMap ∘ θ) (Metric.ball 0 1) :=
    differentiableOn_cardioidMap.comp hθ.differentiableOn (mapsTo_univ _ _)
  let φ := hallenbeckRuscheweyhTransform ((L ^ 3 : ℝ) : ℂ) (cardioidMap ∘ θ)
  have hμ_re : 0 ≤ (((L ^ 3 : ℝ) : ℂ)).re := by rw [ofReal_re]; exact hc_pos.le
  have hμ_ne : (((L ^ 3 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
  have hnot_mem : φ (r : ℂ) ∉ cardioidMap '' Metric.ball (0 : ℂ) 1 :=
    Set.disjoint_left.mp disjoint_cardioidExterior_image_cardioidMap hb_ext
  refine ⟨L ^ 3, φ, hc_ge, differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne hdiff_h,
    by dsimp only [φ]; rw [hallenbeckRuscheweyhTransform_zero hμ_ne, Function.comp_apply,
      hθ.map_zero, cardioidMap_zero],
    (isSubordinate_iff.mpr ⟨θ, hθ, fun _ _ ↦ rfl⟩).congr_left fun z hz ↦
      (hallenbeckRuscheweyhTransform_add_inv_mul_deriv hμ_re hμ_ne hdiff_h hz).symm,
    ⟨φ (r : ℂ), mem_image_of_mem φ hr_ball, hnot_mem⟩,
    fun hsub ↦ hnot_mem (hsub.image_subset (mem_image_of_mem φ hr_ball))⟩

end HallenbeckRuscheweyhCounterexample

end Papers.arxiv_2510_23560
