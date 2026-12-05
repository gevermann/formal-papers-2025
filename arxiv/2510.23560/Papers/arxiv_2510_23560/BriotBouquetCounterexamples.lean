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

public import Papers.arxiv_2510_23560.HallenbeckCounterexample

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Full-Unit-Disc Counterexamples to Section 3 Theorems

Formalizes genuine-carrier counterexamples on `Metric.ball (0 : ℂ) 1` to Theorems 3.1 (repaired),
3.2, and 3.3 of Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential subordinations
of analytic functions involving the Mittag-Leffler function defined in Cardioid domain"*
(`arXiv:2510.23560v1`), using only standard Lean axioms.

## Main declarations

- `theorem_3_3_unitDisc_counterexample`: refutes Theorem 3.3 on the full unit disc $\mathbb{D}$.
- `theorem_3_2_unitDisc_counterexample`: refutes Theorem 3.2 on the full unit disc $\mathbb{D}$.
- `theorem_3_1_repaired_unitDisc_counterexample`: refutes the repaired Theorem 3.1 on the full
  unit disc $\mathbb{D}$.

## Source correspondence

In `arXiv:2510.23560v1`:
- Theorem 3.1 (`\label{thm1}`, repaired hypothesis on $\mathbb{D}$):
  `theorem_3_1_repaired_unitDisc_counterexample`.
- Theorem 3.2 (unlabeled, Section 3): `theorem_3_2_unitDisc_counterexample`.
- Theorem 3.3 (`\label{thm4}`): `theorem_3_3_unitDisc_counterexample`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private lemma cont_exp_neg : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
  Real.continuous_exp.comp continuous_neg

private lemma cont_exp_neg_div (c : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-s / c)) :=
  Real.continuous_exp.comp (continuous_neg.div_const c)

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ k) (Set.Ioi 0) volume := by
  simpa using integrableOn_exp_neg_mul_pow_rate one_pos k

private lemma integral_exp_neg_Ioi : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) = 1 := by
  simpa using integral_exp_neg_Ioi_zero

private lemma integral_exp_neg_mul_s : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s = 1 := by
  have h := integral_exp_neg_mul_pow_succ 0
  simp only [zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, integral_exp_neg_Ioi] at h
  exact h

/-! ### Part 6: Bernardi counterexamples and Theorems 3.3, 3.2, and 3.1 (repaired) -/

section BernardiCounterexamples

private lemma norm_one_sub_cardioidMap_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖1 - cardioidMap z‖ ≤ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [cardioidMap_apply, show (1 : ℂ) - (1 + 4 * z / 3 + 2 * z ^ 2 / 3) =
    -(4 / 3 : ℂ) * z - (2 / 3 : ℂ) * z ^ 2 by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_neg, norm_mul, norm_pow, show ‖(4 / 3 : ℂ)‖ = (4 / 3 : ℝ) by norm_num,
    show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
  nlinarith [norm_nonneg z]

private noncomputable def bbA (L b s : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..s,
    (1 - cardioidMap (rationalTheta (L ^ 3) L b
      (((Real.exp (-τ / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ))))

private noncomputable def bbD (L b : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • Complex.exp ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s)

private noncomputable def bbPhi (L b : ℝ) : ℂ :=
  ((L ^ 3 : ℝ) : ℂ) / bbD L b - ((L ^ 3 - 1 : ℝ) : ℂ)

private lemma cube_ge_27 {L : ℝ} (hL : 3 ≤ L) : (27 : ℝ) ≤ L ^ 3 := by
  simpa only [show (3 : ℝ) ^ 3 = 27 by norm_num] using pow_le_pow_left₀ (by norm_num) hL 3

private lemma norm_bbA_le {L : ℝ} (hL : 2 ≤ L) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖bbA L b s‖ ≤ 2 * s := by
  have hL_pos : 0 < L := by linarith
  have hth := isSchwarzMap_rationalTheta (pow_pos hL_pos 3) hL_pos b
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun τ hτ ↦ ?_).trans
    (by rw [sub_zero, abs_of_nonneg hs])
  rw [Set.uIoc_of_le hs] at hτ
  exact norm_one_sub_cardioidMap_le (hth.mapsTo (exp_mul_r_mem_ball hL hτ.1.le))

private lemma re_inv_c_mul_bbA_le {L : ℝ} (hL : 3 ≤ L) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s).re ≤ s / 2 :=
  (Complex.re_le_norm _).trans <| by
    have hc : 27 ≤ L ^ 3 := cube_ge_27 hL
    have hc_pos : 0 < L ^ 3 := by linarith
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hc_pos.le]
    have h2 : (L ^ 3)⁻¹ * (2 * s) ≤ s / 2 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hc_pos two_pos]; nlinarith
    exact (mul_le_mul_of_nonneg_left (norm_bbA_le (by linarith) b hs)
      (inv_nonneg.mpr hc_pos.le)).trans h2

private lemma continuous_bbA_arg {L : ℝ} (hL : 2 ≤ L) (b : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ 1 - cardioidMap (rationalTheta (L ^ 3) L b
      (((Real.exp (-τ / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ)))) (Set.Ici 0) :=
  continuousOn_const.sub ((differentiableOn_cardioidMap.comp
    (isSchwarzMap_rationalTheta (pow_pos (by linarith) 3) (by linarith) b).differentiableOn
    (mapsTo_univ _ _)).continuousOn.comp
    (Complex.continuous_ofReal.comp ((cont_exp_neg_div (L ^ 3)).mul continuous_const)).continuousOn
    fun _ hτ ↦ exp_mul_r_mem_ball hL hτ)

private lemma hasDerivAt_bbA {L : ℝ} (hL : 2 ≤ L) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (bbA L b)
      (1 - cardioidMap (rationalTheta (L ^ 3) L b
        (((Real.exp (-s / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ)))) s := by
  have hc := continuous_bbA_arg hL b
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (by rw [Set.uIcc_of_le hs.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    ((hc.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hc.continuousAt (Ici_mem_nhds hs))

private lemma integral_exp_neg_smul_bbA {L : ℝ} (hL : 2 ≤ L) (b : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • bbA L b s =
      (2 / 3 : ℂ) - (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b := by
  have hL_pos : 0 < L := by linarith
  let g : ℝ → ℂ := fun τ ↦ 1 - cardioidMap (rationalTheta (L ^ 3) L b
    (((Real.exp (-τ / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ)))
  have hA_oi : ContinuousOn (bbA L b) (Set.Ioi 0) :=
    fun s hs ↦ (hasDerivAt_bbA hL b hs).continuousAt.continuousWithinAt
  have hA0 : ContinuousWithinAt (bbA L b) (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show bbA L b 0 = 0 by simp [bbA], tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun s : ℝ ↦ 2 * s) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ norm_bbA_le hL b hs) ?_
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ)).const_mul (2 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
  have hint_A : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • bbA L b s) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_neg_mul_pow 1).const_mul 2).mono'
      ((cont_exp_neg.continuousOn.smul hA_oi).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]
    have hle := norm_bbA_le hL b (le_of_lt hs); nlinarith [Real.exp_pos (-s)]
  have hint_g : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • g s) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_neg_mul_pow 0).const_mul 2).mono'
      ((cont_exp_neg.continuousOn.smul ((continuous_bbA_arg hL b).mono Set.Ioi_subset_Ici_self)
        ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one]
    have := norm_one_sub_cardioidMap_le ((isSchwarzMap_rationalTheta (pow_pos hL_pos 3) hL_pos b
      ).mapsTo (exp_mul_r_mem_ball hL (le_of_lt hs)))
    nlinarith [Real.exp_pos (-s)]
  let F : ℝ → ℂ := fun s ↦ -((Real.exp (-s) : ℝ) : ℂ) * bbA L b s
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-s) • bbA L b s - Real.exp (-s) • g s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((Real.exp (-t) : ℝ) : ℂ)) ((Real.exp (-s) : ℝ) : ℂ) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id' s).neg.exp
      exact ha.ofReal_comp.neg.congr_deriv (by simp)
    exact (h1.fun_mul (hasDerivAt_bbA hL b hs)).congr_deriv
      (by simp only [Complex.real_smul, g]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun s : ℝ ↦ 2 * (Real.exp (-s) * s ^ 1))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ by
        dsimp only [F]; rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have := norm_bbA_le hL b hs
        rw [show 2 * (Real.exp (-s) * s ^ 1) = Real.exp (-s) * (2 * s) by ring]
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
      (by simpa using (tendsto_exp_neg_mul_pow_atTop one_pos 1).const_mul 2)
  have hF0 : ContinuousWithinAt F (Set.Ici 0) 0 :=
    ((Complex.continuous_ofReal.comp cont_exp_neg).neg.continuousWithinAt).mul hA0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF0 hderiv (hint_A.sub hint_g) htop
  rw [integral_sub hint_A hint_g, show F 0 = 0 by simp [F, bbA], sub_zero] at hftc
  rw [sub_eq_zero.mp hftc]
  have h23 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (2 / 3 : ℂ)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s : ℝ ↦ Real.exp (-s) • (2 / 3 : ℂ) -
      (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * (Real.exp (-s) • (scaledU L b s) ^ 2)) fun s _ ↦ by
      dsimp only [g]; rw [scaledU_apply, cardioidMap_eq_one_third_add]
      simp only [Complex.real_smul]; push_cast
      field_simp [ofReal_ne_zero.mpr hL_pos.ne']; ring,
    integral_sub h23 ((integrableOn_exp_neg_smul_scaledU_sq hL b).const_mul _),
    integral_smul_const, integral_exp_neg_Ioi, one_smul, integral_const_mul, approxK_apply]

private lemma norm_bbD_sub_approx_le {L : ℝ} (hL : 3 ≤ L) (b : ℝ) :
    ‖bbD L b - (1 + (((L ^ 3 : ℝ) : ℂ))⁻¹ *
        ((2 / 3 : ℂ) - (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b))‖ ≤
      512 / L ^ 6 := by
  have hL2 : 2 ≤ L := by linarith
  have hc_ge : 27 ≤ L ^ 3 := cube_ge_27 hL; have hc_pos : 0 < L ^ 3 := by linarith
  have hA_c : ContinuousOn (bbA L b) (Set.Ioi 0) :=
    fun s hs ↦ (hasDerivAt_bbA hL2 b hs).continuousAt.continuousWithinAt
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) •
      Complex.exp ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).mono'
      ((cont_exp_neg.continuousOn.smul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_c))
        ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (re_inv_c_mul_bbA_le hL b (le_of_lt hs)))
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  have hint_1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (1 : ℂ)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_pow 0).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
  have hint_A : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s))
      (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_neg_mul_pow 1).const_mul (2 / L ^ 3)).mono'
      ((cont_exp_neg.continuousOn.smul (continuousOn_const.mul hA_c)
        ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hc_pos.le, pow_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_bbA_le hL2 b (le_of_lt hs))
      (inv_nonneg.mpr hc_pos.le)) (Real.exp_pos _).le).trans_eq (by ring)
  have hint_1A : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-s) • (1 : ℂ) + Real.exp (-s) • ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s))
      (Set.Ioi 0) volume := hint_1.add hint_A
  rw [show (1 : ℂ) = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (1 : ℂ) by
      rw [integral_smul_const, integral_exp_neg_Ioi, one_smul],
    show (((L ^ 3 : ℝ) : ℂ))⁻¹ *
        ((2 / 3 : ℂ) - (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s) by
      rw [← integral_exp_neg_smul_bbA hL2 b, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        simp only [Complex.real_smul]; ring,
    bbD, ← integral_add hint_1 hint_A, ← integral_sub hint_exp hint_1A]
  have hdom : IntegrableOn (fun s : ℝ ↦ (128 / L ^ 6) * Real.exp (-(1 / 4 : ℝ) * s))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) 0).const_mul _
  refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    change ‖Real.exp (-s) • Complex.exp ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s) -
        (Real.exp (-s) • (1 : ℂ) + Real.exp (-s) • ((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s))‖ ≤ _
    rw [← smul_add, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    set w : ℂ := (((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s
    have hw : ‖w‖ ≤ 2 * s / L ^ 3 := by
      dsimp only [w]; rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left (norm_bbA_le hL2 b hs0.le)
        (inv_nonneg.mpr hc_pos.le)).trans_eq (by ring)
    have hw_half : ‖w‖ ≤ s / 2 := hw.trans <| by rw [div_le_div_iff₀ hc_pos two_pos]; nlinarith
    have hrem : ‖Complex.exp w - (1 + w)‖ ≤ (4 / L ^ 6) * (s ^ 2 * Real.exp (s / 2)) := by
      rw [show Complex.exp w - (1 + w) = Complex.exp w - 1 - w by ring]
      exact (norm_exp_sub_one_sub_le w).trans <|
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw 2)
          (Real.exp_le_exp.mpr hw_half) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    have hexp_s2 : Real.exp (-(1 / 2 : ℝ) * s) * s ^ 2 ≤ 32 * Real.exp (-(1 / 4 : ℝ) * s) := by
      have h := exp_neg_mul_pow_le (a := 1 / 2) (by norm_num) 2 hs0.le
      rw [show (2 / (1 / 2 : ℝ)) ^ 2 * ((2 : ℕ).factorial : ℝ) = 32 by norm_num,
        show -((1 / 2 : ℝ) / 2) = -(1 / 4 : ℝ) by norm_num] at h; exact h
    have hexp_m : Real.exp (-s) * Real.exp (s / 2) = Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-s) * ‖Complex.exp w - (1 + w)‖
        ≤ Real.exp (-s) * ((4 / L ^ 6) * (s ^ 2 * Real.exp (s / 2))) :=
          mul_le_mul_of_nonneg_left hrem (Real.exp_pos _).le
      _ = (4 / L ^ 6) * (Real.exp (-(1 / 2 : ℝ) * s) * s ^ 2) := by rw [← hexp_m]; ring
      _ ≤ (4 / L ^ 6) * (32 * Real.exp (-(1 / 4 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hexp_s2 (by positivity)
      _ = (128 / L ^ 6) * Real.exp (-(1 / 4 : ℝ) * s) := by ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) 0]
    norm_num; ring

private lemma continuous_bbD {L : ℝ} (hL : 3 ≤ L) : Continuous (bbD L) := by
  have hL2 : 2 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  refine continuous_of_dominated (bound := fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s))
    (fun b ↦ ((cont_exp_neg.continuousOn.smul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (fun s hs ↦
        (hasDerivAt_bbA hL2 b hs).continuousAt.continuousWithinAt)))
      ).aestronglyMeasurable measurableSet_Ioi))
    (fun b ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (re_inv_c_mul_bbA_le hL b (le_of_lt hs)))
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
    (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hA_cont : Continuous (fun b : ℝ ↦ bbA L b s) := by
    rw [show (fun b : ℝ ↦ bbA L b s) = fun b ↦ ∫ τ in Set.Ioc (0 : ℝ) s, 1 - cardioidMap
        (rationalTheta (L ^ 3) L b (((Real.exp (-τ / L ^ 3) * (1 - 1 / L ^ 4) : ℝ) : ℂ))) from
      funext fun b ↦ by rw [bbA, intervalIntegral.integral_of_le (le_of_lt hs)]]
    refine continuous_of_dominated (bound := fun _ : ℝ ↦ (2 : ℝ))
      (fun b ↦ ((continuous_bbA_arg hL2 b).mono
        (fun (_ : ℝ) (ht : _ ∈ Set.Ioc (0 : ℝ) s) ↦ ht.1.le)).aestronglyMeasurable
        measurableSet_Ioc)
      (fun b ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact norm_one_sub_cardioidMap_le ((isSchwarzMap_rationalTheta (pow_pos hL_pos 3)
          hL_pos b).mapsTo (exp_mul_r_mem_ball hL2 hτ.1.le)))
      (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact continuous_const.sub (differentiable_cardioidMap.continuous.comp
      (continuous_rationalTheta_b (pow_pos hL_pos 3) hL_pos
        (exp_mul_r_mem_ball hL2 hτ.1.le)))
  exact (Complex.continuous_exp.comp (continuous_const.mul hA_cont)).const_smul (Real.exp (-s))

private lemma exists_bbPhi_mem_cardioidExterior :
    ∃ (L b : ℝ), 3 ≤ L ∧
      4 * (‖3 * bbPhi L b - 1‖ + 3 * (bbPhi L b).re - 1) < ‖3 * bbPhi L b - 1‖ ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_const_norm_approxK_sub_asympJ_le
  obtain ⟨MJ, hMJ⟩ :=
    (isCompact_Icc.image_of_continuousOn continuous_asympJ.continuousOn.norm).bddAbove
  set M_K : ℝ := max MJ 0 + C
  set M_X : ℝ := 1 + 3 * M_K + 512
  have hM_X_pos : 0 < M_X := by
    have : 0 ≤ M_K := add_nonneg (le_max_right MJ 0) hC_nn; dsimp only [M_X]; linarith
  set C_BB : ℝ := C + 192 + M_X ^ 2
  set δ : ℝ := min (-(asympJ asympB₁).im) (asympJ asympB₂).im
  have hδ_pos : 0 < δ := lt_min (neg_pos.mpr asympJ_b₁_im_neg) asympJ_b₂_im_pos
  set L : ℝ := max (max 3 (2 * M_X + 1)) (max (C_BB / δ + 1) (C_BB / 4 + 1))
  have hL3 : 3 ≤ L := (le_max_left 3 _).trans (le_max_left _ _)
  have hL2 : 2 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hc_ge : 27 ≤ L ^ 3 := cube_ge_27 hL3; have hc_pos : 0 < L ^ 3 := by linarith
  have hc_ne : (((L ^ 3 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
  obtain ⟨hL_le_c, -, -, -, -⟩ := r_bounds hL2
  have h2MX : 2 * M_X < L :=
    lt_of_lt_of_le (by linarith) ((le_max_right 3 _).trans (le_max_left _ _))
  have hCBB_δ : C_BB / L < δ := (div_lt_iff₀ hL_pos).mpr <| by
    have h1 : C_BB / δ < L := lt_of_lt_of_le (by linarith)
      ((le_max_left _ _).trans (le_max_right _ _))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hCBB_4 : C_BB / L < 4 := (div_lt_iff₀ hL_pos).mpr <| by
    have h1 : C_BB / 4 < L := lt_of_lt_of_le (by linarith)
      ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have happrox : ∀ b ∈ Set.Icc asympB₁ asympB₂, bbD L b ≠ 0 ∧
      ‖(((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) * (bbPhi L b - 1 / 3) - asympJ b‖ ≤ C_BB / L := by
    intro b hb
    have hK_diff := hC L hL2 b hb
    have hK_norm : ‖approxK L b‖ ≤ M_K := by
      have h1 := norm_add_le (approxK L b - asympJ b) (asympJ b); rw [sub_add_cancel] at h1
      linarith [(hMJ ⟨b, hb, rfl⟩).trans (le_max_left MJ 0),
        div_le_self hC_nn (by linarith : 1 ≤ L)]
    set E : ℂ := bbD L b - (1 + (((L ^ 3 : ℝ) : ℂ))⁻¹ *
      ((2 / 3 : ℂ) - (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b))
    have hE : ‖E‖ ≤ 512 / L ^ 6 := norm_bbD_sub_approx_le hL3 b
    set X : ℂ := (2 / 3 : ℂ) - (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b +
      ((L ^ 3 : ℝ) : ℂ) * E
    have hD_eq : bbD L b = 1 + X / ((L ^ 3 : ℝ) : ℂ) := by
      dsimp only [X, E]; field_simp [hc_ne]; ring
    have hX_norm : ‖X‖ ≤ M_X := by
      have h1 : ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) := by norm_num
      have h2 : ‖(((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b‖ ≤ 3 * M_K := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        have : (2 / L) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hL_pos).mpr hL2)
        exact mul_le_mul (by linarith) hK_norm (norm_nonneg _) (by positivity)
      have h3 : ‖((L ^ 3 : ℝ) : ℂ) * E‖ ≤ 512 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
        exact ((mul_le_mul_of_nonneg_left hE hc_pos.le).trans_eq
          (show L ^ 3 * (512 / L ^ 6) = 512 / L ^ 3 by field_simp [hL_pos.ne'])).trans
          (div_le_self (by norm_num) (by linarith))
      have htri := (norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h1.le h2)) h3)
      dsimp only [M_X]; linarith
    have hXc : ‖X / ((L ^ 3 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hc_pos.le, div_le_iff₀ hc_pos]; nlinarith
    have hD_ge : 1 / 2 ≤ ‖bbD L b‖ := by
      rw [hD_eq]; have htri := norm_sub_norm_le (1 : ℂ) (-(X / ((L ^ 3 : ℝ) : ℂ)))
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri; linarith
    have hD_ne : bbD L b ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨hD_ne, ?_⟩
    have halg : (((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) * (bbPhi L b - 1 / 3) - approxK L b =
        (((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) *
          (-((L ^ 3 : ℝ) : ℂ) * E + X ^ 2 / (((L ^ 3 : ℝ) : ℂ) * bbD L b)) := by
      have hphi : bbPhi L b - 1 / 3 = (((2 / 3 : ℝ) * (2 / L) ^ 2 : ℝ) : ℂ) * approxK L b -
          ((L ^ 3 : ℝ) : ℂ) * E + X ^ 2 / (((L ^ 3 : ℝ) : ℂ) * bbD L b) := by
        rw [bbPhi, hD_eq]
        have hden : (1 : ℂ) + X / ((L ^ 3 : ℝ) : ℂ) ≠ 0 := hD_eq ▸ hD_ne
        have hcX_ne : ((L ^ 3 : ℝ) : ℂ) + X ≠ 0 := fun h0 ↦ hden <| by
          rw [show (1 : ℂ) + X / ((L ^ 3 : ℝ) : ℂ) = (((L ^ 3 : ℝ) : ℂ) + X) / ((L ^ 3 : ℝ) : ℂ) by
            field_simp [hc_ne], h0, zero_div]
        have h1 : ((L ^ 3 : ℝ) : ℂ) / (1 + X / ((L ^ 3 : ℝ) : ℂ)) - ((L ^ 3 - 1 : ℝ) : ℂ) -
            1 / 3 =
              (2 / 3 : ℂ) - X + X ^ 2 / (((L ^ 3 : ℝ) : ℂ) * (1 + X / ((L ^ 3 : ℝ) : ℂ))) := by
          rw [show ((L ^ 3 - 1 : ℝ) : ℂ) = ((L ^ 3 : ℝ) : ℂ) - 1 by push_cast; ring]
          field_simp [hc_ne, hden, hcX_ne]; ring
        rw [h1]; dsimp only [X]; ring
      rw [hphi]; push_cast; field_simp [ofReal_ne_zero.mpr hL_pos.ne']; ring
    have herr_K : ‖(((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) * (bbPhi L b - 1 / 3) - approxK L b‖ ≤
        (192 + M_X ^ 2) / L := by
      rw [halg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have hE_t : ‖-((L ^ 3 : ℝ) : ℂ) * E‖ ≤ 512 / L ^ 3 := by
        rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hc_pos.le]
        exact (mul_le_mul_of_nonneg_left hE hc_pos.le).trans_eq (by field_simp [hL_pos.ne'])
      have hX_t : ‖X ^ 2 / (((L ^ 3 : ℝ) : ℂ) * bbD L b)‖ ≤ 2 * M_X ^ 2 / L ^ 3 := by
        rw [norm_div, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
        have h1 : ‖X‖ ^ 2 / (L ^ 3 * ‖bbD L b‖) ≤ ‖X‖ ^ 2 / (L ^ 3 * (1 / 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have h2 : ‖X‖ ^ 2 / (L ^ 3 * (1 / 2)) ≤ M_X ^ 2 / (L ^ 3 * (1 / 2)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hX_norm 2) (by positivity)
        exact (h1.trans h2).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hE_t hX_t))
        (by positivity : 0 ≤ (3 / 2 : ℝ) * (L / 2) ^ 2)
      have hcalc : (3 / 2 : ℝ) * (L / 2) ^ 2 * (512 / L ^ 3 + 2 * M_X ^ 2 / L ^ 3) =
          (192 + (3 / 4 : ℝ) * M_X ^ 2) / L := by field_simp [hL_pos.ne']; ring
      have hle : (192 + (3 / 4 : ℝ) * M_X ^ 2) / L ≤ (192 + M_X ^ 2) / L :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M_X]) hL_pos.le
      linarith
    have htri := norm_add_le
      ((((3 / 2 : ℝ) * (L / 2) ^ 2 : ℝ) : ℂ) * (bbPhi L b - 1 / 3) - approxK L b)
      (approxK L b - asympJ b)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans (by
      linarith [show C_BB / L = C / L + (192 + M_X ^ 2) / L by dsimp only [C_BB]; ring])
  obtain ⟨b, -, hb_ext⟩ := exists_mem_cardioidExterior_of_approx (f := bbPhi L)
    ((continuousOn_const.div (continuous_bbD hL3).continuousOn fun b hb ↦ (happrox b hb).1).sub
      continuousOn_const) (scale := (3 / 2 : ℝ) * (L / 2) ^ 2) (by positivity) hCBB_δ hCBB_4
    fun b hb ↦ (happrox b hb).2
  exact ⟨L, b, hL3, hb_ext⟩

private lemma exists_poly_bernardi_cardioid_counterexample :
    ∃ (σ : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 ≤ σ ∧ 1 ≤ N ∧ a 0 = 1 ∧
      let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
      IsCardioidStarlike P ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (bernardiOp (σ : ℂ) P) 0 z ≠ 0) ∧
      ¬ IsSubordinate (logDerivNormalized (bernardiOp (σ : ℂ) P)) cardioidMap := by
  obtain ⟨L, b, hL3, hExt⟩ := exists_bbPhi_mem_cardioidExterior
  have hL2 : 2 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  set c : ℝ := L ^ 3; have hc_ge : 27 ≤ c := cube_ge_27 hL3; have hc_pos : 0 < c := by linarith
  set σ : ℝ := c - 1; have hσ_nn : 0 ≤ σ := by dsimp only [σ]; linarith
  have hσ_gt : -1 < ((σ : ℂ)).re := by rw [ofReal_re]; linarith
  set r : ℝ := 1 - 1 / L ^ 4; obtain ⟨-, -, -, hr0, hr1⟩ := r_bounds hL2
  set ρ : ℝ := Real.sqrt r; have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr0
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr0.le
  have hρ_lt : ρ < 1 := by nlinarith [Real.sqrt_nonneg r]
  have hR_gt : 1 < ρ⁻¹ := one_lt_inv₀ hρ_pos |>.mpr hρ_lt
  have hρ_ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ_pos.ne'
  let θ := rationalTheta c L b
  have hθ : IsSchwarzMap θ := isSchwarzMap_rationalTheta hc_pos hL_pos b
  let h : ℂ → ℂ := fun w ↦ cardioidMap (θ ((ρ : ℂ) * w))
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 ρ⁻¹) :=
    differentiableOn_cardioidMap.comp (hθ.differentiableOn.comp
      (differentiableOn_id.const_mul (ρ : ℂ)) fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hρ_pos).trans_eq
          (mul_inv_cancel₀ hρ_pos.ne')) (mapsTo_univ _ _)
  have hh0 : h 0 = 1 := by simp [h, hθ.map_zero]
  let ψ : ℂ → ℂ := dslope (fun w ↦ h w - 1) 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 ρ⁻¹) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hρ_pos)))).mpr
      (hh_diff.sub (differentiableOn_const 1))
  let ψR : ℂ → ℂ := fun u ↦ ψ (((ρ⁻¹ : ℝ) : ℂ) * u)
  have hψR_diff : DifferentiableOn ℂ ψR (Metric.ball 0 1) :=
    hψ_diff.comp (differentiableOn_id.const_mul ((ρ⁻¹ : ℝ) : ℂ)) fun u hu ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have h1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (inv_pos.mpr hρ_pos)
      rwa [mul_one] at h1
  let H : ℂ → ℂ := bernardiOp 0 (fun u ↦ u * ψR u)
  have huψR_diff : DifferentiableOn ℂ (fun u ↦ u * ψR u) (Metric.ball 0 1) :=
    differentiableOn_id.mul hψR_diff
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    differentiableOn_bernardiOp (by simp) huψR_diff
  have hH_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv H u = ψR u := fun u hu ↦ by
    have hmul : ∀ w ∈ Metric.ball (0 : ℂ) 1, w * deriv H w = w * ψR w := fun w hw ↦ by
      have hm := mul_deriv_bernardiOp_eq (σ := (0 : ℂ)) (by simp) huψR_diff (by simp) hw
      simpa [H] using hm
    by_cases hu0 : u = 0
    · subst hu0; let seq : ℕ → ℂ := fun n ↦ (((n : ℝ) + 2)⁻¹ : ℝ)
      have hmem : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have htend : Tendsto seq atTop (𝓝 (0 : ℂ)) :=
        ((continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).congr fun _ ↦ rfl
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      exact tendsto_nhds_unique
        (((hH_diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
          ).tendsto.comp htend)
        (((hψR_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp htend).congr
          fun n ↦ (mul_left_cancel₀ (ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))
            (hmul (seq n) (hmem n))).symm)
    · exact mul_left_cancel₀ hu0 (hmul u hu)
  let G : ℂ → ℂ := fun z ↦ ((ρ⁻¹ : ℝ) : ℂ) * H ((ρ : ℂ) * z)
  have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) ρ⁻¹, HasDerivAt G (ψ z) z := fun z hz ↦ by
    have hρz : (ρ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ_pos).trans_eq
        (mul_inv_cancel₀ hρ_pos.ne')
    refine (((hH_diff.differentiableAt (isOpen_ball.mem_nhds hρz)).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id' z).const_mul (ρ : ℂ))).const_mul
        ((ρ⁻¹ : ℝ) : ℂ)).congr_deriv ?_
    rw [hH_deriv _ hρz]; dsimp only [ψR]
    rw [show ((ρ⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * z) = z by
        rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hρ_pos.ne', ofReal_one, one_mul],
      mul_comm (ψ z), ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hρ_pos.ne', ofReal_one, one_mul]
  let q : ℂ → ℂ := fun z ↦ Complex.exp (G z)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 ρ⁻¹) :=
    fun z hz ↦ (hG_deriv z hz).cexp.differentiableAt.differentiableWithinAt
  have hq0 : q 0 = 1 := by simp [q, G, H, bernardiOp_zero]
  have hq_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q z ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hq_img : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      1 + z * deriv q z / q z ∈ cardioidMap '' Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have hzR : z ∈ Metric.ball (0 : ℂ) ρ⁻¹ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR_gt)
    have hqd : deriv q z = ψ z * q z := by simpa [mul_comm] using (hG_deriv z hzR).cexp.deriv
    have hmul : z * ψ z = h z - 1 := by simpa [ψ, hh0] using sub_smul_dslope (fun v ↦ h v - 1) 0 z
    have hne : q z ≠ 0 := Complex.exp_ne_zero (G z)
    rw [hqd, show 1 + z * (ψ z * q z) / q z = 1 + z * ψ z by field_simp [hne], hmul, add_sub_cancel]
    refine mem_image_of_mem cardioidMap (hθ.mapsTo ?_)
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact (mul_le_of_le_one_right hρ_pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt hρ_lt
  have hq_ratio : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      q ((u : ℂ) * z) / q z = Complex.exp (∫ t in u..1, (1 - h ((t : ℂ) * z)) / (t : ℂ)) := by
    intro z hz u hu
    have hftc : G z - G ((u : ℂ) * z) = ∫ t in u..1, (h ((t : ℂ) * z) - 1) / (t : ℂ) := by
      have hd : ∀ t ∈ Set.uIcc u (1 : ℝ),
          HasDerivAt (fun s : ℝ ↦ G ((s : ℂ) * z)) ((h ((t : ℂ) * z) - 1) / (t : ℂ)) t := by
        intro t ht; rw [Set.uIcc_of_le hu.2] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hu.1 ht.1
        have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) ρ⁻¹ := by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
          exact ((mul_le_of_le_one_left (norm_nonneg z) ht.2).trans
            (mem_closedBall_zero_iff.mp hz)).trans_lt hR_gt
        refine ((hG_deriv _ htz).scomp t
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)).congr_deriv ?_
        have hmul : ((t : ℂ) * z) * ψ ((t : ℂ) * z) = h ((t : ℂ) * z) - 1 := by
          simpa [ψ, hh0] using sub_smul_dslope (fun v ↦ h v - 1) 0 ((t : ℂ) * z)
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
        rw [smul_eq_mul, eq_div_iff ht_ne]
        simp only [Complex.ofRealCLM_apply, ofReal_one, one_mul]; linear_combination hmul
      have hcont : ContinuousOn (fun t : ℝ ↦ (h ((t : ℂ) * z) - 1) / (t : ℂ)) (Set.uIcc u 1) := by
        rw [Set.uIcc_of_le hu.2]
        refine ((hh_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ ?_).sub
          continuousOn_const).div Complex.continuous_ofReal.continuousOn fun t ht ↦
          ofReal_ne_zero.mpr (lt_of_lt_of_le hu.1 ht.1).ne'
        change (t : ℂ) * z ∈ Metric.ball (0 : ℂ) ρ⁻¹
        rw [mem_ball_zero_iff, norm_mul, norm_real,
          Real.norm_of_nonneg (lt_of_lt_of_le hu.1 ht.1).le]
        exact ((mul_le_of_le_one_left (norm_nonneg z) ht.2).trans
          (mem_closedBall_zero_iff.mp hz)).trans_lt hR_gt
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable).symm
    rw [show q ((u : ℂ) * z) / q z = Complex.exp (-(G z - G ((u : ℂ) * z))) by
        dsimp only [q]; rw [← Complex.exp_sub]; congr 1; ring,
      hftc, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  let Dq : ℂ → ℂ := fun z ↦ (c : ℂ) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((σ : ℂ)) * q ((u : ℂ) * z)
  have hDq_div : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Dq z / q z =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (q ((Real.exp (-s / c) : ℂ) * z) / q z) :=
    fun z _ ↦ by
      dsimp only [Dq]
      rw [show (c : ℂ) * (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (σ : ℂ) * q ((u : ℂ) * z)) / q z =
        (c : ℂ) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * (q ((u : ℂ) * z) / q z) by
          rw [mul_div_assoc, ← intervalIntegral.integral_div]; congr 1
          exact intervalIntegral.integral_congr fun _ _ ↦ by
            simp only [σ, ofReal_sub, ofReal_one]; ring,
        integral_pow_sub_one_eq_Ioi hc_pos fun u ↦ q ((u : ℂ) * z) / q z]
  have hDq_ratio_ge : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (1 / 2 : ℝ) * ‖q z‖ ≤ ‖Dq z‖ := by
    intro z hz
    have hcont_r : ContinuousOn (fun s : ℝ ↦ q ((Real.exp (-s / c) : ℂ) * z) / q z) (Set.Ioi 0) :=
      (hq_diff.continuousOn.comp ((Complex.continuous_ofReal.comp (cont_exp_neg_div c)).mul
        continuous_const).continuousOn fun s hs ↦ by
          change (Real.exp (-s / c) : ℂ) * z ∈ Metric.ball (0 : ℂ) ρ⁻¹
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have he : Real.exp (-s / c) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (by linarith [show 0 < s from hs]) hc_pos.le)
          exact ((mul_le_of_le_one_left (norm_nonneg z) he).trans
            (mem_closedBall_zero_iff.mp hz)).trans_lt hR_gt).div_const _
    have hpt : ∀ s : ℝ, 0 < s →
        Real.exp (-s) * ‖q ((Real.exp (-s / c) : ℂ) * z) / q z - 1‖ ≤
          (2 / c) * (Real.exp (-(1 / 2 : ℝ) * s) * s) := fun s hs ↦ by
      have hu : Real.exp (-s / c) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le)⟩
      rw [hq_ratio z hz _ hu]
      set W : ℂ := ∫ t in (Real.exp (-s / c))..1, (1 - h ((t : ℂ) * z)) / (t : ℂ)
      have hW_le : ‖W‖ ≤ 2 * s / c := by
        have hint : IntervalIntegrable (fun t : ℝ ↦ 2 / t) volume (Real.exp (-s / c)) 1 :=
          (continuousOn_const.div continuousOn_id fun t ht ↦ by
            rw [Set.uIcc_of_le hu.2] at ht; exact (lt_of_lt_of_le hu.1 ht.1).ne').intervalIntegrable
        refine (intervalIntegral.norm_integral_le_of_norm_le hu.2 (ae_of_all _ fun t ht ↦ by
          have ht0 : 0 < t := lt_of_lt_of_le hu.1 ht.1.le
          change ‖(1 - h ((t : ℂ) * z)) / (t : ℂ)‖ ≤ 2 / t
          rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le]
          have hρtz : (ρ : ℂ) * ((t : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_real, norm_real,
              Real.norm_of_nonneg hρ_pos.le, Real.norm_of_nonneg ht0.le]
            have := (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans
              (mem_closedBall_zero_iff.mp hz)
            nlinarith
          exact div_le_div_of_nonneg_right (norm_one_sub_cardioidMap_le (hθ.mapsTo hρtz)) ht0.le)
          hint).trans_eq ?_
        rw [show (fun t : ℝ ↦ (2 : ℝ) / t) = fun t ↦ 2 * t⁻¹ by ext t; ring,
          intervalIntegral.integral_const_mul, integral_inv_of_pos hu.1 one_pos, one_div,
          Real.log_inv, Real.log_exp]; ring
      have hW_half : ‖W‖ ≤ s / 2 := hW_le.trans <| by rw [div_le_div_iff₀ hc_pos two_pos]; nlinarith
      have hexp_m : Real.exp (-s) * Real.exp (s / 2) = Real.exp (-(1 / 2 : ℝ) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left ((norm_exp_sub_one_le W).trans
        (mul_le_mul hW_le (Real.exp_le_exp.mpr hW_half) (Real.exp_pos _).le (by positivity)))
        (Real.exp_pos _).le).trans_eq (by rw [← hexp_m]; ring)
    have hdom : IntegrableOn (fun s : ℝ ↦ (2 / c) * (Real.exp (-(1 / 2 : ℝ) * s) * s))
        (Set.Ioi 0) volume :=
      ((integrableOn_exp_neg_mul_pow_rate (a := 1 / 2) (by norm_num) 1).const_mul (2 / c)).congr
        (ae_of_all _ fun _ ↦ by simp)
    have hint_1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (1 : ℂ)) (Set.Ioi 0) volume :=
      ((integrableOn_exp_neg_mul_pow 0).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi).smul_const _
    have hint_sub : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-s) • (q ((Real.exp (-s / c) : ℂ) * z) / q z - 1))
        (Set.Ioi 0) volume :=
      hdom.mono' ((cont_exp_neg.continuousOn.smul (hcont_r.sub continuousOn_const)
        ).aestronglyMeasurable measurableSet_Ioi) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt s hs
    have hint_r : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • (q ((Real.exp (-s / c) : ℂ) * z) / q z))
        (Set.Ioi 0) volume :=
      (hint_sub.add hint_1).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply, ← smul_add, sub_add_cancel]) measurableSet_Ioi
    have hdiff_le : ‖Dq z / q z - 1‖ ≤ 8 / c := by
      rw [hDq_div z hz, show (1 : ℂ) = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • (1 : ℂ) by
          rw [integral_smul_const, integral_exp_neg_Ioi, one_smul], ← integral_sub hint_r hint_1]
      refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change ‖Real.exp (-s) • (q ((Real.exp (-s / c) : ℂ) * z) / q z) -
          Real.exp (-s) • (1 : ℂ)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt s hs
      · rw [integral_const_mul]
        have hval : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) * s = 4 := by
          have hcov := integral_comp_mul_left_Ioi (g := fun t : ℝ ↦ Real.exp (-t) * t)
            (a := 0) (b := (1 / 2 : ℝ)) (by norm_num)
          simp only [mul_zero, smul_eq_mul, integral_exp_neg_mul_s] at hcov
          rw [show (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) * s) =
              2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 * s)) * (1 / 2 * s) by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
              rw [show -(1 / 2 : ℝ) * s = -(1 / 2 * s) by ring]; ring, hcov]
          norm_num
        rw [hval]; ring
    have htri := norm_sub_norm_le (1 : ℂ) (1 - Dq z / q z)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    have h8c : 8 / c ≤ 1 / 2 := by rw [div_le_div_iff₀ hc_pos two_pos]; linarith
    have hge : 1 / 2 ≤ ‖Dq z / q z‖ := by linarith
    rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr (hq_ne z hz))] at hge
  have hDq_rho : Dq (ρ : ℂ) / q (ρ : ℂ) = bbD L b := by
    have hρ_cb : (ρ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt.le
    rw [hDq_div (ρ : ℂ) hρ_cb]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hu : Real.exp (-s / c) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le)⟩
    rw [hq_ratio (ρ : ℂ) hρ_cb _ hu]; congr 2
    let φ : ℝ → ℂ := fun t ↦ (1 - cardioidMap (θ (((t * r : ℝ) : ℂ)))) / (t : ℂ)
    have hφ_eq : ∀ t : ℝ, (1 - h ((t : ℂ) * (ρ : ℂ))) / (t : ℂ) = φ t := fun t ↦ by
      dsimp only [h, φ]; congr 3
      rw [← mul_assoc, mul_comm (ρ : ℂ), mul_assoc, ← ofReal_mul, ← ofReal_mul, ← sq, hρ_sq]
    simp_rw [hφ_eq]
    have hcov := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := s)
      (f := fun τ : ℝ ↦ Real.exp (-τ / c)) (f' := fun τ : ℝ ↦ -(1 / c) * Real.exp (-τ / c))
      (g := φ)
      (fun τ _ ↦ ((by simpa [div_eq_mul_inv] using (hasDerivAt_id' τ).neg.div_const c :
        HasDerivAt (fun x ↦ -x / c) _ τ).exp.congr_deriv (by ring)))
      (continuous_const.mul (cont_exp_neg_div c)).continuousOn
      (by
        have hcφ : ContinuousOn φ (Set.Ioc 0 1) :=
          (continuousOn_const.sub ((differentiableOn_cardioidMap.comp hθ.differentiableOn
            (mapsTo_univ _ _)).continuousOn.comp
            (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn
            fun t ht ↦ by
              change (((t * r : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) 1
              rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (mul_nonneg ht.1.le hr0.le)]
              nlinarith [ht.2])).div
            Complex.continuous_ofReal.continuousOn fun _ ht ↦ ofReal_ne_zero.mpr ht.1.ne'
        refine hcφ.mono ?_; rintro _ ⟨τ, hτ, rfl⟩; rw [Set.uIcc_of_le hs0.le] at hτ
        exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) hc_pos.le)⟩)
    simp only [neg_zero, zero_div, Real.exp_zero, Function.comp_apply] at hcov
    rw [intervalIntegral.integral_symm (Real.exp (-s / c)) 1] at hcov
    have hlhs : (∫ τ in (0 : ℝ)..s, (-(1 / c) * Real.exp (-τ / c)) • φ (Real.exp (-τ / c))) =
        -((((L ^ 3 : ℝ) : ℂ))⁻¹ * bbA L b s) := by
      rw [bbA, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [φ, θ, c, r]; rw [Complex.real_smul]
      have he_ne : (Real.exp (-τ / L ^ 3) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      push_cast; field_simp [he_ne]
    rw [hlhs] at hcov; exact neg_inj.mp hcov.symm
  obtain ⟨ha0, hsum_a, hQ_err, -, hev_star⟩ :=
    taylor_truncation_of_differentiableOn_ball hR_gt hq_diff hq0 hq_ne hq_img
  set a : ℕ → ℂ := fun n ↦ taylorCoeffZero (fun w ↦ q (((ρ⁻¹ : ℝ) : ℂ) * w)) n / ((ρ⁻¹ : ℝ) : ℂ) ^ n
  let P : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) ρ⁻¹ := fun _ hw ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR_gt)
  obtain ⟨z₀, hz₀, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (hq_diff.mono hcb_sub).continuousOn.norm
  set δq : ℝ := ‖q z₀‖; have hδq_pos : 0 < δq := norm_pos_iff.mpr (hq_ne z₀ hz₀)
  have hDq_err : ∀ N : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖dslope (bernardiOp (σ : ℂ) (P N)) 0 z - Dq z‖ ≤ ∑' k : ℕ, ‖a (k + N)‖ := by
    intro N z hz
    have hP_diff : DifferentiableOn ℂ (P N) (Metric.ball 0 1) :=
      (Differentiable.fun_sum fun n _ ↦
        (differentiable_pow (n + 1)).const_mul (a n)).differentiableOn
    have hσ1 : (σ : ℂ) + 1 = (c : ℂ) := by simp [σ]
    have hd_eq : dslope (bernardiOp (σ : ℂ) (P N)) 0 z =
        (c : ℂ) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (σ : ℂ) * dslope (P N) 0 ((u : ℂ) * z) := by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same]
        have h1 := taylorCoeffZero_bernardiOp_succ hσ_gt hP_diff 0
        rw [zero_add, taylorCoeffZero_one, taylorCoeffZero_one, Nat.cast_zero, add_zero, hσ1,
          div_self (ofReal_ne_zero.mpr hc_pos.ne'), one_mul] at h1
        rw [h1, ← dslope_same (P N) 0]; simp only [mul_zero]
        rw [intervalIntegral.integral_mul_const, integral_cpow (Or.inl hσ_gt), ofReal_one, one_cpow,
          ofReal_zero, hσ1, Complex.zero_cpow (ofReal_ne_zero.mpr hc_pos.ne'), sub_zero]
        field_simp [ofReal_ne_zero.mpr hc_pos.ne']
      · rw [dslope_of_ne _ hz0, slope_def_field, bernardiOp_zero, sub_zero, sub_zero,
          bernardiOp_apply, hσ1]; field_simp [hz0]
    rw [hd_eq]; dsimp only [Dq]; rw [← mul_sub]
    have hP_c : ContinuousOn (fun u : ℝ ↦ dslope (P N) 0 ((u : ℂ) * z)) (Set.Icc 0 1) := by
      rw [dslope_poly_sum_eq]
      have hpoly : Differentiable ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.range N, a n * w ^ n) :=
        Differentiable.fun_sum fun n _ ↦ (differentiable_pow n).const_mul (a n)
      exact (hpoly.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hq_c : ContinuousOn (fun u : ℝ ↦ q ((u : ℂ) * z)) (Set.Icc 0 1) :=
      (hq_diff.mono hcb_sub).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn fun u hu ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1]
          exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans (mem_ball_zero_iff.mp hz).le
    rw [show (σ : ℂ) = (c : ℂ) - 1 by simp [σ],
      ← intervalIntegral.integral_sub (intervalIntegrable_cpow_sub_one_mul hc_pos hP_c)
        (intervalIntegrable_cpow_sub_one_mul hc_pos hq_c),
      norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
    have hdom := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u : ℝ ↦ (u : ℂ) ^ ((c : ℂ) - 1) * dslope (P N) 0 ((u : ℂ) * z) -
        (u : ℂ) ^ ((c : ℂ) - 1) * q ((u : ℂ) * z))
      (g := fun u : ℝ ↦ u ^ (c - 1) * ∑' k : ℕ, ‖a (k + N)‖)
      zero_le_one (ae_of_all _ fun u hu ↦ by
        rw [← mul_sub, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, ofReal_re,
          one_re]
        have huz : (u : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans (mem_ball_zero_iff.mp hz).le
        exact mul_le_mul_of_nonneg_left (hQ_err N _ huz) (Real.rpow_nonneg hu.1.le _))
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).mul_const _)
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < c - 1)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, sub_add_cancel] at hdom
    exact (mul_le_mul_of_nonneg_left hdom hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρ_lt
  have hDq_rho_ne : Dq (ρ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr
      (hq_ne (ρ : ℂ) (ball_subset_closedBall hρ_ball))))
      (hDq_ratio_ge _ (ball_subset_closedBall hρ_ball)))
  have htail0 := tendsto_tail_tsum_zero hsum_a
  have hP_tend : Tendsto (fun N : ℕ ↦ dslope (P N) 0 (ρ : ℂ)) atTop (𝓝 (q (ρ : ℂ))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ hQ_err N (ρ : ℂ) (ball_subset_closedBall hρ_ball)) htail0
  have hDq_tend : Tendsto (fun N : ℕ ↦ dslope (bernardiOp (σ : ℂ) (P N)) 0 (ρ : ℂ))
      atTop (𝓝 (Dq (ρ : ℂ))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ hDq_err N (ρ : ℂ) hρ_ball) htail0
  have hphi_tend : Tendsto (fun N : ℕ ↦ (c : ℂ) * dslope (P N) 0 (ρ : ℂ) /
      dslope (bernardiOp (σ : ℂ) (P N)) 0 (ρ : ℂ) - (σ : ℂ)) atTop (𝓝 (bbPhi L b)) := by
    rw [show bbPhi L b = (c : ℂ) * q (ρ : ℂ) / Dq (ρ : ℂ) - (σ : ℂ) by
      rw [bbPhi, ← hDq_rho]; simp only [σ, c, ofReal_sub, ofReal_one]
      field_simp [hDq_rho_ne, hq_ne (ρ : ℂ) (ball_subset_closedBall hρ_ball)]]
    exact ((tendsto_const_nhds.mul hP_tend).div hDq_tend hDq_rho_ne).sub tendsto_const_nhds
  obtain ⟨N, hN1, hP_star, htail_lt, hN_ext⟩ := (eventually_ge_atTop 1 |>.and (hev_star.and
    ((htail0.eventually (gt_mem_nhds (show 0 < δq / 4 by positivity))).and
      (hphi_tend.eventually (isOpen_cardioidExterior.mem_nhds hExt))))).exists
  have hB_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (bernardiOp (σ : ℂ) (P N)) 0 z ≠ 0 := by
    intro z hz
    have h2 : δq / 2 ≤ ‖Dq z‖ :=
      (show δq / 2 ≤ (1 / 2 : ℝ) * ‖q z‖ by
        linarith [show δq ≤ ‖q z‖ from hz₀_min (ball_subset_closedBall hz)]).trans
        (hDq_ratio_ge z (ball_subset_closedBall hz))
    have htri := norm_sub_norm_le (Dq z) (dslope (bernardiOp (σ : ℂ) (P N)) 0 z)
    rw [norm_sub_rev] at htri; exact norm_pos_iff.mp (by linarith [hDq_err N z hz])
  refine ⟨σ, N, a, hσ_nn, hN1, ha0, hP_star, hB_ne, fun hsub ↦ ?_⟩
  have hP_norm : IsNormalizedAnalytic (P N) :=
    (isMaMindaStarlike_iff.mp (isCardioidStarlike_iff.mp hP_star)).1
  have hB_norm := isNormalizedAnalytic_bernardiOp hσ_gt hP_norm
  have hlog_eq : logDerivNormalized (bernardiOp (σ : ℂ) (P N)) (ρ : ℂ) =
      (c : ℂ) * dslope (P N) 0 (ρ : ℂ) / dslope (bernardiOp (σ : ℂ) (P N)) 0 (ρ : ℂ) - (σ : ℂ) := by
    rw [logDerivNormalized_eq_mul_deriv_div
        (hB_norm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hρ_ball))
        hB_norm.map_zero hρ_ne ((forall_dslope_ne_zero_iff hB_norm).mp hB_ne (ρ : ℂ) hρ_ball hρ_ne),
      mul_deriv_bernardiOp_eq hσ_gt hP_norm.differentiableOn hP_norm.map_zero hρ_ball,
      hP_norm.eq_mul_dslope (ρ : ℂ), hB_norm.eq_mul_dslope (ρ : ℂ),
      show (σ : ℂ) + 1 = (c : ℂ) by simp [σ]]
    field_simp [hρ_ne, hB_ne (ρ : ℂ) hρ_ball]
  have hmem := hsub.image_subset (mem_image_of_mem _ hρ_ball); rw [hlog_eq] at hmem
  exact Set.disjoint_left.mp disjoint_cardioidExterior_image_cardioidMap hN_ext hmem

/-- **Full-unit-disc counterexample to Theorem 3.3** (`arXiv:2510.23560v1`, `\label{thm4}`):
for every real `α, β, γ > 0`, there exist `0 ≤ σ` and `f ∈ S^γ_{α,β}(h_c)` such that
`mittagLefflerOp α β γ (bernardiOp σ f)` is nonvanishing on `Metric.ball 0 1 \ {0}` and
`Re(1 + 4z/3 + 2z^2/3 + σ) > 0` on `Metric.ball 0 1`, yet `bernardiOp σ f ∉ S^γ_{α,β}(h_c)`. -/
theorem theorem_3_3_unitDisc_counterexample {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (σ : ℝ) (f : ℂ → ℂ), 0 ≤ σ ∧
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) (bernardiOp (σ : ℂ) f) z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + 4 * z / 3 + 2 * z ^ 2 / 3 + (σ : ℂ)).re) ∧
      ¬ IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) (bernardiOp (σ : ℂ) f) := by
  obtain ⟨σ, N, a, hσ, hN, ha0, hP_star, hB_ne, hnot_sub⟩ :=
    exists_poly_bernardi_cardioid_counterexample
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ)) (by simpa using hα) (by simpa using hβ) (by simpa using hγ) hN a ha0
  have hml_eq : mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f = P := funext hf_eq
  have hσ_gt : -1 < ((σ : ℂ)).re := by rw [ofReal_re]; linarith
  have hcomm : Set.EqOn (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) (bernardiOp (σ : ℂ) f))
      (bernardiOp (σ : ℂ) P) (Metric.ball 0 1) := by
    rw [← hml_eq]; exact mittagLefflerOp_bernardiOp_eqOn (by simpa using hα) (β : ℂ) (γ : ℂ) hσ_gt
      hf_norm.differentiableOn
  refine ⟨σ, f, hσ, ?_, fun z hz hz0 ↦ ?_, fun z hz ↦ ?_, fun hmem ↦ ?_⟩
  · rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike
      (by simpa using hα) (by simpa using hβ) (γ : ℂ), hml_eq]
    exact ⟨hf_norm, hP_star⟩
  · rw [hcomm hz]
    exact (forall_dslope_ne_zero_iff (isNormalizedAnalytic_bernardiOp hσ_gt
      (isMaMindaStarlike_iff.mp (isCardioidStarlike_iff.mp hP_star)).1)).mp hB_ne z hz hz0
  · rw [show 1 + 4 * z / 3 + 2 * z ^ 2 / 3 + (σ : ℂ) = cardioidMap z + (σ : ℂ) by
      rw [cardioidMap_apply], add_re, ofReal_re]; linarith [re_cardioidMap_pos hz]
  · exact hnot_sub ((isCardioidMittagLefflerStarlike_iff.mp hmem).2.2.congr_left
      (logDerivNormalized_congr_ball hcomm))

/-- **Full-unit-disc counterexample to Theorem 3.2** (`arXiv:2510.23560v1`, unlabeled, Section 3):
for every real `α, γ > 0`, there exist `β > 0` with `1 ≤ β / α` and `f ∈ S^γ_{α,β}(h_c)` such that
`mittagLefflerOp α (β + 1) γ f` is nonvanishing on `Metric.ball 0 1 \ {0}` and
`Re(4z/3 + 2z^2/3 + β/α) > 0` on `Metric.ball 0 1`, yet
`logDerivNormalized (mittagLefflerOp α (β + 1) γ f)` is not subordinate to `cardioidMap`. -/
theorem theorem_3_2_unitDisc_counterexample {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ (β : ℝ) (f : ℂ → ℂ), 0 < β ∧ 1 ≤ β / α ∧
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) (γ : ℂ) f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (4 * z / 3 + 2 * z ^ 2 / 3 + (β : ℂ) / (α : ℂ)).re) ∧
      ¬ IsSubordinate (logDerivNormalized (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) (γ : ℂ) f))
          cardioidMap := by
  obtain ⟨σ, N, a, hσ, hN, ha0, hP_star, hB_ne, hnot_sub⟩ :=
    exists_poly_bernardi_cardioid_counterexample
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
  set β : ℝ := α * (σ + 1); have hβ_pos : 0 < β := mul_pos hα (by linarith)
  have hβα_eq : β / α = σ + 1 := mul_div_cancel_left₀ (σ + 1) hα.ne'
  have hβα_c : ((β : ℂ) / (α : ℂ)) - 1 = (σ : ℂ) := by rw [← ofReal_div, hβα_eq]; push_cast; ring
  have hσ_gt : -1 < ((σ : ℂ)).re := by rw [ofReal_re]; linarith
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ)) (by simpa using hα) (by simpa using hβ_pos) (by simpa using hγ) hN a ha0
  have hml_eq : mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f = P := funext hf_eq
  have hintw : Set.EqOn (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) (γ : ℂ) f)
      (bernardiOp (σ : ℂ) P) (Metric.ball 0 1) := by
    rw [← hml_eq, ← hβα_c]
    exact mittagLefflerOp_add_one_beta_eqOn_bernardiOp (by simpa using hα)
      (ofReal_ne_zero.mpr hβ_pos.ne') (by rw [← ofReal_div, ofReal_re, hβα_eq]; linarith)
      hf_norm.differentiableOn
  refine ⟨β, f, hβ_pos, by linarith, ?_, fun z hz hz0 ↦ ?_, fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike
      (by simpa using hα) (by simpa using hβ_pos) (γ : ℂ), hml_eq]
    exact ⟨hf_norm, hP_star⟩
  · rw [hintw hz]
    exact (forall_dslope_ne_zero_iff (isNormalizedAnalytic_bernardiOp hσ_gt
      (isMaMindaStarlike_iff.mp (isCardioidStarlike_iff.mp hP_star)).1)).mp hB_ne z hz hz0
  · rw [show 4 * z / 3 + 2 * z ^ 2 / 3 + (β : ℂ) / (α : ℂ) = cardioidMap z + (σ : ℂ) by
      rw [cardioidMap_apply, ← hβα_c]; ring, add_re, ofReal_re]; linarith [re_cardioidMap_pos hz]
  · exact hnot_sub (hsub.congr_left (logDerivNormalized_congr_ball hintw))

/-- **Full-unit-disc counterexample to the repaired Theorem 3.1** (`arXiv:2510.23560v1`,
`\label{thm1}` with `S^{γ+1}_{α,β}(h_c)`): for every real `α, β > 0`, there exist `1 ≤ γ` and
`f ∈ S^{γ+1}_{α,β}(h_c)` such that `mittagLefflerOp α β γ f` is nonvanishing on
`Metric.ball 0 1 \ {0}` and `Re(4z/3 + 2z^2/3 + γ) > 0` on `Metric.ball 0 1`, yet
`logDerivNormalized (mittagLefflerOp α β γ f)` is not subordinate to `cardioidMap`. -/
theorem theorem_3_1_repaired_unitDisc_counterexample {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (γ : ℝ) (f : ℂ → ℂ), 1 ≤ γ ∧
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (4 * z / 3 + 2 * z ^ 2 / 3 + (γ : ℂ)).re) ∧
      ¬ IsSubordinate (logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f))
          cardioidMap := by
  obtain ⟨σ, N, a, hσ, hN, ha0, hP_star, hB_ne, hnot_sub⟩ :=
    exists_poly_bernardi_cardioid_counterexample
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
  set γ : ℝ := σ + 1; have hγ_ge : 1 ≤ γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hγ_c : (γ : ℂ) - 1 = (σ : ℂ) := by dsimp only [γ]; push_cast; ring
  have hσ_gt : -1 < ((σ : ℂ)).re := by rw [ofReal_re]; linarith
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ) + 1) (by simpa using hα) (by simpa using hβ)
    (by simp only [add_re, ofReal_re, one_re]; linarith) hN a ha0
  have hml_eq : mittagLefflerOp (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f = P := funext hf_eq
  have hintw : Set.EqOn (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f)
      (bernardiOp (σ : ℂ) P) (Metric.ball 0 1) := by
    rw [← hml_eq, ← hγ_c]
    exact mittagLefflerOp_eqOn_bernardiOp_gamma (by simpa using hα) (by simpa using hγ_pos)
      hf_norm.differentiableOn
  refine ⟨γ, f, hγ_ge, ?_, fun z hz hz0 ↦ ?_, fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike
      (by simpa using hα) (by simpa using hβ) ((γ : ℂ) + 1), hml_eq]
    exact ⟨hf_norm, hP_star⟩
  · rw [hintw hz]
    exact (forall_dslope_ne_zero_iff (isNormalizedAnalytic_bernardiOp hσ_gt
      (isMaMindaStarlike_iff.mp (isCardioidStarlike_iff.mp hP_star)).1)).mp hB_ne z hz hz0
  · rw [show 4 * z / 3 + 2 * z ^ 2 / 3 + (γ : ℂ) = cardioidMap z + (σ : ℂ) by
      rw [cardioidMap_apply, ← hγ_c]; ring, add_re, ofReal_re]; linarith [re_cardioidMap_pos hz]
  · exact hnot_sub (hsub.congr_left (logDerivNormalized_congr_ball hintw))

end BernardiCounterexamples

end Papers.arxiv_2510_23560
