module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.VarianceEstimation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative Variance Estimation and Valid Chebyshev Confidence Intervals

Formalizes Section 3.3 and Appendix B of
*Stronger Neyman Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`),
proving the variance decomposition into optimal nonadaptive variance plus Neyman regret, the
$O_p(\sqrt{h(T)/T})$ convergence of $T \widehat{V}_T$ to $T \mathrm{VB}_T$, and the asymptotic
validity of Chebyshev confidence intervals for the adaptive IPW estimator (Theorem 2).
-/

public section

namespace Papers.arxiv_2502_17427

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section ConfidenceIntervals

section PrivateHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {P : Measure Ω}

private lemma integrable_finset_sum_fun (S : Finset ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ x ∈ S, Integrable (f x) P) : Integrable (fun ω ↦ ∑ x ∈ S, f x ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integral_finset_sum_fun (S : Finset ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ x ∈ S, Integrable (f x) P) :
    ∫ ω, ∑ x ∈ S, f x ω ∂P = ∑ x ∈ S, ∫ ω, f x ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a u))
        (integrable_finset_sum_fun u f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma runningCorrelation_le_one {y : ℕ → Bool → ℝ} {c C : ℝ}
    (hB : OutcomeBounds y c C) {T : ℕ} (hT : 0 < T) : runningCorrelation y T ≤ 1 := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs1 : 0 < Real.sqrt (secondRawMoment y true T) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hB.c_pos) (hB.avg_sq_ge T true hT))
  have hs0 : 0 < Real.sqrt (secondRawMoment y false T) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hB.c_pos) (hB.avg_sq_ge T false hT))
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hsq1 : ∑ t ∈ Finset.range T, y t true ^ 2 = (T : ℝ) * s1 ^ 2 := by
    rw [Real.sq_sqrt (secondRawMoment_nonneg y true T), secondRawMoment_def]
    field_simp [hT_pos.ne']
  have hsq0 : ∑ t ∈ Finset.range T, y t false ^ 2 = (T : ℝ) * s0 ^ 2 := by
    rw [Real.sq_sqrt (secondRawMoment_nonneg y false T), secondRawMoment_def]
    field_simp [hT_pos.ne']
  have hcs : 0 ≤ ∑ t ∈ Finset.range T, (s0 * y t true - s1 * y t false) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ t ∈ Finset.range T, (s0 * y t true - s1 * y t false) ^ 2 =
      2 * (T : ℝ) * s1 ^ 2 * s0 ^ 2 -
        2 * s0 * s1 * ∑ t ∈ Finset.range T, y t true * y t false := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
      ← Finset.mul_sum]
    have hm : ∑ t ∈ Finset.range T, 2 * (s0 * y t true) * (s1 * y t false) =
        2 * s0 * s1 * ∑ t ∈ Finset.range T, y t true * y t false := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hm, hsq1, hsq0]; ring
  rw [runningCorrelation_def, div_le_one (mul_pos hs1 hs0)]
  have hle : (T : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t true * y t false) ≤
      (T : ℝ) * (s1 * s0) := by
    nlinarith [mul_pos hs1 hs0, hcs, hexp,
      show (T : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t true * y t false) =
        ∑ t ∈ Finset.range T, y t true * y t false by field_simp [hT_pos.ne']]
  exact le_of_mul_le_mul_left hle hT_pos

private lemma optimalNonadaptive_le_vb {y : ℕ → Bool → ℝ} {c C : ℝ}
    (hB : OutcomeBounds y c C) {T : ℕ} (hT : 0 < T) :
    (2 / (T : ℝ)) * (1 + runningCorrelation y T) * Real.sqrt (secondRawMoment y true T) *
        Real.sqrt (secondRawMoment y false T) ≤ varianceUpperBound y T := by
  have hmul : (2 / (T : ℝ)) * (1 + runningCorrelation y T) ≤ 4 / (T : ℝ) := by
    have hle : 1 + runningCorrelation y T ≤ 2 := by linarith [runningCorrelation_le_one hB hT]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  rw [varianceUpperBound_def, Real.sqrt_mul (secondRawMoment_nonneg y true T), mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sqrt_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 / b := by
  have hrb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hden_ge : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sqrt_nonneg a, Real.sq_sqrt hb.le]
  have hid : (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 = (a - b) ^ 2 := by
    have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2
        = ((Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)) ^ 2 := by ring
      _ = (a - b) ^ 2 := by rw [hdiff]
  exact (le_div_iff₀ hb).mpr ((mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)).trans_eq hid)

private lemma adaptiveIPW_sm {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (adaptiveIPW y p Z T) := by
  have hsum : ∀ k ≤ T, StronglyMeasurable[ℱ T]
      (fun ω ↦ ∑ t ∈ Finset.range k, ipwRoundEstimate y p Z t ω) := by
    intro k hk; induction k with
    | zero => exact (show (fun _ ↦ ∑ t ∈ Finset.range 0, (0 : ℝ)) = fun _ ↦ 0 by
        ext; simp) ▸ stronglyMeasurable_const
    | succ n ih =>
        have hlt : n < T := Nat.lt_of_succ_le hk
        have hterm : StronglyMeasurable[ℱ T] (ipwRoundEstimate y p Z n) := by
          rw [show ipwRoundEstimate y p Z n = fun ω ↦ if Z n ω then y n true / p n ω
            else -(y n false / (1 - p n ω)) by ext ω; rw [ipwRoundEstimate_def]]
          let _ : MeasurableSpace Ω := ℱ T
          have hpn := (hD.prob_stronglyMeasurable n).mono (ℱ.mono hlt.le)
          exact StronglyMeasurable.ite
            (ℱ.mono (Nat.succ_le_of_lt hlt) _
              (hD.treatment_measurable n (measurableSet_singleton true)))
            (stronglyMeasurable_const.div hpn)
            (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hpn)).neg
        have hadd : StronglyMeasurable[ℱ T]
            (fun ω ↦ (∑ t ∈ Finset.range n, ipwRoundEstimate y p Z t ω) +
              ipwRoundEstimate y p Z n ω) := (ih hlt.le).add hterm
        simpa only [Finset.sum_range_succ] using hadd
  rw [show adaptiveIPW y p Z T = fun ω ↦
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ipwRoundEstimate y p Z t ω by
    ext ω; rw [adaptiveIPW_def]]
  exact stronglyMeasurable_const.mul (hsum T le_rfl)

private lemma estTrue_sm {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (fun ω ↦ estSecondRawMomentTrue y (fun t ↦ p t ω)
      (fun t ↦ Z t ω) T) := by
  have hsum : ∀ k ≤ T, StronglyMeasurable[ℱ T]
      (fun ω ↦ ∑ t ∈ Finset.range k, if Z t ω then y t true ^ 2 / p t ω else 0) := by
    intro k hk; induction k with
    | zero => simp [stronglyMeasurable_const]
    | succ n ih =>
        have hlt : n < T := Nat.lt_of_succ_le hk
        let _ : MeasurableSpace Ω := ℱ T
        have hterm : StronglyMeasurable[ℱ T]
            (fun ω ↦ if Z n ω then y n true ^ 2 / p n ω else 0) :=
          StronglyMeasurable.ite
            (ℱ.mono (Nat.succ_le_of_lt hlt) _
              (hD.treatment_measurable n (measurableSet_singleton true)))
            (stronglyMeasurable_const.div ((hD.prob_stronglyMeasurable n).mono (ℱ.mono hlt.le)))
            stronglyMeasurable_const
        have hadd : StronglyMeasurable[ℱ T]
            (fun ω ↦ (∑ t ∈ Finset.range n, if Z t ω then y t true ^ 2 / p t ω else 0) +
              (if Z n ω then y n true ^ 2 / p n ω else 0)) := (ih hlt.le).add hterm
        simpa only [Finset.sum_range_succ] using hadd
  rw [show (fun ω ↦ estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T) =
      fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, if Z t ω then y t true ^ 2 / p t ω else 0 by
    ext ω; rw [estSecondRawMomentTrue_def]]
  exact stronglyMeasurable_const.mul (hsum T le_rfl)

private lemma estFalse_sm {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (fun ω ↦ estSecondRawMomentFalse y (fun t ↦ p t ω)
      (fun t ↦ Z t ω) T) := by
  have hsum : ∀ k ≤ T, StronglyMeasurable[ℱ T]
      (fun ω ↦ ∑ t ∈ Finset.range k, if Z t ω then 0 else y t false ^ 2 / (1 - p t ω)) := by
    intro k hk; induction k with
    | zero => simp [stronglyMeasurable_const]
    | succ n ih =>
        have hlt : n < T := Nat.lt_of_succ_le hk
        let _ : MeasurableSpace Ω := ℱ T
        have hterm : StronglyMeasurable[ℱ T]
            (fun ω ↦ if Z n ω then 0 else y n false ^ 2 / (1 - p n ω)) :=
          StronglyMeasurable.ite
            (ℱ.mono (Nat.succ_le_of_lt hlt) _
              (hD.treatment_measurable n (measurableSet_singleton true)))
            stronglyMeasurable_const (stronglyMeasurable_const.div
              (stronglyMeasurable_const.sub
                ((hD.prob_stronglyMeasurable n).mono (ℱ.mono hlt.le))))
        have hadd : StronglyMeasurable[ℱ T]
            (fun ω ↦ (∑ t ∈ Finset.range n, if Z t ω then 0 else y t false ^ 2 / (1 - p t ω)) +
              (if Z n ω then 0 else y n false ^ 2 / (1 - p n ω))) := (ih hlt.le).add hterm
        simpa only [Finset.sum_range_succ] using hadd
  rw [show (fun ω ↦ estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T) = fun ω ↦
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, if Z t ω then 0 else y t false ^ 2 / (1 - p t ω) by
    ext ω; rw [estSecondRawMomentFalse_def]]
  exact stronglyMeasurable_const.mul (hsum T le_rfl)

private lemma estMoments_bdd {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z) {h : ℝ → ℝ}
    (hclip : IsClippedDesign h p) (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ)) {T : ℕ} (hT : 0 < T)
    (hh_gt1 : 1 ≤ h (T : ℝ)) (ω : Ω) :
    estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T ≤ C ^ 2 * h (T : ℝ) ∧
      estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T ≤ C ^ 2 * h (T : ℝ) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hH_nn : 0 ≤ h (T : ℝ) := le_trans zero_le_one hh_gt1
  have hinv := hD.inv_le_of_clipped hclip hh_pos
  have h1 : ∑ t ∈ Finset.range T, (if Z t ω then y t true ^ 2 / p t ω else 0) ≤
      (T : ℝ) * (C ^ 2 * h (T : ℝ)) :=
    (Finset.sum_le_sum (g := fun _ ↦ C ^ 2 * h (T : ℝ)) fun t ht ↦ by
      split_ifs
      · rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul (hB.sq_le t true) ((hinv t ω).1.trans (hh_mono (Finset.mem_range.mp ht)))
          (one_div_nonneg.mpr (hD.prob_pos t ω).le) (sq_nonneg C)
      · positivity).trans_eq (by simp)
  have h0 : ∑ t ∈ Finset.range T, (if Z t ω then 0 else y t false ^ 2 / (1 - p t ω)) ≤
      (T : ℝ) * (C ^ 2 * h (T : ℝ)) :=
    (Finset.sum_le_sum (g := fun _ ↦ C ^ 2 * h (T : ℝ)) fun t ht ↦ by
      split_ifs
      · positivity
      · rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul (hB.sq_le t false)
          ((hinv t ω).2.trans (hh_mono (Finset.mem_range.mp ht)))
          (one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le) (sq_nonneg C)).trans_eq (by simp)
  rw [estSecondRawMomentTrue_def, estSecondRawMomentFalse_def]
  exact ⟨(mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp),
    (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by field_simp)⟩

end PrivateHelpers

/-- Variance decomposition of the adaptive IPW estimator into the optimal nonadaptive variance
plus normalized Neyman regret (Section 3.3). -/
theorem ipwVariance_eq_optimal_add_regret {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) {T : ℕ} (hT : 0 < T) :
    ProbabilityTheory.variance (adaptiveIPW y p Z T) P =
      (2 / (T : ℝ)) * (1 + runningCorrelation y T) *
          Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T) +
        (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) ^ 2 := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  set s1 := Real.sqrt (secondRawMoment y true T); set s0 := Real.sqrt (secondRawMoment y false T)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hB.c_pos)
    (hB.avg_sq_ge T true hT))
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hB.c_pos)
    (hB.avg_sq_ge T false hT))
  have hpStar_eq : optimalPropensity y T = s1 / (s1 + s0) := by
    rw [optimalPropensity_def]; simp [s1, s0, (add_pos hs1 hs0).ne']
  have hpStar_Ioo : optimalPropensity y T ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hpStar_eq]; exact ⟨div_pos hs1 (add_pos hs1 hs0), (div_lt_one (add_pos hs1 hs0)).mpr
      (by linarith)⟩
  have hreg_eq : ∀ ω, neymanRegret y (fun t ↦ p t ω) T =
      ∑ t ∈ Finset.range T, neymanObjective y t (p t ω) - (T : ℝ) * (s1 + s0) ^ 2 := fun ω ↦ by
    refine le_antisymm ?_ ?_
    · rw [neymanRegret_def]
      refine csSup_le ⟨_, ⟨optimalPropensity y T, hpStar_Ioo, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩; dsimp only
      rw [Finset.sum_sub_distrib]; linarith [sum_neymanObjective_sub_min_sq y T hq]
    · have hopt := neymanRegret_ge_sub_optimalPropensity y (fun t ↦ p t ω) T hpStar_Ioo
      rw [Finset.sum_sub_distrib, sum_neymanObjective_optimalPropensity y T (add_pos hs1 hs0)]
        at hopt
      exact hopt
  have hinv := hD.inv_le_of_clipped hclip hh_pos
  have hint_t : ∀ t : ℕ, Integrable (fun ω ↦ neymanObjective y t (p t ω)) P := fun t ↦ by
    simp_rw [neymanObjective_def]
    exact hD.integrable_of_bounded
      ((stronglyMeasurable_const.div (hD.prob_stronglyMeasurable t)).add
        (stronglyMeasurable_const.div
          (stronglyMeasurable_const.sub (hD.prob_stronglyMeasurable t))))
      (B := C ^ 2 * h ((t : ℝ) + 1) + C ^ 2 * h ((t : ℝ) + 1)) fun ω ↦ by
        have hp0 := hD.prob_pos t ω; have hp1 := hD.one_sub_prob_pos t ω
        rw [abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hp0.le)
            (div_nonneg (sq_nonneg _) hp1.le)),
          div_eq_mul_inv (y t true ^ 2), div_eq_mul_inv (y t false ^ 2), ← one_div, ← one_div]
        exact add_le_add (mul_le_mul (hB.sq_le t true) (hinv t ω).1 (one_div_nonneg.mpr hp0.le)
          (sq_nonneg C)) (mul_le_mul (hB.sq_le t false) (hinv t ω).2
          (one_div_nonneg.mpr hp1.le) (sq_nonneg C))
  have hint_sum := integrable_finset_sum_fun (Finset.range T)
    (fun t ω ↦ neymanObjective y t (p t ω)) fun t _ ↦ hint_t t
  have hreg_int : ∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P =
      ∑ t ∈ Finset.range T, ∫ ω, neymanObjective y t (p t ω) ∂P - (T : ℝ) * (s1 + s0) ^ 2 := by
    simp_rw [hreg_eq]
    rw [integral_sub hint_sum (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_finset_sum_fun (Finset.range T) _ fun t _ ↦ hint_t t]
  have hdet : (s1 + s0) ^ 2 / (T : ℝ) - designIndependentVarianceConst y T =
      (2 / (T : ℝ)) * (1 + runningCorrelation y T) * s1 * s0 := by
    have hsq1 : s1 ^ 2 = secondRawMoment y true T :=
      Real.sq_sqrt (secondRawMoment_nonneg y true T)
    have hsq0 : s0 ^ 2 = secondRawMoment y false T :=
      Real.sq_sqrt (secondRawMoment_nonneg y false T)
    have hexp : ∑ t ∈ Finset.range T, (y t true - y t false) ^ 2 =
        ∑ t ∈ Finset.range T, y t true ^ 2 - 2 * ∑ t ∈ Finset.range T, y t true * y t false +
          ∑ t ∈ Finset.range T, y t false ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hm : ∑ t ∈ Finset.range T, 2 * y t true * y t false =
          2 * ∑ t ∈ Finset.range T, y t true * y t false := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hm]
    rw [designIndependentVarianceConst_def, runningCorrelation_def, hexp]
    have hsum1 : ∑ t ∈ Finset.range T, y t true ^ 2 = (T : ℝ) * s1 ^ 2 := by
      rw [hsq1, secondRawMoment_def]; field_simp [hT_ne]
    have hsum0 : ∑ t ∈ Finset.range T, y t false ^ 2 = (T : ℝ) * s0 ^ 2 := by
      rw [hsq0, secondRawMoment_def]; field_simp [hT_ne]
    rw [hsum1, hsum0, show Real.sqrt (secondRawMoment y true T) = s1 from rfl,
      show Real.sqrt (secondRawMoment y false T) = s0 from rfl]
    field_simp [hT_ne, hs1.ne', hs0.ne']; ring
  rw [hD.ipw_variance_eq y T (fun t _ ↦ hint_t t), hreg_int]; linarith [hdet,
    show ((∑ t ∈ Finset.range T, ∫ ω, neymanObjective y t (p t ω) ∂P) - (T : ℝ) * (s1 + s0) ^ 2) /
      (T : ℝ) ^ 2 = (1 / (T : ℝ) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, neymanObjective y t (p t ω) ∂P - (s1 + s0) ^ 2 / (T : ℝ) by
      field_simp [hT_ne]]

/-- Bounds on the hindsight-optimal nonadaptive IPW variance term under `OutcomeBounds` and
`CorrelationBound` (Section 3.3). -/
theorem ipwVariance_optimalNonadaptive_ge {y : ℕ → Bool → ℝ} {c C cRho : ℝ}
    (hB : OutcomeBounds y c C) (hC_corr : CorrelationBound y cRho) {T : ℕ} (hT : 0 < T) :
    2 * cRho * c ^ 2 / (T : ℝ) ≤ (2 / (T : ℝ)) * (1 + runningCorrelation y T) *
        Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T) ∧
      (2 / (T : ℝ)) * (1 + runningCorrelation y T) *
        Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T) ≤
        varianceUpperBound y T := by
  refine ⟨?_, optimalNonadaptive_le_vb hB hT⟩
  have hs1 : c ≤ Real.sqrt (secondRawMoment y true T) :=
    (Real.sqrt_sq hB.c_pos.le).symm ▸ Real.sqrt_le_sqrt (hB.avg_sq_ge T true hT)
  have hs0 : c ≤ Real.sqrt (secondRawMoment y false T) :=
    (Real.sqrt_sq hB.c_pos.le).symm ▸ Real.sqrt_le_sqrt (hB.avg_sq_ge T false hT)
  have hcorr : cRho ≤ 1 + runningCorrelation y T := by linarith [hC_corr.corr_ge T hT]
  have hprod : c ^ 2 ≤
      Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T) :=
    (mul_le_mul hs1 hs0 hB.c_pos.le (Real.sqrt_nonneg _)).trans_eq' (by ring)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul hcorr hprod (sq_nonneg c) (by linarith [hC_corr.cRho_pos]))
    (by positivity : 0 ≤ 2 / (T : ℝ))
  linarith [show (2 / (T : ℝ)) * (cRho * c ^ 2) = 2 * cRho * c ^ 2 / (T : ℝ) by ring]

/-- Upper bound on the variance of the adaptive IPW estimator by $\mathrm{VB}_T$ plus normalized
Neyman regret (Theorem 2 setup, Section 3.3). -/
theorem ipwVariance_le_varianceUpperBound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) {T : ℕ} (hT : 0 < T) :
    ProbabilityTheory.variance (adaptiveIPW y p Z T) P ≤
      varianceUpperBound y T + (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) ^ 2 := by
  rw [ipwVariance_eq_optimal_add_regret hB hD hclip hh_pos hT]
  linarith [optimalNonadaptive_le_vb hB hT]

/-- Theorem 2 (`\label{thm:confidence}`, Part 1): $O_p(\sqrt{h(T)/T})$ convergence of
$T \widehat{V}_T$ to $T \mathrm{VB}_T$ and in-probability convergence of the variance ratio
$\widehat{V}_T / \mathrm{VB}_T \to_P 1$. -/
theorem theorem2_variance_estimator_convergence {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_gt1 : ∀ T : ℕ, 0 < T → 1 ≤ h (T : ℝ))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ))
    (hh_rate : Tendsto (fun T : ℕ ↦ h (T : ℝ) / (T : ℝ)) atTop (nhds 0)) :
    (∀ {T : ℕ}, 0 < T → ∀ {ε : ℝ}, 0 < ε →
      P.real {ω | ε ≤ |(T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
          (T : ℝ) * varianceUpperBound y T|} ≤
        (640 * C ^ 8 / (c ^ 4 * ε ^ 2)) *
          (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2)) ∧
    (∀ {K : ℝ}, 0 < K → ∀ {T : ℕ}, 0 < T →
      P.real {ω | K * Real.sqrt (h (T : ℝ) / (T : ℝ)) ≤
          |(T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
            (T : ℝ) * varianceUpperBound y T|} ≤
        (640 * C ^ 8 / (c ^ 4 * K ^ 2)) * (1 + h (T : ℝ) / (T : ℝ))) ∧
    TendstoInMeasure P
      (fun (T : ℕ) ω ↦ (T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
        (T : ℝ) * varianceUpperBound y T) atTop (fun _ ↦ 0) ∧
    TendstoInMeasure P
      (fun (T : ℕ) ω ↦ ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T /
        varianceUpperBound y T) atTop (fun _ ↦ 1) := by
  have hmarkov : ∀ {T : ℕ}, 0 < T → ∀ {ε : ℝ}, 0 < ε →
      P.real {ω | ε ≤ |(T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
          (T : ℝ) * varianceUpperBound y T|} ≤
        (640 * C ^ 8 / (c ^ 4 * ε ^ 2)) *
          (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) := by
    intro T hT ε hε
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hc4_pos : 0 < c ^ 4 := pow_pos hB.c_pos 4
    set A1 : Ω → ℝ := fun ω ↦ estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T
    set A0 : Ω → ℝ := fun ω ↦ estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T
    set S1 := secondRawMoment y true T; set S0 := secondRawMoment y false T
    set diff : Ω → ℝ := fun ω ↦ (T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω)
      (fun t ↦ Z t ω) T - (T : ℝ) * varianceUpperBound y T
    have hS_ge : c ^ 4 ≤ S1 * S0 := (mul_le_mul (hB.avg_sq_ge T true hT)
      (hB.avg_sq_ge T false hT) (sq_nonneg c) (secondRawMoment_nonneg y true T)).trans_eq'
      (by ring)
    have hS_pos : 0 < S1 * S0 := lt_of_lt_of_le hc4_pos hS_ge
    have hA1_sm := estTrue_sm hD y T; have hA0_sm := estFalse_sm hD y T
    have hA_bdd := fun ω ↦ estMoments_bdd hB hD hclip hh_pos hh_mono hT (hh_gt1 T hT) ω
    have hA_nn : ∀ ω, 0 ≤ A1 ω ∧ 0 ≤ A0 ω := fun ω ↦
      ⟨estSecondRawMomentTrue_nonneg fun t ↦ (hD.prob_pos t ω).le,
       estSecondRawMomentFalse_nonneg fun t ↦ (hD.prob_mem_Ioo t ω).2.le⟩
    have hH_nn : 0 ≤ h (T : ℝ) := le_trans zero_le_one (hh_gt1 T hT)
    have hprod_int : Integrable (fun ω ↦ (A1 ω * A0 ω - S1 * S0) ^ 2) P :=
      hD.integrable_of_bounded (((hA1_sm.mul hA0_sm).sub stronglyMeasurable_const).pow 2)
        (B := ((C ^ 2 * h (T : ℝ)) ^ 2 + S1 * S0) ^ 2) fun ω ↦ by
          rw [abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
          · rw [abs_of_nonneg (mul_nonneg (hA_nn ω).1 (hA_nn ω).2)]
            exact (mul_le_mul (hA_bdd ω).1 (hA_bdd ω).2 (hA_nn ω).2 (by positivity)).trans_eq
              (by ring)
          · rw [abs_of_nonneg hS_pos.le]
    have hdiff_sm : StronglyMeasurable[ℱ T] diff := by
      have heq : diff = fun ω ↦ 4 * Real.sqrt (A1 ω * A0 ω) - 4 * Real.sqrt (S1 * S0) := by
        ext ω; simp only [diff, ipwVarianceEstimator_def, varianceUpperBound_def, A1, A0, S1, S0]
        field_simp [hT_pos.ne']
      rw [heq]
      exact (stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable
        (hA1_sm.mul hA0_sm))).sub stronglyMeasurable_const
    have hdiff_int : Integrable (fun ω ↦ diff ω ^ 2) P :=
      hD.integrable_of_bounded (hdiff_sm.pow 2)
        (B := (4 * (C ^ 2 * h (T : ℝ)) + 4 * Real.sqrt (S1 * S0)) ^ 2) fun ω ↦ by
          rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have hsq : Real.sqrt (A1 ω * A0 ω) ≤ C ^ 2 * h (T : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ C ^ 2 * h (T : ℝ))]
            exact Real.sqrt_le_sqrt ((mul_le_mul (hA_bdd ω).1 (hA_bdd ω).2 (hA_nn ω).2
              (by positivity)).trans_eq (by ring))
          have hd_eq : diff ω = 4 * Real.sqrt (A1 ω * A0 ω) - 4 * Real.sqrt (S1 * S0) := by
            simp only [diff, ipwVarianceEstimator_def, varianceUpperBound_def, A1, A0, S1, S0]
            field_simp [hT_pos.ne']
          rw [hd_eq]
          exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)]; linarith)
            (by rw [abs_of_nonneg (by positivity)]))
    have hpt_le : ∀ ω, diff ω ^ 2 ≤ (16 / c ^ 4) * (A1 ω * A0 ω - S1 * S0) ^ 2 := fun ω ↦ by
      have hd_eq : diff ω = 4 * (Real.sqrt (A1 ω * A0 ω) - Real.sqrt (S1 * S0)) := by
        simp only [diff, ipwVarianceEstimator_def, varianceUpperBound_def, A1, A0, S1, S0]
        field_simp [hT_pos.ne']
      rw [hd_eq, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
      have h1 := mul_le_mul_of_nonneg_left
        (sqrt_sub_sq_le (mul_nonneg (hA_nn ω).1 (hA_nn ω).2) hS_pos) (by norm_num : (0 : ℝ) ≤ 16)
      have h2 : 16 * ((A1 ω * A0 ω - S1 * S0) ^ 2 / (S1 * S0)) ≤
          (16 / c ^ 4) * (A1 ω * A0 ω - S1 * S0) ^ 2 := by
        have hdiv := one_div_le_one_div_of_le hc4_pos hS_ge
        calc
          16 * ((A1 ω * A0 ω - S1 * S0) ^ 2 / (S1 * S0))
            = 16 * (A1 ω * A0 ω - S1 * S0) ^ 2 * (1 / (S1 * S0)) := by ring
          _ ≤ 16 * (A1 ω * A0 ω - S1 * S0) ^ 2 * (1 / c ^ 4) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (16 / c ^ 4) * (A1 ω * A0 ω - S1 * S0) ^ 2 := by ring
      exact h1.trans h2
    have hint_le : ∫ ω, diff ω ^ 2 ∂P ≤
        (640 * C ^ 8 / c ^ 4) * (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) := by
      have hmono := integral_mono hdiff_int (hprod_int.const_mul (16 / c ^ 4)) hpt_le
      rw [integral_const_mul] at hmono
      have hmse := mul_le_mul_of_nonneg_left
        (estSecondMomentProd_mse_bound hB hD hclip hh_pos hh_mono hT (hh_gt1 T hT))
        (by positivity : 0 ≤ 16 / c ^ 4)
      have hrhs : (16 / c ^ 4) * (40 * (C ^ 8 * h (T : ℝ) / (T : ℝ) +
            C ^ 8 * h (T : ℝ) ^ 2 / (T : ℝ) ^ 2)) =
          (640 * C ^ 8 / c ^ 4) * (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) := by
        ring
      exact (hmono.trans hmse).trans_eq hrhs
    have hmkv := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg (diff ω)) hdiff_int (ε ^ 2)
    have hsub : {ω | ε ≤ |diff ω|} ⊆ {ω | ε ^ 2 ≤ diff ω ^ 2} := fun ω hω ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2
    have hm_le : ε ^ 2 * P.real {ω | ε ≤ |diff ω|} ≤
        (640 * C ^ 8 / c ^ 4) * (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans (hmkv.trans hint_le)
    exact ((le_div_iff₀' (sq_pos_of_pos hε)).mpr hm_le).trans_eq (by ring)
  refine ⟨hmarkov, fun {K} hK {T} hT ↦ ?_, ?_, ?_⟩
  · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hH_pos : 0 < h (T : ℝ) := lt_of_lt_of_le zero_lt_one (hh_gt1 T hT)
    have hrate_pos : 0 < h (T : ℝ) / (T : ℝ) := div_pos hH_pos hT_pos
    have hε_pos : 0 < K * Real.sqrt (h (T : ℝ) / (T : ℝ)) :=
      mul_pos hK (Real.sqrt_pos.mpr hrate_pos)
    refine (hmarkov hT hε_pos).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hrate_pos.le]
    field_simp [hB.c_pos.ne', hK.ne', hrate_pos.ne', hH_pos.ne', hT_pos.ne']
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hrhs : Tendsto (fun T : ℕ ↦ (640 * C ^ 8 / (c ^ 4 * ε ^ 2)) *
        (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun T : ℕ ↦ h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) atTop (nhds 0) := by
        simpa [div_pow] using hh_rate.pow 2
      simpa using (hh_rate.add hsq).const_mul (640 * C ^ 8 / (c ^ 4 * ε ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    rw [eventually_atTop]
    exact ⟨1, fun T hT ↦ by simpa only [sub_zero, Real.norm_eq_abs] using hmarkov hT hε⟩
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hε' : 0 < 4 * c ^ 2 * ε := by have := hB.c_pos; positivity
    have hrhs : Tendsto (fun T : ℕ ↦ (640 * C ^ 8 / (c ^ 4 * (4 * c ^ 2 * ε) ^ 2)) *
        (h (T : ℝ) / (T : ℝ) + h (T : ℝ) ^ 2 / (T : ℝ) ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun T : ℕ ↦ h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) atTop (nhds 0) := by
        simpa [div_pow] using hh_rate.pow 2
      simpa using (hh_rate.add hsq).const_mul (640 * C ^ 8 / (c ^ 4 * (4 * c ^ 2 * ε) ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    rw [eventually_atTop]
    refine ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hvb_ge : 4 * c ^ 2 ≤ (T : ℝ) * varianceUpperBound y T := by
      have hlo := (varianceUpperBound_bounds hB hT).1
      exact (mul_le_mul_of_nonneg_left hlo hT_pos.le).trans_eq' (by field_simp)
    have hvb_pos : 0 < varianceUpperBound y T :=
      lt_of_lt_of_le (by have := hB.c_pos; positivity) (varianceUpperBound_bounds hB hT).1
    have hsub : {ω | ε ≤ ‖ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T /
        varianceUpperBound y T - 1‖} ⊆
        {ω | 4 * c ^ 2 * ε ≤ |(T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω)
          (fun t ↦ Z t ω) T - (T : ℝ) * varianceUpperBound y T|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hid : |ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T /
          varianceUpperBound y T - 1| =
          |(T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
            (T : ℝ) * varianceUpperBound y T| / ((T : ℝ) * varianceUpperBound y T) := by
        have heq : ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T /
            varianceUpperBound y T - 1 =
            ((T : ℝ) * ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
              (T : ℝ) * varianceUpperBound y T) / ((T : ℝ) * varianceUpperBound y T) := by
          field_simp [hT_pos.ne', hvb_pos.ne']
        rw [heq, abs_div, abs_of_pos (mul_pos hT_pos hvb_pos)]
      rw [hid, le_div_iff₀ (mul_pos hT_pos hvb_pos)] at hω
      exact (mul_le_mul_of_nonneg_right hvb_ge hε.le).trans (hω.trans_eq' (by ring))
    exact (measureReal_mono hsub).trans (hmarkov hT hε')

/-- Theorem 2 (`\label{thm:confidence}`, Part 2): under `OutcomeBounds`, clipping convergence
$h(T)/T \to 0$, and non-positive asymptotic normalized Neyman regret
$\limsup_{T \to \infty} \mathbb{E}[\mathrm{RegVar}_T]/T \le 0$, the Chebyshev confidence
interval $\hat{\tau}_T \pm \sqrt{\widehat{V}_T / \alpha}$ achieves asymptotic coverage at
least $1 - \alpha$. -/
theorem theorem2_chebyshev_ci {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_gt1 : ∀ T : ℕ, 0 < T → 1 ≤ h (T : ℝ))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ))
    (hh_rate : Tendsto (fun T : ℕ ↦ h (T : ℝ) / (T : ℝ)) atTop (nhds 0))
    (hreg_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)))
    (hreg : limsup (fun T : ℕ ↦ (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ))
      atTop ≤ 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    1 - α ≤ liminf (fun T : ℕ ↦ P.real {ω |
      |adaptiveIPW y p Z T ω - ate y T| ≤
        Real.sqrt (ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T / α)})
      atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ measureReal_le_one) ?_
  set η : ℝ := min (1 / 2) (ε / (8 * α)); set δ : ℝ := ε * c ^ 2 / 2
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / (8 * α) := min_le_right _ _
  have h1η_ge : (1 : ℝ) / 2 ≤ 1 - η := by linarith
  have h1η_pos : 0 < 1 - η := by linarith
  have hδ_pos : 0 < δ := by have := hB.c_pos; positivity
  have hconv := (theorem2_variance_estimator_convergence hB hD hclip hh_pos hh_gt1 hh_mono
    hh_rate).2.2.2
  rw [tendstoInMeasure_iff_measureReal_norm] at hconv
  have hEV_ratio := (hconv η hη_pos).eventually (gt_mem_nhds (half_pos hε))
  have hEV_reg := eventually_lt_add_pos_of_limsup_le hreg_bdd hreg hδ_pos
  filter_upwards [eventually_ge_atTop 1, hEV_reg, hEV_ratio] with T hT_ge hR_lt hV_lt
  have hT : 0 < T := hT_ge
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hvb_ge : 4 * c ^ 2 / (T : ℝ) ≤ varianceUpperBound y T :=
    (varianceUpperBound_bounds hB hT).1
  have hvb_pos : 0 < varianceUpperBound y T :=
    lt_of_lt_of_le (by have := hB.c_pos; positivity) hvb_ge
  set Vhat : Ω → ℝ := fun ω ↦ ipwVarianceEstimator y (fun t ↦ p t ω) (fun t ↦ Z t ω) T
  set VB : ℝ := varianceUpperBound y T
  set good : Set Ω := {ω | |adaptiveIPW y p Z T ω - ate y T| ≤ Real.sqrt (Vhat ω / α)}
  set E1 : Set Ω := {ω | Real.sqrt ((1 - η) * VB / α) < |adaptiveIPW y p Z T ω - ate y T|}
  set E2 : Set Ω := {ω | Vhat ω / VB < 1 - η}
  have hcompl_sub : goodᶜ ⊆ E1 ∪ E2 := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, Set.mem_ofPred_eq, not_lt] at hnot
    apply hω; refine hnot.1.trans (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hvb_pos).mp hnot.2) hα_pos.le
  have hE2_sub : E2 ⊆ {ω | η ≤ ‖Vhat ω / VB - 1‖} := fun ω (hω : Vhat ω / VB < 1 - η) ↦ by
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using le_trans (by linarith) (neg_le_abs _)
  have hE2_le : P.real E2 ≤ ε / 2 := (measureReal_mono hE2_sub).trans hV_lt.le
  have hE1_sub : E1 ⊆ {ω | (1 - η) * VB / α ≤ (adaptiveIPW y p Z T ω - ate y T) ^ 2} :=
    fun ω (hω : Real.sqrt ((1 - η) * VB / α) < |adaptiveIPW y p Z T ω - ate y T|) ↦ by
      have hsq : Real.sqrt ((1 - η) * VB / α) ^ 2 ≤ |adaptiveIPW y p Z T ω - ate y T| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hω.le 2
      rwa [Real.sq_sqrt (by positivity), sq_abs] at hsq
  have hdiff_sm : StronglyMeasurable[ℱ T] (fun ω ↦ adaptiveIPW y p Z T ω - ate y T) :=
    (adaptiveIPW_sm hD y T).sub stronglyMeasurable_const
  have hdiff_int : Integrable (fun ω ↦ (adaptiveIPW y p Z T ω - ate y T) ^ 2) P := by
    have hinv := hD.inv_le_of_clipped hclip hh_pos
    have hB_ipw : ∀ ω, |adaptiveIPW y p Z T ω| ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, C * h ((t : ℝ) + 1) := fun ω ↦ by
      rw [adaptiveIPW_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (T : ℝ))]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun t _ ↦ ?_)) (by positivity)
      rw [ipwRoundEstimate_def]; split_ifs
      · rw [abs_div, abs_of_pos (hD.prob_pos t ω), div_eq_mul_inv, ← one_div]
        exact mul_le_mul (hB.abs_le t true) (hinv t ω).1 (one_div_nonneg.mpr
          (hD.prob_pos t ω).le) hB.C_pos.le
      · rw [abs_neg, abs_div, abs_of_pos (hD.one_sub_prob_pos t ω), div_eq_mul_inv, ← one_div]
        exact mul_le_mul (hB.abs_le t false) (hinv t ω).2 (one_div_nonneg.mpr
          (hD.one_sub_prob_pos t ω).le) hB.C_pos.le
    set M := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, C * h ((t : ℝ) + 1) + |ate y T|
    exact hD.integrable_of_bounded (hdiff_sm.pow 2) (B := M ^ 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hB_ipw ω) le_rfl)) 2
  have hvar_eq : ∫ ω, (adaptiveIPW y p Z T ω - ate y T) ^ 2 ∂P =
      ProbabilityTheory.variance (adaptiveIPW y p Z T) P := by
    rw [ProbabilityTheory.variance_eq_integral
        ((adaptiveIPW_sm hD y T).mono (ℱ.le T)).aemeasurable,
      hD.ipw_unbiased y T]
  have hvar_le : ProbabilityTheory.variance (adaptiveIPW y p Z T) P ≤
      (1 + δ / (4 * c ^ 2)) * VB := by
    have hR_le : (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) ^ 2 ≤
        (δ / (4 * c ^ 2)) * VB := by
      have h1 : (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) ^ 2 ≤ δ / (T : ℝ) := by
        rw [show (∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ) ^ 2 =
          ((∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) / (T : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hT_pos.le
      have h2 : δ / (T : ℝ) ≤ (δ / (4 * c ^ 2)) * VB := by
        have hmul := mul_le_mul_of_nonneg_left hvb_ge (by positivity : 0 ≤ δ / (4 * c ^ 2))
        exact hmul.trans_eq' (by field_simp [hB.c_pos.ne', hT_pos.ne'])
      exact h1.trans h2
    linarith [ipwVariance_le_varianceUpperBound hB hD hclip hh_pos hT]
  have hmkv := (mul_le_mul_of_nonneg_left (measureReal_mono hE1_sub) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_int
      ((1 - η) * VB / α))
  rw [hvar_eq] at hmkv
  have hE1_le : P.real E1 ≤ α + ε / 2 := by
    have hratio : ((1 - η) / α) * P.real E1 ≤ 1 + δ / (4 * c ^ 2) := by
      have h1 : (((1 - η) / α) * P.real E1) * VB ≤ (1 + δ / (4 * c ^ 2)) * VB := by
        linarith [hmkv, hvar_le,
          show (((1 - η) / α) * P.real E1) * VB = (1 - η) * VB / α * P.real E1 by ring]
      exact le_of_mul_le_mul_right h1 hvb_pos
    have hdiv : P.real E1 ≤ (α / (1 - η)) * (1 + δ / (4 * c ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hratio (div_nonneg hα_pos.le h1η_pos.le)
      exact h1.trans_eq' (by field_simp [hα_pos.ne', h1η_pos.ne'])
    have hterm1 : α / (1 - η) - α ≤ ε / 4 := by
      have hαη : α * η ≤ ε / 8 :=
        (mul_le_mul_of_nonneg_left hη_eps hα_pos.le).trans_eq (by field_simp [hα_pos.ne'])
      rw [show α / (1 - η) - α = α * η / (1 - η) by field_simp [h1η_pos.ne']; ring]
      rw [div_le_iff₀ h1η_pos]
      nlinarith [mul_le_of_le_one_right hα_pos.le hα_le, hαη]
    have hterm2 : (α / (1 - η)) * (δ / (4 * c ^ 2)) ≤ ε / 4 := by
      have ha12 : α / (1 - η) ≤ 2 := (div_le_iff₀ h1η_pos).mpr (by linarith)
      have hd_eq : δ / (4 * c ^ 2) = ε / 8 := by
        dsimp only [δ]; field_simp [hB.c_pos.ne']; ring
      rw [hd_eq]; exact (mul_le_mul_of_nonneg_right ha12 (by positivity)).trans_eq (by ring)
    linarith
  have hVhat_sm : StronglyMeasurable[ℱ T] Vhat := by
    have hVhat_eq : Vhat = fun ω ↦ (4 / (T : ℝ)) * Real.sqrt
        (estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T *
          estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T) := by
      ext ω; simp only [Vhat, ipwVarianceEstimator_def]
    rw [hVhat_eq]
    exact (stronglyMeasurable_const (b := 4 / (T : ℝ))).mul
      (Real.continuous_sqrt.comp_stronglyMeasurable
        ((estTrue_sm hD y T).mul (estFalse_sm hD y T)))
  have hgood_meas : MeasurableSet[m0] good :=
    measurableSet_le (continuous_abs.measurable.comp ((hdiff_sm.mono (ℱ.le T)).measurable))
      (((hVhat_sm.mono (ℱ.le T)).measurable.div_const α).sqrt)
  have hcompl_eq : P.real good + P.real goodᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hgood_meas, probReal_univ]
  have hcompl_le : P.real goodᶜ ≤ α + ε :=
    (measureReal_mono hcompl_sub).trans ((measureReal_union_le E1 E2).trans (by linarith))
  linarith

end ConfidenceIntervals

end Papers.arxiv_2502_17427
