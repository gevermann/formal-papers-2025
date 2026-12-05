module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cost Calculus, Hamiltonian Ball Supremum, and Value-Function Lipschitz Bounds

Cost-functional integrability and dynamic splitting lemmas, exact evaluation of the bounded-control
Hamiltonian closed-ball supremum (`\eqref{ball_sup_formula}`), and global Lipschitz bounds for
`valueFun` and `unboundedValueFun` (`arXiv:2511.11122`).

## Source correspondence
- Section 2 (`main.tex:333-380`, and Lemma 2.1(iii) cited at
  `main.tex:365`).

## Formalization notes
None.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

section CostCalculus
variable {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
lemma IsUnboundedCtrl.costFunctional_integrableOn (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
      Real.exp (-lam * s)) (Ioi 0) := by
  have hcont : ContinuousOn (fun s ↦ f (ctrlTrajectory x α s) * Real.exp (-lam * s)) (Ioi 0) :=
    (hf.continuous.comp_continuousOn ((hα.ctrlTrajectory_continuousOn x).mono
      Ioi_subset_Ici_self)).mul (Continuous.continuousOn (by fun_prop))
  have h2 : IntegrableOn (fun s ↦ f (ctrlTrajectory x α s) * Real.exp (-lam * s)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul
      (max |fLow| |fHigh|)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_le_max_abs_abs (hf.le_apply _) (hf.apply_le _))
      (Real.exp_pos _).le
  exact ((hα.integrableOn_sq_mul_exp.const_mul (1 / 2 : ℝ)).add h2).congr
    (.of_forall fun s ↦ by simp only [Pi.add_apply, neg_mul]; ring)
lemma IsAdmissibleCtrl.costFunctional_integrableOn (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) : IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) (Ioi 0) :=
  (hα.isUnboundedCtrl hlam).costFunctional_integrableOn hlam hf x
private lemma integral_exp_neg_mul_Ioi (hlam : 0 < lam) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) = 1 / lam := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hlam) 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, one_div]
private lemma integral_interval_exp_neg_mul {T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp; ring
private lemma integral_Ioi_ite_le_exp {T c : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ if s ≤ T then c * Real.exp (-lam * s) else 0) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (if s ≤ T then c * Real.exp (-lam * s) else 0) =
        c * (1 - Real.exp (-lam * T)) / lam := by
  have hE0 : IntegrableOn (fun s ↦ c * Real.exp (-lam * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul c
  have hE : IntegrableOn (fun s ↦ c * Real.exp (-lam * s)) (Ioc 0 T) :=
    hE0.mono_set (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0)
  have hEq : EqOn (fun s ↦ if s ≤ T then c * Real.exp (-lam * s) else 0)
      ((Ioc 0 T).indicator fun s ↦ c * Real.exp (-lam * s)) (Ioi 0) := fun s hs ↦ by
    dsimp only; split_ifs with hsT
    · exact (indicator_of_mem (s := Ioc (0 : ℝ) T) (⟨hs.out, hsT⟩ : s ∈ Ioc (0 : ℝ) T)
        (fun s ↦ c * Real.exp (-lam * s))).symm
    · exact (indicator_of_notMem (s := Ioc (0 : ℝ) T) (fun (h : s ∈ Ioc (0 : ℝ) T) ↦ hsT h.2)
        (fun s ↦ c * Real.exp (-lam * s))).symm
  refine ⟨(hE.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
    (fun s hs ↦ (hEq hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0), ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam]; ring
lemma costFunctional_zero_ctrl (hlam : 0 < lam) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : costFunctional lam f x (fun _ ↦ 0) = f x / lam := by
  simp only [costFunctional_apply, norm_zero, sq, mul_zero, zero_add, ctrlTrajectory_zero_ctrl]
  rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam, mul_one_div]
lemma IsUnboundedCtrl.shiftedCostFunctional_eq_costFunctional_sub (hlam : 0 < lam)
    (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    shiftedCostFunctional lam f x α = costFunctional lam f x α - globalMinVal f / lam := by
  have hI2 : IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      (f (ctrlTrajectory x α s) - globalMinVal f)) * Real.exp (-lam * s)) (Ioi 0) := by
    simpa only [shiftedObj_apply] using hα.costFunctional_integrableOn hlam hf.shiftedObj x
  have hsub : ∫ s in Ioi (0 : ℝ), (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
      Real.exp (-lam * s) - ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + (f (ctrlTrajectory x α s) - globalMinVal f))
        * Real.exp (-lam * s)) = globalMinVal f / lam := by
    rw [show (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) -
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + (f (ctrlTrajectory x α s) - globalMinVal f)) *
          Real.exp (-lam * s)) = fun s ↦ globalMinVal f * Real.exp (-lam * s) from
      funext fun s ↦ by ring, integral_const_mul, integral_exp_neg_mul_Ioi hlam, mul_one_div]
  rw [costFunctional_apply, shiftedCostFunctional_apply]
  linarith [integral_sub (hα.costFunctional_integrableOn hlam hf x) hI2]
lemma shiftedCostFunctional_eq_costFunctional_sub (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) :
    shiftedCostFunctional lam f x α = costFunctional lam f x α - globalMinVal f / lam :=
  (hα.isUnboundedCtrl hlam).shiftedCostFunctional_eq_costFunctional_sub hlam hf x
lemma IsUnboundedCtrl.le_costFunctional (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    fLow / lam ≤ costFunctional lam f x α := by
  have hmono := setIntegral_mono_on
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul fLow)
    (hα.costFunctional_integrableOn hlam hf x) measurableSet_Ioi fun s _ ↦
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖α s‖, hf.le_apply (ctrlTrajectory x α s)])
        (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam, mul_one_div] at hmono
  rwa [costFunctional_apply]
lemma le_costFunctional (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) :
    fLow / lam ≤ costFunctional lam f x α := (hα.isUnboundedCtrl hlam).le_costFunctional hlam hf x
lemma valueFun_bddBelow (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {v | ∃ α, IsAdmissibleCtrl M α ∧ v = costFunctional lam f x α} :=
  ⟨fLow / lam, fun _ ⟨_, hα, hv⟩ ↦ hv ▸ le_costFunctional hlam hf x hα⟩
lemma valueFun_nonempty (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    {v | ∃ α, IsAdmissibleCtrl M α ∧ v = costFunctional lam f x α}.Nonempty :=
  ⟨costFunctional lam f x (fun _ ↦ 0), fun _ ↦ 0, IsAdmissibleCtrl.zero hM, rfl⟩
lemma valueFun_le_costFunctional (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) : valueFun lam M f x ≤ costFunctional lam f x α :=
  by rw [valueFun_def]; exact csInf_le (valueFun_bddBelow hlam hf x) ⟨α, hα, rfl⟩
lemma le_valueFun_of_forall (hM : 0 ≤ M) {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : ∀ α, IsAdmissibleCtrl M α → c ≤ costFunctional lam f x α) : c ≤ valueFun lam M f x :=
  by rw [valueFun_def]; exact le_csInf (valueFun_nonempty hM x) fun _ ⟨α, hα, hv⟩ ↦ hv ▸ hc α hα
lemma unboundedValueFun_bddBelow (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {v | ∃ α, IsUnboundedCtrl lam α ∧ v = costFunctional lam f x α} :=
  ⟨fLow / lam, fun _ ⟨_, hα, hv⟩ ↦ hv ▸ hα.le_costFunctional hlam hf x⟩
lemma unboundedValueFun_nonempty (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    {v | ∃ α, IsUnboundedCtrl lam α ∧ v = costFunctional lam f x α}.Nonempty :=
  ⟨costFunctional lam f x (fun _ ↦ 0), fun _ ↦ 0, IsUnboundedCtrl.zero hlam, rfl⟩
lemma unboundedValueFun_le_costFunctional (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    unboundedValueFun lam f x ≤ costFunctional lam f x α :=
  by rw [unboundedValueFun_def]; exact csInf_le (unboundedValueFun_bddBelow hlam hf x) ⟨α, hα, rfl⟩
lemma le_unboundedValueFun_of_forall (hlam : 0 < lam) {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : ∀ α, IsUnboundedCtrl lam α → c ≤ costFunctional lam f x α) :
    c ≤ unboundedValueFun lam f x :=
  by
  rw [unboundedValueFun_def]
  exact le_csInf (unboundedValueFun_nonempty hlam x) fun _ ⟨α, hα, hv⟩ ↦ hv ▸ hc α hα
lemma unboundedValueFun_le_valueFun (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : unboundedValueFun lam f x ≤ valueFun lam M f x :=
  le_valueFun_of_forall hM fun _ hα ↦
    unboundedValueFun_le_costFunctional hlam hf (hα.isUnboundedCtrl hlam)
lemma shiftedValueFun_eq_valueFun_sub (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    shiftedValueFun lam M f x = valueFun lam M f x - globalMinVal f / lam := by
  refine le_antisymm ?_ ?_
  · have hle : shiftedValueFun lam M f x + globalMinVal f / lam ≤ valueFun lam M f x :=
      le_valueFun_of_forall hM fun α hα ↦ by
        have hs := valueFun_le_costFunctional hlam hf.shiftedObj (x := x) hα
        rw [← shiftedValueFun_def, ← shiftedCostFunctional_def,
          shiftedCostFunctional_eq_costFunctional_sub hlam hf x hα] at hs; linarith
    linarith
  · rw [shiftedValueFun_def]; refine le_valueFun_of_forall hM fun α hα ↦ ?_
    rw [← shiftedCostFunctional_def, shiftedCostFunctional_eq_costFunctional_sub hlam hf x hα]
    linarith [valueFun_le_costFunctional hlam hf (x := x) hα]
lemma le_valueFun (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : fLow / lam ≤ valueFun lam M f x :=
  le_valueFun_of_forall hM fun _ hα ↦ le_costFunctional hlam hf x hα
lemma valueFun_le_div (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : valueFun lam M f x ≤ f x / lam := by
  rw [← costFunctional_zero_ctrl hlam f x]
  exact valueFun_le_costFunctional hlam hf (IsAdmissibleCtrl.zero hM)
lemma valueFun_le_high_div (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : valueFun lam M f x ≤ fHigh / lam :=
  (valueFun_le_div hlam hM hf x).trans (div_le_div_of_nonneg_right (hf.apply_le x) hlam.le)
lemma shiftedValueFun_nonneg (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ shiftedValueFun lam M f x := by
  simpa [shiftedValueFun_def, zero_div] using le_valueFun hlam hM hf.shiftedObj x
lemma shiftedValueFun_le_div (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : shiftedValueFun lam M f x ≤ (f x - fLow) / lam := by
  rw [shiftedValueFun_eq_valueFun_sub hlam hM hf x, ← hf.low_eq_globalMinVal, sub_div]
  exact sub_le_sub_right (valueFun_le_div hlam hM hf x) _
lemma le_unboundedValueFun (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : fLow / lam ≤ unboundedValueFun lam f x :=
  le_unboundedValueFun_of_forall hlam fun _ hα ↦ hα.le_costFunctional hlam hf x
lemma unboundedValueFun_le_div (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) : unboundedValueFun lam f x ≤ f x / lam := by
  rw [← costFunctional_zero_ctrl hlam f x]
  exact unboundedValueFun_le_costFunctional hlam hf (IsUnboundedCtrl.zero hlam)
lemma IsUnboundedCtrl.costFunctional_split {T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    costFunctional lam f x α =
      (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
        Real.exp (-lam * s)) +
      Real.exp (-lam * T) * costFunctional lam f (ctrlTrajectory x α T) (fun s ↦ α (s + T)) := by
  have hI := hα.costFunctional_integrableOn hlam hf x
  rw [costFunctional_apply, ← intervalIntegral.integral_interval_add_Ioi hI
    (hI.mono_set (Ioi_subset_Ioi hT))]; congr 1
  have htr := (measurePreserving_add_right volume T).setIntegral_preimage_emb
    (measurableEmbedding_addRight T)
    (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) (Ioi T)
  rw [show (fun s ↦ s + T) ⁻¹' Ioi T = Ioi 0 by ext s; simp [mem_Ioi]] at htr
  rw [← htr, costFunctional_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [← hα.ctrlTrajectory_shift x hT hs.out.le,
    show -lam * (s + T) = -lam * T + -lam * s by ring, Real.exp_add]; ring
lemma costFunctional_split {T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) :
    costFunctional lam f x α =
      (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
        Real.exp (-lam * s)) +
      Real.exp (-lam * T) * costFunctional lam f (ctrlTrajectory x α T) (fun s ↦ α (s + T)) :=
  (hα.isUnboundedCtrl hlam).costFunctional_split hlam hT hf x
lemma IsUnboundedCtrl.costFunctional_piecewise {T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n))
    {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hα₁ : IsUnboundedCtrl lam α₁)
    (hα₂ : IsUnboundedCtrl lam α₂) :
    costFunctional lam f x (fun s ↦ if s < T then α₁ s else α₂ (s - T)) =
      (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α₁ s‖ ^ 2 + f (ctrlTrajectory x α₁ s)) *
        Real.exp (-lam * s)) +
      Real.exp (-lam * T) * costFunctional lam f (ctrlTrajectory x α₁ T) α₂ := by
  rw [(hα₁.piecewise hα₂ hT).costFunctional_split hlam hT hf x,
    hα₁.ctrlTrajectory_piecewise_left x hT le_rfl]; congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne T] with s hsT hsIoc
    have hlt : s < T := lt_of_le_of_ne (uIoc_of_le hT ▸ hsIoc).2 hsT
    rw [hα₁.ctrlTrajectory_piecewise_left x (uIoc_of_le hT ▸ hsIoc).1.le
      (uIoc_of_le hT ▸ hsIoc).2 (α₂ := α₂)]; simp only [hlt, ↓reduceIte]
  · rw [costFunctional_apply, costFunctional_apply]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hint : ∫ r in (0 : ℝ)..s, (if r + T < T then α₁ (r + T) else α₂ r) =
        ∫ r in (0 : ℝ)..s, α₂ r := intervalIntegral.integral_congr_ae (by
      filter_upwards with r hr
      simp only [not_lt.2 (by linarith [(uIoc_of_le hs.out.le ▸ hr).1] : T ≤ r + T), ↓reduceIte])
    simp only [not_lt.2 (by linarith [hs.out] : T ≤ s + T), ↓reduceIte, add_sub_cancel_right]
    simp only [ctrlTrajectory_apply]; rw [hint]
lemma costFunctional_piecewise {T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα₁ : IsAdmissibleCtrl M α₁) (hα₂ : IsAdmissibleCtrl M α₂) :
    costFunctional lam f x (fun s ↦ if s < T then α₁ s else α₂ (s - T)) =
      (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α₁ s‖ ^ 2 + f (ctrlTrajectory x α₁ s)) *
        Real.exp (-lam * s)) +
      Real.exp (-lam * T) * costFunctional lam f (ctrlTrajectory x α₁ T) α₂ :=
  (hα₁.isUnboundedCtrl hlam).costFunctional_piecewise hlam hT hf x (hα₂.isUnboundedCtrl hlam)
end CostCalculus
/-! #### Hamiltonian closed-ball supremum (`\eqref{ball_sup_formula}`) -/
/-- Exact closed-form supremum of `α ↦ -⟨α, p⟩ - (1/2)‖α‖²` over `closedBall 0 M`. -/
theorem sSup_closedBall_neg_inner_sub_half_sq {M : ℝ} (hM : 0 ≤ M)
    (p : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun α : EuclideanSpace ℝ (Fin n) ↦
      -inner ℝ α p - (1 / 2 : ℝ) * ‖α‖ ^ 2) '' Metric.closedBall 0 M) =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * max (‖p‖ - M) 0 ^ 2 := by
  have hid (α : EuclideanSpace ℝ (Fin n)) :
      -inner ℝ α p - (1 / 2 : ℝ) * ‖α‖ ^ 2 = (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖α + p‖ ^ 2 := by
    rw [norm_add_sq_real]; ring
  have hne : ((fun α : EuclideanSpace ℝ (Fin n) ↦
      -inner ℝ α p - (1 / 2 : ℝ) * ‖α‖ ^ 2) '' Metric.closedBall 0 M).Nonempty :=
    ⟨_, 0, mem_closedBall_self hM, rfl⟩
  have hupp : ∀ v ∈ (fun α : EuclideanSpace ℝ (Fin n) ↦
      -inner ℝ α p - (1 / 2 : ℝ) * ‖α‖ ^ 2) '' Metric.closedBall 0 M,
      v ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * max (‖p‖ - M) 0 ^ 2 := by
    rintro _ ⟨α, hα, rfl⟩; dsimp only; rw [hid α]
    have hαM : ‖α‖ ≤ M := mem_closedBall_zero_iff.1 hα
    have hrev : ‖p‖ - M ≤ ‖α + p‖ := by
      have h1 := norm_sub_norm_le (-p) α; rw [norm_neg] at h1
      linarith [show ‖-p - α‖ = ‖α + p‖ by rw [← norm_neg (-p - α)]; congr 1; abel]
    linarith [sq_le_sq' (by linarith [norm_nonneg (α + p), le_max_right (‖p‖ - M) 0])
      (max_le hrev (norm_nonneg _))]
  refine le_antisymm (csSup_le hne hupp) (le_csSup ⟨_, hupp⟩ ?_)
  by_cases hpM : ‖p‖ ≤ M
  · refine ⟨-p, mem_closedBall_zero_iff.2 (by simpa [norm_neg] using hpM), ?_⟩
    dsimp only; rw [hid (-p), neg_add_cancel, norm_zero, max_eq_right (sub_nonpos.2 hpM)]
  · have hpM_lt : M < ‖p‖ := not_le.1 hpM; have hp_pos : 0 < ‖p‖ := hM.trans_lt hpM_lt
    refine ⟨-(M / ‖p‖) • p, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hM hp_pos.le),
        div_mul_cancel₀ _ hp_pos.ne']), ?_⟩
    dsimp only; rw [hid, show -(M / ‖p‖) • p + p = (1 - M / ‖p‖) • p by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hp_pos).2 hpM_lt.le)), sub_mul, one_mul,
      div_mul_cancel₀ _ hp_pos.ne', max_eq_left (sub_nonneg.2 hpM_lt.le)]
lemma sSup_closedBall_neg_inner_sub_half_sq_ite {M : ℝ} (hM : 0 ≤ M)
    (p : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun α : EuclideanSpace ℝ (Fin n) ↦
      -inner ℝ α p - (1 / 2 : ℝ) * ‖α‖ ^ 2) '' Metric.closedBall 0 M) =
      if ‖p‖ ≤ M then (1 / 2 : ℝ) * ‖p‖ ^ 2 else M * ‖p‖ - (1 / 2 : ℝ) * M ^ 2 := by
  rw [sSup_closedBall_neg_inner_sub_half_sq hM p]; split_ifs with hpM
  · rw [max_eq_right (sub_nonpos.2 hpM)]; ring
  · rw [max_eq_left (sub_nonneg.2 (not_le.1 hpM).le)]; ring
/-! #### Uniform bounds and global Lipschitz continuity of `valueFun` and `unboundedValueFun` -/
private lemma steering_shifted_cost_bound {lam fLow fHigh v : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hv : 0 < v) {x z : EuclideanSpace ℝ (Fin n)} (hxz : x ≠ z)
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    shiftedCostFunctional lam f x (fun s ↦ if s < ‖x - z‖ / v then
      (v / ‖x - z‖) • (z - x) else α (s - ‖x - z‖ / v)) ≤
      ((1 / 2 : ℝ) * v + (fHigh - fLow) / v) * ‖x - z‖ + shiftedCostFunctional lam f z α := by
  set d := ‖x - z‖; set T := d / v; set w : EuclideanSpace ℝ (Fin n) := (v / d) • (z - x)
  have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have hT_nonneg : 0 ≤ T := div_nonneg hd_pos.le hv.le
  have hw_norm : ‖w‖ = v := by
    simp only [w, norm_smul, Real.norm_of_nonneg (div_nonneg hv.le hd_pos.le), norm_sub_rev z x]
    exact div_mul_cancel₀ v hd_pos.ne'
  have hreach : ctrlTrajectory x (fun _ ↦ w) T = z := by
    rw [ctrlTrajectory_const]; simp only [T, w, smul_smul]
    rw [show d / v * (v / d) = 1 by field_simp, one_smul, add_sub_cancel]
  have hpw :=
    (IsUnboundedCtrl.const hlam w).costFunctional_piecewise hlam hT_nonneg hf.shiftedObj x hα
  rw [hreach] at hpw
  simp only [← shiftedCostFunctional_def] at hpw
  have h_nonneg_tail : 0 ≤ shiftedCostFunctional lam f z α := by
    simpa [zero_div] using hα.le_costFunctional hlam hf.shiftedObj z
  have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
      Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x (fun _ ↦ w) s)) *
        Real.exp (-lam * s) := by
    simp_rw [ctrlTrajectory_const]
    exact (continuous_const.add (hf.shiftedObj.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h_head_le : ∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
      Papers.arxiv_2511_11122.shiftedObj f
        (ctrlTrajectory x (fun _ ↦ w) s)) * Real.exp (-lam * s) ≤
      ((1 / 2 : ℝ) * v ^ 2 + (fHigh - fLow)) * T := by
    have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := T)
      ((1 / 2 : ℝ) * v ^ 2 + (fHigh - fLow))
    simp only [sub_zero, smul_eq_mul, mul_comm T _] at hconst; rw [← hconst]
    refine intervalIntegral.integral_mono_on hT_nonneg (hfn.intervalIntegrable 0 T)
      intervalIntegrable_const fun s hs ↦ ?_
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x (fun _ ↦ w) s) := by
      linarith [sq_nonneg ‖w‖, hf.shiftedObj.le_apply (ctrlTrajectory x (fun _ ↦ w) s)]
    have h2 : (1 / 2 : ℝ) * ‖w‖ ^ 2 + Papers.arxiv_2511_11122.shiftedObj f
        (ctrlTrajectory x (fun _ ↦ w) s) ≤ (1 / 2 : ℝ) * v ^ 2 + (fHigh - fLow) := by
      rw [hw_norm]; linarith [hf.shiftedObj.apply_le (ctrlTrajectory x (fun _ ↦ w) s)]
    nlinarith [Real.exp_le_one_iff.2 (by nlinarith [hs.1] : -lam * s ≤ 0), Real.exp_pos (-lam * s)]
  have halg : ((1 / 2 : ℝ) * v ^ 2 + (fHigh - fLow)) * T =
      ((1 / 2 : ℝ) * v + (fHigh - fLow) / v) * d := by dsimp only [T]; field_simp
  nlinarith [Real.exp_le_one_iff.2 (by nlinarith : -lam * T ≤ 0)]
private lemma half_mul_sqrt_add_div_sqrt {a : ℝ} (ha : 0 < a) :
    (1 / 2 : ℝ) * √(2 * a) + a / √(2 * a) = √(2 * a) := by
  have hpos : 0 < √(2 * a) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(2 * a) * √(2 * a) = 2 * a := Real.mul_self_sqrt (by positivity)
  field_simp; nlinarith
private lemma valueFun_diff_le_of_speed {lam M fLow fHigh v : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hv : 0 < v) (hvM : v ≤ M) : ∀ x z, |valueFun lam M f x - valueFun lam M f z| ≤
      ((1 / 2 : ℝ) * v + (fHigh - fLow) / v) * ‖x - z‖ := by
  have hM0 : 0 ≤ M := hv.le.trans hvM
  suffices h : ∀ a b, valueFun lam M f a - valueFun lam M f b ≤
      ((1 / 2 : ℝ) * v + (fHigh - fLow) / v) * ‖a - b‖ by
    intro x z; have hzx := h z x; rw [norm_sub_rev z x] at hzx; exact abs_le.2 ⟨by linarith, h x z⟩
  intro a b; rcases eq_or_ne a b with rfl | hab; · simp
  have hsh : shiftedValueFun lam M f a -
      ((1 / 2 : ℝ) * v + (fHigh - fLow) / v) * ‖a - b‖ ≤ shiftedValueFun lam M f b := by
    simp only [shiftedValueFun_def]; refine le_valueFun_of_forall hM0 fun α hα ↦ ?_
    have hd_pos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have hw_norm : ‖(v / ‖a - b‖) • (b - a)‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hv.le hd_pos.le), norm_sub_rev b a,
        div_mul_cancel₀ v hd_pos.ne']; exact hvM
    have hbd := steering_shifted_cost_bound hlam hf hv hab (hα.isUnboundedCtrl hlam)
    have hle_val := valueFun_le_costFunctional hlam hf.shiftedObj (x := a)
      ((IsAdmissibleCtrl.const hw_norm).piecewise hα (T := ‖a - b‖ / v))
    rw [shiftedCostFunctional_def] at hbd; linarith
  rw [shiftedValueFun_eq_valueFun_sub hlam hM0 hf a,
    shiftedValueFun_eq_valueFun_sub hlam hM0 hf b] at hsh; linarith

/-- Global Lipschitz bound for `valueFun` (`|u_λ(x) - u_λ(z)| ≤ √(2(fHigh - fLow)) ‖x - z‖`)
whenever `M ≥ √(2(fHigh - fLow))`. -/
theorem abs_valueFun_sub_le {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (x z : EuclideanSpace ℝ (Fin n)) :
    |valueFun lam M f x - valueFun lam M f z| ≤ √(2 * (fHigh - fLow)) * ‖x - z‖ := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  rcases hf.low_le_high.eq_or_lt with hfl | hfl
  · have hconst (y) : valueFun lam M f y = fLow / lam :=
      le_antisymm ((valueFun_le_div hlam hM0 hf y).trans
        (by rw [le_antisymm (hfl ▸ hf.apply_le y) (hf.le_apply y)])) (le_valueFun hlam hM0 hf y)
    rw [hconst x, hconst z, sub_self, abs_zero]; positivity
  · simpa only [half_mul_sqrt_add_div_sqrt (sub_pos.2 hfl)] using
      valueFun_diff_le_of_speed hlam hf (Real.sqrt_pos.2 (by linarith)) hM x z
lemma lipschitzWith_valueFun {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M) :
    LipschitzWith (Real.toNNReal √(2 * (fHigh - fLow))) (valueFun lam M f) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact abs_valueFun_sub_le hlam hf hM x z
private lemma unboundedValueFun_shiftedObj {lam fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (y : EuclideanSpace ℝ (Fin n)) :
    unboundedValueFun lam (shiftedObj f) y = unboundedValueFun lam f y - globalMinVal f / lam := by
  refine le_antisymm ?_ ?_
  · have hle : unboundedValueFun lam (shiftedObj f) y + globalMinVal f / lam ≤
        unboundedValueFun lam f y := le_unboundedValueFun_of_forall hlam fun α hα ↦ by
      have hs := unboundedValueFun_le_costFunctional hlam hf.shiftedObj (x := y) hα
      rw [← shiftedCostFunctional_def,
        hα.shiftedCostFunctional_eq_costFunctional_sub hlam hf y] at hs; linarith
    linarith
  · refine le_unboundedValueFun_of_forall hlam fun α hα ↦ ?_
    rw [← shiftedCostFunctional_def, hα.shiftedCostFunctional_eq_costFunctional_sub hlam hf y]
    linarith [unboundedValueFun_le_costFunctional hlam hf (x := y) hα]

/-- Global Lipschitz bound for `unboundedValueFun` (`|u_{λ,∞}(x) - u_{λ,∞}(z)| ≤
√(2(fHigh - fLow)) ‖x - z‖`) for all `lam > 0`. -/
theorem abs_unboundedValueFun_sub_le {lam fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (x z : EuclideanSpace ℝ (Fin n)) :
    |unboundedValueFun lam f x - unboundedValueFun lam f z| ≤
      √(2 * (fHigh - fLow)) * ‖x - z‖ := by
  suffices h : ∀ a b, unboundedValueFun lam f a - unboundedValueFun lam f b ≤
      √(2 * (fHigh - fLow)) * ‖a - b‖ by
    have hzx := h z x; rw [norm_sub_rev z x] at hzx; exact abs_le.2 ⟨by linarith, h x z⟩
  intro a b; rcases eq_or_ne a b with rfl | hab; · simp
  rcases hf.low_le_high.eq_or_lt with hfl | hfl
  · have hconst (y) : unboundedValueFun lam f y = fLow / lam := le_antisymm
      ((unboundedValueFun_le_div hlam hf y).trans (by rw [le_antisymm (hfl ▸ hf.apply_le y)
        (hf.le_apply y)])) (le_unboundedValueFun hlam hf y)
    rw [hconst a, hconst b, sub_self]; positivity
  set v := √(2 * (fHigh - fLow)); have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hsh : unboundedValueFun lam (shiftedObj f) a - v * ‖a - b‖ ≤
      unboundedValueFun lam (shiftedObj f) b := by
    refine le_unboundedValueFun_of_forall hlam fun α hα ↦ ?_
    have hbd := steering_shifted_cost_bound hlam hf hv hab hα
    rw [half_mul_sqrt_add_div_sqrt (sub_pos.2 hfl)] at hbd
    have hle_val := unboundedValueFun_le_costFunctional hlam hf.shiftedObj (x := a)
      ((IsUnboundedCtrl.const hlam ((v / ‖a - b‖) • (b - a))).piecewise hα
        (div_nonneg (norm_nonneg (a - b)) hv.le))
    rw [shiftedCostFunctional_def] at hbd; linarith
  rw [unboundedValueFun_shiftedObj hlam hf a, unboundedValueFun_shiftedObj hlam hf b] at hsh
  linarith
lemma lipschitzWith_unboundedValueFun {lam fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) :
    LipschitzWith (Real.toNNReal √(2 * (fHigh - fLow))) (unboundedValueFun lam f) :=
  LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact abs_unboundedValueFun_sub_le hlam hf x z
lemma continuous_valueFun {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh) :
    Continuous (valueFun lam M f) := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hEq : valueFun lam 0 f = fun x ↦ f x / lam := by
      ext x
      refine le_antisymm (valueFun_le_div hlam le_rfl hf x)
        (le_valueFun_of_forall le_rfl fun α hα ↦ ?_)
      have h0 : ∀ s ≥ 0, α s = 0 := fun s hs ↦ norm_le_zero_iff.1 (hα.norm_le hs)
      have htr : ∀ s ≥ 0, ctrlTrajectory x α s = x := fun s hs ↦ by
        simp only [ctrlTrajectory_apply, add_eq_left]
        exact (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦
          h0 r (uIcc_of_le hs ▸ hr).1).trans intervalIntegral.integral_zero
      rw [← costFunctional_zero_ctrl hlam f x, costFunctional_apply, costFunctional_apply]
      exact le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [h0 s hs.out.le, htr s hs.out.le, ctrlTrajectory_zero_ctrl])
    rw [hEq]; exact hf.continuous.div_const lam
  · have hnn : 0 ≤ (1 / 2 : ℝ) * M + (fHigh - fLow) / M :=
      add_nonneg (by positivity) (div_nonneg (sub_nonneg.2 hf.low_le_high) hMpos.le)
    let K : ℝ≥0 := ⟨(1 / 2 : ℝ) * M + (fHigh - fLow) / M, hnn⟩
    refine (LipschitzWith.of_dist_le_mul (K := K) fun x z ↦ ?_).continuous
    have h := valueFun_diff_le_of_speed hlam hf hMpos le_rfl x z
    rwa [← Real.dist_eq, ← dist_eq_norm,
      show (1 / 2 : ℝ) * M + (fHigh - fLow) / M = (K : ℝ) from rfl] at h

end Papers.arxiv_2511_11122
end
